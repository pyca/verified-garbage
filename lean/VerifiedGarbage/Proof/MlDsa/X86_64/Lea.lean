module

public import VerifiedGarbage.Proof.Framework.X86_64.LeaCall
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.KeyGen
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.PrimsOk
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify

/-! # ML-DSA's primitives, called with their addresses in `r11`

The shared bodies of ML-DSA's x86-64 variants call the functions the variants
differ in through their slots, by `mov r11, [slot]; call r11`, which reaches
each with its address in `r11` (`Slotted.slotR`): as a direct call of
`leaCall n c`. The proofs of the bodies are over direct calls of their
primitives, so they hold of the slots' calls once each primitive's facts hold
of `leaCall n c`: here, from `c`'s, for contracts that read neither `r10`,
`r11` nor the flags (`Insens`). -/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Lea

open VG VG.X86_64
open VG.Impl.ForwardCall.X86_64 (leaCall)

/-! ## What the code of `leaCall n c` is -/

theorem nosp {n : String} {c : Prog isa} (h : NoSp c) : NoSp (leaCall n c) := by
  intro i hi
  simp only [leaCall, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | hi
  · rfl
  · exact h i hi

theorem allInstrs {p : Instr → Bool} {n : String} {c : Prog isa} (hp : p (.leaSym .r11 n) = true)
    (h : c.allInstrs p = true) : (leaCall n c).allInstrs p = true := by
  simp [leaCall, Code.allInstrs, hp, h]

theorem all {p : Instr → Bool} {n : String} {c : Prog isa} (hp : p (.leaSym .r11 n) = true)
    (h : c.all p = true) : (leaCall n c).all p = true := by
  simp [leaCall, Code.all, hp, h]

theorem depth_eq {n : String} {c : Prog isa} : (leaCall n c).depth = c.depth := by
  simp only [leaCall, Code.depth, Nat.zero_max]

theorem ctlOk_leaCall {n : String} {c : Prog isa} (h : ctlOk c = true) : ctlOk (leaCall n c) = true := by
  simp [leaCall, ctlOk, KList.all, loadsMxcsr, h]

/-! ## Contracts that read none of `r10`, `r11` and the flags -/

theorem absorb_insens : Insens Proof.Sha3.absorbX86_64 :=
  ⟨fun s u h hp => by simp only [Proof.Sha3.absorbX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.rd, h.wr]; exact hp,
    fun s u s' h hp => by simp only [Proof.Sha3.absorbX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.mem] at hp; exact hp,
    fun s₁ s₂ u₁ u₂ h₁ h₂ hp => by simp only [Proof.Sha3.absorbX86_64] at hp ⊢; simp (disch := decide) only [h₁.gpr, h₂.gpr]; exact hp⟩

theorem pad_insens : Insens Proof.Sha3.padX86_64 :=
  ⟨fun s u h hp => by simp only [Proof.Sha3.padX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.rd, h.wr]; exact hp,
    fun s u s' h hp => by simp only [Proof.Sha3.padX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.mem] at hp; exact hp,
    fun s₁ s₂ u₁ u₂ h₁ h₂ hp => by simp only [Proof.Sha3.padX86_64] at hp ⊢; simp (disch := decide) only [h₁.gpr, h₂.gpr]; exact hp⟩

theorem squeeze_insens : Insens Proof.Sha3.squeezeX86_64 :=
  ⟨fun s u h hp => by simp only [Proof.Sha3.squeezeX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.rd, h.wr]; exact hp,
    fun s u s' h hp => by simp only [Proof.Sha3.squeezeX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.mem] at hp; exact hp,
    fun s₁ s₂ u₁ u₂ h₁ h₂ hp => by simp only [Proof.Sha3.squeezeX86_64] at hp ⊢; simp (disch := decide) only [h₁.gpr, h₂.gpr]; exact hp⟩

/-! ## The bundles of facts the proofs take of the primitives -/

theorem spongeFn {n : String} {c : Prog isa} {k : Contract isa} (hk : Insens k)
    (h : Proof.MlKem.X86_64.SpongeFn c k) : Proof.MlKem.X86_64.SpongeFn (leaCall n c) k :=
  ⟨correct_leaCall hk h.ok, ct_leaCall hk h.ct, nosp h.nosp, by rw [depth_eq]; exact h.depth⟩

theorem spongeOk {na np nq : String} {a p q : Prog isa} (h : Proof.MlKem.X86_64.SpongeOk a p q) :
    Proof.MlKem.X86_64.SpongeOk (leaCall na a) (leaCall np p) (leaCall nq q) :=
  ⟨spongeFn absorb_insens h.absorb, spongeFn pad_insens h.pad, spongeFn squeeze_insens h.squeeze,
    ⟨allInstrs rfl h.noMx.1, allInstrs rfl h.noMx.2.1, allInstrs rfl h.noMx.2.2⟩,
    ⟨all rfl h.spSafe.1, all rfl h.spSafe.2.1, all rfl h.spSafe.2.2⟩⟩

theorem retPub {n : String} {c : Prog isa} {k : Contract isa} (hk : Insens k)
    (h : Proof.MlDsa.X86_64.RetPub k c) : Proof.MlDsa.X86_64.RetPub k (leaCall n c) :=
  relCT_leaCall hk h

/-! ## Key generation -/

section KeyGen
open VG.Proof.MlDsa.X86_64.KeyGen

theorem callee {n : String} {c : Prog isa} {k : Nat → Contract isa} (hk : ∀ stk, Insens (k stk))
    (h : Callee c k) : Callee (leaCall n c) k :=
  ⟨h.verified.elim fun stk h => ⟨stk, h.1, VG.X86_64.Verified.leaCall h.2 (hk stk)⟩, nosp h.nosp, allInstrs rfl h.mx,
    by rw [depth_eq]; exact h.depth⟩

theorem callee8 {n : String} {c : Prog isa} (h : Callee8 c) : Callee8 (leaCall n c) :=
  ⟨VG.X86_64.Verified.leaCall h.verified (Insens.sig abiInsens), nosp h.nosp, allInstrs rfl h.mx, by rw [depth_eq]; exact h.depth⟩

theorem rejh_insens (m : Nat) (N : Impl.MlDsa.X86_64.Sample.Rej8.Count) : Insens (Rej8.gK m N) := by
  have area : ∀ {s u}, Scr s u → Proof.Sha3.X86_64.Shake34.ahR m u = Proof.Sha3.X86_64.Shake34.ahR m s ∧
      Proof.Sha3.X86_64.Shake34.ahW m u = Proof.Sha3.X86_64.Shake34.ahW m s := fun h => by
    unfold Proof.Sha3.X86_64.Shake34.ahR Proof.Sha3.X86_64.Shake34.ahW
    simp (disch := decide) only [h.gpr, and_self]
  have regs : ∀ {s u}, Scr s u → Rej8.sdR u = Rej8.sdR s ∧ Rej8.aR u m N = Rej8.aR s m N ∧ Rej8.scrR u = Rej8.scrR s ∧
      Rej8.stkR u = Rej8.stkR s ∧ MlKem.X86_64.retR u = MlKem.X86_64.retR s ∧ Rej8.stR u = Rej8.stR s ∧
      Rej8.datR u m = Rej8.datR s m := fun {s u} h => by
    have e : ∀ r, r ≠ .r10 → r ≠ .r11 → u.gpr r = s.gpr r := fun r h1 h2 => h.gpr h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Rej8.sdR, Rej8.sd, e _ (by decide) (by decide)]
    · rw [Rej8.aR, Rej8.aP, e _ (by decide) (by decide)]
    · rw [Rej8.scrR, Rej8.scr, e _ (by decide) (by decide)]
    · rw [Rej8.stkR, e _ (by decide) (by decide)]
    · rw [MlKem.X86_64.retR, e _ (by decide) (by decide)]
    · rw [Rej8.stR, e _ (by decide) (by decide)]
    · rw [Rej8.datR, e _ (by decide) (by decide)]
  have post : ∀ {s u}, Scr s u → (∀ k, Rej8.L u k = Rej8.L s k) ∧ Rej8.aP u = Rej8.aP s ∧
      ∀ H M, Rej8.SP u m H M = Rej8.SP s m H M := fun {s u} h => by
    refine ⟨fun k => ?_, h.gpr (by decide) (by decide), fun H M => ?_⟩
    · rw [Rej8.L, Rej8.B, Rej8.sd, h.mem, h.gpr (by decide) (by decide)]
    · unfold Rej8.SP
      rw [h.mem, h.gpr (r := .rcx) (by decide) (by decide), h.gpr (r := .r8) (by decide) (by decide)]
  refine ⟨fun s u h hp => ?_, fun s u s' h hp => ?_, fun s₁ s₂ u₁ u₂ h₁ h₂ hp => ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := regs h
    refine Rej8.Pre.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p12 fun h0 => ?_
    · rw [(area h).1, h.rd, p1, e1]
    · rw [(area h).2, h.wr, p2, e2, e3]
    · rw [e1, e2]; exact p3
    · rw [e1, e3]; exact p4
    · rw [e2, e3]; exact p5
    · rw [e5, e2]; exact p6
    · rw [e5, e3]; exact p7
    · rw [e4, e1]; exact p8
    · rw [e4, e2]; exact p9
    · rw [e4, e3]; exact p10
    · rw [Rej8.scr, h.gpr (by decide) (by decide)]; exact p11
    · obtain ⟨q1, q2, q3⟩ := p13 h0
      exact ⟨by rw [h.gpr (by decide) (by decide)]; exact q1, by rw [e1, e2, e3, e4, e5, e6, e7]; exact q2,
        by rw [e2, e3, e4, e7]; exact q3⟩
  · obtain ⟨eL, ea, eS⟩ := post h
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨h1.trans ?_, fun k hk hl hL => ?_, by rw [← eS]; exact h3⟩
    · unfold Rej8.okN; simp only [eL]
    · have := h2 k hk hl (by rw [eL]; exact hL)
      rwa [eL, ea] at this
  · obtain ⟨⟨q1, q2, q3, q4, q5⟩, q6⟩ := hp
    have e₁ : ∀ r, r ≠ .r10 → r ≠ .r11 → u₁.gpr r = s₁.gpr r := fun r a b => h₁.gpr a b
    have e₂ : ∀ r, r ≠ .r10 → r ≠ .r11 → u₂.gpr r = s₂.gpr r := fun r a b => h₂.gpr a b
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun h0 => ⟨?_, ?_⟩⟩
    · rw [e₁ _ (by decide) (by decide), e₂ _ (by decide) (by decide)]; exact q1
    · rw [e₁ _ (by decide) (by decide), e₂ _ (by decide) (by decide)]; exact q2
    · rw [e₁ _ (by decide) (by decide), e₂ _ (by decide) (by decide)]; exact q3
    · rw [e₁ _ (by decide) (by decide), e₂ _ (by decide) (by decide)]; exact q4
    · rw [h₁.mem, h₂.mem, e₁ _ (by decide) (by decide), e₂ _ (by decide) (by decide)]; exact q5
    · rw [e₁ _ (by decide) (by decide), e₂ _ (by decide) (by decide)]; exact (q6 h0).1
    · rw [e₁ _ (by decide) (by decide), e₂ _ (by decide) (by decide)]; exact (q6 h0).2

theorem calleeh {n : String} {N : Impl.MlDsa.X86_64.Sample.Rej8.Count} {c : Prog isa} (h : CalleeH N c) : CalleeH N (leaCall n c) :=
  ⟨fun m hm => correct_leaCall (rejh_insens m N) (h.ok m hm), fun m hm => ct_leaCall (rejh_insens m N) (h.ct m hm), nosp h.nosp,
    by rw [depth_eq]; exact h.depth⟩

theorem primsOk {P : Impl.MlDsa.X86_64.KeyGen.Prims} (h : PrimsOk P) : PrimsOk P.lea where
  ntt := callee (fun _ => by
    unfold Proof.MlDsa.Arith.Representation.nttContract Proof.MlDsa.Arith.Representation.transformContract; exact Insens.sig abiInsens) h.ntt
  rejBounded := callee (fun _ => Insens.sig abiInsens) h.rejBounded
  rejBoundedRet := ⟨VG.X86_64.Verified.leaCall h.rejBoundedRet.1 (Insens.sig abiInsens), retPub (Insens.sig abiInsens) h.rejBoundedRet.2⟩
  rowPack := callee (fun _ => Insens.sig abiInsens) h.rowPack
  bitPack := callee (fun _ => Insens.sig abiInsens) h.bitPack
  rej8 := callee8 h.rej8
  rej8Ret := retPub (Insens.sig abiInsens) h.rej8Ret
  rejh := fun N => match N with
    | .four => calleeh (h.rejh .four)
    | .eight => calleeh (h.rejh .eight)
  streams := h.streams.elim fun v h => ⟨v, callee (fun _ => Insens.sig abiInsens) h⟩
  dot c hc := by
    rcases hc with rfl | rfl | rfl
    · exact callee (fun _ => Insens.sig abiInsens) (h.dot 4 (.inl rfl))
    · exact callee (fun _ => Insens.sig abiInsens) (h.dot 5 (.inr (.inl rfl)))
    · exact callee (fun _ => Insens.sig abiInsens) (h.dot 7 (.inr (.inr rfl)))
  invNtt := callee (fun _ => by
    unfold Proof.MlDsa.Arith.Representation.inverseContract Proof.MlDsa.Arith.Representation.transformContract
    exact Insens.sig abiInsens) h.invNtt
  keccak := spongeOk h.keccak

end KeyGen

/-! ## Verification -/

section Verify
open VG.Proof.MlDsa.X86_64.Verify

theorem calleeOk {n : String} {c : Prog isa} {k : Contract isa} (hk : Insens k) (h : CalleeOk c k) :
    CalleeOk (leaCall n c) k :=
  ⟨correct_leaCall hk h.correct, ct_leaCall hk h.ct, nosp h.nosp, allInstrs rfl h.mx,
    by rw [depth_eq]; exact h.depth, ctlOk_leaCall h.ctl, all rfl h.spSafe⟩

theorem rej8K_insens : Insens rej8K :=
  have h : Insens (Proof.MlDsa.rejNTT8Contract X86_64.abi 24) := Insens.sig abiInsens
  ⟨h.pre, fun s u s' hs hp => ⟨h.post s u s' hs hp.1, by
    have := hp.2
    rwa [hs.mem, hs.gpr (by decide) (by decide)] at this⟩, h.pub⟩

theorem verifyPrimsOk {P : Impl.MlDsa.X86_64.Verify.Prims} (h : PrimsOk P) : PrimsOk P.lea where
  ntt := calleeOk (by unfold Proof.MlDsa.Arith.Representation.nttContract Proof.MlDsa.Arith.Representation.transformContract; exact Insens.sig abiInsens) h.ntt
  invNtt := calleeOk (by
    unfold Proof.MlDsa.Arith.Representation.inverseContract Proof.MlDsa.Arith.Representation.transformContract
    exact Insens.sig abiInsens) h.invNtt
  dot c hc := by
    rcases hc with rfl | rfl | rfl
    · exact calleeOk (Insens.sig abiInsens) (h.dot 5 (.inl rfl))
    · exact calleeOk (Insens.sig abiInsens) (h.dot 6 (.inr (.inl rfl)))
    · exact calleeOk (Insens.sig abiInsens) (h.dot 8 (.inr (.inr rfl)))
  sub := calleeOk (Insens.sig abiInsens) h.sub
  ball := calleeOk (Insens.sig abiInsens) h.ball
  useHintPack := calleeOk (Insens.sig abiInsens) h.useHintPack
  bitUnpack := calleeOk (Insens.sig abiInsens) h.bitUnpack
  unpackT1 := calleeOk (Insens.sig abiInsens) h.unpackT1
  hintUnpack := h.hintUnpack
  normLt := calleeOk (Insens.sig abiInsens) h.normLt
  rej8 := calleeOk (Insens.sig abiInsens) h.rej8
  rej8Ret := retPub (Insens.sig abiInsens) h.rej8Ret
  rej8Val := correct_leaCall rej8K_insens h.rej8Val
  rej7 := ⟨fun m hm => correct_leaCall (rejh_insens m .eight) (h.rej7.ok m hm),
    fun m hm => ct_leaCall (rejh_insens m .eight) (h.rej7.ct m hm),
    nosp h.rej7.nosp, allInstrs rfl h.rej7.mx,
    by rw [show P.lea.rej7 = leaCall _ P.rej7 from rfl, depth_eq]; exact h.rej7.depth,
    ctlOk_leaCall h.rej7.ctl, all rfl h.rej7.sp⟩
  keccak := spongeOk h.keccak

end Verify

end VG.Proof.MlDsa.X86_64.Lea
