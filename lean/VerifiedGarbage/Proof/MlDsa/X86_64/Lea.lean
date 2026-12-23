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

theorem primsOk {P : Impl.MlDsa.X86_64.KeyGen.Prims} (h : PrimsOk P) : PrimsOk P.lea where
  ntt := callee (fun _ => by
    unfold Proof.MlDsa.nttContract Proof.MlDsa.inPlaceContract; exact Insens.sig abiInsens) h.ntt
  rejBounded := callee (fun _ => Insens.sig abiInsens) h.rejBounded
  rowPack := callee (fun _ => Insens.sig abiInsens) h.rowPack
  bitPack := callee (fun _ => Insens.sig abiInsens) h.bitPack
  rej8 := callee8 h.rej8
  rej8Ret := retPub (Insens.sig abiInsens) h.rej8Ret
  streams4 := h.streams4.elim fun v h => ⟨v, callee (fun _ => Insens.sig abiInsens) h⟩
  dot c hc := by
    rcases hc with rfl | rfl | rfl
    · exact callee (fun _ => Insens.sig abiInsens) (h.dot 4 (.inl rfl))
    · exact callee (fun _ => Insens.sig abiInsens) (h.dot 5 (.inr (.inl rfl)))
    · exact callee (fun _ => Insens.sig abiInsens) (h.dot 7 (.inr (.inr rfl)))
  invNtt := callee (fun _ => by
    unfold Proof.MlDsa.Arith.Representation.inverseContract Proof.MlDsa.inPlaceContract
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
  ntt := calleeOk (by unfold Proof.MlDsa.nttContract Proof.MlDsa.inPlaceContract; exact Insens.sig abiInsens) h.ntt
  invNtt := calleeOk (by
    unfold Proof.MlDsa.Arith.Representation.inverseContract Proof.MlDsa.inPlaceContract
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
  keccak := spongeOk h.keccak

end Verify

end VG.Proof.MlDsa.X86_64.Lea
