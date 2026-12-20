module

public import VerifiedGarbage.Proof.Rsa.Arm.ScrubTab
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFns
public import VerifiedGarbage.Impl.ICall.Arm
public import VerifiedGarbage.Impl.ICall.ArmWrap
public import VerifiedGarbage.Impl.RsaPkcs1Sig.Arm.Wrap
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubTwo
import VerifiedGarbage.Proof.Framework.Arm.CallF

/-!
# What the cleanup needs of an RSA function whose body is shared (ARMv7)

A function whose body is the same for every implementation of the function
`n` it calls is a wrapper (`Impl.Arm.sigWrap`) around a body that calls `n`
by its address (`Impl.Arm.callSlot`). What the cleanup needs of it
(`Arm.Scrub.verifiedScrubbedAllFns`): its frames within the stack its
contract reserves, and indirect calls only of `n` and of the functions of
its tables, follows from the body's (`CodeOkT.sigWrap`), and that from the
call's (`CodeOkT.callSlot`), from what `n`'s implementation states of its
own code.
-/

-- separate module: the RSA functions on ARMv7 whose body is shared use it, without each other's proofs.

@[expose] public section

namespace VG.Proof.Rsa.Arm.Scrub

open VG.Arm VG.Arm.Scrub VG.Arm.FrameStack

/-- The call of `n` by the address in a stack slot, of code that makes no
indirect call and uses at most `N` bytes. -/
theorem CodeOkT.callSlot {n : String} {off : Nat} {b : Prog isa} {N : Nat} {T : List String}
    (hb : CodeOk b N) (hn : n ∈ T) : CodeOkT (Impl.Arm.callSlot n off b) N T := by
  refine ⟨?_, ?_⟩
  · simp only [Impl.Arm.callSlot, Impl.Arm.callReg, Code.icalls, armStack, Nat.zero_max, Nat.max_zero]
    exact hb.1
  · simp only [Impl.Arm.callSlot, Impl.Arm.callReg, Code.icalls, inames, inames_of_noIcall hb.2,
      List.nil_append, List.append_nil, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true hn]

/-- The wrapper, from its body. -/
theorem CodeOkT.sigWrap {k : Nat} {n bodyN : String} {body : Prog isa} {N : Nat} {T : List String}
    (hb : CodeOkT body N T) : CodeOkT (Impl.Arm.sigWrap k n bodyN body) (N + Impl.Arm.wrapBytes k + 8) T := by
  refine ⟨?_, ?_⟩
  · simp only [Impl.Arm.sigWrap, armStack, Nat.max_zero, List.length_cons, List.length_nil]
    have := hb.1
    omega
  · simp only [Impl.Arm.sigWrap, inames, List.nil_append, List.append_nil]
    exact hb.2

/-- `body` in a frame of `F` bytes, inside the push of every register. -/
theorem wrap_codeOkT {F n : Nat} {body : Prog isa} {T : List String} (h : CodeOkT body n T) :
    CodeOkT (Impl.RsaPkcs1Sig.Arm.wrap F body) (n + F + 56) T := by
  refine ⟨?_, ?_⟩
  · simp only [Impl.RsaPkcs1Sig.Arm.wrap, Impl.RsaPkcs1Sig.Arm.pushRegs, armStack, Nat.max_zero, List.length_cons,
      List.length_nil]
    have := h.1
    omega
  · simp only [Impl.RsaPkcs1Sig.Arm.wrap, inames, List.append_nil]
    exact h.2

/-- Code that calls indirectly only the functions `fns` and those of the
tables `ts`, as `verifiedScrubbedAllFns` asks. -/
theorem fnsCall_of {c : Prog isa} {N : Nat} {fns : List String} {ts : List (String × List FnTable)}
    (h : CodeOkT c N (fns ++ tableFns ts)) : fnsCall c fns ts = true := by
  have h2 := h.2
  simp only [fnsCall, List.all_eq_true, decide_eq_true_eq, List.mem_append] at h2 ⊢
  exact h2

/-- `Arm.Scrub.verifiedScrubbedAllFns`, with the stack wiped in two frames
(`Impl.Rsa.Arm.WipeTwo.scrubAll2`). -/
theorem verifiedScrubbedAll2Fns {A : Abi isa} (hA : ScrubAbi A) {fns : List String} {sig : Sig}
    {ts : List (String × List FnTable)}
    {pre : Curry (sig.words ((A.withFns fns).withTables sig ts).ptrBits) (Mem → Prop)}
    {post : sig.Post ((A.withFns fns).withTables sig ts).ptrBits} {wa : Bool} {a b : Nat}
    {leak : Option (Curry (sig.words ((A.withFns fns).withTables sig ts).ptrBits) (Mem → List Nat))}
    {c : Prog isa} {rb : Nat}
    (hv : Verified target c (sig.contract ((A.withFns fns).withTables sig ts) pre post wa (a + b) leak))
    (hpost : PostOut (sig.contract ((A.withFns fns).withTables sig ts) pre post wa (a + b) leak) rb)
    (hd : armStack c ≤ a + b) (ha : FrameOk a) (hb : FrameOk b) (hc : fnsCall c fns ts = true)
    (e : rb = sig.retBits ((A.withFns fns).withTables sig ts).ptrBits) :
    VerifiedScrubbed target (Impl.Rsa.Arm.WipeTwo.scrubAll2 rb a b c)
      (sig.contract ((A.withFns fns).withTables sig ts) pre post wa (a + b) leak) rb := by
  obtain ⟨h₁, h₂⟩ := Proof.Rsa.Arm.ScrubTwo.Verified.scrubAll2S ((hA.withFns fns).tables sig ts) hv hd
    (fnsCall_pub hc) ha hb e hpost
  exact ⟨h₁, h₂, (fun ty _ h => by cases ty <;> cases h),
    Code.fpSafe_of_forall (fun _ => rfl) _⟩

/-- Membership in the functions of the tables, among those of `fns` too. -/
theorem fns_right {α : Type} {P : α → Prop} {fns T : List String} {l : List α} {nm : α → String}
    (h : ∀ p ∈ l, P p ∧ nm p ∈ T) : ∀ p ∈ l, P p ∧ nm p ∈ fns ++ T :=
  fun p hp => ⟨(h p hp).1, List.mem_append_right _ (h p hp).2⟩

end VG.Proof.Rsa.Arm.Scrub
