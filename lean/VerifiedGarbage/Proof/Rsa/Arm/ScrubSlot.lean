module

public import VerifiedGarbage.Proof.Framework.Arm.SigWrap
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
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
  refine ⟨?_, ?_, ?_⟩
  · simp only [Impl.Arm.callSlot, Impl.Arm.callReg, Code.icalls, armStack, Nat.zero_max, Nat.max_zero]
    exact hb.1
  · simp only [Impl.Arm.callSlot, Impl.Arm.callReg, Code.icalls, inames, inames_of_calleeOk hb.2,
      List.nil_append, List.append_nil, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true hn]
  · have hc : fpOk (Impl.Arm.callSlot n off b) = (true && ((true && fpOk b) && true)) := rfl
    rw [hc, fpOk_of_calleeOk hb.2]; rfl

theorem copyArgs_leave (src : Nat) : ∀ k j, ∀ i ∈ Impl.Arm.copyArgs src j k, i.leavesFpK = true
  | 0, _, _, h => nomatch h
  | k + 1, j, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    rcases List.mem_cons.mp h with rfl | h
    exacts [rfl, copyArgs_leave src k (j + 1) i h]

theorem wrapArgs_fpOk (k : Nat) (n : String) : fpOk (.block (Impl.Arm.wrapArgs k n)) = true :=
  fpOk_block fun i hi => by
    simp only [Impl.Arm.wrapArgs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | hi) | rfl
    exacts [rfl, copyArgs_leave _ _ _ i hi, rfl]

/-- The wrapper, from its body. -/
theorem CodeOkT.sigWrap {k : Nat} {n bodyN : String} {body : Prog isa} {N : Nat} {T : List String}
    (hb : CodeOkT body N T) : CodeOkT (Impl.Arm.sigWrap k n bodyN body) (N + Impl.Arm.wrapBytes k + 8) T := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Impl.Arm.sigWrap, armStack, Nat.max_zero, List.length_cons, List.length_nil]
    have := hb.1
    omega
  · simp only [Impl.Arm.sigWrap, inames, List.nil_append, List.append_nil]
    exact hb.2.1
  · have hw : fpOk (.block (Impl.Arm.wrapArgs k n)) = true := wrapArgs_fpOk k n
    have hc : fpOk (Impl.Arm.sigWrap k n bodyN body) =
        ((true && ((true && (fpOk (.block (Impl.Arm.wrapArgs k n)) && fpOk body) && true) && true)) && true) := rfl
    rw [hc, hw, hb.2.2]; rfl

/-- `body` in a frame of `F` bytes, inside the push of every register. -/
theorem wrap_codeOkT {F n : Nat} {body : Prog isa} {T : List String} (h : CodeOkT body n T) :
    CodeOkT (Impl.RsaPkcs1Sig.Arm.wrap F body) (n + F + 56) T := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Impl.RsaPkcs1Sig.Arm.wrap, Impl.RsaPkcs1Sig.Arm.pushRegs, armStack, Nat.max_zero, List.length_cons,
      List.length_nil]
    have := h.1
    omega
  · simp only [Impl.RsaPkcs1Sig.Arm.wrap, inames, List.append_nil]
    exact h.2.1
  · rw [Impl.RsaPkcs1Sig.Arm.wrap, fpOk_frame, fpOk_seq, fpOk_frame, h.2.2]; rfl

/-- Code that calls indirectly only the functions `fns` and those of the
tables `ts`, as `verifiedScrubbedAllFns` asks. -/
theorem fnsCall_of {c : Prog isa} {N : Nat} {fns : List String} {ts : List (String × List FnTable)}
    (h : CodeOkT c N (fns ++ tableFns ts)) : fnsCall c fns ts = true := by
  have h2 := h.2.1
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
    (hfp : fpOk c = true) (e : rb = sig.retBits ((A.withFns fns).withTables sig ts).ptrBits) :
    VerifiedScrubbed target (Impl.Rsa.Arm.WipeTwo.scrubAll2 rb a b c)
      (sig.contract ((A.withFns fns).withTables sig ts) pre post wa (a + b) leak) rb := by
  obtain ⟨h₁, h₂⟩ := Proof.Rsa.Arm.ScrubTwo.Verified.scrubAll2S ((hA.withFns fns).tables sig ts) hv hd
    (fnsCall_pub hc) ha hb e hpost
  exact ⟨h₁, h₂, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified h₁ (fpSafe_of_fpOk (Proof.Rsa.Arm.ScrubTwo.scrubAll2_fpOk _ _ _ hfp))⟩

theorem find_of_lookup {x : String} {v : Param} : ∀ {ps : List (String × Param)},
    ps.lookup x = some v → ps.find? (·.1 = x) = some (x, v)
  | (a, b) :: ps, h => by
    rw [List.lookup_cons] at h
    by_cases e : x = a
    · subst e
      rw [beq_self_eq_true] at h
      rw [List.find?_cons_of_pos (by exact decide_eq_true rfl), Option.some.inj h]
    · rw [beq_eq_false_iff_ne.mpr e] at h
      rw [List.find?_cons_of_neg (by simpa using fun h => e h.symm)]
      exact find_of_lookup h

theorem fits_of {sig : Sig} {ts : List (String × List FnTable)} (h : Proof.Arm.SigWrap.TablesFit sig ts) :
    tablesFit sig.params ts = true :=
  List.all_eq_true.mpr fun t ht => by
    obtain ⟨I, h1, h2⟩ := h t ht
    rw [find_of_lookup h1]
    exact List.all_eq_true.mpr fun T hT => decide_eq_true (h2 T hT)

/-- The convention of a function that is given the address of a function it calls, and tables of functions. -/
theorem fnsTables_abi (sig : Sig) {m : Nat} (hm : Rec.slotsOk sig m = true) (f : String) (gs : List String)
    (ts : List (String × List FnTable)) (ht : tablesFit sig.params ts = true) :
    Rec.FrameAbi ((abi.withFns (f :: gs)).withTables sig ts) sig 0 m ((f :: gs) ++ tableFns ts) :=
  ⟨((Rec.MoveAbi.plain sig hm).fns _).tables ts ht, fun _ _ hp n hn => (List.mem_append.mp hn).elim
    (fun h => (withTables_pub hp).2 n h) (tables_pub_syms hp n)⟩

theorem CodeOkT.frameable {c : Prog isa} {n : Nat} {T : List String} (h : CodeOkT c n T) : Rec.Frameable c T n :=
  ⟨h.1, fun f hf => of_decide_eq_true (List.all_eq_true.mp h.2.1 f hf)⟩

/-- What the frame of a frame record needs of code whose stack is wiped in two frames. -/
theorem frameable2 {c : Prog isa} (a b : Nat) {T : List String} (h : CodeOkT c (a + b) T) (rb : Nat) :
    VG.Arm.Rec.Frameable (Impl.Rsa.Arm.WipeTwo.scrubAll2 rb a b c) T (a + b) := by
  have hw : armStack (Impl.Rsa.Arm.WipeTwo.wipeBelow2 a b) = b + a ∧
      inames (Impl.Rsa.Arm.WipeTwo.wipeBelow2 a b) = [] := by
    simp only [Impl.Rsa.Arm.WipeTwo.wipeBelow2, Impl.Scrub.Arm.wipeBelow, Impl.Scrub.Arm.wipeBody]
    split <;> split <;>
      exact ⟨congrArg (· + a) ((Nat.zero_max _).trans (Nat.zero_add b)), rfl⟩
  refine ⟨Nat.max_le.mpr ⟨h.1, Nat.max_le.mpr ⟨by rw [hw.1, Nat.add_comm], Nat.zero_le _⟩⟩, ?_⟩
  intro n hn
  rw [Impl.Rsa.Arm.WipeTwo.scrubAll2, inames, inames, hw.2] at hn
  simp only [inames, List.append_nil] at hn
  exact of_decide_eq_true (List.all_eq_true.mp h.2.1 n hn)

/-- Membership in the functions of the tables, among those of `fns` too. -/
theorem fns_right {α : Type} {P : α → Prop} {fns T : List String} {l : List α} {nm : α → String}
    (h : ∀ p ∈ l, P p ∧ nm p ∈ T) : ∀ p ∈ l, P p ∧ nm p ∈ fns ++ T :=
  fun p hp => ⟨(h p hp).1, List.mem_append_right _ (h p hp).2⟩

end VG.Proof.Rsa.Arm.Scrub
