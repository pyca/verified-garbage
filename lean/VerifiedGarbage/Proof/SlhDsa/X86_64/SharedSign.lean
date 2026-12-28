module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Shared
public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignDet
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardCall
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-! # SLH-DSA (SHAKE) on x86-64: signing, shared by the implementations of `thash4`

Signing and deterministic signing share the signing code
(`Shared.signBodyName`): signing calls it by `forward`, which forwards its
stack arguments, and deterministic signing by `Fn.signDetBody`, both from a
frame of 16 bytes and with `thash4`'s slot 24 bytes above their stack
pointer on entry. What is verified of each, calling `thash4` by name, is
verified of the entry that calls it with `thash4`'s address in its frame
(`verifiedScrubbedSlotted`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Shared

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64.Shared (t4Name signBodyName signBodySlotted)
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Spec.SlhDsa

variable {p : Params}

theorem sign_side {p : Params} (T : Thash4Impl p.family p.n) (set : String) {a : Prog isa}
    (ha : stubCallee a VecLevel.sse.level (fun _ => 16) 120 = true)
    (hf : Fill T.level.level (fun _ => 16) a (Impl.SlhDsa.X86_64.Shake.sign p (fnsOf p T set))) :
    calleeSide (Impl.SlhDsa.X86_64.Shake.sign p (fnsOf p T set)) T.level.level 120 = true :=
  calleeSide_of_fill hf (by cases T.level <;> decide) ha

theorem sign_side' {p : Params} (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    calleeSide (Impl.SlhDsa.X86_64.Shake.sign p (fnsOf p T set)) T.level.level 120 = true := by
  have := T.side
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sign_side T set (a := SignTop.stubS128s) (by lit_decide) (by fill_calls)
  · exact sign_side T set (a := SignTop.stubS128f) (by lit_decide) (by fill_calls)
  · exact sign_side T set (a := SignTop.stubS192s) (by lit_decide) (by fill_calls)
  · exact sign_side T set (a := SignTop.stubS192f) (by lit_decide) (by fill_calls)
  · exact sign_side T set (a := SignTop.stubS256s) (by lit_decide) (by fill_calls)
  · exact sign_side T set (a := SignTop.stubS256f) (by lit_decide) (by fill_calls)

/-! ## Signing -/

/-- The code of `vg_slhdsa_shake_{set}_sign_shared` but for its slot: the
signing code, called with its stack arguments forwarded. -/
abbrev signFwd (p : Params) (f : Impl.SlhDsa.X86_64.Shake.Fns) (set : String) : Prog isa :=
  Impl.ForwardCall.X86_64.forward 16 2 (signBodyName set) (Impl.SlhDsa.X86_64.Shake.sign p f)

theorem signFwd_verified (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Verified X86_64.target (signFwd p (fnsOf p T set) set) (signContract p X86_64.abi 144) :=
  Verified.forward (sig := signSig p) (stack := 120) (bytes := 16)
    (SignTop.sign_verified hp T (f := fnsOf p T set) rfl (Wots4.wotsFn hp.sz T _) (by have := T.stack_le; omega) (by decide))
    (by show 6 ≤ 8; decide) (by show 0 < 2; decide) (by show 8 * 2 ≤ 16 ∧ 16 < 4096 ∧ 16 % 8 = 0; decide)
    (by decide) (SignTop.sign_spSafe hp T rfl (Wots4.wotsFn hp.sz T _)) (SignDet.depth_of_side (sign_side' hp T set))
    (fun vs m₁ m₂ hl _ _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl hb _ h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₁ sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ rnd p.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ rnd p.n))
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1]
        exact id)
    (fun vs m m₁ m₂ r hl _ hb _ h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m rnd p.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m rnd p.n))
        rw [e]
        exact id)
    (SignTop.sign_verified hp T (f := fnsOf p T set) (stack := 144) rfl (Wots4.wotsFn hp.sz T _) (by have := T.stack_le; omega)
      (by decide)).2.2
    (fun vs m₁ m₂ hl hb _ => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ rnd p.n) =
          signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ rnd p.n)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem signFwd_side (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    calleeSide (signFwd p (fnsOf p T set) set) T.level.level 144 = true :=
  frameCall_side (sign_side' hp T set) (List.all_eq_true.mpr fun i hi => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
    simp only [Impl.ForwardCall.X86_64.copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) (by decide)

theorem signFwd_spSafe (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (signFwd p (fnsOf p T set) set).all (fun i => !isa.writesSp i) = true :=
  forward_spSafe (SignTop.sign_spSafe hp T rfl (Wots4.wotsFn hp.sz T _))

theorem sign_scrubbed (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.sign T.level p (fnsOf p T set) set)
      ((signApi p module name).contract (X86_64.abi.withFns [t4Name p.n T.sfx]) 192) 32 :=
  goVerifiedScrubbedSlottedG (sig := signSig p) (stack := 144) (bytes := 24) T.level
    (signFwd_verified hp T set) (slotC_slotted (m := 2) _ 0) (signFwd_spSafe hp T set) (signFwd_side hp T set)
    (by show 6 ≤ 8; decide) (by show 8 * (2 + 1) ≤ 24 ∧ 24 < 4096 ∧ 24 % 8 = 0; decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₁ sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ rnd p.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ rnd p.n))
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1]
        exact id)
    (fun vs m m₁ m₂ r hl _ hb h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m rnd p.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m rnd p.n))
        rw [e]
        exact id)
    (SignTop.sign_verified hp T (f := fnsOf p T set) (stack := 192) rfl (Wots4.wotsFn hp.sz T _) (by have := T.stack_le; omega)
      (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ rnd p.n) =
          signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ rnd p.n)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem sign_spSafe (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.X86_64.Shared.sign T.level p (fnsOf p T set) set).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotC_slotted (m := 2) _ 0).all (fun _ => rfl) (signFwd_spSafe hp T set)))

/-! ## Deterministic signing -/

/-- The code of `vg_slhdsa_shake_{set}_sign_deterministic_shared` but for its slot. -/
abbrev detCode (p : Params) (f : Impl.SlhDsa.X86_64.Shake.Fns) (set : String) : Prog isa :=
  Impl.SlhDsa.X86_64.Fn.signDetBody p (signBodyName set) (Impl.SlhDsa.X86_64.Shake.sign p f)

theorem det_verified (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Verified X86_64.target (detCode p (fnsOf p T set) set) (signDeterministicContract p X86_64.abi 144) :=
  SignDet.signDet_verified (KeyGen.Sets7.of_shake hp)
    (SignTop.sign_verified hp T (f := fnsOf p T set) rfl (Wots4.wotsFn hp.sz T _) (by have := T.stack_le; omega) (by decide))
    (SpSafe.of_all (SignTop.sign_spSafe hp T rfl (Wots4.wotsFn hp.sz T _))) (SignDet.depth_of_side (sign_side' hp T set))

theorem det_side (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    calleeSide (detCode p (fnsOf p T set) set) T.level.level 144 = true :=
  frameCall_side (sign_side' hp T set) (by
    simp [Impl.SlhDsa.X86_64.Fn.signDetArgs, Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) (by decide)

theorem det_spSafe' (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (detCode p (fnsOf p T set) set).all (fun i => !isa.writesSp i) = true := by
  have h := SignTop.sign_spSafe hp T (f := fnsOf p T set) rfl (Wots4.wotsFn hp.sz T _)
  simp only [detCode, Impl.SlhDsa.X86_64.Fn.signDetBody, Impl.SlhDsa.X86_64.Fn.signDetArgs, Code.all, h]
  rfl

/-- `signDeterministicContract`'s precondition, with 176 bytes of stack, holds of a state. -/
theorem det_sat (hp : KeyGen.Sets7 p) : ∃ s, (signDeterministicContract p X86_64.abi 192).pre s := by
  refine ⟨SignDet.dgSat p, ?_⟩
  have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide
  have hsl : p.sigLen < 2 ^ 20 := by rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide
  have hsw : scratchWords * 8 = 65536 := rfl
  sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, X86_64.abi,
    VG.X86_64.argRegs, List.range, List.range.loop, SignDet.dgSat_arg0]
  have ea : stackArgAddr (SignDet.dgSat p) 0 = BitVec.ofNat 64 (2 ^ 64 - 24) := rfl
  have e1 : (0x1000 : Addr).toNat = 0x1000 := rfl
  have e2 : (0x2000 : Addr).toNat = 0x2000 := rfl
  have e3 : (0x3000 : Addr).toNat = 0x3000 := rfl
  have e5 : (0x10000 : Addr).toNat = 0x10000 := rfl
  have e6 : (BitVec.ofNat 64 (2 ^ 32)).toNat = 2 ^ 32 := rfl
  have e7 : (BitVec.ofNat 64 (2 ^ 64 - 24)).toNat = 2 ^ 64 - 24 := rfl
  have e8 : (BitVec.ofNat 64 (2 ^ 64 - 32)).toNat = 2 ^ 64 - 32 := rfl
  have e0 : (0 : BitVec 64).toNat = 0 := rfl
  have e9 : (BitVec.ofNat 64 (2 ^ 64 - 32) - BitVec.ofNat 64 192).toNat = 2 ^ 64 - 32 - 192 := rfl
  sig_and_intros
  all_goals try rw [ea]
  all_goals first
    | omega
    | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | rfl

theorem signDeterministic_scrubbed (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.signDeterministic T.level p (fnsOf p T set) set)
      ((signDeterministicApi p module name).contract
        (X86_64.abi.withFns [signBodySlotted set, t4Name p.n T.sfx]) 192) 32 :=
  goVerifiedScrubbedSlottedG (sig := signDeterministicSig p) (stack := 144) (bytes := 24) T.level
    (det_verified hp T set) (slotC_slotted' (slots := slotOffs 1 [signBodySlotted set, t4Name p.n T.sfx]) (j := 24) (by simp [slotOffs]; rfl) _ 0)
    (det_spSafe' hp T set) (det_side hp T set)
    (by show 6 ≤ 7; decide) (by show 8 * (1 + 2) ≤ 24 ∧ 24 < 4096 ∧ 24 % 8 = 0; decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₁ sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m₁ sk p.skLen) (skPkSeed p (Spec.Sha3.bytesAt m₁ sk p.skLen))) →
          (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m₂ sk p.skLen) (skPkSeed p (Spec.Sha3.bytesAt m₂ sk p.skLen)))
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
        exact id)
    (fun vs m m₁ m₂ r hl _ hb h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen))) →
          (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen =
              signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen)))
        rw [e]
        exact id)
    (det_sat (KeyGen.Sets7.of_shake hp))
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (skPkSeed p (Spec.Sha3.bytesAt m₁ sk p.skLen)) =
          signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (skPkSeed p (Spec.Sha3.bytesAt m₂ sk p.skLen))
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1])

theorem signDeterministic_spSafe (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.X86_64.Shared.signDeterministic T.level p (fnsOf p T set) set).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotC_slotted' (slots := slotOffs 1 [signBodySlotted set, t4Name p.n T.sfx]) (j := 24)
    (by simp [slotOffs]; rfl) _ 0).all (fun _ => rfl) (det_spSafe' hp T set)))

/-! The parameter sets, as their registrations name them. -/

theorem sign128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.sign T.level shake_128s (fnsOf shake_128s T "128s") "128s")
      (signShake_128sApi.contract (X86_64.abi.withFns [t4Name 16 T.sfx]) 192) 32 :=
  sign_scrubbed (.inl rfl) T _ _ "128s"

theorem signDeterministic128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.signDeterministic T.level shake_128s (fnsOf shake_128s T "128s") "128s")
      (signDeterministicShake_128sApi.contract (X86_64.abi.withFns [signBodySlotted "128s", t4Name 16 T.sfx]) 192) 32 :=
  signDeterministic_scrubbed (.inl rfl) T _ _ "128s"

theorem sign128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.sign T.level shake_128f (fnsOf shake_128f T "128f") "128f")
      (signShake_128fApi.contract (X86_64.abi.withFns [t4Name 16 T.sfx]) 192) 32 :=
  sign_scrubbed (.inr (.inl rfl)) T _ _ "128f"

theorem signDeterministic128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.signDeterministic T.level shake_128f (fnsOf shake_128f T "128f") "128f")
      (signDeterministicShake_128fApi.contract (X86_64.abi.withFns [signBodySlotted "128f", t4Name 16 T.sfx]) 192) 32 :=
  signDeterministic_scrubbed (.inr (.inl rfl)) T _ _ "128f"

theorem sign256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.sign T.level shake_256s (fnsOf shake_256s T "256s") "256s")
      (signShake_256sApi.contract (X86_64.abi.withFns [t4Name 32 T.sfx]) 192) 32 :=
  sign_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ "256s"

theorem signDeterministic256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.signDeterministic T.level shake_256s (fnsOf shake_256s T "256s") "256s")
      (signDeterministicShake_256sApi.contract (X86_64.abi.withFns [signBodySlotted "256s", t4Name 32 T.sfx]) 192) 32 :=
  signDeterministic_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ "256s"

end VG.Proof.SlhDsa.X86_64.Shared
