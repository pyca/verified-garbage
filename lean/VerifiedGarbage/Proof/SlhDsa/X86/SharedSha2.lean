module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.SlhDsa.X86.SharedSha2
public import VerifiedGarbage.Proof.Framework.X86.ForwardSlots
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.SlhDsa.Local
public import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenSha2
public import VerifiedGarbage.Proof.SlhDsa.X86.SignSha2Scrub
public import VerifiedGarbage.Proof.SlhDsa.X86.VerifySha2
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.SignDet
import VerifiedGarbage.Proof.SlhDsa.X86.SignInst
import VerifiedGarbage.Proof.SlhDsa.X86.SignScrub
import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopMain
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# SLH-DSA (SHA2) on x86 (32-bit): one copy of the code for every implementation of SHA-256

Each function's entry (`Impl.SlhDsa.X86.SharedSha2`) copies its arguments,
stores the addresses of SHA-256's compression, `update` and `finalize` above
them and calls the shared code, which is the function's code over that
implementation with those calls made through the slots (`slotted`,
`slotted_slotted`): what is verified of the code over the implementation is
verified of the entry, with those addresses public, with its cleanup
(`verifiedScrubbedSlotted`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.SharedSha2

open VG VG.X86 VG.X86.Scrub
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86.SharedSha2 (slotNames slotNamesKg slotTargets rename)
open VG.Proof.SlhDsa.X86.KeyGenSha2 (fnsOf)
open VG.Proof.SlhDsa.X86.Sign (bytesAt_of')
open VG.Proof.SlhDsa.X86.SignDet (setW_le)

/-- The slots of the shared code are those of `slotsOf`. -/
theorem targets_slots (ns : List String) (m : Nat) :
    (slotTargets ns m).map (fun p => (p.2, p.1)) = slotsOf m ns := by
  simp only [slotTargets, slotsOf, List.map_map]
  rfl

/-! ## Key generation -/

open VG.Proof.MlKem.X86 (satState) in
/-- With the functions' addresses public, a contract's precondition is that of
the contract without them. -/
theorem pre_withFns {sig : Sig} {pre : Curry (sig.words X86.abi.ptrBits) (Mem → Prop)}
    {post : sig.Post X86.abi.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words X86.abi.ptrBits) (Mem → List Nat))} {x : String} {xs : List String} {s : State} :
    (sig.contract (X86.abi.withFns (x :: xs)) pre post wa st leak).pre s ↔
      (sig.contract X86.abi pre post wa st leak).pre s := Iff.rfl

/-- With the functions' addresses public, a contract's postcondition is that
of the contract without them. -/
theorem post_withFns {sig : Sig} {pre : Curry (sig.words X86.abi.ptrBits) (Mem → Prop)}
    {post : sig.Post X86.abi.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words X86.abi.ptrBits) (Mem → List Nat))} {x : String} {xs : List String}
    {s s' : State} :
    (sig.contract (X86.abi.withFns (x :: xs)) pre post wa st leak).post s s' ↔
      (sig.contract X86.abi pre post wa st leak).post s s' := Iff.rfl

theorem keyGen_sat {N : Nat} (hN : N ≤ 1024) (x : String) (xs : List String) :
    ∃ s, (keyGenContract sha2_128s (X86.abi.withFns (x :: xs)) N).pre s := by
  have : ∃ s, (keyGenContract sha2_128s X86.abi Impl.SlhDsa.X86.SharedSha2.stackKg).pre s ∧ Room 1024 s := by
    refine ⟨KeyGen.kgSat sha2_128s, ?_, by decide⟩
    sig_sat_check [keyGenContract, keyGenSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes,
      KeyGen.kgSat, satState, KeyGen.satMem, Impl.SlhDsa.X86.SharedSha2.stackKg, Impl.SlhDsa.X86.FnSha2.stackKgSha2,
      Impl.CallWipe.X86.frameSize, Impl.CallWipe.X86.argWords]
  obtain ⟨s, h⟩ := sat_grow (K := fun n => keyGenContract sha2_128s X86.abi n) .plain this (hN := hN)
  exact ⟨s, pre_withFns.mpr h⟩

/-- `vg_slhdsa_sha2_128s_keygen{sfx}` without its frame record, over any implementation `T`
of SHA2's `thash4` and SHA-256's backend `b`, meets its contract with the
addresses of `b`'s functions public, in constant time, and returns without
secret residue. -/
theorem keyGenBody_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.keyGenBody sha2_128s (fnsOf T b "128s") "128s" T.sfx)
      (keyGenSha2_128sApi.contract (X86.abi.withFns (slotNamesKg (fnsOf T b "128s")))
        Impl.SlhDsa.X86.SharedSha2.stackKg) 0 := by
  have := InstSha2.stack_le T
  obtain ⟨hd, -, hm, -, hfp⟩ := of_scrubFSide (KeyGenSha2.keyGen_side T b "128s")
  have hv := KeyGenSha2.keyGenBody_verified (f := fnsOf T b "128s") (stkX := T.stack + 72) (by omega) b.cmp
    b.cmpSp b.cmpFp b.cmpStack (InstSha2.xmss_verified T "128s") (InstSha2.xmss_nosp T "128s")
    (InstSha2.xmss_stackUse T "128s") (InstSha2.xmss_fp T "128s")
  refine verifiedScrubbedSlotted (sig := keyGenSig sha2_128s) (stack := 136) hv
    ((targets_slots _ 8) ▸ slotted_slotted _ _ _ 0) rfl (by decide)
    (KeyGenSha2.keyGenBody_nosp b.cmpSp (InstSha2.xmss_nosp T "128s"))
    (by have := (of_scrubFSide (KeyGenSha2.keyGen_side T b "128s")).2.1
        exact List.eq_nil_iff_forall_not_mem.mpr (by simpa [tablesCall, tableFns] using this)) hd hm hfp (by decide)
    (by show 4 * (8 + 1) ≤ 44; decide) ?_ ?_ ?_ (keyGen_sat (by decide) _ _) ?_ rfl
    (by decide) rfl
  · exact fun vs _ _ hl _ h => by match vs, hl with | [_, _, _, _], _ => exact h
  · exact fun vs m₁ m₂ m' r hl hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m' sk sha2_128s.skLen, Spec.Sha3.bytesAt m' pk sha2_128s.pkLen) =
          keyGenInternal sha2_128s (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 1)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 2)
        rw [bytesAt_of' (Nat.le_refl _) hb.1]
        exact h
  · exact fun vs m m₁ m₂ r hl hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen, Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen) = _
        rw [bytesAt_of' (Nat.le_refl _) hb.2.1, bytesAt_of' (Nat.le_refl _) hb.2.2.1]
        exact h
  · exact fun vs m₁ m₂ hl hb => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (keyGenInternal sha2_128s (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * sha2_128s.n)) sha2_128s.n 0)
            (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * sha2_128s.n)) sha2_128s.n 1)
            (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * sha2_128s.n)) sha2_128s.n 2)).2 =
          leakBytes (keyGenInternal sha2_128s (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 1)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 2)).2
        rw [bytesAt_of' (Nat.le_refl _) hb.1]


/-! ## Signing -/

open VG.Proof.MlKem.X86 (satState) in
theorem sign_sat {N : Nat} (hN : N ≤ 1024) (x : String) (xs : List String) :
    ∃ s, (signContract sha2_128s (X86.abi.withFns (x :: xs)) N).pre s := by
  have : ∃ s, (signContract sha2_128s X86.abi Impl.SlhDsa.X86.SharedSha2.stackS).pre s ∧ Room 1024 s := by
    refine ⟨Sign.signSat sha2_128s, ?_, by decide⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, Sign.signSat, satState,
      Sign.signSatMem, Impl.SlhDsa.X86.SharedSha2.stackS, Impl.SlhDsa.X86.FnSha2.stackSSha2,
      Impl.CallWipe.X86.frameSize, Impl.CallWipe.X86.argWords]
  obtain ⟨s, h⟩ := sat_grow (K := fun n => signContract sha2_128s X86.abi n) .plain this (hN := hN)
  exact ⟨s, pre_withFns.mpr h⟩

/-- `vg_slhdsa_sha2_128s_sign{sfx}` without its frame record, over any implementation `T`
of SHA2's `thash4` and SHA-256's backend `b`, meets its contract with the
addresses of `b`'s functions public, in constant time, and returns without
secret residue. -/
theorem signBody_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.signBody sha2_128s (fnsOf T b "128s") "128s" T.sfx)
      (signSha2_128sApi.contract (X86.abi.withFns (slotNames (fnsOf T b "128s")))
        Impl.SlhDsa.X86.SharedSha2.stackS) 32 := by
  obtain ⟨hd, hn, hm, -, hfp⟩ := of_scrubFSide (SignSha2.sign_side T b "128s")
  refine verifiedScrubbedSlotted (sig := signSig sha2_128s) (stack := 136) (SignSha2.sign_verified T b "128s")
    ((targets_slots _ 8) ▸ slotted_slotted _ _ _ 0) rfl (Nat.le_refl _) (Sign.sign2_nosp (SignSha2.hyp T b "128s"))
    (List.eq_nil_iff_forall_not_mem.mpr (by simpa [tablesCall, tableFns] using hn)) hd hm hfp (by decide)
    (by show 4 * (8 + 3) ≤ 44; decide) ?_ ?_ ?_ (sign_sat (by decide) _ _) ?_ rfl (by decide) rfl
  · exact fun vs _ _ hl _ h => by match vs, hl with | [_, _, _, _, _, _, _, _], _ => exact h
  · exact fun vs m₁ m₂ m' r hl hb h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m₁ ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m₁ msg (ml.setWidth 32).toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen)
                (Spec.Sha3.bytesAt m₁ rnd sha2_128s.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m₂ ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m₂ msg (ml.setWidth 32).toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen)
                (Spec.Sha3.bytesAt m₂ rnd sha2_128s.n))
        rw [bytesAt_of' (Nat.le_refl _) hb.1, bytesAt_of' (setW_le ml) hb.2.1,
          bytesAt_of' (setW_le cl) hb.2.2.1, bytesAt_of' (Nat.le_refl _) hb.2.2.2.1,
          bytesAt_of' (Nat.le_refl _) hb.2.2.2.2.1]
        exact id
  · exact fun vs m m₁ m₂ r hl hb h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e := bytesAt_of' (Nat.le_refl _) hb.2.2.2.2.1
        revert h
        show (match formatMessage (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (Spec.Sha3.bytesAt m rnd sha2_128s.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (Spec.Sha3.bytesAt m rnd sha2_128s.n))
        rw [e]
        exact id
  · exact fun vs m₁ m₂ hl hb => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen)
            (Spec.Sha3.bytesAt m₁ msg (ml.setWidth 32).toNat) (Spec.Sha3.bytesAt m₁ ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m₁ rnd sha2_128s.n) =
          signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen)
            (Spec.Sha3.bytesAt m₂ msg (ml.setWidth 32).toNat) (Spec.Sha3.bytesAt m₂ ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m₂ rnd sha2_128s.n)
        rw [bytesAt_of' (Nat.le_refl _) hb.1, bytesAt_of' (setW_le ml) hb.2.1,
          bytesAt_of' (setW_le cl) hb.2.2.1, bytesAt_of' (Nat.le_refl _) hb.2.2.2.1]


/-! ## Verification -/

theorem verify_sat {N : Nat} (hN : N ≤ 1024) (x : String) (xs : List String) :
    ∃ s, (verifyContract sha2_128s (X86.abi.withFns (x :: xs)) N).pre s := by
  have : ∃ s, (verifyContract sha2_128s X86.abi Impl.SlhDsa.X86.SharedSha2.stackV).pre s ∧ Room 1024 s := by
    refine ⟨VerifyTop.vSat sha2_128s, ?_, by decide⟩
    sig_sat_check [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, VerifyTop.vSat,
      Proof.MlKem.X86.satState, VerifyTop.satMem, Impl.SlhDsa.X86.SharedSha2.stackV,
      Impl.SlhDsa.X86.FnSha2.stackVSha2, Impl.CallWipe.X86.frameSize, Impl.CallWipe.X86.argWords]
  obtain ⟨s, h⟩ := sat_grow (K := fun n => verifyContract sha2_128s X86.abi n) .plain this (hN := hN)
  exact ⟨s, pre_withFns.mpr h⟩

/-- `verify` over `T` and `b` meets `verifyContract` with 100 bytes of stack. -/
theorem verify_verified (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    Verified X86.target
      (Impl.SlhDsa.X86.FnSha2.verifyCode sha2_128s (fnsOf T b "128s") (Impl.SlhDsa.X86.FnSha2.vfnsOf "128s" T.sfx))
      (verifyContract sha2_128s X86.abi 100) := by
  have := InstSha2.stack_le T
  exact VerifyTop.verifyWith_verified VerifySha2.hP
    (VerifySha2.body_nosp b.cmpSp (Proof.Pbkdf2.Stream.X86.sha256OK b.stream) (InstSha2.forsPk_nosp T "128s")
      (InstSha2.xmssPk_nosp T "128s"))
    (VerifySha2.body_fp b.cmpFp (Proof.Pbkdf2.Stream.X86.sha256OK b.stream) (InstSha2.forsPk_fp T "128s")
      (InstSha2.xmssPk_fp T "128s"))
    (VerifySha2.body_piece b.cmp b.cmpSp b.cmpStack (Proof.Pbkdf2.Stream.X86.sha256OK b.stream) rfl (Nat.le_refl _)
      rfl rfl (fun _ => rfl) (stk := T.stack + 36) (by omega) (InstSha2.forsPk_verified T "128s")
      (InstSha2.forsPk_nosp T "128s") (InstSha2.forsPk_stackUse T "128s") (InstSha2.xmssPk_verified T "128s")
      (InstSha2.xmssPk_nosp T "128s") (InstSha2.xmssPk_stackUse T "128s"))

/-- `vg_slhdsa_sha2_128s_verify{sfx}` without its frame record, over any implementation `T`
of SHA2's `thash4` and SHA-256's backend `b`, meets its contract with the
addresses of `b`'s functions public, in constant time, and returns without
secret residue. -/
theorem verifyBody_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.verifyBody sha2_128s (fnsOf T b "128s") "128s" T.sfx
        (Impl.SlhDsa.X86.FnSha2.vfnsOf "128s" T.sfx))
      (verifySha2_128sApi.contract (X86.abi.withFns (slotNames (fnsOf T b "128s")))
        Impl.SlhDsa.X86.SharedSha2.stackV) 32 := by
  obtain ⟨hd, hn, hm, -, hfp⟩ := of_scrubFSide (VerifySha2.verify_side T b "128s")
  refine verifiedScrubbedSlotted (sig := verifySig sha2_128s) (stack := 100) (verify_verified T b)
    ((targets_slots _ 8) ▸ slotted_slotted _ _ _ 0) rfl (Nat.le_refl _)
    (VerifyTop.verifyWith_nosp (VerifySha2.body_nosp b.cmpSp (Proof.Pbkdf2.Stream.X86.sha256OK b.stream)
      (InstSha2.forsPk_nosp T "128s") (InstSha2.xmssPk_nosp T "128s")))
    (List.eq_nil_iff_forall_not_mem.mpr (by simpa [tablesCall, tableFns] using hn)) hd hm hfp (by decide)
    (by show 4 * (8 + 3) ≤ 44; decide) ?_ ?_ ?_ (verify_sat (by decide) _ _) ?_ rfl (by decide) rfl
  · exact fun vs _ _ hl _ h => by match vs, hl with | [_, _, _, _, _, _, _, _], _ => exact h
  · exact fun vs m₁ m₂ m' r hl hb h => by
      match_len vs, hl with
      | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        revert h
        show r = (if verify sha2_128s (Spec.Sha3.bytesAt m₁ msg (ml.setWidth 32).toNat)
              (Spec.Sha3.bytesAt m₁ sig (sl.setWidth 32).toNat) (Spec.Sha3.bytesAt m₁ ctx (cl.setWidth 32).toNat)
              (Spec.Sha3.bytesAt m₁ pk sha2_128s.pkLen) then 1 else 0) →
          r = (if verify sha2_128s (Spec.Sha3.bytesAt m₂ msg (ml.setWidth 32).toNat)
              (Spec.Sha3.bytesAt m₂ sig (sl.setWidth 32).toNat) (Spec.Sha3.bytesAt m₂ ctx (cl.setWidth 32).toNat)
              (Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen) then 1 else 0)
        rw [bytesAt_of' (Nat.le_refl _) hb.1, bytesAt_of' (setW_le ml) hb.2.1,
          bytesAt_of' (setW_le cl) hb.2.2.1, bytesAt_of' (setW_le sl) hb.2.2.2.1]
        exact id
  · exact fun vs m m₁ m₂ r hl _ h => by match vs, hl with | [_, _, _, _, _, _, _, _], _ => exact h
  · exact fun vs m₁ m₂ hl hb => by
      match_len vs, hl with
      | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (Spec.Sha3.bytesAt m₁ pk sha2_128s.pkLen ++ Spec.Sha3.bytesAt m₁ msg (ml.setWidth 32).toNat ++
            Spec.Sha3.bytesAt m₁ ctx (cl.setWidth 32).toNat ++ Spec.Sha3.bytesAt m₁ sig (sl.setWidth 32).toNat) =
          leakBytes (Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen ++ Spec.Sha3.bytesAt m₂ msg (ml.setWidth 32).toNat ++
            Spec.Sha3.bytesAt m₂ ctx (cl.setWidth 32).toNat ++ Spec.Sha3.bytesAt m₂ sig (sl.setWidth 32).toNat)
        rw [bytesAt_of' (Nat.le_refl _) hb.1, bytesAt_of' (setW_le ml) hb.2.1,
          bytesAt_of' (setW_le cl) hb.2.2.1, bytesAt_of' (setW_le sl) hb.2.2.2.1]



/-! ## The entries -/

section
open VG.Impl.SlhDsa.X86.SharedSha2 (share)
open VG.Impl.CallFwd.X86 (callFwdS)

/-- An entry writes `esp` only in its frames and calls, as its code does. -/
theorem entry_spSafe {m k rb W : Nat} {name sfx : String} {ns : List String} {c : Prog isa}
    (hc : NoSp c) :
    (Impl.Scrub.X86.scrubAll rb W (callFwdS m k ns name (share ns sfx k c))).all
      (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (writesSp_of_noSp (callFwdS_noSp ((slotted_slotted _ _ c 0).noSp hc)))

/-- An entry calls only the slots' functions indirectly. -/
theorem entry_inames {m k rb W : Nat} {name sfx : String} {ns : List String} {c : Prog isa}
    (hn : inames c = []) (hw : inames (Impl.Scrub.X86.wipeBelow W) = []) :
    ∀ n ∈ inames (Impl.Scrub.X86.scrubAll rb W (callFwdS m k ns name (share ns sfx k c))), n ∈ ns := by
  intro n hn'
  simp only [Impl.Scrub.X86.scrubAll, inames, inames_callFwdS, hw, List.append_nil] at hn'
  have := (slotted_slotted _ _ c 0).inames_sub hn n hn'
  rw [targets_slots] at this
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp this
  exact (mem_slotsOf hq).2.2

/-- An entry has no MMX instruction where its code has none. -/
theorem entry_noMmx {m k rb W : Nat} {name sfx : String} {ns : List String} {c : Prog isa}
    (hm : c.allInstrs (fun i => !i.isMmx) = true)
    (hw : (Impl.Scrub.X86.scrubAll rb W (.block [])).allInstrs (fun i => !i.isMmx) = true) :
    (Impl.Scrub.X86.scrubAll rb W (callFwdS m k ns name (share ns sfx k c))).allInstrs
      (fun i => !i.isMmx) = true := by
  have hm' : ∀ i ∈ instrs (share ns sfx k c), i.isMmx = false := fun i hi => by
    rcases (slotted_slotted _ _ c 0).instrs_sub i hi with h' | ⟨d, rfl⟩ | rfl
    · rw [Code.allInstrs_eq] at hm
      simpa using List.all_eq_true.mp hm i h'
    · rfl
    · rfl
  simp only [Impl.Scrub.X86.scrubAll, Code.allInstrs, Bool.and_eq_true] at hw ⊢
  exact ⟨callFwdS_noMmx hm', hw.2⟩

/-- An entry leaves the frame pointer to frame records where its code does. -/
theorem entry_fpOk {m k rb W : Nat} {name sfx : String} {ns : List String} {c : Prog isa} (h : fpOk c = true) :
    fpOk (Impl.Scrub.X86.scrubAll rb W (callFwdS m k ns name (share ns sfx k c))) = true :=
  Scrub.scrubAll_fpOk rb W (callFwdS_fpOk ((slotted_slotted _ _ c 0).fpOk_of h))

/-- What a frame record around an entry needs of it, from its code's. -/
theorem entry_frameable {m k rb W n : Nat} {name sfx : String} {ns : List String} {c : Prog isa} (hc : NoSp c)
    (hn : tablesCall c [] = true) (hd : stackUse c ≤ n) (hW : n + 4 + Impl.CallWipe.X86.frameSize k ≤ W := by decide) :
    Frameable (Impl.Scrub.X86.scrubAll rb W (callFwdS m k ns name (share ns sfx k c))) ns W := by
  refine Frameable.scrubAll ⟨writesSp_of_noSp (callFwdS_noSp ((slotted_slotted _ _ c 0).noSp hc)), ?_, ?_⟩ rb
  · have e : stackUse (share ns sfx k c) = stackUse c := (slotted_slotted _ _ c 0).stackUse_eq
    have h := stackUse_callFwdS (m := m) (k := k) (fns := ns) (name := name) (body := share ns sfx k c)
    rw [e] at h
    exact Nat.le_trans h (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hd 4) _) hW)
  · intro f hf
    refine entry_inames (rb := 0) (W := 0) (m := m) (k := k) (name := name) (sfx := sfx) (ns := ns)
      (List.eq_nil_iff_forall_not_mem.mpr (by simpa [tablesCall, tableFns] using hn)) (by decide) f ?_
    simp only [Impl.Scrub.X86.scrubAll, inames, List.mem_append]
    exact Or.inl hf

/-! ### The entries, below their frame records -/

/-- `vg_slhdsa_sha2_128s_keygen{sfx}` as emitted, over any implementation `T`
of SHA2's `thash4` and SHA-256's backend `b`, meets its contract with the
addresses of `b`'s functions public, in constant time, and returns without
secret residue. -/
theorem keyGen_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.keyGen sha2_128s (fnsOf T b "128s") "128s" T.sfx)
      (keyGenSha2_128sApi.contract (X86.abi.withFns (slotNamesKg (fnsOf T b "128s")))
        (Impl.SlhDsa.X86.SharedSha2.stackKg + 32)) 0 := by
  have hs := KeyGenSha2.keyGen_side T b "128s"
  exact framedWipedOf (K := fun n => keyGenContract sha2_128s (X86.abi.withFns (slotNamesKg (fnsOf T b "128s"))) n)
    (Proof.SlhDsa.keyGen_local sha2_128s _) (keyGen_sat (by decide) _ _) (keyGenBody_scrubbed T b)
    (hc := entry_frameable (KeyGenSha2.keyGenBody_nosp b.cmpSp (InstSha2.xmss_nosp T "128s")) (of_scrubFSide hs).2.1 (of_scrubFSide hs).1)

/-- `vg_slhdsa_sha2_128s_sign{sfx}` as emitted, over any implementation `T`
of SHA2's `thash4` and SHA-256's backend `b`, meets its contract with the
addresses of `b`'s functions public, in constant time, and returns without
secret residue. -/
theorem sign_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.sign sha2_128s (fnsOf T b "128s") "128s" T.sfx)
      (signSha2_128sApi.contract (X86.abi.withFns (slotNames (fnsOf T b "128s")))
        (Impl.SlhDsa.X86.SharedSha2.stackS + 48)) 32 := by
  have hs := SignSha2.sign_side T b "128s"
  exact framedWipedOf (K := fun n => signContract sha2_128s (X86.abi.withFns (slotNames (fnsOf T b "128s"))) n)
    (Proof.SlhDsa.sign_local sha2_128s _) (sign_sat (by decide) _ _) (signBody_scrubbed T b)
    (hc := entry_frameable (Sign.sign2_nosp (SignSha2.hyp T b "128s")) (of_scrubFSide hs).2.1 (of_scrubFSide hs).1)

/-- `vg_slhdsa_sha2_128s_verify{sfx}` as emitted, over any implementation `T`
of SHA2's `thash4` and SHA-256's backend `b`, meets its contract with the
addresses of `b`'s functions public, in constant time, and returns without
secret residue. -/
theorem verify_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.verify sha2_128s (fnsOf T b "128s") "128s" T.sfx
        (Impl.SlhDsa.X86.FnSha2.vfnsOf "128s" T.sfx))
      (verifySha2_128sApi.contract (X86.abi.withFns (slotNames (fnsOf T b "128s")))
        (Impl.SlhDsa.X86.SharedSha2.stackV + 48)) 32 := by
  have hs := VerifySha2.verify_side T b "128s"
  exact framedWipedOf (K := fun n => verifyContract sha2_128s (X86.abi.withFns (slotNames (fnsOf T b "128s"))) n)
    (Proof.SlhDsa.verify_local sha2_128s _) (verify_sat (by decide) _ _) (verifyBody_scrubbed T b)
    (hc := entry_frameable (VerifyTop.verifyWith_nosp (VerifySha2.body_nosp b.cmpSp (Proof.Pbkdf2.Stream.X86.sha256OK b.stream)
    (InstSha2.forsPk_nosp T "128s") (InstSha2.xmssPk_nosp T "128s"))) (of_scrubFSide hs).2.1 (of_scrubFSide hs).1)

end

/-! ## Deterministic signing -/

section
open VG.Proof.SlhDsa.X86.SignDet
open VG.Impl.SlhDsa.X86.Fn (signDetBody)
variable {p : Params} {stack : Nat} {pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop)}
  {post : (signDeterministicSig p).Post abi.ptrBits}
  {leak7 : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat)}
  {pre8 : Curry ((signSig p).words abi.ptrBits) (Mem → Prop)}
  {post8 : (signSig p).Post abi.ptrBits} {leak8 : Curry ((signSig p).words abi.ptrBits) (Mem → List Nat)}

/-- `SignDet.wrap_ct`, for a callee whose contract makes the addresses of the
functions `x :: xs` public, as the caller's does. -/
theorem wrap_ctF {x : String} {xs : List String} {name : String} {c : Prog isa}
    (h : Verified target c ((signSig p).contract (abi.withFns (x :: xs)) pre8 post8 true stack (some leak8)))
    (hpre : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) pre vs m →
      Curry.apply ((signSig p).words abi.ptrBits) pre8 (ins vs (zOf p vs)) m')
    (hleak : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signSig p).words abi.ptrBits) leak8 (ins vs (zOf p vs)) m' =
        Curry.apply ((signDeterministicSig p).words abi.ptrBits) leak7 vs m) :
    ConstantTime isa ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pre
      ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pub (signDetBody p name c) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, (((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pre σ₁ ∧
      ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pre σ₂ ∧
      ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pre σ₁ ∧
      ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pre σ₂ ∧
      ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  obtain ⟨hp, hfn⟩ := pub_withFns.mp hp
  have h₁ := pre_withFns.mp h₁
  have h₂ := pre_withFns.mp h₂
  obtain ⟨⟨hesp, hlk⟩, hpa⟩ := (pubL_stack (det_hl p)).mp hp
  have hfb : fb σ₁ = fb σ₂ := by simp only [fb, hesp]
  have hA : ∀ i, i < 7 → arg σ₁ i = arg σ₂ i := by
    intro i hi
    have := hpa i (by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi])
    have hw : (widths (signDeterministicSig p)).getD i 64 = 32 := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    rw [hw, det_args, det_args] at this
    clear hw
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    all_goals first
      | (simp only [List.getD_cons_zero, List.getD_cons_succ, av_setWidth] at this; exact this)
      | omega_using [hi]
  have hdet : stackArgs (signDeterministicSig p) σ₁ = stackArgs (signDeterministicSig p) σ₂ := by
    rw [det_args, det_args]
    simp only [av, hA 0 (by decide), hA 1 (by decide), hA 2 (by decide), hA 3 (by decide), hA 4 (by decide),
      hA 5 (by decide), hA 6 (by decide)]
  have hz : zA p σ₁ = zA p σ₂ := by simp only [zA, zW, hA 0 (by decide)]
  have F₁ := site_facts h₁ (by omega_using [])
  have F₂ := site_facts h₂ (by omega_using [])
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frameAlloc (R := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => a = allocFrame 32 σ₁ ∧ b = allocFrame 32 σ₂) ?_
    (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
  -- The arguments.
  refine RelCT.seq (R := fun a b => a = siteSt p σ₁ ∧ b = siteSt p σ₂) (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, F₁.1, by rw [F₂.1, hfb], rfl, rfl⟩
  -- The call.
  refine RelCT.callEx h.1 h.2.1 fun a b hab => ?_
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨c₁, w₁⟩ := site_covers h₁
  obtain ⟨c₂, w₂⟩ := site_covers h₂
  refine ⟨_, _, _, _, pre_withFns.mpr (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₁),
    pre_withFns.mpr (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₂), pub_withFns.mpr ⟨?_, ?_⟩,
    c₁, w₁, c₂, w₂, by rw [F₁.2.1, F₂.2.1, hfb]⟩
  swap
  · intro g hg
    have e₁ := execBlock_syms F₁.1
    have e₂ := execBlock_syms F₂.1
    show ((siteSt p σ₁).syms g).setWidth 64 = ((siteSt p σ₂).syms g).setWidth 64
    rw [e₁, e₂]
    exact hfn g hg
  refine (pubL_stack (hed_hl p)).mpr ⟨⟨?_, ?_⟩, fun i _ => ?_⟩
  · show (entrySt p σ₁).gpr .esp = (entrySt p σ₂).gpr .esp
    rw [entry_esp h₁, entry_esp h₂, hfb]
  · show Curry.apply _ leak8 (stackArgs (signSig p) (narrowD p σ₁)) (entrySt p σ₁).mem =
      Curry.apply _ leak8 (stackArgs (signSig p) (narrowD p σ₂)) (entrySt p σ₂).mem
    rw [narrowD_args, narrowD_args, entry_args' h₁, entry_args' h₂,
      hleak _ _ _ (stackArgs_length _ _) (entry_agree h₁), hleak _ _ _ (stackArgs_length _ _) (entry_agree h₂)]
    exact hlk
  · show ((stackArgs (signSig p) (narrowD p σ₁)).getD i 0).setWidth _ =
      ((stackArgs (signSig p) (narrowD p σ₂)).getD i 0).setWidth _
    rw [narrowD_args, narrowD_args, entry_args h₁, entry_args h₂, hdet, hz]


/-- `SignDet.verified`, for a callee whose contract makes the addresses of
the functions `x :: xs` public, as the caller's does. -/
theorem signDet_verifiedF {x : String} {xs : List String} {name : String} {c : Prog isa}
    (h : Verified target c ((signSig p).contract (abi.withFns (x :: xs)) pre8 post8 true stack (some leak8)))
    (hc : NoSp c) (hd : stackUse c ≤ stack)
    (hpre : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) pre vs m →
      Curry.apply ((signSig p).words abi.ptrBits) pre8 (ins vs (zOf p vs)) m')
    (hpost : ∀ vs m m' m₁ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signSig p).words abi.ptrBits) post8 (ins vs (zOf p vs)) m' m₁ r →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₁ r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₁ r →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₂ r)
    (hleak : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signSig p).words abi.ptrBits) leak8 (ins vs (zOf p vs)) m' =
        Curry.apply ((signDeterministicSig p).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36)
      (some leak7)).pre s) :
    Verified target (Impl.SlhDsa.X86.Fn.signDetBody p name c)
      ((signDeterministicSig p).contract (abi.withFns (x :: xs)) pre post true (stack + 36) (some leak7)) :=
  ⟨fun s₀ hs => by
    have hv : ∀ s, ((signSig p).contract abi pre8 post8 true stack (some leak8)).pre s → ∃ t s', Exec isa c s t s' ∧
        abiPreserved s s' ∧ ((signSig p).contract abi pre8 post8 true stack (some leak8)).post s s' := fun s hs' => by
      obtain ⟨t, s', he, ha, hq⟩ := h.1 s (pre_withFns.mpr hs')
      exact ⟨t, s', he, ha, post_withFns.mp hq⟩
    obtain ⟨t, s', he, ha, hq⟩ := wrap_wp (name := name) hv hc hd hpre hpost hpostOut (pre_withFns.mp hs)
    exact ⟨t, s', he, ha, post_withFns.mpr hq⟩,
    wrap_ctF h hpre hleak, hsat⟩

end


/-! ## The code as emitted never writes `esp` itself -/

theorem keyGen_spSafe (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    (Impl.SlhDsa.X86.SharedSha2.keyGen sha2_128s (fnsOf T b "128s") "128s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <| entry_spSafe (KeyGenSha2.keyGenBody_nosp b.cmpSp (InstSha2.xmss_nosp T "128s"))

theorem sign_spSafe (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    (Impl.SlhDsa.X86.SharedSha2.sign sha2_128s (fnsOf T b "128s") "128s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <| entry_spSafe (Sign.sign2_nosp (SignSha2.hyp T b "128s"))

theorem verify_spSafe (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    (Impl.SlhDsa.X86.SharedSha2.verify sha2_128s (fnsOf T b "128s") "128s" T.sfx
      (Impl.SlhDsa.X86.FnSha2.vfnsOf "128s" T.sfx)).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <| entry_spSafe (VerifyTop.verifyWith_nosp (VerifySha2.body_nosp b.cmpSp (Proof.Pbkdf2.Stream.X86.sha256OK b.stream)
    (InstSha2.forsPk_nosp T "128s") (InstSha2.xmssPk_nosp T "128s")))

theorem signDet_spSafe (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    (Impl.SlhDsa.X86.SharedSha2.signDeterministic sha2_128s (fnsOf T b "128s") "128s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <| scrubAll_spSafe (writesSp_of_noSp (SignDet.body_noSp (noSp_of_all (sign_spSafe T b))))

/-! ## Deterministic signing, as emitted -/

theorem signDet_sat {N : Nat} (hN : N ≤ 1024) (x : String) (xs : List String) :
    ∃ s, (signDeterministicContract sha2_128s (X86.abi.withFns (x :: xs)) N).pre s := by
  have : ∃ s, (signDeterministicContract sha2_128s X86.abi Impl.SlhDsa.X86.SharedSha2.stackSd).pre s ∧ Room 1024 s := by
    refine ⟨SignDet.detSat sha2_128s, ?_, by decide⟩
    sig_sat_check [signDeterministicContract, signDeterministicSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes, SignDet.detSat, Proof.MlKem.X86.satState, SignDet.detSatMem,
      Impl.SlhDsa.X86.SharedSha2.stackSd, Impl.SlhDsa.X86.SharedSha2.stackS, Impl.SlhDsa.X86.FnSha2.stackSSha2,
      Impl.CallWipe.X86.frameSize, Impl.CallWipe.X86.argWords]
  obtain ⟨s, h⟩ := sat_grow (K := fun n => signDeterministicContract sha2_128s X86.abi n) .plain this (hN := hN)
  exact ⟨s, pre_withFns.mpr h⟩

/-- Signing as emitted uses at most `stackS + 48` bytes of stack. -/
theorem sign_stackUse (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    stackUse (Impl.SlhDsa.X86.SharedSha2.sign sha2_128s (fnsOf T b "128s") "128s" T.sfx) ≤
      Impl.SlhDsa.X86.SharedSha2.stackS + 48 := by
  have hd₀ := (of_scrubFSide (SignSha2.sign_side T b "128s")).1
  have hw : stackUse (Impl.Scrub.X86.wipeBelow Impl.SlhDsa.X86.SharedSha2.stackS : Prog isa) = 184 := by decide
  rw [Impl.SlhDsa.X86.SharedSha2.sign, SignDet.stackUse_framed8]
  refine Nat.add_le_add_right ?_ 48
  simp only [Impl.SlhDsa.X86.SharedSha2.signBody, Impl.Scrub.X86.scrubAll, stackUse, hw, Nat.max_le]
  refine ⟨Nat.le_trans stackUse_callFwdS ?_, by decide, by decide⟩
  rw [Impl.SlhDsa.X86.SharedSha2.share, (slotted_slotted _ _ _ 0).stackUse_eq]
  have hd₀' : stackUse (Impl.SlhDsa.X86.FnSha2.signCode sha2_128s (fnsOf T b "128s")) ≤ 136 := hd₀
  show _ + 4 + 44 ≤ 184
  omega_using [hd₀']

/-- Signing as emitted calls only the slots' functions indirectly. -/
theorem sign_inames (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    ∀ n ∈ inames (Impl.SlhDsa.X86.SharedSha2.sign sha2_128s (fnsOf T b "128s") "128s" T.sfx),
      n ∈ slotNames (fnsOf T b "128s") := by
  intro n hn
  simp only [Impl.SlhDsa.X86.SharedSha2.sign, Impl.Frame.X86.framedWiped, Impl.Frame.X86.framedThen, inames,
    List.nil_append, List.append_nil] at hn
  have hs := SignSha2.sign_side T b "128s"
  exact (entry_frameable (Sign.sign2_nosp (SignSha2.hyp T b "128s")) (of_scrubFSide hs).2.1
    (of_scrubFSide hs).1).calls n hn

/-- `vg_slhdsa_sha2_128s_sign_deterministic{sfx}` without its frame record, calling
`vg_slhdsa_sha2_128s_sign{sfx}` as emitted, over any implementation `T` of
SHA2's `thash4` and SHA-256's backend `b`, meets its contract with the
addresses of `b`'s functions public, in constant time, and returns without
secret residue. -/
theorem signDetBody_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.signDeterministicBody sha2_128s (fnsOf T b "128s") "128s" T.sfx)
      (signDeterministicSha2_128sApi.contract (X86.abi.withFns (slotNames (fnsOf T b "128s")))
        Impl.SlhDsa.X86.SharedSha2.stackSd) 32 := by
  open SignDet in
  obtain ⟨-, -, hm₀, -, hfp₀⟩ := of_scrubFSide (SignSha2.sign_side T b "128s")
  have hsS := noSp_of_all (sign_spSafe T b)
  have hA : Scrub.ScrubAbi (X86.abi.withFns (slotNames (fnsOf T b "128s"))) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, Scrub.ScrubAbi.plain.wf,
      fun s₁ s₂ h => Scrub.ScrubAbi.plain.pub s₁ s₂ h.1, fun _ _ h => h, Scrub.abi_args_len⟩
  have hV := signDet_verifiedF (p := sha2_128s) (name := s!"vg_slhdsa_sha2_128s_sign{T.sfx}")
    (stack := Impl.SlhDsa.X86.SharedSha2.stackS + 48) (sign_scrubbed T b).verified hsS (sign_stackUse T b) ?_ ?_ ?_ ?_
    (signDet_sat (by decide) _ _)
  rotate_left
  · exact fun vs _ _ hl _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial
  · exact fun vs m m' m₁ r hl hb' hq => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignDet.PostD sha2_128s (Spec.Sha3.bytesAt m' sk sha2_128s.skLen)
            (Spec.Sha3.bytesAt m' msg (ml.setWidth 32).toNat) (Spec.Sha3.bytesAt m' ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m' (sk + BitVec.ofNat 64 (2 * sha2_128s.n)) sha2_128s.n)
            (Spec.Sha3.bytesAt m' sg sha2_128s.sigLen) (Spec.Sha3.bytesAt m₁ sg sha2_128s.sigLen) r := hq
        rw [SignDet.seed_bytes, bytesAt_of' (Nat.le_refl _) hb'.1, bytesAt_of' (setW_le ml) hb'.2.1,
          bytesAt_of' (setW_le cl) hb'.2.2.1, bytesAt_of' (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
  · exact (fun vs m m₁ m₂ r hl hb' hq => by
        match_len vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb'
          have h' : SignDet.PostD sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen)
              (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat) (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat)
              (skPkSeed sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen))
              (Spec.Sha3.bytesAt m sg sha2_128s.sigLen) (Spec.Sha3.bytesAt m₁ sg sha2_128s.sigLen) r := hq
          rw [← bytesAt_of' (Nat.le_refl _) hb'.2.2.2.1] at h'
          exact h')
  · exact fun vs m m' hl hb' => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        show signMessageLeak sha2_128s (Spec.Sha3.bytesAt m' sk sha2_128s.skLen)
            (Spec.Sha3.bytesAt m' msg (ml.setWidth 32).toNat) (Spec.Sha3.bytesAt m' ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m' (sk + BitVec.ofNat 64 (2 * sha2_128s.n)) sha2_128s.n) =
          signMessageLeak sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen)
            (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat) (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat)
            (skPkSeed sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen))
        rw [SignDet.seed_bytes, bytesAt_of' (Nat.le_refl _) hb'.1, bytesAt_of' (setW_le ml) hb'.2.1,
          bytesAt_of' (setW_le cl) hb'.2.2.1]
  have hsd : stackUse (Impl.SlhDsa.X86.Fn.signDetBody sha2_128s s!"vg_slhdsa_sha2_128s_sign{T.sfx}"
      (Impl.SlhDsa.X86.SharedSha2.sign sha2_128s (fnsOf T b "128s") "128s" T.sfx)) ≤
      Impl.SlhDsa.X86.SharedSha2.stackSd := SignDet.stackUse_body (sign_stackUse T b)
  have r := Scrub.Verified.scrubAllT hA hV (SignDet.body_noSp hsS) hsd
    (fun s₁ s₂ hp n hn' => hp.2 n (by
      simp only [Impl.SlhDsa.X86.Fn.signDetBody, inames] at hn'
      exact sign_inames T b n hn'))
    ?_ (by decide) rfl (Scrub.postOut_of_local hA (fun vs m m₁ m₂ r hl hb' hq => by
          match_len vs, hl with
          | [sk, msg, ml, ctx, cl, sg, sc], _ =>
            simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq, Elem.size, Nat.mul_one] at hb'
            have h' : SignDet.PostD sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen)
                (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat) (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat)
                (skPkSeed sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen))
                (Spec.Sha3.bytesAt m sg sha2_128s.sigLen) (Spec.Sha3.bytesAt m₁ sg sha2_128s.sigLen) r := hq
            rw [← bytesAt_of' (Nat.le_refl _) hb'.2.2.2.1] at h'
            exact h'))
  · exact ⟨r.1, r.2, (fun ty _ h => by cases ty <;> cases h),
    have hs : fpOk (Impl.SlhDsa.X86.SharedSha2.sign sha2_128s (fnsOf T b "128s") "128s" T.sfx) = true :=
      framedWiped_fpOk 8 (entry_fpOk hfp₀)
    fpSafe_of_verified r.1 (Scrub.scrubAll_fpSafe _ _ (fpOk_frame (by rw [fpOk_seq, fpOk_call, hs]; rfl)))⟩
  · have := entry_noMmx (m := 8) (k := 8) (rb := 32) (W := Impl.SlhDsa.X86.SharedSha2.stackS)
      (name := "vg_slhdsa_sha2_128s_sign_shared") (sfx := T.sfx) (ns := slotNames (fnsOf T b "128s")) hm₀ (by decide)
    simp only [Impl.SlhDsa.X86.Fn.signDetBody, Code.allInstrs, Bool.and_eq_true]
    refine ⟨⟨rfl, by decide, ?_⟩, rfl⟩
    simp only [Impl.SlhDsa.X86.SharedSha2.sign, Impl.Frame.X86.framedWiped, Impl.Frame.X86.framedThen,
      Code.allInstrs, Bool.and_eq_true]
    exact ⟨⟨rfl, by decide, ⟨rfl, by decide, this, by decide⟩, rfl⟩, rfl⟩

/-- `vg_slhdsa_sha2_128s_sign_deterministic{sfx}` as emitted, over any
implementation `T` of SHA2's `thash4` and SHA-256's backend `b`, meets its
contract with the addresses of `b`'s functions public, in constant time, and
returns without secret residue. -/
theorem signDet_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.SharedSha2.signDeterministic sha2_128s (fnsOf T b "128s") "128s" T.sfx)
      (signDeterministicSha2_128sApi.contract (X86.abi.withFns (slotNames (fnsOf T b "128s")))
        (Impl.SlhDsa.X86.SharedSha2.stackSd + 48)) 32 :=
  framedWipedOf (K := fun n => signDeterministicContract sha2_128s
      (X86.abi.withFns (slotNames (fnsOf T b "128s"))) n)
    (Proof.SlhDsa.signDet_local sha2_128s _) (signDet_sat (by decide) _ _) (signDetBody_scrubbed T b)
    (hc := Frameable.scrubAll
      ⟨writesSp_of_noSp (SignDet.body_noSp (noSp_of_all (sign_spSafe T b))), SignDet.stackUse_body (sign_stackUse T b),
        fun n hn => sign_inames T b n (by simpa only [Impl.SlhDsa.X86.Fn.signDetBody, inames, List.nil_append,
          List.append_nil] using hn)⟩ _)

end VG.Proof.SlhDsa.X86.SharedSha2
