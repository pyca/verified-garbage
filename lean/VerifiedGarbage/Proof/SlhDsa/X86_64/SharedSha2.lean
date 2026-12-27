module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SharedSign
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignSha2
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifySha2
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2Lit
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-! # SLH-DSA (SHA2) on x86-64: code shared by the implementations of SHA-256

As SHAKE's (`Shared.lean`, `SharedSign.lean`, `SharedVerify.lean`), with
four functions of the implementation `V` called through slots: `thash4`, the
compression function, and SHA-256's streaming `update` and `finalize`
(`Impl.SlhDsa.X86_64.Shared.slotSha2`). The functions above them are named
without `V`'s suffix (`stripSfx`), so that every implementation shares them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Shared

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64.Shared (slotCL sha2Targets sha2Names sha2TargetsKG sha2NamesKG slotSha2 signBodyNameSha2
  signBodySlottedSha2)
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Spec.SlhDsa

/-- The slots of SHA2's implementation are where `forwardS` and `forwardAt`
put them, after the functions `xs`. -/
theorem sha2_slots (f : Impl.SlhDsa.X86_64.Sha2.Fns) (m : Nat) (xs : List String) :
    ∀ t j, (t, j) ∈ sha2Targets f (8 * (m + xs.length + 1)) → (j, t) ∈ slotOffs m (xs ++ sha2Names f) := by
  intro t j h
  simp only [sha2Targets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [slotOffs, List.mem_map]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨(f.t4name, xs.length), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [sha2Names]
    · simp only [Prod.mk.injEq, and_true]; omega
  · refine ⟨(f.cName, xs.length + 1), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [sha2Names]
    · simp only [Prod.mk.injEq, and_true]; omega
  · refine ⟨(f.hs.updN, xs.length + 2), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [sha2Names]
    · simp only [Prod.mk.injEq, and_true]; omega
  · refine ⟨(f.hs.finN, xs.length + 3), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [sha2Names]
    · simp only [Prod.mk.injEq, and_true]; omega

/-- `slotSha2` makes the calls of SHA2's implementation calls through its slots. -/
theorem slotSha2_slotted (f : Impl.SlhDsa.X86_64.Sha2.Fns) (sfx : String) (m : Nat) (xs : List String)
    (c : Prog isa) :
    Slotted (slotOffs m (xs ++ sha2Names f)) 0 c (slotSha2 f sfx (8 * (m + xs.length + 1)) c) :=
  slotCL_slotted (sha2_slots f m xs) c 0

/-- The slots of key generation's functions. -/
theorem sha2KG_slots (f : Impl.SlhDsa.X86_64.Sha2.Fns) (m : Nat) :
    ∀ t j, (t, j) ∈ sha2TargetsKG f (8 * (m + 1)) → (j, t) ∈ slotOffs m (sha2NamesKG f) := by
  intro t j h
  simp only [sha2TargetsKG, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [slotOffs, List.mem_map]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(f.t4name, 0), by simp [sha2NamesKG], by simp⟩
  · refine ⟨(f.cName, 1), by simp [sha2NamesKG], ?_⟩
    simp only [Prod.mk.injEq, and_true]; omega

/-! ## What the shared code is verified as calling by name -/

theorem sign2At (V : Sha2Impl) (set : String) {N : Nat} (h1 : 120 ≤ N) (h2 : N < 2 ^ 62) :
    Verified X86_64.target (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s set))
      (signContract sha2_128s X86_64.abi N) :=
  SignTop.sign2_verified V.T rfl (SignTop.forsFn2 V.T rfl) V.hso V.C.okS V.C.mxcsr
    (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream rfl (by show V.C.callee.so + 48 ≤ 1024; have := V.hso; omega)
    rfl rfl (fun _ => rfl) (by have := V.T.stack_le; omega)
    (by show V.T.stack + 24 + 80 ≤ N; have := V.T.stack_le; omega) h2

theorem verify2At (V : Sha2Impl) (set : String) {st : Nat} (h1 : 32 ≤ st) (h2 : st < 2 ^ 62) :
    Verified X86_64.target
      (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s set) (Impl.SlhDsa.X86_64.Sha2.vfnsOf set V.T.sfx))
      (verifyContract sha2_128s X86_64.abi (st + 80)) :=
  VerifyTop.verify2_verified (st := st) V.T rfl V.hso V.C.okS V.C.mxcsr (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream
    rfl (by show V.C.callee.so + 48 ≤ 1024; have := V.hso; omega) rfl rfl (fun _ => rfl) VerifyTop.init_nm
    (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).updMx (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).finMx _
    (by have := V.T.stack_le; omega) h2

theorem keyGen2_side (V : Sha2Impl) :
    calleeSide (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s "128s")) V.T.level.level 48 = true := by
  have := V.T.side
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have hf : Fill V.T.level.level (fun _ => 16) KeyGenSha2.stub128s
      (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s "128s")) := by fill_calls
  exact calleeSide_of_fill hf (by cases V.T.level <;> decide)
    (show stubCallee KeyGenSha2.stub128s VecLevel.sse.level (fun _ => 16) 48 = true by lit_decide)

theorem sign2_side' (V : Sha2Impl) :
    calleeSide (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s")) V.T.level.level 120 = true := by
  have := V.T.side
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have := SignTop.upd_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.fin_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.init_side V.T.level.level
  have hf : Fill V.T.level.level (fun _ => 16) SignTop.stubS2_128s
      (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s")) := by fill_calls
  exact calleeSide_of_fill hf (by cases V.T.level <;> decide)
    (show stubCallee SignTop.stubS2_128s VecLevel.sse.level (fun _ => 16) 120 = true by lit_decide)

theorem verify2_side (V : Sha2Impl) :
    calleeSide (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s "128s")
      (Impl.SlhDsa.X86_64.Sha2.vfnsOf "128s" V.T.sfx)) V.T.level.level 112 = true := by
  have := V.T.side
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have := SignTop.upd_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.fin_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.init_side V.T.level.level
  have hf : Fill V.T.level.level (fun _ => 16) SignTop.stubV2_128s
      (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s "128s")
        (Impl.SlhDsa.X86_64.Sha2.vfnsOf "128s" V.T.sfx)) := by fill_calls
  exact calleeSide_of_fill hf (by cases V.T.level <;> decide)
    (show stubCallee SignTop.stubV2_128s VecLevel.sse.level (fun _ => 16) 112 = true by lit_decide)

/-! ## Key generation -/

theorem keyGenSha2_scrubbed.body (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.keyGenSha2.body V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx)
      (keyGenSha2_128sApi.contract (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) 184) 0 :=
  verifiedScrubbedSlottedR (sig := keyGenSig sha2_128s) (stack := 48) (bytes := 128) (j := 14) V.T.level
    (KeyGenSha2.keyGen_verified V.T (f := V.fns sha2_128s "128s") rfl V.hso V.C.okS V.C.mxcsr (by have := V.T.stack_le; omega) (by decide))
    (slotCL_slotted (sha2KG_slots _ 14) _ 0) (KeyGen.spSafe_of_nosp (KeyGenSha2.keyGen_nosp V "128s")) (keyGen2_side V)
    (by show 4 ≤ 6; decide) rfl (by show 8 * (14 + 2) ≤ 128 ∧ 128 < 4096 ∧ 128 % 8 = 0; decide) (by decide)
    (fun vs m₁ m₂ hl _ h => by
      match vs, hl with
      | [_, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb h => by
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m' sk sha2_128s.skLen, Spec.Sha3.bytesAt m' pk sha2_128s.pkLen) =
          keyGenInternal sha2_128s (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 1) (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 2)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1]
        exact h)
    (fun vs m m₁ m₂ r hl _ hb h => by
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen, Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h)
    (KeyGenSha2.keyGen_verified V.T (f := V.fns sha2_128s "128s") rfl V.hso V.C.okS V.C.mxcsr (stack := 184) (by have := V.T.stack_le; omega)
      (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (keyGenInternal sha2_128s (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * sha2_128s.n)) sha2_128s.n 0)
            (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * sha2_128s.n)) sha2_128s.n 1) (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * sha2_128s.n)) sha2_128s.n 2)).2 =
          leakBytes (keyGenInternal sha2_128s (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 1) (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 2)).2
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1])

theorem keyGenSha2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.keyGenSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx)
      (keyGenSha2_128sApi.contract (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) (184 + 16)) 0 := by
  have hb : VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.keyGenSha2.body V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx)
      (keyGenContract sha2_128s (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) 184) 0 :=
    keyGenSha2_scrubbed.body V
  have hs := (KeyGenSha2.keyGen_verified V.T (f := V.fns sha2_128s "128s") rfl V.hso V.C.okS V.C.mxcsr (stack := 200)
    (by have := V.T.stack_le; omega) (by decide)).2.2
  show VerifiedScrubbed target _
    (keyGenContract sha2_128s (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) (184 + 16)) 0
  unfold keyGenContract at hb hs ⊢
  unfold Impl.SlhDsa.X86_64.Shared.keyGenSha2.body at hb
  unfold Impl.SlhDsa.X86_64.Shared.keyGenSha2
  exact framedSlottedR (stack := 48) (bytes := 128) hb (slotCL_slotted (sha2KG_slots _ 14) _ 0)
    ((slotCL_slotted (sha2KG_slots _ 14) _ 0).all (fun _ => rfl) (KeyGen.spSafe_of_nosp (KeyGenSha2.keyGen_nosp V "128s")))
    (keyGen2_side V) (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain (fun vs m m₁ m₂ r hl _ hb h => by
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen, Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h)))
    hs (by show 4 ≤ 6; decide) (by decide)

theorem keyGenSha2_spSafe (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Shared.keyGenSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx).all
      (fun i => !isa.writesSp i) = true := by
  unfold Impl.SlhDsa.X86_64.Shared.keyGenSha2
  exact VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe (forwardAt_spSafe ((slotCL_slotted (sha2KG_slots _ 14) _ 0).all (fun _ => rfl)
    (KeyGen.spSafe_of_nosp (KeyGenSha2.keyGen_nosp V "128s")))))

/-! ## Signing -/

abbrev signFwd2 (V : Sha2Impl) : Prog isa :=
  Impl.ForwardCall.X86_64.forward 16 2 (signBodyNameSha2 "128s") (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s"))

theorem signFwd2_verified (V : Sha2Impl) :
    Verified X86_64.target (signFwd2 V) (signContract sha2_128s X86_64.abi 144) :=
  Verified.forward (sig := signSig sha2_128s) (stack := 120) (bytes := 16) (sign2At V "128s" (by decide) (by decide))
    (by show 6 ≤ 8; decide) (by show 0 < 2; decide) (by show 8 * 2 ≤ 16 ∧ 16 < 4096 ∧ 16 % 8 = 0; decide)
    (by decide) (SignTop.sign2_spSafe V "128s") (SignDet.depth_of_side (sign2_side' V))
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
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₁ rnd sha2_128s.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₂ rnd sha2_128s.n))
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
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (Spec.Sha3.bytesAt m rnd sha2_128s.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (Spec.Sha3.bytesAt m rnd sha2_128s.n))
        rw [e]
        exact id)
    (sign2At V "128s" (N := 144) (by decide) (by decide)).2.2
    (fun vs m₁ m₂ hl hb _ => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ rnd sha2_128s.n) =
          signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ rnd sha2_128s.n)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem signFwd2_spSafe (V : Sha2Impl) : (signFwd2 V).all (fun i => !isa.writesSp i) = true :=
  forward_spSafe (SignTop.sign2_spSafe V "128s")

theorem signSha2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.signSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx)
      (signSha2_128sApi.contract (X86_64.abi.withFns (sha2Names (V.fns sha2_128s "128s"))) 216) 32 :=
  goVerifiedScrubbedSlottedG (sig := signSig sha2_128s) (stack := 144) (bytes := 48) V.T.level
    (signFwd2_verified V) (slotSha2_slotted _ _ 2 [] _) (signFwd2_spSafe V)
    (frameCall_side (sign2_side' V) (List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [Impl.ForwardCall.X86_64.copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) (by decide))
    (by show 6 ≤ 8; decide) (by show 8 * (2 + 4) ≤ 48 ∧ 48 < 4096 ∧ 48 % 8 = 0; decide)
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
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₁ rnd sha2_128s.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₂ rnd sha2_128s.n))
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
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (Spec.Sha3.bytesAt m rnd sha2_128s.n)) →
          (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (Spec.Sha3.bytesAt m rnd sha2_128s.n))
        rw [e]
        exact id)
    (sign2At V "128s" (N := 216) (by decide) (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ rnd sha2_128s.n) =
          signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ rnd sha2_128s.n)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem signSha2_spSafe (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Shared.signSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotSha2_slotted _ _ 2 [] _).all (fun _ => rfl) (signFwd2_spSafe V)))

/-! ## Deterministic signing -/

abbrev detCode2 (V : Sha2Impl) : Prog isa :=
  Impl.SlhDsa.X86_64.Fn.signDetBody sha2_128s (signBodyNameSha2 "128s")
    (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s"))

theorem detCode2_spSafe (V : Sha2Impl) : (detCode2 V).all (fun i => !isa.writesSp i) = true := by
  have h := SignTop.sign2_spSafe V "128s"
  simp only [detCode2, Impl.SlhDsa.X86_64.Fn.signDetBody, Impl.SlhDsa.X86_64.Fn.signDetArgs, Code.all, h]
  rfl

theorem det2_sat : ∃ s, (signDeterministicContract sha2_128s X86_64.abi 216).pre s := by
  refine ⟨SignDet.dgSat sha2_128s, ?_⟩
  have hsk : sha2_128s.skLen ≤ 128 := by decide
  have hsl : sha2_128s.sigLen < 2 ^ 20 := by decide
  have hsw : scratchWords * 8 = 65536 := rfl
  sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, X86_64.abi,
    VG.X86_64.argRegs, List.range, List.range.loop, SignDet.dgSat_arg0]
  have ea : stackArgAddr (SignDet.dgSat sha2_128s) 0 = BitVec.ofNat 64 (2 ^ 64 - 24) := rfl
  have e1 : (0x1000 : Addr).toNat = 0x1000 := rfl
  have e2 : (0x2000 : Addr).toNat = 0x2000 := rfl
  have e3 : (0x3000 : Addr).toNat = 0x3000 := rfl
  have e5 : (0x10000 : Addr).toNat = 0x10000 := rfl
  have e6 : (BitVec.ofNat 64 (2 ^ 32)).toNat = 2 ^ 32 := rfl
  have e7 : (BitVec.ofNat 64 (2 ^ 64 - 24)).toNat = 2 ^ 64 - 24 := rfl
  have e8 : (BitVec.ofNat 64 (2 ^ 64 - 32)).toNat = 2 ^ 64 - 32 := rfl
  have e0 : (0 : BitVec 64).toNat = 0 := rfl
  have e9 : (BitVec.ofNat 64 (2 ^ 64 - 32) - BitVec.ofNat 64 216).toNat = 2 ^ 64 - 32 - 216 := rfl
  sig_and_intros
  all_goals try rw [ea]
  all_goals first
    | omega
    | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | rfl

theorem signDeterministicSha2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.signDeterministicSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx)
      (signDeterministicSha2_128sApi.contract
        (X86_64.abi.withFns (signBodySlottedSha2 "128s" :: sha2Names (V.fns sha2_128s "128s"))) 216) 32 :=
  goVerifiedScrubbedSlottedG (sig := signDeterministicSig sha2_128s) (stack := 144) (bytes := 48) V.T.level
    (SignDet.signDet_verified (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) (sign2At V "128s" (by decide) (by decide))
      (SpSafe.of_all (SignTop.sign2_spSafe V "128s")) (SignDet.depth_of_side (sign2_side' V)))
    (slotSha2_slotted _ _ 1 [signBodySlottedSha2 "128s"] _) (detCode2_spSafe V)
    (frameCall_side (sign2_side' V) (by
      simp [Impl.SlhDsa.X86_64.Fn.signDetArgs, Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) (by decide))
    (by show 6 ≤ 7; decide) (by show 8 * (1 + 5) ≤ 48 ∧ 48 < 4096 ∧ 48 % 8 = 0; decide)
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
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen) (skPkSeed sha2_128s (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen))) →
          (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen = Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen) (skPkSeed sha2_128s (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen)))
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
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (skPkSeed sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen))) →
          (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen = Spec.Sha3.bytesAt m sig sha2_128s.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig sha2_128s.sigLen =
              signInternal sha2_128s M' (Spec.Sha3.bytesAt m sk sha2_128s.skLen) (skPkSeed sha2_128s (Spec.Sha3.bytesAt m sk sha2_128s.skLen)))
        rw [e]
        exact id)
    det2_sat
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (skPkSeed sha2_128s (Spec.Sha3.bytesAt m₁ sk sha2_128s.skLen)) =
          signMessageLeak sha2_128s (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (skPkSeed sha2_128s (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen))
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1])

theorem signDeterministicSha2_spSafe (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Shared.signDeterministicSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s"
      V.T.sfx).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotSha2_slotted _ _ 1 [signBodySlottedSha2 "128s"] _).all (fun _ => rfl)
    (detCode2_spSafe V)))

/-! ## Verification -/

theorem verifySha2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.verifySha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx)
      (verifySha2_128sApi.contract (X86_64.abi.withFns (sha2Names (V.fns sha2_128s "128s"))) 184) 32 :=
  goVerifiedScrubbedSlottedG (sig := verifySig sha2_128s) (stack := 112) (bytes := 48) V.T.level
    (verify2At V "128s" (st := 32) (by decide) (by decide)) (slotSha2_slotted _ _ 2 [] _)
    (VerifyTop.verify2_spSafe V "128s") (verify2_side V)
    (by show 6 ≤ 8; decide) (by show 8 * (2 + 4) ≤ 48 ∧ 48 < 4096 ∧ 48 % 8 = 0; decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match vs, hl with
      | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        revert h
        show (r = if verify sha2_128s (Spec.Sha3.bytesAt m₁ msg ml.toNat) (Spec.Sha3.bytesAt m₁ sig sl.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ pk sha2_128s.pkLen) then 1 else 0) →
          (r = if verify sha2_128s (Spec.Sha3.bytesAt m₂ msg ml.toNat) (Spec.Sha3.bytesAt m₂ sig sl.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen) then 1 else 0)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
        exact id)
    (fun vs m m₁ m₂ r hl _ _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (verify2At V "128s" (st := 104) (by decide) (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match vs, hl with
      | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (Spec.Sha3.bytesAt m₁ pk sha2_128s.pkLen ++ Spec.Sha3.bytesAt m₁ msg ml.toNat ++
            Spec.Sha3.bytesAt m₁ ctx cl.toNat ++ Spec.Sha3.bytesAt m₁ sig sl.toNat) =
          leakBytes (Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen ++ Spec.Sha3.bytesAt m₂ msg ml.toNat ++
            Spec.Sha3.bytesAt m₂ ctx cl.toNat ++ Spec.Sha3.bytesAt m₂ sig sl.toNat)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem verifySha2_spSafe (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Shared.verifySha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotSha2_slotted _ _ 2 [] _).all (fun _ => rfl) (VerifyTop.verify2_spSafe V "128s")))

end VG.Proof.SlhDsa.X86_64.Shared
