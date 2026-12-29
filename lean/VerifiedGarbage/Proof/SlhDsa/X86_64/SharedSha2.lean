module

public import VerifiedGarbage.Proof.Framework.MatchLen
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
the functions of the implementation `V` called through slots: `thash4`,
`wotsLeaves4` (in verification, `thash1` and the chains of a WOTS⁺ signature), the compression function, and SHA-256's
streaming `update` and `finalize`
(`Impl.SlhDsa.X86_64.Shared.slotSha2`). The functions above them are named
without `V`'s suffix (`stripSfx`), so that every implementation shares them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Shared

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64.Shared (sha2Wots sha2Targets sha2Names sha2TargetsV sha2NamesV sha2Chains sha2TargetsKG sha2NamesKG
  slotSha2 signBodyNameSha2 signBodySlottedSha2)
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Spec.SlhDsa

/-- `ts` and `ws` name slots of the functions `ns`, which are consecutive from the first. -/
structure Consec (ws : Nat → List (String × String × Nat)) (ts : Nat → List (String × Nat)) (ns : List String) : Prop where
  ws : ∀ j, ∀ e ∈ ws j, (e.2.1, e.2.2) ∈ ns.zipIdx.map fun (t, i) => (t, j + 8 * i)
  ts : ∀ j, ∀ e ∈ ts j, e ∈ ns.zipIdx.map fun (t, i) => (t, j + 8 * i)

theorem consec_sign (f : Impl.SlhDsa.X86_64.Sha2.Fns) : Consec (sha2Wots f) (sha2Targets f) (sha2Names f) :=
  ⟨fun _ _ h => by obtain rfl := List.mem_singleton.mp h; exact .tail _ (.head _), fun _ _ h => by
    simp only [sha2Targets, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [sha2Names, List.zipIdx]⟩

theorem consec_verify (f : Impl.SlhDsa.X86_64.Sha2.Fns) (g : Impl.SlhDsa.X86_64.Sha2.VFns) :
    Consec (sha2Chains g) (sha2TargetsV f g) (sha2NamesV f g) :=
  ⟨fun _ _ h => by obtain rfl := List.mem_singleton.mp h; exact .tail _ (.tail _ (.head _)), fun _ _ h => by
    simp only [sha2TargetsV, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [sha2NamesV, List.zipIdx]⟩

theorem consec_keyGen (f : Impl.SlhDsa.X86_64.Sha2.Fns) : Consec (sha2Wots f) (sha2TargetsKG f) (sha2NamesKG f) :=
  ⟨fun _ _ h => by obtain rfl := List.mem_singleton.mp h; exact .tail _ (.head _), fun _ _ h => by
    simp only [sha2TargetsKG, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [sha2NamesKG, List.zipIdx]⟩

/-- The slots of SHA2's implementation are where `forwardS` and `forwardAt`
put them, after the functions `xs`. -/
theorem sha2_slots (ns : List String) (m : Nat) (xs : List String) {t : String} {j : Nat}
    (hm : (t, j) ∈ ns.zipIdx.map fun (t, i) => (t, 8 * (m + xs.length + 1) + 8 * i)) : (j, t) ∈ slotOffs m (xs ++ ns) := by
  rw [List.mem_map] at hm
  obtain ⟨⟨t', i⟩, hi, he⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [slotOffs, List.mem_map]
  refine ⟨(t', xs.length + i), ?_, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?] at hi ⊢
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
  · simp only [Prod.mk.injEq, and_true]; omega

/-- `slotSha2` makes the calls of SHA2's implementation calls through its slots. -/
theorem slotSha2_slotted {ws : Nat → List (String × String × Nat)} {ts : Nat → List (String × Nat)} {ns : List String}
    (h : Consec ws ts ns) (sfx : String) (m : Nat) (xs : List String) (c : Prog isa) :
    Slotted (slotOffs m (xs ++ ns)) 0 c (slotSha2 ws ts sfx (8 * (m + xs.length + 1)) c) :=
  slotCW_slotted (fun _ _ _ e => sha2_slots ns m xs (h.ws _ _ e)) (fun _ _ e => sha2_slots ns m xs (h.ts _ _ e)) c 0

/-! ## What the shared code is verified as calling by name -/

theorem sign2At (V : Sha2Impl) (set : String) {N : Nat} (h1 : 120 ≤ N) (h2 : N < 2 ^ 62) :
    Verified X86_64.target (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s set))
      (signContract sha2_128s X86_64.abi N) :=
  SignTop.sign2_verified V.T rfl (V.W _) (SignTop.forsFn2 V.T rfl) V.hso V.C.okS V.C.mxcsr
    (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream rfl (by show V.C.callee.so + 48 ≤ 1024; have := V.hso; omega)
    rfl rfl (fun _ => rfl) (by have := V.T.stack_le; omega)
    (by show V.T.stack + 24 + 80 ≤ N; have := V.T.stack_le; omega) h2

theorem verify2At (V : Sha2Impl) (set : String) {st : Nat} (h1 : 40 ≤ st) (h2 : st < 2 ^ 62) :
    Verified X86_64.target
      (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s set) (V.vfns sha2_128s set).toVFns)
      (verifyContract sha2_128s X86_64.abi (st + 80)) :=
  VerifyTop.verify2_verified (st := st) V.T rfl V.hso V.C.okS V.C.mxcsr (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream
    rfl (by show V.C.callee.so + 48 ≤ 1024; have := V.hso; omega) rfl rfl (fun _ => rfl) VerifyTop.init_nm
    (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).updMx (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).finMx
    (V.vfns_ok set h1 h2)
    (by have := V.T.stack_le; omega) h2

theorem keyGen2_side (V : Sha2Impl) :
    calleeSide (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s "128s")) V.level.level 48 = true := by
  have := V.t4side
  have := V.wside
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have hf : Fill V.level.level Sha2Impl.room KeyGenSha2.stub128s
      (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s "128s")) := by fill_calls
  exact calleeSide_of_fill hf (by cases V.level <;> decide)
    (show stubCallee KeyGenSha2.stub128s VecLevel.sse.level Sha2Impl.room 48 = true by lit_decide)

theorem sign2_side' (V : Sha2Impl) :
    calleeSide (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s")) V.level.level 120 = true := by
  have := V.t4side
  have := V.wside
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have := SignTop.upd_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.fin_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.init_side V.level.level
  have hf : Fill V.level.level Sha2Impl.room SignTop.stubS2_128s
      (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s")) := by fill_calls
  exact calleeSide_of_fill hf (by cases V.level <;> decide)
    (show stubCallee SignTop.stubS2_128s VecLevel.sse.level Sha2Impl.room 120 = true by lit_decide)

theorem verify2_side (V : Sha2Impl) :
    calleeSide (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s "128s")
      (V.vfns sha2_128s "128s").toVFns) V.level.level 120 = true := by
  have := V.t4side
  have := V.t1side
  have := V.chside
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have := SignTop.upd_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.fin_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.init_side V.level.level
  have hf : Fill V.level.level Sha2Impl.room SignTop.stubV2_128s
      (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s "128s")
        (V.vfns sha2_128s "128s").toVFns) := by fill_calls
  exact calleeSide_of_fill hf (by cases V.level <;> decide)
    (show stubCallee SignTop.stubV2_128s VecLevel.sse.level Sha2Impl.room 120 = true by lit_decide)

/-! ## Key generation -/

theorem keyGenSha2_scrubbed.body (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.keyGenSha2.body V.level sha2_128s (V.fns sha2_128s "128s") "128s" V.sfx)
      (keyGenSha2_128sApi.contract (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) 192) 0 :=
  verifiedScrubbedSlottedR (sig := keyGenSig sha2_128s) (stack := 48) (bytes := 136) (j := 14) V.level
    (KeyGenSha2.keyGen_verified V.T (f := V.fns sha2_128s "128s") rfl (V.W _) V.hso V.C.okS V.C.mxcsr (by have := V.T.stack_le; omega) (by decide))
    (slotSha2_slotted (consec_keyGen _) _ 14 [] _) (KeyGen.spSafe_of_nosp (KeyGenSha2.keyGen_nosp V "128s")) (keyGen2_side V)
    (by show 4 ≤ 6; decide) rfl (by show 8 * (14 + 3) ≤ 136 ∧ 136 < 4096 ∧ 136 % 8 = 0; decide) (by decide)
    (fun vs m₁ m₂ hl _ h => by
      match_len vs, hl with
      | [_, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m' sk sha2_128s.skLen, Spec.Sha3.bytesAt m' pk sha2_128s.pkLen) =
          keyGenInternal sha2_128s (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 1) (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * sha2_128s.n)) sha2_128s.n 2)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1]
        exact h)
    (fun vs m m₁ m₂ r hl _ hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen, Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h)
    (KeyGenSha2.keyGen_verified V.T (f := V.fns sha2_128s "128s") rfl (V.W _) V.hso V.C.okS V.C.mxcsr (stack := 192) (by have := V.T.stack_le; omega)
      (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match_len vs, hl with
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
      (Impl.SlhDsa.X86_64.Shared.keyGenSha2 V.level sha2_128s (V.fns sha2_128s "128s") "128s" V.sfx)
      (keyGenSha2_128sApi.contract (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) (192 + 16)) 0 := by
  have hb : VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.keyGenSha2.body V.level sha2_128s (V.fns sha2_128s "128s") "128s" V.sfx)
      (keyGenContract sha2_128s (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) 192) 0 :=
    keyGenSha2_scrubbed.body V
  have hs := (KeyGenSha2.keyGen_verified V.T (f := V.fns sha2_128s "128s") rfl (V.W _) V.hso V.C.okS V.C.mxcsr (stack := 208)
    (by have := V.T.stack_le; omega) (by decide)).2.2
  show VerifiedScrubbed target _
    (keyGenContract sha2_128s (X86_64.abi.withFns (sha2NamesKG (V.fns sha2_128s "128s"))) (192 + 16)) 0
  unfold keyGenContract at hb hs ⊢
  unfold Impl.SlhDsa.X86_64.Shared.keyGenSha2.body at hb
  unfold Impl.SlhDsa.X86_64.Shared.keyGenSha2
  exact framedSlottedR (stack := 48) (bytes := 136) hb (slotSha2_slotted (consec_keyGen _) _ 14 [] _)
    ((slotSha2_slotted (consec_keyGen _) _ 14 [] _).all (fun _ => rfl) (KeyGen.spSafe_of_nosp (KeyGenSha2.keyGen_nosp V "128s")))
    (keyGen2_side V) (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain (fun vs m m₁ m₂ r hl _ hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk sha2_128s.skLen, Spec.Sha3.bytesAt m₂ pk sha2_128s.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h)))
    hs (by show 4 ≤ 6; decide) (by decide)

theorem keyGenSha2_spSafe (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Shared.keyGenSha2 V.level sha2_128s (V.fns sha2_128s "128s") "128s" V.sfx).all
      (fun i => !isa.writesSp i) = true := by
  unfold Impl.SlhDsa.X86_64.Shared.keyGenSha2
  exact VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe (forwardAt_spSafe ((slotSha2_slotted (consec_keyGen _) _ 14 [] _).all (fun _ => rfl)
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
      match_len vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl hb _ h => by
      match_len vs, hl with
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
      match_len vs, hl with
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
      match_len vs, hl with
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
      (Impl.SlhDsa.X86_64.Shared.signSha2 V.level sha2_128s (V.fns sha2_128s "128s") "128s" V.sfx)
      (signSha2_128sApi.contract (X86_64.abi.withFns (sha2Names (V.fns sha2_128s "128s"))) 224) 32 :=
  goVerifiedScrubbedSlottedG (sig := signSig sha2_128s) (stack := 144) (bytes := 56) V.level
    (signFwd2_verified V) (slotSha2_slotted (consec_sign _) _ 2 [] _) (signFwd2_spSafe V)
    (frameCall_side (sign2_side' V) (List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [Impl.ForwardCall.X86_64.copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) (by decide))
    (by show 6 ≤ 8; decide) (by show 8 * (2 + 5) ≤ 56 ∧ 56 < 4096 ∧ 56 % 8 = 0; decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match_len vs, hl with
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
      match_len vs, hl with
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
    (sign2At V "128s" (N := 224) (by decide) (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match_len vs, hl with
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
    (Impl.SlhDsa.X86_64.Shared.signSha2 V.level sha2_128s (V.fns sha2_128s "128s") "128s" V.sfx).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotSha2_slotted (consec_sign _) _ 2 [] _).all (fun _ => rfl) (signFwd2_spSafe V)))

/-! ## Deterministic signing -/

abbrev detCode2 (V : Sha2Impl) : Prog isa :=
  Impl.SlhDsa.X86_64.Fn.signDetBody sha2_128s (signBodyNameSha2 "128s")
    (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s"))

theorem detCode2_spSafe (V : Sha2Impl) : (detCode2 V).all (fun i => !isa.writesSp i) = true := by
  have h := SignTop.sign2_spSafe V "128s"
  simp only [detCode2, Impl.SlhDsa.X86_64.Fn.signDetBody, Impl.SlhDsa.X86_64.Fn.signDetArgs, Code.all, h]
  rfl

theorem det2_sat : ∃ s, (signDeterministicContract sha2_128s X86_64.abi 224).pre s := by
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
  have e9 : (BitVec.ofNat 64 (2 ^ 64 - 32) - BitVec.ofNat 64 224).toNat = 2 ^ 64 - 32 - 224 := rfl
  sig_and_intros
  all_goals try rw [ea]
  all_goals first
    | omega
    | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | rfl

theorem signDeterministicSha2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.signDeterministicSha2 V.level sha2_128s (V.fns sha2_128s "128s") "128s" V.sfx)
      (signDeterministicSha2_128sApi.contract
        (X86_64.abi.withFns (signBodySlottedSha2 "128s" :: sha2Names (V.fns sha2_128s "128s"))) 224) 32 :=
  goVerifiedScrubbedSlottedG (sig := signDeterministicSig sha2_128s) (stack := 144) (bytes := 56) V.level
    (SignDet.signDet_verified (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) (sign2At V "128s" (by decide) (by decide))
      (SpSafe.of_all (SignTop.sign2_spSafe V "128s")) (SignDet.depth_of_side (sign2_side' V)))
    (slotSha2_slotted (consec_sign _) _ 1 [signBodySlottedSha2 "128s"] _) (detCode2_spSafe V)
    (frameCall_side (sign2_side' V) (by
      simp [Impl.SlhDsa.X86_64.Fn.signDetArgs, Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) (by decide))
    (by show 6 ≤ 7; decide) (by show 8 * (1 + 6) ≤ 56 ∧ 56 < 4096 ∧ 56 % 8 = 0; decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match_len vs, hl with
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
      match_len vs, hl with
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
      match_len vs, hl with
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
    (Impl.SlhDsa.X86_64.Shared.signDeterministicSha2 V.level sha2_128s (V.fns sha2_128s "128s") "128s"
      V.sfx).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotSha2_slotted (consec_sign _) _ 1 [signBodySlottedSha2 "128s"] _).all (fun _ => rfl)
    (detCode2_spSafe V)))

/-! ## Verification -/

theorem verifySha2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Shared.verifySha2 V.level sha2_128s (V.fns sha2_128s "128s") (V.vfns sha2_128s "128s") "128s" V.sfx)
      (verifySha2_128sApi.contract (X86_64.abi.withFns (sha2NamesV (V.fns sha2_128s "128s") (V.vfns sha2_128s "128s"))) 208) 32 :=
  goVerifiedScrubbedSlottedG (sig := verifySig sha2_128s) (stack := 120) (bytes := 64) V.level
    (verify2At V "128s" (st := 40) (by decide) (by decide)) (slotSha2_slotted (consec_verify _ _) _ 2 [] _)
    (VerifyTop.verify2_spSafe V "128s") (verify2_side V)
    (by show 6 ≤ 8; decide) (by show 8 * (2 + 6) ≤ 64 ∧ 64 < 4096 ∧ 64 % 8 = 0; decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match_len vs, hl with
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
      match_len vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (verify2At V "128s" (st := 128) (by decide) (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match_len vs, hl with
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
    (Impl.SlhDsa.X86_64.Shared.verifySha2 V.level sha2_128s (V.fns sha2_128s "128s") (V.vfns sha2_128s "128s") "128s" V.sfx).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotSha2_slotted (consec_verify _ _) _ 2 [] _).all (fun _ => rfl) (VerifyTop.verify2_spSafe V "128s")))

end VG.Proof.SlhDsa.X86_64.Shared
