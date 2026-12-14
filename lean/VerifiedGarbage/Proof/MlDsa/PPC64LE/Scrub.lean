module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.PkTr
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.Inst
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Deterministic
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha3.PPC64LE.Stream.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.CallLr
import VerifiedGarbage.Proof.MlDsa.MessageLocal
import VerifiedGarbage.Proof.Framework.Sig

/-!
# ML-DSA on PPC64LE, without secret residue

Key generation, `pk_tr`, the preparation of keys, signing and verification
(of a message representative or of a message, with a key or a prepared key),
followed by `Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which
clears the volatile registers and the stack their frames used. The
postconditions of key generation, `pk_tr`, the preparations and signing read
the memory on return only within their outputs, and those of verification
not at all; the proofs are x86-64's (`Proof/MlDsa/X86_64/Scrub.lean`,
`Proof/MlDsa/X86_64/PreparedKey/Scrub.lean`), for this target's scrub.

Signing and verifying a message call the signing or verification of a
message representative: here as the internal `vg_mldsa*_sign_core`, … (an
`_core` suffix to each name), whose code is that of the exported functions
without the clearing (`Message.signMessage_verified`, generic in the name).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Spec.MlDsa

theorem agreeBuf {m₁ m₂ : Mem} {q : Addr} {N : Nat} (hN : N < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i) := fun i hi =>
  (h _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hN, hi]))).symm

theorem bytesAt_congr {m₁ m₂ : Mem} {q : Addr} {n N : Nat} (hn : n ≤ N)
    (h : ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i)) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n :=
  List.map_congr_left fun i hi => h i (by have := List.mem_range.mp hi; omega_using [hn, this])

/-- A polynomial stored in the `1024` bytes at `q + d` of a buffer of `N`
bytes at `q`, in memories that agree on the buffer. -/
theorem polyStored_congr {m₁ m₂ : Mem} {q : Addr} {d N : Nat} {f : Poly} (hd : d + 4 * n ≤ N)
    (h : ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i))
    (hf : PolyStored m₁ (q + BitVec.ofNat 64 d) f) : PolyStored m₂ (q + BitVec.ofNat 64 d) f := by
  intro i hi
  rw [← hf i hi]
  congr 1
  apply Mem.readW_congr
  intro t ht
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact h _ (by simp only [n] at hi hd; omega_using [hd, hi, ht])

theorem pub_bytes : ∀ p, (p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) → preparedPublicKeyBytes p < 2 ^ 64 := by
  rintro p (rfl | rfl | rfl) <;> decide
theorem sec_bytes : ∀ p, (p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) → preparedSecretKeyBytes p < 2 ^ 64 := by
  rintro p (rfl | rfl | rfl) <;> decide

theorem pubOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (preparePublicKeyContract p PPC64LE.abi stack) ((preparePublicKeySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨pk, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨prep, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [preparePublicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    have hw := agreeBuf (pub_bytes p hp) hb.2.1
    obtain ⟨h₁, h₂⟩ := h
    change Spec.Sha3.bytesAt m₁ prep p.pkLen = Spec.Sha3.bytesAt m pk p.pkLen at h₁
    change PreparedPublicKey p m₁ prep at h₂
    change Spec.Sha3.bytesAt m₂ prep p.pkLen = Spec.Sha3.bytesAt m pk p.pkLen ∧ PreparedPublicKey p m₂ prep
    have e := bytesAt_congr (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hw
    refine ⟨?_, fun i hi => ?_⟩
    · exact e.trans h₁
    · rw [e]
      exact polyStored_congr (N := preparedPublicKeyBytes p)
        (by simp only [preparedPublicKeyBytes]; have := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ p.k by omega_using [hi])
            rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]) hw (h₂ i hi)

theorem secOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (prepareSecretKeyContract p PPC64LE.abi stack) ((prepareSecretKeySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨sk, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨prep, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [prepareSecretKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    have hw := agreeBuf (sec_bytes p hp) hb.2.1
    obtain ⟨h₁, h₂⟩ := h
    change Spec.Sha3.bytesAt m₁ prep p.skLen = Spec.Sha3.bytesAt m sk p.skLen at h₁
    change PreparedSecretKey p m₁ prep at h₂
    change Spec.Sha3.bytesAt m₂ prep p.skLen = Spec.Sha3.bytesAt m sk p.skLen ∧ PreparedSecretKey p m₂ prep
    have e := bytesAt_congr (n := p.skLen) (by simp [preparedSecretKeyBytes]) hw
    refine ⟨?_, fun i hi => ?_⟩
    · exact e.trans h₁
    · rw [e]
      exact polyStored_congr (N := preparedSecretKeyBytes p)
        (by simp only [preparedSecretKeyBytes]
            have := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ p.ℓ + 2 * p.k by omega_using [hi])
            rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]) hw (h₂ i hi)

section
/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

variable (p : Params) (stack : Nat)

theorem keyGenOut : PostOut (keyGenContract p PPC64LE.abi stack) ((keyGenSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p PPC64LE.abi stack) ((pkTrSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

theorem signOut : PostOut (signContract p PPC64LE.abi stack) ((signSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem preparedSignOut : PostOut (Spec.MlDsa.preparedSignContract p PPC64LE.abi stack) ((Spec.MlDsa.preparedSignSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [Spec.MlDsa.preparedSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem signMessageOut : PostOut (signMessageContract p PPC64LE.abi stack) ((signMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem preparedSignMessageOut :
    PostOut (preparedSignMessageContract p PPC64LE.abi stack) ((preparedSignMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem verifyOut : PostOut (verifyContract p PPC64LE.abi stack) ((verifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut : PostOut (Spec.MlDsa.preparedVerifyContract p PPC64LE.abi stack) ((Spec.MlDsa.preparedVerifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p PPC64LE.abi stack) ((verifyMessageCachedSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (preparedVerifyMessageContract p PPC64LE.abi stack) ((preparedVerifyMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

theorem secret_congr {p : Params} {m₁ m₂ : Mem} {q : Addr}
    (hw : ∀ i < preparedSecretKeyBytes p, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i))
    (h : PreparedSecretKey p m₁ q) : PreparedSecretKey p m₂ q := by
  have e := bytesAt_congr (n := p.skLen) (by simp [preparedSecretKeyBytes]) hw
  intro i hi
  rw [e]
  exact polyStored_congr (N := preparedSecretKeyBytes p)
    (by simp only [preparedSecretKeyBytes]
        have := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ p.ℓ + 2 * p.k by omega_using [hi])
        rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]) hw (h i hi)

/-! ## Signing a message, a call of the shared code -/

/-- `msSat` meets `signMessageContract`'s precondition with 288 bytes of stack. -/
theorem msSat_pre288 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (Message.msgSK p false abi 288).pre (Message.msSat p) := by
  simp only [Message.msgSK, Bool.false_eq_true, ↓reduceIte]
  rcases hp3 with rfl | rfl | rfl
  all_goals sig_sat_check [signMessageContract, signMessageSig, PPC64LE.abi, PPC64LE.argRegs, Message.msSat]

/-- `pmsSat` meets `preparedSignMessageContract`'s precondition with 288
bytes of stack, where `m` holds a prepared private key at `0x10000`. -/
theorem pmsSat_pre288 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hm : PreparedSecretKey p m 0x10000) : (Message.msgSK p true abi 288).pre (Message.pmsSat p m) := by
  simp only [Message.msgSK, ↓reduceIte]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [preparedSignMessageContract, preparedSignMessageSig, PPC64LE.abi, PPC64LE.argRegs, Message.pmsSat]
    sig_and_intros
    all_goals first
      | exact hm
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

open VG.Proof.MlDsa.MessageLocal (post_entry post_out len_le leak_local bytesAt_in) in
/-- The code of signing a message, verified with 240 bytes of stack, called
in a frame that keeps the link register (`callLr`), as the hedged and the
deterministic functions call it: verified with 288. -/
theorem msgCall_verified {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {pr : Bool}
    {c : Prog isa} (hv : Verified target c (Message.msgSK p pr abi 240)) (hd : sdepth c ≤ 240) (name : String) :
    Verified target (Impl.CallLr.PPC64LE.callLr name c) (Message.msgSK p pr abi 288) := by
  have hl : p.skLen ≤ preparedSecretKeyBytes p := by simp only [preparedSecretKeyBytes]; omega_using []
  cases pr
  · simp only [Message.msgSK, Bool.false_eq_true, ↓reduceIte] at hv ⊢
    exact Verified.callLr (stack := 240) hv (Nat.le_of_ble_eq_true rfl) rfl hd (by decide)
      (fun vs _ _ hl' _ _ => by
        match vs, hl' with
        | [_, _, _, _, _, _, _, _], _ => trivial)
      (fun vs m₁ m₂ m' r hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          exact post_entry p (bytesAt_in (Nat.le_refl _) hb.1) (bytesAt_in (len_le ml) hb.2.1)
            (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1)
            (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h)
      (fun vs m m₁ m₂ r hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          exact post_out p (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h)
      (by have := msSat_pre288 hp; simp only [Message.msgSK, Bool.false_eq_true, ↓reduceIte] at this
          exact ⟨_, this⟩)
      (fun vs m₁ m₂ hl' hb => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          exact leak_local p (bytesAt_in (Nat.le_refl _) hb.1) (bytesAt_in (len_le ml) hb.2.1)
            (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1))
  · simp only [Message.msgSK, ↓reduceIte] at hv ⊢
    exact Verified.callLr (stack := 240) hv (Nat.le_of_ble_eq_true rfl) rfl hd (by decide)
      (fun vs m₁ m₂ hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact secret_congr (agreeBuf (sec_bytes p hp) hb.1) h)
      (fun vs m₁ m₂ m' r hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact post_entry p (bytesAt_in hl hb.1) (bytesAt_in (len_le ml) hb.2.1)
            (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1)
            (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h)
      (fun vs m m₁ m₂ r hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact post_out p (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h)
      (by obtain ⟨m, hm⟩ := PreparedKey.secret_mem hp
          have := pmsSat_pre288 hp hm; simp only [Message.msgSK, ↓reduceIte] at this
          exact ⟨_, this⟩)
      (fun vs m₁ m₂ hl' hb => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact leak_local p (bytesAt_in hl hb.1) (bytesAt_in (len_le ml) hb.2.1)
            (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1))

/-- What the cleanups of the three parameter sets' functions need of their
code (`verifiedScrubbedAll`), in one check: the functions share code, which
the kernel then evaluates once. -/
theorem sides :
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen44) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa44) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.preparePublic Spec.MlDsa.mlDsa44) 144 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepareSecret Spec.MlDsa.mlDsa44) 144 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.sign44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.signPrepared44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44)) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa44" ++ "_core") Impl.MlDsa.PPC64LE.Sign.signPrepared44 Spec.MlDsa.mlDsa44)) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verifyPrepared44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify44 Spec.MlDsa.mlDsa44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa44" ++ "_core") Impl.MlDsa.PPC64LE.Verify.verifyPrepared44 Spec.MlDsa.mlDsa44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) ∧
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen65) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa65) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.preparePublic Spec.MlDsa.mlDsa65) 144 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepareSecret Spec.MlDsa.mlDsa65) 144 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.sign65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.signPrepared65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65)) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa65" ++ "_core") Impl.MlDsa.PPC64LE.Sign.signPrepared65 Spec.MlDsa.mlDsa65)) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verifyPrepared65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify65 Spec.MlDsa.mlDsa65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa65" ++ "_core") Impl.MlDsa.PPC64LE.Verify.verifyPrepared65 Spec.MlDsa.mlDsa65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) ∧
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen87) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa87) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.preparePublic Spec.MlDsa.mlDsa87) 144 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepareSecret Spec.MlDsa.mlDsa87) 144 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.sign87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.signPrepared87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87)) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa87" ++ "_core") Impl.MlDsa.PPC64LE.Sign.signPrepared87 Spec.MlDsa.mlDsa87)) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verifyPrepared87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify87 Spec.MlDsa.mlDsa87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa87" ++ "_core") Impl.MlDsa.PPC64LE.Verify.verifyPrepared87 Spec.MlDsa.mlDsa87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) := by
  lit_decide

/-- `Spec.MlDsa.keyGen44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen44`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen44
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa44 PPC64LE.abi 96) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.keyGen44Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen44
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen44_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.1)

/-- `Spec.MlDsa.pkTr44Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr44`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr44
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa44 PPC64LE.abi 48) 0 :=
  verifiedScrubbedAll (api := Spec.MlDsa.pkTr44Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr44_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.1)

/-- `(Spec.MlDsa.preparePublicKeyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.preparePublic44`) meets its
contract in constant time and returns without secret residue. -/
theorem preparePublic44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparePublic44
      (Spec.MlDsa.preparePublicKeyContract Spec.MlDsa.mlDsa44 PPC64LE.abi 240) 0 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparePublicKeyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.PreparedKey.preparePublic Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.PPC64LE.PreparedKey.preparePublic_verified (.inl rfl) }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (by exact pubOut _ (.inl rfl))
    (by exact sides.1.2.2.1)

/-- `(Spec.MlDsa.prepareSecretKeyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.prepareSecret44`) meets its
contract in constant time and returns without secret residue. -/
theorem prepareSecret44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.prepareSecret44
      (Spec.MlDsa.prepareSecretKeyContract Spec.MlDsa.mlDsa44 PPC64LE.abi 240) 0 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.prepareSecretKeyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.PreparedKey.prepareSecret Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.PPC64LE.PreparedKey.prepareSecret_verified (.inl rfl) }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (by exact secOut _ (.inl rfl))
    (by exact sides.1.2.2.2.1)

/-- `Spec.MlDsa.sign44Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.sign44`)
meets its contract in constant time and returns without secret residue. -/
theorem sign44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.sign44
      (Spec.MlDsa.signContract Spec.MlDsa.mlDsa44 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.sign44Api) {
      code := Impl.MlDsa.PPC64LE.Sign.sign44
      verified := Proof.MlDsa.PPC64LE.Sign.sign44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.1)

/-- `(Spec.MlDsa.preparedSignApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.signPrepared44`) meets its
contract in constant time and returns without secret residue. -/
theorem signPrepared44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signPrepared44
      (Proof.MlDsa.preparedSignContract Spec.MlDsa.mlDsa44 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedSignApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.Sign.signPrepared44
      verified := Proof.MlDsa.PPC64LE.Sign.signPrepared44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.1)

/-- `Spec.MlDsa.signMessage44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.signMessage44`) meets its contract in constant time
and returns without secret residue. -/
theorem signMessage44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signMessage44
      (Proof.MlDsa.PPC64LE.Message.msgSK Spec.MlDsa.mlDsa44 false PPC64LE.abi 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessage44Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44)
      verified := msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide) Message.sign44Fn _
        (Message.signMessage_sat (.inl rfl))) (by lit_decide) _ }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.1)

/-- `vg_mldsa44_sign_message_prepared` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessage44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44
      (Message.msgSK mlDsa44 true abi 288) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedSignMessageApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa44" ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.signPrepared44 Spec.MlDsa.mlDsa44)
      verified := msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide) Message.signPrepared44Fn _
        (Message.preparedSignMessage_sat (.inl rfl))) (by lit_decide) _ }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.1)

/-- `Spec.MlDsa.verify44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify44`) meets its contract in constant time and
returns without secret residue. -/
theorem verify44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify44
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa44 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.verify44Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify44
      verified := Proof.MlDsa.PPC64LE.Verify.verify44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.1)

/-- `(Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared44`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared44
      (Proof.MlDsa.preparedVerifyContract Spec.MlDsa.mlDsa44 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.Verify.verifyPrepared44
      verified := Proof.MlDsa.PPC64LE.Verify.verifyPrepared44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.1)

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44"
"ML-DSA-44")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached44`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached44
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa44 false PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify44 Spec.MlDsa.mlDsa44
      verified := Message.verifyMessageCached_verified (.inl rfl) (by decide) Message.verify44Fn _
        (Message.verifyMessageCached_sat (.inl rfl)) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.2.1)

/-- `vg_mldsa44_verify_message_prepared` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage44`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage44
      (Message.msgVK mlDsa44 true abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa44" ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verifyPrepared44 Spec.MlDsa.mlDsa44
      verified := Message.verifyMessageCached_verified (.inl rfl) (by decide) Message.verifyPrepared44Fn _
        (Message.preparedVerifyMessage_sat (.inl rfl)) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.2.2)


/-- `Spec.MlDsa.keyGen65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen65`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen65
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa65 PPC64LE.abi 96) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.keyGen65Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen65
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen65_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.1)

/-- `Spec.MlDsa.pkTr65Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr65`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr65
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa65 PPC64LE.abi 48) 0 :=
  verifiedScrubbedAll (api := Spec.MlDsa.pkTr65Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr65_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.1)

/-- `(Spec.MlDsa.preparePublicKeyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.preparePublic65`) meets its
contract in constant time and returns without secret residue. -/
theorem preparePublic65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparePublic65
      (Spec.MlDsa.preparePublicKeyContract Spec.MlDsa.mlDsa65 PPC64LE.abi 240) 0 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparePublicKeyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.PreparedKey.preparePublic Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.PPC64LE.PreparedKey.preparePublic_verified (.inr (.inl rfl)) }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (by exact pubOut _ (.inr (.inl rfl)))
    (by exact sides.2.1.2.2.1)

/-- `(Spec.MlDsa.prepareSecretKeyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.prepareSecret65`) meets its
contract in constant time and returns without secret residue. -/
theorem prepareSecret65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.prepareSecret65
      (Spec.MlDsa.prepareSecretKeyContract Spec.MlDsa.mlDsa65 PPC64LE.abi 240) 0 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.prepareSecretKeyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.PreparedKey.prepareSecret Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.PPC64LE.PreparedKey.prepareSecret_verified (.inr (.inl rfl)) }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (by exact secOut _ (.inr (.inl rfl)))
    (by exact sides.2.1.2.2.2.1)

/-- `Spec.MlDsa.sign65Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.sign65`)
meets its contract in constant time and returns without secret residue. -/
theorem sign65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.sign65
      (Spec.MlDsa.signContract Spec.MlDsa.mlDsa65 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.sign65Api) {
      code := Impl.MlDsa.PPC64LE.Sign.sign65
      verified := Proof.MlDsa.PPC64LE.Sign.sign65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.1)

/-- `(Spec.MlDsa.preparedSignApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.signPrepared65`) meets its
contract in constant time and returns without secret residue. -/
theorem signPrepared65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signPrepared65
      (Proof.MlDsa.preparedSignContract Spec.MlDsa.mlDsa65 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedSignApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.Sign.signPrepared65
      verified := Proof.MlDsa.PPC64LE.Sign.signPrepared65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.1)

/-- `Spec.MlDsa.signMessage65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.signMessage65`) meets its contract in constant time
and returns without secret residue. -/
theorem signMessage65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signMessage65
      (Proof.MlDsa.PPC64LE.Message.msgSK Spec.MlDsa.mlDsa65 false PPC64LE.abi 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessage65Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65)
      verified := msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.sign65Fn _
        (Message.signMessage_sat (.inr (.inl rfl)))) (by lit_decide) _ }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.1)

/-- `vg_mldsa65_sign_message_prepared` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessage65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65
      (Message.msgSK mlDsa65 true abi 288) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedSignMessageApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa65" ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.signPrepared65 Spec.MlDsa.mlDsa65)
      verified := msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.signPrepared65Fn _
        (Message.preparedSignMessage_sat (.inr (.inl rfl)))) (by lit_decide) _ }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.1)

/-- `Spec.MlDsa.verify65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify65`) meets its contract in constant time and
returns without secret residue. -/
theorem verify65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify65
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa65 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.verify65Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify65
      verified := Proof.MlDsa.PPC64LE.Verify.verify65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.1)

/-- `(Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared65`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared65
      (Proof.MlDsa.preparedVerifyContract Spec.MlDsa.mlDsa65 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.Verify.verifyPrepared65
      verified := Proof.MlDsa.PPC64LE.Verify.verifyPrepared65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.1)

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65"
"ML-DSA-65")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached65`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached65
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa65 false PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify65 Spec.MlDsa.mlDsa65
      verified := Message.verifyMessageCached_verified (.inr (.inl rfl)) (by decide) Message.verify65Fn _
        (Message.verifyMessageCached_sat (.inr (.inl rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.2.1)

/-- `vg_mldsa65_verify_message_prepared` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage65`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage65
      (Message.msgVK mlDsa65 true abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa65" ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verifyPrepared65 Spec.MlDsa.mlDsa65
      verified := Message.verifyMessageCached_verified (.inr (.inl rfl)) (by decide) Message.verifyPrepared65Fn _
        (Message.preparedVerifyMessage_sat (.inr (.inl rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.2.2)


/-- `Spec.MlDsa.keyGen87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen87`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen87
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa87 PPC64LE.abi 96) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.keyGen87Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen87
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen87_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.1)

/-- `Spec.MlDsa.pkTr87Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr87`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr87
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa87 PPC64LE.abi 48) 0 :=
  verifiedScrubbedAll (api := Spec.MlDsa.pkTr87Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa87
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr87_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.1)

/-- `(Spec.MlDsa.preparePublicKeyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.preparePublic87`) meets its
contract in constant time and returns without secret residue. -/
theorem preparePublic87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparePublic87
      (Spec.MlDsa.preparePublicKeyContract Spec.MlDsa.mlDsa87 PPC64LE.abi 240) 0 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparePublicKeyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.PreparedKey.preparePublic Spec.MlDsa.mlDsa87
      verified := Proof.MlDsa.PPC64LE.PreparedKey.preparePublic_verified (.inr (.inr rfl)) }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (by exact pubOut _ (.inr (.inr rfl)))
    (by exact sides.2.2.2.2.1)

/-- `(Spec.MlDsa.prepareSecretKeyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.prepareSecret87`) meets its
contract in constant time and returns without secret residue. -/
theorem prepareSecret87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.prepareSecret87
      (Spec.MlDsa.prepareSecretKeyContract Spec.MlDsa.mlDsa87 PPC64LE.abi 240) 0 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.prepareSecretKeyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.PreparedKey.prepareSecret Spec.MlDsa.mlDsa87
      verified := Proof.MlDsa.PPC64LE.PreparedKey.prepareSecret_verified (.inr (.inr rfl)) }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (by exact secOut _ (.inr (.inr rfl)))
    (by exact sides.2.2.2.2.2.1)

/-- `Spec.MlDsa.sign87Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.sign87`)
meets its contract in constant time and returns without secret residue. -/
theorem sign87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.sign87
      (Spec.MlDsa.signContract Spec.MlDsa.mlDsa87 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.sign87Api) {
      code := Impl.MlDsa.PPC64LE.Sign.sign87
      verified := Proof.MlDsa.PPC64LE.Sign.sign87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.1)

/-- `(Spec.MlDsa.preparedSignApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.signPrepared87`) meets its
contract in constant time and returns without secret residue. -/
theorem signPrepared87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signPrepared87
      (Proof.MlDsa.preparedSignContract Spec.MlDsa.mlDsa87 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedSignApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.Sign.signPrepared87
      verified := Proof.MlDsa.PPC64LE.Sign.signPrepared87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.1)

/-- `Spec.MlDsa.signMessage87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.signMessage87`) meets its contract in constant time
and returns without secret residue. -/
theorem signMessage87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signMessage87
      (Proof.MlDsa.PPC64LE.Message.msgSK Spec.MlDsa.mlDsa87 false PPC64LE.abi 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessage87Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87)
      verified := msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.sign87Fn _
        (Message.signMessage_sat (.inr (.inr rfl)))) (by lit_decide) _ }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.1)

/-- `vg_mldsa87_sign_message_prepared` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessage87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87
      (Message.msgSK mlDsa87 true abi 288) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedSignMessageApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa87" ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.signPrepared87 Spec.MlDsa.mlDsa87)
      verified := msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.signPrepared87Fn _
        (Message.preparedSignMessage_sat (.inr (.inr rfl)))) (by lit_decide) _ }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.1)

/-- `Spec.MlDsa.verify87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify87`) meets its contract in constant time and
returns without secret residue. -/
theorem verify87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify87
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa87 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.verify87Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify87
      verified := Proof.MlDsa.PPC64LE.Verify.verify87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.1)

/-- `(Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared87`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared87
      (Proof.MlDsa.preparedVerifyContract Spec.MlDsa.mlDsa87 PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedVerifyApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.Verify.verifyPrepared87
      verified := Proof.MlDsa.PPC64LE.Verify.verifyPrepared87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.1)

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87"
"ML-DSA-87")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached87`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached87
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa87 false PPC64LE.abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify87 Spec.MlDsa.mlDsa87
      verified := Message.verifyMessageCached_verified (.inr (.inr rfl)) (by decide) Message.verify87Fn _
        (Message.verifyMessageCached_sat (.inr (.inr rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- `vg_mldsa87_verify_message_prepared` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage87`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage87
      (Message.msgVK mlDsa87 true abi 240) 32 :=
  verifiedScrubbedAll (api := (Spec.MlDsa.preparedVerifyMessageApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa87" ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verifyPrepared87 Spec.MlDsa.mlDsa87
      verified := Message.verifyMessageCached_verified (.inr (.inr rfl)) (by decide) Message.verifyPrepared87Fn _
        (Message.preparedVerifyMessage_sat (.inr (.inr rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.2.2)


/-! ## Deterministic signing

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic`: the code of
`vg_mldsa*_sign_message` (or `_prepared`) with `setup` before its core, which
passes the address of the table of 32 zero bytes (`Det.zeroRnd`) as `rnd`
(`Proof/MlDsa/PPC64LE/Deterministic.lean`). -/

open VG.Proof.MlDsa.Det (zeroRnd bytesAt_zero)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPost (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

/-- The postcondition and leak of the hedged contract, with 32 zero bytes as
`rnd`, are the deterministic one's. -/
theorem detVerified {p : Params} {pr : Bool} {c : Prog isa}
    (hv : Verified target c (Message.msgSK p pr abi 288))
    (hsat : ∃ s, (if pr then preparedSignMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288
      else signMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288).pre s) :
    Verified target (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) c)
      (if pr then preparedSignMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288
      else signMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288) := by
  have hpost : ∀ (vs : List (BitVec 64)) z m m' (r : BitVec 32), vs.length = 7 →
      (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      SignPost p (Spec.Sha3.bytesAt m (vs.getD 0 0) p.skLen)
        (Spec.Sha3.bytesAt m (vs.getD 1 0) ((ArgWord.int abi.ptrBits).ofRaw (vs.getD 2 0)).toNat)
        (Spec.Sha3.bytesAt m (vs.getD 3 0) ((ArgWord.int abi.ptrBits).ofRaw (vs.getD 4 0)).toNat)
        (Spec.Sha3.bytesAt m z 32) (Spec.Sha3.bytesAt m (vs.getD 5 0) p.sigLen)
        (Spec.Sha3.bytesAt m' (vs.getD 5 0) p.sigLen) r →
      SignPost p (Spec.Sha3.bytesAt m (vs.getD 0 0) p.skLen)
        (Spec.Sha3.bytesAt m (vs.getD 1 0) ((ArgWord.int abi.ptrBits).ofRaw (vs.getD 2 0)).toNat)
        (Spec.Sha3.bytesAt m (vs.getD 3 0) ((ArgWord.int abi.ptrBits).ofRaw (vs.getD 4 0)).toNat)
        deterministicRnd (Spec.Sha3.bytesAt m (vs.getD 5 0) p.sigLen)
        (Spec.Sha3.bytesAt m' (vs.getD 5 0) p.sigLen) r := fun vs z m m' r _ hz h => by
    rw [bytesAt_zero hz] at h
    exact h
  cases pr <;> simp only [Message.msgSK, Bool.false_eq_true, ↓reduceIte] at hv hsat ⊢
  · exact Proof.MlDsa.PPC64LE.Det.verified (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) hv
      (fun vs z m hl _ _ => by
        match vs, hl with
        | [_, _, _, _, _, _, _], _ => trivial)
      (fun vs z m m' r hl hz h => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ => exact hpost [sk, msg, ml, ctx, cl, sg, sc] z m m' r rfl hz h)
      (fun vs z m hl hz => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
            signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          rw [bytesAt_zero hz]) hsat
  · exact Proof.MlDsa.PPC64LE.Det.verified (k := preparedSecretKeyBytes p) (L := p.sigLen)
      (W := messageScratchWords p) hv
      (fun vs z m hl _ h => by
        match vs, hl with
        | [_, _, _, _, _, _, _], _ => exact h)
      (fun vs z m m' r hl hz h => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ => exact hpost [sk, msg, ml, ctx, cl, sg, sc] z m m' r rfl hz h)
      (fun vs z m hl hz => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
            signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          rw [bytesAt_zero hz]) hsat

/-- The deterministic contract can be met. -/
theorem detSat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (signMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288).pre s := by
  have hs := msSat_pre288 hp
  simp only [Message.msgSK, Bool.false_eq_true, ↓reduceIte] at hs
  refine Proof.MlDsa.PPC64LE.Det.sat_of_hed (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) hs
    (by show (0xA000 : BitVec 64).toNat % 64 = 0; decide) ?_ (fun _ _ _ => trivial)
  intro R hR
  simp only [Message.msSat, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hp with rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-- The prepared deterministic contract can be met. -/
theorem detPreparedSat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (preparedSignMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288).pre s := by
  obtain ⟨m, hm⟩ := PreparedKey.secret_mem hp
  have hs := pmsSat_pre288 hp hm
  simp only [Message.msgSK, ↓reduceIte] at hs
  refine Proof.MlDsa.PPC64LE.Det.sat_of_hed (k := preparedSecretKeyBytes p) (L := p.sigLen)
    (W := messageScratchWords p) hs (by show (0xA000 : BitVec 64).toNat % 64 = 0; decide) ?_
    (fun m' hm' h => secret_congr (agreeBuf (sec_bytes p hp)
      fun a ha => (hm' _ (List.mem_cons_self ..) a (by simpa [Elem.size, ArgWord.ofRaw] using ha)).symm) h)
  intro R hR
  rw [show (Message.pmsSat p m).gpr = (Message.pmsSat p fun _ => 0).gpr from rfl] at hR ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hp with rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

section
variable (p : Params) (stack : Nat)

theorem detSignMessageOut :
    PostOut (signMessageDeterministicContract p (PPC64LE.abi.withConsts [zeroRnd]) stack)
      ((signMessageDeterministicSig p).retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat)
        (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

theorem detPreparedSignMessageOut :
    PostOut (preparedSignMessageDeterministicContract p (PPC64LE.abi.withConsts [zeroRnd]) stack)
      ((preparedSignMessageDeterministicSig p).retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat)
        (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

end

/-- The scrub checks of the deterministic functions' code. -/
theorem detSides :
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44))) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa44" ++ "_core") Impl.MlDsa.PPC64LE.Sign.signPrepared44 Spec.MlDsa.mlDsa44))) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65))) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa65" ++ "_core") Impl.MlDsa.PPC64LE.Sign.signPrepared65 Spec.MlDsa.mlDsa65))) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87))) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa87" ++ "_core") Impl.MlDsa.PPC64LE.Sign.signPrepared87 Spec.MlDsa.mlDsa87))) 240 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true := by
  lit_decide

/-- `vg_mldsa44_sign_message_deterministic` as emitted meets its contract in
constant time and returns without secret residue. -/
theorem signMessageDeterministic44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.signMessage44
      (signMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessageDeterministic44Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44))
      verified := detVerified (pr := false) (msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide) Message.sign44Fn _
        (Message.signMessage_sat (.inl rfl))) (by lit_decide) _) (detSat (.inl rfl)) }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOut mlDsa44 _)
    (by exact detSides.1)

/-- `vg_mldsa44_sign_message_prepared_deterministic` as emitted meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage44
      (preparedSignMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.preparedSignMessageDeterministic44Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa44" ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.signPrepared44 Spec.MlDsa.mlDsa44))
      verified := detVerified (pr := true) (msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide)
        Message.signPrepared44Fn _ (Message.preparedSignMessage_sat (.inl rfl))) (by lit_decide) _) (detPreparedSat (.inl rfl)) }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOut mlDsa44 _)
    (by exact detSides.2.1)

/-- `vg_mldsa65_sign_message_deterministic` as emitted meets its contract in
constant time and returns without secret residue. -/
theorem signMessageDeterministic65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.signMessage65
      (signMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessageDeterministic65Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65))
      verified := detVerified (pr := false) (msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.sign65Fn _
        (Message.signMessage_sat (.inr (.inl rfl)))) (by lit_decide) _) (detSat (.inr (.inl rfl))) }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOut mlDsa65 _)
    (by exact detSides.2.2.1)

/-- `vg_mldsa65_sign_message_prepared_deterministic` as emitted meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage65
      (preparedSignMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.preparedSignMessageDeterministic65Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa65" ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.signPrepared65 Spec.MlDsa.mlDsa65))
      verified := detVerified (pr := true) (msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide)
        Message.signPrepared65Fn _ (Message.preparedSignMessage_sat (.inr (.inl rfl)))) (by lit_decide) _) (detPreparedSat (.inr (.inl rfl))) }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOut mlDsa65 _)
    (by exact detSides.2.2.2.1)

/-- `vg_mldsa87_sign_message_deterministic` as emitted meets its contract in
constant time and returns without secret residue. -/
theorem signMessageDeterministic87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.signMessage87
      (signMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessageDeterministic87Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87))
      verified := detVerified (pr := false) (msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.sign87Fn _
        (Message.signMessage_sat (.inr (.inr rfl)))) (by lit_decide) _) (detSat (.inr (.inr rfl))) }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOut mlDsa87 _)
    (by exact detSides.2.2.2.2.1)

/-- `vg_mldsa87_sign_message_prepared_deterministic` as emitted meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage87
      (preparedSignMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) 288) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.preparedSignMessageDeterministic87Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa87" ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.signPrepared87 Spec.MlDsa.mlDsa87))
      verified := detVerified (pr := true) (msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide)
        Message.signPrepared87Fn _ (Message.preparedSignMessage_sat (.inr (.inr rfl)))) (by lit_decide) _) (detPreparedSat (.inr (.inr rfl))) }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOut mlDsa87 _)
    (by exact detSides.2.2.2.2.2)

end VG.Proof.MlDsa.PPC64LE.Scrub
