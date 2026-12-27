module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.PkTr
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.Inst
import VerifiedGarbage.Proof.Framework.PublicOut
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Deterministic
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha3.PPC64LE.Stream.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.CallLr
import VerifiedGarbage.Proof.MlDsa.MessageLocal
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# ML-DSA on PPC64LE, without secret residue

Key generation, `pk_tr`, the preparation of keys, signing and verification
(of a message representative or of a message, with an encoded key or a matrix key),
followed by `Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which
clears the volatile registers and the stack their frames used. The
postconditions of key generation, `pk_tr`, the preparations and signing read
the memory on return only within their outputs, and those of verification
not at all; the proofs are as x86-64's (`Proof/MlDsa/X86_64/Scrub.lean`), for
this target's scrub.

Signing and verifying a message call the signing or verification of a
message representative: here as the internal `vg_mldsa*_sign_core`, … (an
`_core` suffix to each name), whose code is that of the exported functions
without the clearing (`Message.signMessage_verified`, generic in the name).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm KeyKind)

theorem agreeBuf {m₁ m₂ : Mem} {q : Addr} {N : Nat} (hN : N < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i) := fun i hi =>
  (h _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hN, hi]))).symm

theorem key_lt {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) :
    Proof.MlDsa.Prepare.keyB p k < 2 ^ 64 := by
  rcases hp with rfl | rfl | rfl <;> cases k <;> decide

/-- A prepared key, in memories that agree on its bytes. -/
theorem prepared_agree {p : Params} {k : KeyKind} {key : List Byte} {m₁ m₂ : Mem} {q : Addr}
    (hN : Proof.MlDsa.Prepare.keyB p k < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, Proof.MlDsa.Prepare.keyB p k⟩ a 1 → m₁ a = m₂ a)
    (hp : Proof.MlDsa.Prepare.Prepared p k key m₁ q) : Proof.MlDsa.Prepare.Prepared p k key m₂ q :=
  hp.congr (agreeBuf hN h)

theorem pubOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (Proof.MlDsa.Prepare.publicContract p PPC64LE.abi stack) ((preparePublicKeyMatrixSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt hp .verifying) hb.2.1 h

theorem secOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (Proof.MlDsa.Prepare.secretContract p PPC64LE.abi stack) ((prepareSecretKeyMatrixSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt hp .signing) hb.2.1 h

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

theorem preparedSignOut : PostOut (Spec.MlDsa.matrixSignContract p PPC64LE.abi stack) ((Spec.MlDsa.matrixSignSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [Spec.MlDsa.matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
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
    PostOut (matrixSignMessageContract p PPC64LE.abi stack) ((matrixSignMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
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

theorem preparedVerifyOut : PostOut (Spec.MlDsa.matrixVerifyContract p PPC64LE.abi stack) ((Spec.MlDsa.matrixVerifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p PPC64LE.abi stack) ((verifyMessageCachedSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (matrixVerifyMessageContract p PPC64LE.abi stack) ((matrixVerifyMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

/-! ## Signing a message, a call of the shared code -/

/-- `msSat` meets `signMessageContract`'s precondition with 288 bytes of stack. -/
theorem msSat_pre288 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (Message.msgSK p .encoded abi 288).pre (Message.msSat p) := by
  simp only [Message.msgSK]
  rcases hp3 with rfl | rfl | rfl
  all_goals sig_sat_check [signMessageContract, signMessageSig, PPC64LE.abi, PPC64LE.argRegs, Message.msSat]

/-- `pmsSat` meets `matrixSignMessageContract`'s precondition with 288 bytes of stack, and with
the 56 more of a frame record. -/
theorem pmsSat_pre288 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {stack : Nat}
    (hst : stack = 288 ∨ stack = 288 + 56 := by decide) :
    (Message.msgSK p .matrix abi stack).pre (Message.pmsSat p) := by
  simp only [Message.msgSK]
  rcases hp3 with rfl | rfl | rfl <;> rcases hst with rfl | rfl
  all_goals
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, PPC64LE.abi, PPC64LE.argRegs, Message.pmsSat]
    sig_and_intros
    all_goals first
      | exact secretMem_holds (by decide)
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

open VG.Proof.MlDsa.MessageLocal (post_entry post_out len_le leak_local bytesAt_in) in
/-- The code of signing a message, verified with 240 bytes of stack, called
in a frame that keeps the link register (`callLr`), as the hedged and the
deterministic functions call it: verified with 288. -/
theorem msgCall_verified {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {q : KeyForm}
    {c : Prog isa} (hv : Verified target c (Message.msgSK p q abi 240)) (hd : sdepth c ≤ 240) (name : String) :
    Verified target (Impl.CallLr.PPC64LE.callLr name c) (Message.msgSK p q abi 288) := by
  have hl : p.skLen ≤ matrixKeyBytes p p.skLen := len_le_size p p.skLen .matrix
  cases q
  · simp only [Message.msgSK] at hv ⊢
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
      (by have := msSat_pre288 hp; simp only [Message.msgSK] at this
          exact ⟨_, this⟩)
      (fun vs m₁ m₂ hl' hb => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          exact leak_local p (bytesAt_in (Nat.le_refl _) hb.1) (bytesAt_in (len_le ml) hb.2.1)
            (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1))
  · simp only [Message.msgSK] at hv ⊢
    exact Verified.callLr (stack := 240) hv (Nat.le_of_ble_eq_true rfl) rfl hd (by decide)
      (fun vs m₁ m₂ hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact SecretHolds.congr (p := p) (k := .matrix) (m := m₁) (m' := m₂) (key := sk)
            (bytesAt_of (Nat.le_refl _) hb.1) h)
      (fun vs m₁ m₂ m' r hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact post_entry p (bytesAt_in hl hb.1) (bytesAt_in (len_le ml) hb.2.1)
            (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1)
            (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h)
      (fun vs m m₁ m₂ r hl' hb h => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact post_out p (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h)
      (by have := pmsSat_pre288 (stack := 288) hp; simp only [Message.msgSK] at this
          exact ⟨_, this⟩)
      (fun vs m₁ m₂ hl' hb => by
        match vs, hl' with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          exact matrixLeak_congr (p := p) (len := p.skLen) (bytesAt_of (Nat.le_refl _) hb.1)
            (leak_local p (bytesAt_in hl hb.1) (bytesAt_in (len_le ml) hb.2.1)
              (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1)))

/-- Signing with a matrix key, called in a frame that keeps the link register (`callLr`). -/
theorem signCall_verified {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {c : Prog isa}
    (hv : Verified target c (matrixSignContract p abi 192)) (hd : sdepth c ≤ 192) (name : String) :
    Verified target (Impl.CallLr.PPC64LE.callLr name c) (matrixSignContract p abi 240) := by
  have hl : p.skLen ≤ matrixKeyBytes p p.skLen := len_le_size p p.skLen .matrix
  exact Verified.callLr (stack := 192) hv (Nat.le_of_ble_eq_true rfl) rfl hd (by decide)
    (fun vs m₁ m₂ hl' hb h => by
      match vs, hl' with
      | [sk, mu, rnd, sig, sc], _ =>
        simp only [matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        exact SecretHolds.congr (p := p) (k := .matrix) (m := m₁) (m' := m₂) (key := sk)
          (bytesAt_of (Nat.le_refl _) hb.1) h)
    (fun vs m₁ m₂ m' r hl' hb h => by
      match vs, hl' with
      | [sk, mu, rnd, sig, sc], _ =>
        simp only [matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        show Outcome (fun b => signMu p b (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64)
          (Spec.Sha3.bytesAt m₂ rnd 32)) r (Spec.Sha3.bytesAt m' sig p.sigLen)
        rw [bytesAt_of hl hb.1, bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h)
    (fun vs m m₁ m₂ r hl' hb h => by
      match vs, hl' with
      | [sk, mu, rnd, sig, sc], _ =>
        simp only [matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
        rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
        exact h)
    (Sign.matrix_sat hp)
    (fun vs m₁ m₂ hl' hb => by
      match vs, hl' with
      | [sk, mu, rnd, sig, sc], _ =>
        simp only [matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        refine matrixLeak_congr (p := p) (len := p.skLen) (bytesAt_of (Nat.le_refl _) hb.1) ?_
        show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) =
          signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [bytesAt_of hl hb.1, bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1])

/-- Preparing a private key, called in a frame that keeps the link register (`callLr`). -/
theorem prepareCall_verified {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {c : Prog isa}
    (hv : Verified target c (Proof.MlDsa.Prepare.secretContract p abi 96)) (hd : sdepth c ≤ 96) (name : String) :
    Verified target (Impl.CallLr.PPC64LE.callLr name c) (Proof.MlDsa.Prepare.secretContract p abi 144) :=
  Verified.callLr (stack := 96) hv (Nat.le_of_ble_eq_true rfl) rfl hd (by decide)
    (fun vs _ _ hl' _ _ => by
      match vs, hl' with
      | [_, _, _], _ => trivial)
    (fun vs m₁ m₂ m' r hl' hb h => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show Proof.MlDsa.Prepare.Prepared p .signing (Spec.Sha3.bytesAt m₂ sk p.skLen) m' prep
        rw [bytesAt_of (Nat.le_refl _) hb.1]
        exact h)
    (fun vs m m₁ m₂ r hl' hb h => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact prepared_agree (key_lt hp .signing) hb.2.1 h)
    (by
      rcases hp with rfl | rfl | rfl <;> ppc_frame_sat)
    (fun vs m₁ m₂ hl' hb => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (skDecode p (Spec.Sha3.bytesAt m₁ sk p.skLen)).1 =
          leakBytes (skDecode p (Spec.Sha3.bytesAt m₂ sk p.skLen)).1
        rw [bytesAt_of (Nat.le_refl _) hb.1])

/-- What the cleanups of the three parameter sets' functions need of their
code (`verifiedScrubbedAll`), in one check: the functions share code, which
the kernel then evaluates once. -/
theorem sides :
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen44) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa44) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa44 .verifying) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_prepare_signing_key_matrix_core" (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa44 .signing)) 96 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.sign44) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify44 Spec.MlDsa.mlDsa44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) Spec.MlDsa.mlDsa44 .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) ∧
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen65) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa65) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa65 .verifying) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_prepare_signing_key_matrix_core" (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa65 .signing)) 96 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.sign65) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify65 Spec.MlDsa.mlDsa65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) Spec.MlDsa.mlDsa65 .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) ∧
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen87) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa87) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa87 .verifying) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_prepare_signing_key_matrix_core" (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa87 .signing)) 96 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Sign.sign87) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify87 Spec.MlDsa.mlDsa87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) Spec.MlDsa.mlDsa87 .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) := by
  lit_decide

/-- `Spec.MlDsa.keyGen44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen44`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen44
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa44 PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen44Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen44
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen44_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.pkTr44Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr44`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr44
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa44 PPC64LE.abi (48 + 56)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr44Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr44_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic44
      (Proof.MlDsa.Prepare.publicContract mlDsa44 abi (96 + 56)) 0 :=
  framedScrubbedAll
    (api := { preparePublicKeyMatrix44Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa44 A st })
    { code := Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa44 .verifying
      verified := Proof.MlDsa.PPC64LE.Prepare.public_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inl rfl) }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact pubOut _ (.inl rfl))
    (by exact sides.1.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_prepare_verifying_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem preparePublic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic44
      (preparePublicKeyMatrixContract mlDsa44 abi (96 + 56)) 0 :=
  VerifiedScrubbed.post_mono preparePublic44V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa44_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret44
      (Proof.MlDsa.Prepare.secretContract mlDsa44 abi (144 + 56)) 0 :=
  framedScrubbedAll
    (api := { prepareSecretKeyMatrix44Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa44 A st })
    { code := Impl.CallLr.PPC64LE.callLr "vg_mldsa44_prepare_signing_key_matrix_core"
        (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa44 .signing)
      verified := prepareCall_verified (.inl rfl)
        (Proof.MlDsa.PPC64LE.Prepare.secret_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inl rfl)) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact secOut _ (.inl rfl))
    (by exact sides.1.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_prepare_signing_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem prepareSecret44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret44
      (prepareSecretKeyMatrixContract mlDsa44 abi (144 + 56)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret44V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret44_public :
    (prepareSecretKeyMatrixOut mlDsa44).Of abi Impl.MlDsa.PPC64LE.Fn.prepareSecret44
      (prepareSecretKeyMatrixContract mlDsa44 abi (144 + 56)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret44V.verified

/-- `Spec.MlDsa.sign44Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.sign44`)
meets its contract in constant time and returns without secret residue. -/
theorem sign44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.sign44
      (Spec.MlDsa.signContract Spec.MlDsa.mlDsa44 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.sign44Api) {
      code := Impl.MlDsa.PPC64LE.Sign.sign44
      verified := Proof.MlDsa.PPC64LE.Sign.sign44_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixSign44Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.signPrepared44`) meets its
contract in constant time and returns without secret residue. -/
theorem signPrepared44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signPrepared44
      (Spec.MlDsa.matrixSignContract Spec.MlDsa.mlDsa44 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSign44Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix)
      verified := signCall_verified (.inl rfl) Proof.MlDsa.PPC64LE.Sign.signMatrix44_verified (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.1)
    (hsat := Sign.matrix_sat (.inl rfl))

/-- `Spec.MlDsa.signMessage44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.signMessage44`) meets its contract in constant time
and returns without secret residue. -/
theorem signMessage44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signMessage44
      (Proof.MlDsa.PPC64LE.Message.msgSK Spec.MlDsa.mlDsa44 .encoded PPC64LE.abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.signMessage44Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44)
      verified := msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide) Message.sign44Fn _
        (Message.signMessage_sat (.inl rfl))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_sign_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessage44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44
      (Message.msgSK mlDsa44 .matrix abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSignMessage44Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix)
      verified := msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide) Message.signPrepared44Fn _
        (Message.matrixSignMessage_sat (.inl rfl))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.1)
    (hsat := ⟨_, pmsSat_pre288 (.inl rfl)⟩)

/-- `Spec.MlDsa.verify44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify44`) meets its contract in constant time and
returns without secret residue. -/
theorem verify44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify44
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa44 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify44Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify44
      verified := Proof.MlDsa.PPC64LE.Verify.verify44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixVerify44Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared44`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared44
      (Spec.MlDsa.matrixVerifyContract Spec.MlDsa.mlDsa44 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerify44Api) {
      code := (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix)
      verified := Proof.MlDsa.PPC64LE.Verify.verifyMatrix44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.1)
    (hsat := Verify.matrix_sat (.inl rfl))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44"
"ML-DSA-44")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached44`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached44
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa44 .encoded PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify44 Spec.MlDsa.mlDsa44
      verified := Message.verifyMessageCached_verified (.inl rfl) (by decide) Message.verify44Fn _
        (Message.verifyMessageCached_sat (.inl rfl)) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Proof.MlDsa.PPC64LE.Message.verifyMessageCached_sat56 (.inl rfl))

/-- `vg_mldsa44_verify_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage44`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage44
      (Message.msgVK mlDsa44 .matrix abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerifyMessage44Api) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) Spec.MlDsa.mlDsa44 .matrix
      verified := Message.verifyMessageCached_verified (.inl rfl) (by decide) Message.verifyPrepared44Fn _
        (Message.matrixVerifyMessage_sat (.inl rfl)) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.2.2)
    (hsat := Proof.MlDsa.PPC64LE.Message.matrixVerifyMessage_sat56 (.inl rfl))


/-- `Spec.MlDsa.keyGen65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen65`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen65
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa65 PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen65Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen65
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen65_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.pkTr65Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr65`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr65
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa65 PPC64LE.abi (48 + 56)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr65Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr65_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic65
      (Proof.MlDsa.Prepare.publicContract mlDsa65 abi (96 + 56)) 0 :=
  framedScrubbedAll
    (api := { preparePublicKeyMatrix65Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa65 A st })
    { code := Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa65 .verifying
      verified := Proof.MlDsa.PPC64LE.Prepare.public_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inl rfl)) }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact pubOut _ (.inr (.inl rfl)))
    (by exact sides.2.1.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_prepare_verifying_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem preparePublic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic65
      (preparePublicKeyMatrixContract mlDsa65 abi (96 + 56)) 0 :=
  VerifiedScrubbed.post_mono preparePublic65V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa65_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret65
      (Proof.MlDsa.Prepare.secretContract mlDsa65 abi (144 + 56)) 0 :=
  framedScrubbedAll
    (api := { prepareSecretKeyMatrix65Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa65 A st })
    { code := Impl.CallLr.PPC64LE.callLr "vg_mldsa65_prepare_signing_key_matrix_core"
        (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa65 .signing)
      verified := prepareCall_verified (.inr (.inl rfl))
        (Proof.MlDsa.PPC64LE.Prepare.secret_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inl rfl))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact secOut _ (.inr (.inl rfl)))
    (by exact sides.2.1.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_prepare_signing_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem prepareSecret65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret65
      (prepareSecretKeyMatrixContract mlDsa65 abi (144 + 56)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret65V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret65_public :
    (prepareSecretKeyMatrixOut mlDsa65).Of abi Impl.MlDsa.PPC64LE.Fn.prepareSecret65
      (prepareSecretKeyMatrixContract mlDsa65 abi (144 + 56)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret65V.verified

/-- `Spec.MlDsa.sign65Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.sign65`)
meets its contract in constant time and returns without secret residue. -/
theorem sign65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.sign65
      (Spec.MlDsa.signContract Spec.MlDsa.mlDsa65 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.sign65Api) {
      code := Impl.MlDsa.PPC64LE.Sign.sign65
      verified := Proof.MlDsa.PPC64LE.Sign.sign65_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixSign65Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.signPrepared65`) meets its
contract in constant time and returns without secret residue. -/
theorem signPrepared65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signPrepared65
      (Spec.MlDsa.matrixSignContract Spec.MlDsa.mlDsa65 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSign65Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix)
      verified := signCall_verified (.inr (.inl rfl)) Proof.MlDsa.PPC64LE.Sign.signMatrix65_verified (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.1)
    (hsat := Sign.matrix_sat (.inr (.inl rfl)))

/-- `Spec.MlDsa.signMessage65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.signMessage65`) meets its contract in constant time
and returns without secret residue. -/
theorem signMessage65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signMessage65
      (Proof.MlDsa.PPC64LE.Message.msgSK Spec.MlDsa.mlDsa65 .encoded PPC64LE.abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.signMessage65Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65)
      verified := msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.sign65Fn _
        (Message.signMessage_sat (.inr (.inl rfl)))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_sign_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessage65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65
      (Message.msgSK mlDsa65 .matrix abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSignMessage65Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix)
      verified := msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.signPrepared65Fn _
        (Message.matrixSignMessage_sat (.inr (.inl rfl)))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.1)
    (hsat := ⟨_, pmsSat_pre288 (.inr (.inl rfl))⟩)

/-- `Spec.MlDsa.verify65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify65`) meets its contract in constant time and
returns without secret residue. -/
theorem verify65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify65
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa65 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify65Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify65
      verified := Proof.MlDsa.PPC64LE.Verify.verify65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixVerify65Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared65`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared65
      (Spec.MlDsa.matrixVerifyContract Spec.MlDsa.mlDsa65 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerify65Api) {
      code := (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix)
      verified := Proof.MlDsa.PPC64LE.Verify.verifyMatrix65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.1)
    (hsat := Verify.matrix_sat (.inr (.inl rfl)))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65"
"ML-DSA-65")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached65`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached65
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa65 .encoded PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify65 Spec.MlDsa.mlDsa65
      verified := Message.verifyMessageCached_verified (.inr (.inl rfl)) (by decide) Message.verify65Fn _
        (Message.verifyMessageCached_sat (.inr (.inl rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Proof.MlDsa.PPC64LE.Message.verifyMessageCached_sat56 (.inr (.inl rfl)))

/-- `vg_mldsa65_verify_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage65`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage65
      (Message.msgVK mlDsa65 .matrix abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerifyMessage65Api) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) Spec.MlDsa.mlDsa65 .matrix
      verified := Message.verifyMessageCached_verified (.inr (.inl rfl)) (by decide) Message.verifyPrepared65Fn _
        (Message.matrixVerifyMessage_sat (.inr (.inl rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.2.2)
    (hsat := Proof.MlDsa.PPC64LE.Message.matrixVerifyMessage_sat56 (.inr (.inl rfl)))


/-- `Spec.MlDsa.keyGen87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen87`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen87
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa87 PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen87Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen87
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen87_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.pkTr87Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr87`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr87
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa87 PPC64LE.abi (48 + 56)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr87Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa87
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr87_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic87
      (Proof.MlDsa.Prepare.publicContract mlDsa87 abi (96 + 56)) 0 :=
  framedScrubbedAll
    (api := { preparePublicKeyMatrix87Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa87 A st })
    { code := Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa87 .verifying
      verified := Proof.MlDsa.PPC64LE.Prepare.public_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inr rfl)) }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact pubOut _ (.inr (.inr rfl)))
    (by exact sides.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_prepare_verifying_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem preparePublic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic87
      (preparePublicKeyMatrixContract mlDsa87 abi (96 + 56)) 0 :=
  VerifiedScrubbed.post_mono preparePublic87V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa87_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret87
      (Proof.MlDsa.Prepare.secretContract mlDsa87 abi (144 + 56)) 0 :=
  framedScrubbedAll
    (api := { prepareSecretKeyMatrix87Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa87 A st })
    { code := Impl.CallLr.PPC64LE.callLr "vg_mldsa87_prepare_signing_key_matrix_core"
        (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa87 .signing)
      verified := prepareCall_verified (.inr (.inr rfl))
        (Proof.MlDsa.PPC64LE.Prepare.secret_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inr rfl))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact secOut _ (.inr (.inr rfl)))
    (by exact sides.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_prepare_signing_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem prepareSecret87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret87
      (prepareSecretKeyMatrixContract mlDsa87 abi (144 + 56)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret87V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret87_public :
    (prepareSecretKeyMatrixOut mlDsa87).Of abi Impl.MlDsa.PPC64LE.Fn.prepareSecret87
      (prepareSecretKeyMatrixContract mlDsa87 abi (144 + 56)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret87V.verified

/-- `Spec.MlDsa.sign87Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.sign87`)
meets its contract in constant time and returns without secret residue. -/
theorem sign87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.sign87
      (Spec.MlDsa.signContract Spec.MlDsa.mlDsa87 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.sign87Api) {
      code := Impl.MlDsa.PPC64LE.Sign.sign87
      verified := Proof.MlDsa.PPC64LE.Sign.sign87_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixSign87Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.signPrepared87`) meets its
contract in constant time and returns without secret residue. -/
theorem signPrepared87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signPrepared87
      (Spec.MlDsa.matrixSignContract Spec.MlDsa.mlDsa87 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSign87Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix)
      verified := signCall_verified (.inr (.inr rfl)) Proof.MlDsa.PPC64LE.Sign.signMatrix87_verified (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.1)
    (hsat := Sign.matrix_sat (.inr (.inr rfl)))

/-- `Spec.MlDsa.signMessage87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.signMessage87`) meets its contract in constant time
and returns without secret residue. -/
theorem signMessage87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.signMessage87
      (Proof.MlDsa.PPC64LE.Message.msgSK Spec.MlDsa.mlDsa87 .encoded PPC64LE.abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.signMessage87Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87)
      verified := msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.sign87Fn _
        (Message.signMessage_sat (.inr (.inr rfl)))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_sign_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessage87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87
      (Message.msgSK mlDsa87 .matrix abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSignMessage87Api) {
      code := Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix)
      verified := msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.signPrepared87Fn _
        (Message.matrixSignMessage_sat (.inr (.inr rfl)))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.1)
    (hsat := ⟨_, pmsSat_pre288 (.inr (.inr rfl))⟩)

/-- `Spec.MlDsa.verify87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify87`) meets its contract in constant time and
returns without secret residue. -/
theorem verify87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify87
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa87 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify87Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify87
      verified := Proof.MlDsa.PPC64LE.Verify.verify87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixVerify87Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared87`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared87
      (Spec.MlDsa.matrixVerifyContract Spec.MlDsa.mlDsa87 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerify87Api) {
      code := (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix)
      verified := Proof.MlDsa.PPC64LE.Verify.verifyMatrix87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Verify.matrix_sat (.inr (.inr rfl)))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87"
"ML-DSA-87")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached87`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached87
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa87 .encoded PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify87 Spec.MlDsa.mlDsa87
      verified := Message.verifyMessageCached_verified (.inr (.inr rfl)) (by decide) Message.verify87Fn _
        (Message.verifyMessageCached_sat (.inr (.inr rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Proof.MlDsa.PPC64LE.Message.verifyMessageCached_sat56 (.inr (.inr rfl)))

/-- `vg_mldsa87_verify_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage87`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage87
      (Message.msgVK mlDsa87 .matrix abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerifyMessage87Api) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) Spec.MlDsa.mlDsa87 .matrix
      verified := Message.verifyMessageCached_verified (.inr (.inr rfl)) (by decide) Message.verifyPrepared87Fn _
        (Message.matrixVerifyMessage_sat (.inr (.inr rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (hsat := Proof.MlDsa.PPC64LE.Message.matrixVerifyMessage_sat56 (.inr (.inr rfl)))


/-! ## Deterministic signing

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic_matrix`: the code of
`vg_mldsa*_sign_message` (or `_prepared_matrix`) with `setup` before its core, which
passes the address of the table of 32 zero bytes (`Det.zeroRnd`) as `rnd`
(`Proof/MlDsa/PPC64LE/Deterministic.lean`). -/

open VG.Proof.MlDsa.Det (zeroRnd bytesAt_zero)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPost (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

/-- The deterministic contract of a message, with the key in the form `q`. -/
def detK (p : Params) : KeyForm → Contract isa
  | .encoded => signMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288
  | .matrix => matrixSignMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288

/-- The postcondition and leak of the hedged contract, with 32 zero bytes as
`rnd`, are the deterministic one's. -/
theorem detVerified {p : Params} {q : KeyForm} {c : Prog isa}
    (hv : Verified target c (Message.msgSK p q abi 288))
    (hsat : ∃ s, (detK p q).pre s) :
    Verified target (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) c)
      (detK p q) := by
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
  cases q <;> simp only [Message.msgSK, detK] at hv hsat ⊢
  · exact Proof.MlDsa.PPC64LE.Det.verified (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) hv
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
  · exact Proof.MlDsa.PPC64LE.Det.verified (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
      (W := matrixMessageScratchWords p) hv
      (fun vs z m hl _ h => by
        match vs, hl with
        | [_, _, _, _, _, _, _], _ => exact h)
      (fun vs z m m' r hl hz h => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ => exact hpost [sk, msg, ml, ctx, cl, sg, sc] z m m' r rfl hz h)
      (fun vs z m hl hz => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          refine congrArg (matrixKeyLeak p.skLen m sk ++ ·) ?_
          show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
            signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          rw [bytesAt_zero hz]) hsat

/-- The deterministic contract can be met. -/
theorem detSat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (signMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288).pre s := by
  have hs := msSat_pre288 hp
  simp only [Message.msgSK] at hs
  refine Proof.MlDsa.PPC64LE.Det.sat_of_hed (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) hs
    (by show (0xA000 : BitVec 64).toNat % 64 = 0; decide) ?_ (fun _ _ _ => trivial)
  intro R hR
  simp only [Message.msSat, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hp with rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-- The deterministic contract of matrix keys can be met. -/
theorem detPreparedSat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {stack : Nat}
    (hst : stack = 288 ∨ stack = 288 + 56 := by decide) :
    ∃ s, (matrixSignMessageDeterministicContract p (abi.withConsts [zeroRnd]) stack).pre s := by
  have hs := pmsSat_pre288 hp hst
  simp only [Message.msgSK] at hs
  refine Proof.MlDsa.PPC64LE.Det.sat_of_hed (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
    (W := matrixMessageScratchWords p) hs (by show (0xA000 : BitVec 64).toNat % 64 = 0; decide) ?_
    (fun m' hm' h => SecretHolds.congr (p := p) (k := .matrix) (bytesAt_of (Nat.le_refl _)
      fun a ha => (hm' _ (List.mem_cons_self ..) a (by exact ha)).symm) h)
  intro R hR
  simp only [Message.pmsSat, List.mem_cons, List.not_mem_nil, or_false] at hR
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
    PostOut (matrixSignMessageDeterministicContract p (PPC64LE.abi.withConsts [zeroRnd]) stack)
      ((matrixSignMessageDeterministicSig p).retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [matrixSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat)
        (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

end

/-- The scrub checks of the deterministic functions' code. -/
theorem detSides :
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true := by
  lit_decide

/-- `vg_mldsa44_sign_message_deterministic` as emitted meets its contract in
constant time and returns without secret residue. -/
theorem signMessageDeterministic44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.signMessage44
      (signMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.signMessageDeterministic44Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44))
      verified := detVerified (q := .encoded) (msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide) Message.sign44Fn _
        (Message.signMessage_sat (.inl rfl))) (by lit_decide) _) (detSat (.inl rfl)) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOut mlDsa44 _)
    (by exact detSides.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_sign_message_prepared_deterministic_matrix` as emitted meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage44
      (matrixSignMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSignMessageDeterministic44Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix))
      verified := detVerified (q := .matrix) (msgCall_verified (.inl rfl) (Message.signMessage_verified (.inl rfl) (by decide)
        Message.signPrepared44Fn _ (Message.matrixSignMessage_sat (.inl rfl))) (by lit_decide) _) (detPreparedSat (.inl rfl)) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOut mlDsa44 _)
    (by exact detSides.2.1)
    (hsat := detPreparedSat (.inl rfl))

/-- `vg_mldsa65_sign_message_deterministic` as emitted meets its contract in
constant time and returns without secret residue. -/
theorem signMessageDeterministic65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.signMessage65
      (signMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.signMessageDeterministic65Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65))
      verified := detVerified (q := .encoded) (msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.sign65Fn _
        (Message.signMessage_sat (.inr (.inl rfl)))) (by lit_decide) _) (detSat (.inr (.inl rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOut mlDsa65 _)
    (by exact detSides.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_sign_message_prepared_deterministic_matrix` as emitted meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage65
      (matrixSignMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSignMessageDeterministic65Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix))
      verified := detVerified (q := .matrix) (msgCall_verified (.inr (.inl rfl)) (Message.signMessage_verified (.inr (.inl rfl)) (by decide)
        Message.signPrepared65Fn _ (Message.matrixSignMessage_sat (.inr (.inl rfl)))) (by lit_decide) _) (detPreparedSat (.inr (.inl rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOut mlDsa65 _)
    (by exact detSides.2.2.2.1)
    (hsat := detPreparedSat (.inr (.inl rfl)))

/-- `vg_mldsa87_sign_message_deterministic` as emitted meets its contract in
constant time and returns without secret residue. -/
theorem signMessageDeterministic87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.signMessage87
      (signMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.signMessageDeterministic87Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87))
      verified := detVerified (q := .encoded) (msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.sign87Fn _
        (Message.signMessage_sat (.inr (.inr rfl)))) (by lit_decide) _) (detSat (.inr (.inr rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOut mlDsa87 _)
    (by exact detSides.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_sign_message_prepared_deterministic_matrix` as emitted meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage87
      (matrixSignMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixSignMessageDeterministic87Api) {
      code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix))
      verified := detVerified (q := .matrix) (msgCall_verified (.inr (.inr rfl)) (Message.signMessage_verified (.inr (.inr rfl)) (by decide)
        Message.signPrepared87Fn _ (Message.matrixSignMessage_sat (.inr (.inr rfl)))) (by lit_decide) _) (detPreparedSat (.inr (.inr rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOut mlDsa87 _)
    (by exact detSides.2.2.2.2.2)
    (hsat := detPreparedSat (.inr (.inr rfl)))

end VG.Proof.MlDsa.PPC64LE.Scrub
