module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Proof.MlDsa.Sign.Kept
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.AbiGap
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-DSA on x86-64, without secret residue

The postconditions of `pk_tr` and of signing (of a
message representative or of a message, with a key or a matrix key) read
the memory on return only within their outputs, and those of verification
not at all (`X86_64.Scrub.PostOut`): each function returns with its whole
stack, 32 to 224 bytes, wiped (`Impl.Scrub.X86_64.scrubAll`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub VG.Spec.MlDsa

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

theorem pkTrOut : PostOut (pkTrContract p X86_64.abi stack) ((pkTrSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

theorem signOut : PostOut (signContract p X86_64.abi stack) ((signSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem signOutK (keep : List Byte → List Nat → List Nat) :
    PostOut (Proof.MlDsa.Sign.signContractK p keep X86_64.abi stack) ((signSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, ?_⟩
      · show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
        rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
        exact h1
      · show (Spec.Sha3.bytesAt m₂ sc (8 * scratchWords p)).map (·.toNat) = _
        rw [bytesAt_of (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2]
        exact h2

theorem matrixSignOut : PostOut (matrixSignContract p X86_64.abi stack) ((matrixSignSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem matrixSignOutK (keep : BitVec 64 → List Byte → List Nat → List Nat) :
    PostOut (Proof.MlDsa.Sign.matrixSignContractK p keep X86_64.abi stack) ((matrixSignSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, ?_⟩
      · show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
        rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
        exact h1
      · show (Spec.Sha3.bytesAt m₂ sc (8 * matrixScratchWords p)).map (·.toNat) = _
        rw [bytesAt_of (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2]
        exact h2

theorem signMessageOutGK (keep : Option (List Byte) → List Nat → List Nat) (l : List String) :
    PostOut (Proof.MlDsa.Sign.signMessageContractK p keep ((abiG 16).withFns l) stack) ((signMessageSig p).retBits 64) :=
  postOut_of_localC (scrubAbiCore_abiG_fnsL 16 l) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨h1, h2⟩ := h
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      have e2 : Spec.Zeroize.left m₂ sc (8 * messageScratchWords p) = Spec.Zeroize.left m₁ sc (8 * messageScratchWords p) :=
        congrArg (List.map (fun b : Byte => b.toNat)) (bytesAt_of (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2.2)
      refine ⟨?_, e2.trans h2⟩
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h1

theorem matrixSignMessageOutGK (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat) (l : List String) :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageContractK p keep ((abiG 16).withFns l) stack) ((matrixSignMessageSig p).retBits 64) :=
  postOut_of_localC (scrubAbiCore_abiG_fnsL 16 l) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨h1, h2⟩ := h
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      have e2 : Spec.Zeroize.left m₂ sc (8 * matrixMessageScratchWords p) = Spec.Zeroize.left m₁ sc (8 * matrixMessageScratchWords p) :=
        congrArg (List.map (fun b : Byte => b.toNat)) (bytesAt_of (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2.2)
      refine ⟨?_, e2.trans h2⟩
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h1

/-- `signMessageOut` in Go's frame record, under `(abiG 16).withFns`. -/
theorem signMessageOutG (l : List String) : PostOut (signMessageContract p ((abiG 16).withFns l) stack) ((signMessageSig p).retBits 64) :=
  postOut_of_localC (scrubAbiCore_abiG_fnsL 16 l) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

/-- `sign_message_prepared_matrix`'s postcondition in Go's frame record, under `(abiG 16).withFns`. -/
theorem matrixSignMessageOutG (l : List String) :
    PostOut (matrixSignMessageContract p ((abiG 16).withFns l) stack) ((matrixSignMessageSig p).retBits 64) :=
  postOut_of_localC (scrubAbiCore_abiG_fnsL 16 l) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int ((abiG 16).withFns l).ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

end VG.Proof.MlDsa.X86_64.Scrub
