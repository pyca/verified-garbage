module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.MlDsa.Sign.Kept
public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Proof.Framework.Scratch
import VerifiedGarbage.Proof.MlDsa.MessageLocal
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA signing, wiped: where the contracts read the memory

A signing function that calls signing's code, then zeroes the whole of `scratch` (`callWipe`), meets the contract
with `scratch` left zero (`signContractK` and the like, `keep` giving zeros), if signing's contract reads the memory
on entry only within the buffers, and on return only within them, the signature apart from `scratch` (`Reads`,
`Wipes`): what each target's `Verified.callWipe'` asks, for every target, whatever the width of its pointers.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Sign.Wiped

open VG VG.Spec.MlDsa
open VG.Proof.MlDsa.MessageLocal (bytesAt_in post_entry post_out)

/-- What a contract's precondition, postcondition and leak read of the memory: on entry, only the buffers; on
return, only the buffers. -/
structure Reads (pb : Nat) (sg : Sig) (pre : Curry (sg.words pb) (Mem → Prop)) (post : sg.Post pb)
    (leak : Option (Curry (sg.words pb) (Mem → List Nat))) : Prop where
  onPre : ∀ vs m₁ m₂, vs.length = (sg.words pb).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words pb) pre vs m₁ → Curry.apply (sg.words pb) pre vs m₂
  onPost : ∀ vs m₁ m₂ m' x, vs.length = (sg.words pb).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words pb) post vs m₁ m' x → Curry.apply (sg.words pb) post vs m₂ m' x
  onExit : ∀ vs m m₁ m₂ x, vs.length = (sg.words pb).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words pb) post vs m m₁ x → Curry.apply (sg.words pb) post vs m m₂ x
  onLeak : Sig.LeakLocal pb sg leak

/-- `post'` is `post` with the first `n` bytes of `scratch`, the writable array of `k` words at argument `i`, zero on
return, and `post` reads the memory on return only within the buffers apart from `scratch`. -/
structure Wipes (pb : Nat) (sg : Sig) (post post' : sg.Post pb) (i k n : Nat) : Prop where
  params : ∃ ps₁ ps₂ nm, sg.params = ps₁ ++ (nm, .array true .u64 k) :: ps₂ ∧
    i = (ps₁.flatMap fun p => p.2.words pb).length
  le : n ≤ k * Elem.u64.size
  out : ∀ vs (m m₁ m₂ : Mem) x, vs.length = (sg.words pb).length →
    (Sig.bufs sg.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
    (∀ b ∈ Sig.bufs sg.params vs, b.1.Disjoint ⟨vs.getD i 0, k * Elem.u64.size⟩ →
      ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words pb) post vs m m₁ x → Curry.apply (sg.words pb) post vs m m₂ x
  wiped : ∀ vs (m m' : Mem) x, vs.length = (sg.words pb).length →
    Curry.apply (sg.words pb) post vs m m' x →
    Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
      Curry.apply (sg.words pb) post' vs m m' x

/-- The memories agree on a function's buffers. -/
local macro "bufs_at " h:ident "[" s:ident "]" : tactic => `(tactic|
  simp only [$s:ident, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Elem.size, Nat.mul_one] at $h:ident)

/-- A length argument's value is at most its word's. -/
theorem len_le {pb : Nat} (x : BitVec 64) : ((ArgWord.int pb).ofRaw x).toNat ≤ x.toNat := by
  show (x.setWidth pb).toNat ≤ x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

/-- The last two of a list are related. -/
theorem pw_last2 {α : Type} {R : α → α → Prop} {l : List α} {a b : α} (h : List.Pairwise R (l ++ [a, b])) :
    R a b :=
  (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 b (List.mem_singleton_self b)

/-- The bytes of `scratch` zero: what `left` gives with `keep` giving zeros. -/
theorem left_zeros {m : Mem} {sc : Addr} {n : Nat}
    (hz : Spec.Zeroize.bytesAt m sc n = Spec.Zeroize.zeros n) : Spec.Zeroize.left m sc n = List.replicate n 0 := by
  rw [Spec.Zeroize.left, hz, Spec.Zeroize.zeros, List.map_replicate]
  rfl

/-- `scratch` as `left` reads it, read only within it. -/
theorem left_in {m₁ m₂ : Mem} {sc : Addr} {k : Nat}
    (h : ∀ a, Region.Contains ⟨sc, k * 8⟩ a 1 → m₁ a = m₂ a) :
    Spec.Zeroize.left m₁ sc (8 * k) = Spec.Zeroize.left m₂ sc (8 * k) := by
  unfold Spec.Zeroize.left
  exact congrArg (List.map fun b : Byte => b.toNat) (bytesAt_in (Nat.le_of_eq (Nat.mul_comm _ _)) h).symm

/-! ## Signing a message representative -/

/-- `signContract`'s postcondition, of the bytes it reads. -/
def SignMuPost (p : Params) (sk mu rnd sg : List Byte) (r : BitVec 32) : Prop :=
  Outcome (fun b => signMu p b sk mu rnd) r sg

/-- `signContract`'s postcondition. -/
def signPost (p : Params) (pb : Nat) : (signSig p).Post pb :=
  fun sk mu rnd sig _scratch m m' r =>
    Outcome (fun b => signMu p b (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
      (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m' sig p.sigLen)

/-- `signContract`'s leak. -/
def signLeakC (p : Params) (pb : Nat) : Curry ((signSig p).words pb) (Mem → List Nat) :=
  fun sk mu rnd _sig _scratch m =>
    signLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32)

/-- `signContractK` with `scratch` zeroed. -/
abbrev signZeros (p : Params) : List Byte → List Nat → List Nat := fun _ _ => List.replicate (8 * scratchWords p) 0

theorem sign_reads (p : Params) (pb : Nat) :
    Reads pb (signSig p) (Curry.const (fun _ => True) _) (signPost p pb) (some (signLeakC p pb)) where
  onPre := fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [signSig]
      have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64)
        (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
      rw [← bytesAt_in (Nat.le_refl _) hb.1, ← bytesAt_in (Nat.le_refl _) hb.2.1,
        ← bytesAt_in (Nat.le_refl _) hb.2.2.1] at h'
      exact h'
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [signSig]
      have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
        (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
      rw [← bytesAt_in (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'
  onLeak vs m₁ m₂ hlen hb := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [signSig]
      show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) =
        signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
      rw [bytesAt_in (Nat.le_refl _) hb.1, bytesAt_in (Nat.le_refl _) hb.2.1, bytesAt_in (Nat.le_refl _) hb.2.2.1]

theorem sign_readsK (p : Params) (pb : Nat) :
    Reads pb (signSig p) (Curry.const (fun _ => True) _) (signPostK p (signZeros p) pb) (some (signLeakC p pb)) where
  onPre := (sign_reads p pb).onPre
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ => exact ⟨(sign_reads p pb).onPost _ m₁ m₂ m' x rfl hb h.1, h.2⟩
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      refine ⟨(sign_reads p pb).onExit _ m m₁ m₂ x rfl hb h.1, ?_⟩
      bufs_at hb [signSig]
      exact (left_in hb.2.2.2.2).symm.trans h.2
  onLeak := (sign_reads p pb).onLeak

theorem sign_wipes (p : Params) (pb : Nat) :
    Wipes pb (signSig p) (signPost p pb) (signPostK p (signZeros p) pb) 4 (scratchWords p) (8 * scratchWords p) where
  params := ⟨(signSig p).params.dropLast, [], _, rfl, rfl⟩
  le := Nat.le_of_eq (Nat.mul_comm _ _)
  out vs m m₁ m₂ x hlen hpw hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [signSig]
      simp only [signSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
      have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
        (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
      rw [← bytesAt_in (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))] at h'
      exact h'
  wiped vs m m' x hlen h hz := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ => exact ⟨h, left_zeros hz⟩

/-! ## Signing a message representative with a private matrix key -/

/-- `matrixSignContract`'s precondition. -/
def matrixPre5 (p : Params) (pb : Nat) : Curry ((matrixSignSig p).words pb) (Mem → Prop) :=
  fun sk _mu _rnd _sig _scratch m => MatrixSecretKey p m sk

/-- `matrixSignContract`'s leak. -/
def matrixSignLeakC (p : Params) (pb : Nat) : Curry ((matrixSignSig p).words pb) (Mem → List Nat) :=
  fun sk mu rnd _sig _scratch m =>
    matrixKeyLeak p.skLen m sk ++
      signLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32)

/-- `matrixSignContractK` with `scratch` zeroed. -/
abbrev matrixSignZeros (p : Params) : BitVec 64 → List Byte → List Nat → List Nat :=
  fun _ _ _ => List.replicate (8 * matrixScratchWords p) 0

theorem matrixSign_reads (p : Params) (pb : Nat) :
    Reads pb (matrixSignSig p) (matrixPre5 p pb) (signPost p pb) (some (matrixSignLeakC p pb)) where
  onPre vs m₁ m₂ hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignSig]
      exact SecretHolds.congr (k := .matrix) (bytesAt_in (Nat.le_refl _) hb.1) h
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignSig]
      have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64)
        (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
      rw [← bytesAt_in (len_le_size p p.skLen .matrix) hb.1, ← bytesAt_in (Nat.le_refl _) hb.2.1,
        ← bytesAt_in (Nat.le_refl _) hb.2.2.1] at h'
      exact h'
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignSig]
      have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
        (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
      rw [← bytesAt_in (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'
  onLeak vs m₁ m₂ hlen hb := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignSig]
      refine matrixLeak_congr (p := p) (len := p.skLen) (bytesAt_in (Nat.le_refl _) hb.1) ?_
      show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) =
        signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
      rw [bytesAt_in (len_le_size p p.skLen .matrix) hb.1, bytesAt_in (Nat.le_refl _) hb.2.1,
        bytesAt_in (Nat.le_refl _) hb.2.2.1]

theorem matrixSign_readsK (p : Params) (pb : Nat) :
    Reads pb (matrixSignSig p) (matrixPre5 p pb) (matrixSignPostK p (matrixSignZeros p) pb)
      (some (matrixSignLeakC p pb)) where
  onPre := (matrixSign_reads p pb).onPre
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ => exact ⟨(matrixSign_reads p pb).onPost _ m₁ m₂ m' x rfl hb h.1, h.2⟩
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      refine ⟨(matrixSign_reads p pb).onExit _ m m₁ m₂ x rfl hb h.1, ?_⟩
      bufs_at hb [matrixSignSig]
      exact (left_in hb.2.2.2.2).symm.trans h.2
  onLeak := (matrixSign_reads p pb).onLeak

theorem matrixSign_wipes (p : Params) (pb : Nat) :
    Wipes pb (matrixSignSig p) (signPost p pb) (matrixSignPostK p (matrixSignZeros p) pb) 4 (matrixScratchWords p)
      (8 * matrixScratchWords p) where
  params := ⟨(matrixSignSig p).params.dropLast, [], _, rfl, rfl⟩
  le := Nat.le_of_eq (Nat.mul_comm _ _)
  out vs m m₁ m₂ x hlen hpw hb h := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignSig]
      simp only [matrixSignSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
      have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
        (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
      rw [← bytesAt_in (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))] at h'
      exact h'
  wiped vs m m' x hlen h hz := by
    match_len vs, hlen with
    | [sk, mu, rnd, sig, sc], _ => exact ⟨h, left_zeros hz⟩

/-! ## Signing a message -/

/-- `signMessageContract`'s postcondition. -/
def signMessagePost (p : Params) (pb : Nat) : (signMessageSig p).Post pb :=
  fun sk msg msgLen ctx ctxLen rnd sig _scratch m m' r =>
    match formatMessage (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m msg msgLen.toNat) with
    | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
    | some M' =>
      Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M' (Spec.Sha3.bytesAt m rnd 32)) r
        (Spec.Sha3.bytesAt m' sig p.sigLen)

/-- `signMessageContract`'s leak. -/
def signMessageLeakC (p : Params) (pb : Nat) : Curry ((signMessageSig p).words pb) (Mem → List Nat) :=
  fun sk msg msgLen ctx ctxLen rnd _sig _scratch m =>
    signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg msgLen.toNat)
      (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m rnd 32)

/-- `signMessageContractK` with `scratch` zeroed. -/
abbrev messageZeros (p : Params) : Option (List Byte) → List Nat → List Nat :=
  fun _ _ => List.replicate (8 * messageScratchWords p) 0

theorem signMessage_reads (p : Params) (pb : Nat) :
    Reads pb (signMessageSig p) (Curry.const (fun _ => True) _) (signMessagePost p pb)
      (some (signMessageLeakC p pb)) where
  onPre := fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [signMessageSig]
      exact post_entry p (bytesAt_in (Nat.le_refl _) hb.1) (bytesAt_in (len_le ml) hb.2.1)
        (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1)
        (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [signMessageSig]
      exact post_out p (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h
  onLeak vs m₁ m₂ hlen hb := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [signMessageSig]
      exact MessageLocal.leak_local p (bytesAt_in (Nat.le_refl _) hb.1) (bytesAt_in (len_le ml) hb.2.1)
        (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1)

theorem signMessage_readsK (p : Params) (pb : Nat) :
    Reads pb (signMessageSig p) (Curry.const (fun _ => True) _) (signMessagePostK p (messageZeros p) pb)
      (some (signMessageLeakC p pb)) where
  onPre := (signMessage_reads p pb).onPre
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      exact ⟨(signMessage_reads p pb).onPost _ m₁ m₂ m' x rfl hb h.1, h.2⟩
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      refine ⟨(signMessage_reads p pb).onExit _ m m₁ m₂ x rfl hb h.1, ?_⟩
      bufs_at hb [signMessageSig]
      exact (left_in hb.2.2.2.2.2).symm.trans h.2
  onLeak := (signMessage_reads p pb).onLeak

theorem signMessage_wipes (p : Params) (pb : Nat) :
    Wipes pb (signMessageSig p) (signMessagePost p pb) (signMessagePostK p (messageZeros p) pb) 7
      (messageScratchWords p) (8 * messageScratchWords p) where
  params := ⟨(signMessageSig p).params.dropLast, [], _, rfl, rfl⟩
  le := Nat.le_of_eq (Nat.mul_comm _ _)
  out vs m m₁ m₂ x hlen hpw hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [signMessageSig]
      simp only [signMessageSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
      exact post_out p (bytesAt_in (Nat.le_refl _) (hb.2.2.2.2.1 (pw_last2 (l := [_, _, _, _]) hpw rfl))) h
  wiped vs m m' x hlen h hz := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ => exact ⟨h, left_zeros hz⟩

/-! ## Signing a message with a private matrix key -/

/-- `matrixSignMessageContract`'s precondition. -/
def matrixPre8 (p : Params) (pb : Nat) : Curry ((matrixSignMessageSig p).words pb) (Mem → Prop) :=
  fun sk _msg _msgLen _ctx _ctxLen _rnd _sig _scratch m => MatrixSecretKey p m sk

/-- `matrixSignMessageContract`'s leak. -/
def matrixSignMessageLeakC (p : Params) (pb : Nat) : Curry ((matrixSignMessageSig p).words pb) (Mem → List Nat) :=
  fun sk msg msgLen ctx ctxLen rnd _sig _scratch m =>
    matrixKeyLeak p.skLen m sk ++ signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
      (Spec.Sha3.bytesAt m msg msgLen.toNat) (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m rnd 32)

/-- `matrixSignMessageContractK` with `scratch` zeroed. -/
abbrev matrixMessageZeros (p : Params) : BitVec 64 → Option (List Byte) → List Nat → List Nat :=
  fun _ _ _ => List.replicate (8 * matrixMessageScratchWords p) 0

theorem matrixSignMessage_reads (p : Params) (pb : Nat) :
    Reads pb (matrixSignMessageSig p) (matrixPre8 p pb) (signMessagePost p pb : (signMessageSig p).Post pb)
      (some (matrixSignMessageLeakC p pb)) where
  onPre vs m₁ m₂ hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignMessageSig]
      exact SecretHolds.congr (k := .matrix) (bytesAt_in (Nat.le_refl _) hb.1) h
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignMessageSig]
      exact post_entry p (bytesAt_in (len_le_size p p.skLen .matrix) hb.1) (bytesAt_in (len_le ml) hb.2.1)
        (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1)
        (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignMessageSig]
      exact post_out p (bytesAt_in (Nat.le_refl _) hb.2.2.2.2.1) h
  onLeak vs m₁ m₂ hlen hb := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignMessageSig]
      exact matrixLeak_congr (p := p) (len := p.skLen) (bytesAt_in (Nat.le_refl _) hb.1)
        (MessageLocal.leak_local p (bytesAt_in (len_le_size p p.skLen .matrix) hb.1)
          (bytesAt_in (len_le ml) hb.2.1) (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1))

theorem matrixSignMessage_readsK (p : Params) (pb : Nat) :
    Reads pb (matrixSignMessageSig p) (matrixPre8 p pb) (matrixSignMessagePostK p (matrixMessageZeros p) pb)
      (some (matrixSignMessageLeakC p pb)) where
  onPre := (matrixSignMessage_reads p pb).onPre
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      exact ⟨(matrixSignMessage_reads p pb).onPost _ m₁ m₂ m' x rfl hb h.1, h.2⟩
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      refine ⟨(matrixSignMessage_reads p pb).onExit _ m m₁ m₂ x rfl hb h.1, ?_⟩
      bufs_at hb [matrixSignMessageSig]
      exact (left_in hb.2.2.2.2.2).symm.trans h.2
  onLeak := (matrixSignMessage_reads p pb).onLeak

theorem matrixSignMessage_wipes (p : Params) (pb : Nat) :
    Wipes pb (matrixSignMessageSig p) (signMessagePost p pb : (signMessageSig p).Post pb)
      (matrixSignMessagePostK p (matrixMessageZeros p) pb) 7 (matrixMessageScratchWords p)
      (8 * matrixMessageScratchWords p) where
  params := ⟨(matrixSignMessageSig p).params.dropLast, [], _, rfl, rfl⟩
  le := Nat.le_of_eq (Nat.mul_comm _ _)
  out vs m m₁ m₂ x hlen hpw hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      bufs_at hb [matrixSignMessageSig]
      simp only [matrixSignMessageSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
      exact post_out p (bytesAt_in (Nat.le_refl _) (hb.2.2.2.2.1 (pw_last2 (l := [_, _, _, _]) hpw rfl))) h
  wiped vs m m' x hlen h hz := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ => exact ⟨h, left_zeros hz⟩

/-! ## Signing a message deterministically -/

/-- `signMessageDeterministicContract`'s postcondition. -/
def signMessageDetPost (p : Params) (pb : Nat) : (signMessageDeterministicSig p).Post pb :=
  fun sk msg msgLen ctx ctxLen sig _scratch m m' r =>
    match formatMessage (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m msg msgLen.toNat) with
    | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
    | some M' =>
      Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M' deterministicRnd) r
        (Spec.Sha3.bytesAt m' sig p.sigLen)

/-- `signMessageDeterministicContract`'s leak. -/
def signMessageDetLeakC (p : Params) (pb : Nat) : Curry ((signMessageDeterministicSig p).words pb) (Mem → List Nat) :=
  fun sk msg msgLen ctx ctxLen _sig _scratch m =>
    signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg msgLen.toNat)
      (Spec.Sha3.bytesAt m ctx ctxLen.toNat) deterministicRnd

/-- The deterministic postcondition, read from the memory on entry within the buffers. -/
theorem det_entry (p : Params) {sk msg ctx sig : BitVec 64} {ml cl : Nat} {m m₂ m' : Mem} {r : BitVec 32}
    (e1 : Spec.Sha3.bytesAt m₂ sk p.skLen = Spec.Sha3.bytesAt m sk p.skLen)
    (e2 : Spec.Sha3.bytesAt m₂ msg ml = Spec.Sha3.bytesAt m msg ml)
    (e3 : Spec.Sha3.bytesAt m₂ ctx cl = Spec.Sha3.bytesAt m ctx cl)
    (e5 : Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen)
    (h : match formatMessage (Spec.Sha3.bytesAt m ctx cl) (Spec.Sha3.bytesAt m msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
          deterministicRnd) r (Spec.Sha3.bytesAt m' sig p.sigLen)) :
    match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl) (Spec.Sha3.bytesAt m₂ msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m₂ sk p.skLen) M'
          deterministicRnd) r (Spec.Sha3.bytesAt m' sig p.sigLen) := by
  rw [e1, e2, e3, e5]
  exact h

/-- The deterministic postcondition, read from the memory on return within the signature. -/
theorem det_out (p : Params) {sk msg ctx sig : BitVec 64} {ml cl : Nat} {m m₁ m₂ : Mem} {r : BitVec 32}
    (e : Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m₁ sig p.sigLen)
    (h : match formatMessage (Spec.Sha3.bytesAt m ctx cl) (Spec.Sha3.bytesAt m msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
          deterministicRnd) r (Spec.Sha3.bytesAt m₁ sig p.sigLen)) :
    match formatMessage (Spec.Sha3.bytesAt m ctx cl) (Spec.Sha3.bytesAt m msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
          deterministicRnd) r (Spec.Sha3.bytesAt m₂ sig p.sigLen) := by
  rw [e]
  exact h

/-- The deterministic leak reads the memory only within the buffers. -/
theorem det_leak (p : Params) {sk msg ctx : BitVec 64} {ml cl : Nat} {m₁ m₂ : Mem}
    (e1 : Spec.Sha3.bytesAt m₂ sk p.skLen = Spec.Sha3.bytesAt m₁ sk p.skLen)
    (e2 : Spec.Sha3.bytesAt m₂ msg ml = Spec.Sha3.bytesAt m₁ msg ml)
    (e3 : Spec.Sha3.bytesAt m₂ ctx cl = Spec.Sha3.bytesAt m₁ ctx cl) :
    signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ml)
        (Spec.Sha3.bytesAt m₁ ctx cl) deterministicRnd =
      signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ml)
        (Spec.Sha3.bytesAt m₂ ctx cl) deterministicRnd := by
  rw [e1, e2, e3]

theorem signMessageDet_reads (p : Params) (pb : Nat) :
    Reads pb (signMessageDeterministicSig p) (Curry.const (fun _ => True) _) (signMessageDetPost p pb)
      (some (signMessageDetLeakC p pb)) where
  onPre := fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [signMessageDeterministicSig]
      exact det_entry p (bytesAt_in (Nat.le_refl _) hb.1) (bytesAt_in (len_le ml) hb.2.1)
        (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1) h
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [signMessageDeterministicSig]
      exact det_out p (bytesAt_in (Nat.le_refl _) hb.2.2.2.1) h
  onLeak vs m₁ m₂ hlen hb := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [signMessageDeterministicSig]
      exact det_leak p (bytesAt_in (Nat.le_refl _) hb.1) (bytesAt_in (len_le ml) hb.2.1)
        (bytesAt_in (len_le cl) hb.2.2.1)

theorem signMessageDet_readsK (p : Params) (pb : Nat) :
    Reads pb (signMessageDeterministicSig p) (Curry.const (fun _ => True) _)
      (signMessageDetPostK p (messageZeros p) pb) (some (signMessageDetLeakC p pb)) where
  onPre := (signMessageDet_reads p pb).onPre
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      exact ⟨(signMessageDet_reads p pb).onPost _ m₁ m₂ m' x rfl hb h.1, h.2⟩
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      refine ⟨(signMessageDet_reads p pb).onExit _ m m₁ m₂ x rfl hb h.1, ?_⟩
      bufs_at hb [signMessageDeterministicSig]
      exact (left_in hb.2.2.2.2).symm.trans h.2
  onLeak := (signMessageDet_reads p pb).onLeak

theorem signMessageDet_wipes (p : Params) (pb : Nat) :
    Wipes pb (signMessageDeterministicSig p) (signMessageDetPost p pb) (signMessageDetPostK p (messageZeros p) pb) 6
      (messageScratchWords p) (8 * messageScratchWords p) where
  params := ⟨(signMessageDeterministicSig p).params.dropLast, [], _, rfl, rfl⟩
  le := Nat.le_of_eq (Nat.mul_comm _ _)
  out vs m m₁ m₂ x hlen hpw hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [signMessageDeterministicSig]
      simp only [signMessageDeterministicSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
      exact det_out p (bytesAt_in (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))) h
  wiped vs m m' x hlen h hz := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ => exact ⟨h, left_zeros hz⟩

/-! ## Signing a message deterministically with a private matrix key -/

/-- `matrixSignMessageDeterministicContract`'s precondition. -/
def matrixPre7 (p : Params) (pb : Nat) : Curry ((matrixSignMessageDeterministicSig p).words pb) (Mem → Prop) :=
  fun sk _msg _msgLen _ctx _ctxLen _sig _scratch m => MatrixSecretKey p m sk

/-- `matrixSignMessageDeterministicContract`'s leak. -/
def matrixSignMessageDetLeakC (p : Params) (pb : Nat) :
    Curry ((matrixSignMessageDeterministicSig p).words pb) (Mem → List Nat) :=
  fun sk msg msgLen ctx ctxLen _sig _scratch m =>
    matrixKeyLeak p.skLen m sk ++ signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
      (Spec.Sha3.bytesAt m msg msgLen.toNat) (Spec.Sha3.bytesAt m ctx ctxLen.toNat) deterministicRnd

theorem matrixSignMessageDet_reads (p : Params) (pb : Nat) :
    Reads pb (matrixSignMessageDeterministicSig p) (matrixPre7 p pb)
      (signMessageDetPost p pb : (signMessageDeterministicSig p).Post pb) (some (matrixSignMessageDetLeakC p pb)) where
  onPre vs m₁ m₂ hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [matrixSignMessageDeterministicSig]
      exact SecretHolds.congr (k := .matrix) (bytesAt_in (Nat.le_refl _) hb.1) h
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [matrixSignMessageDeterministicSig]
      exact det_entry p (bytesAt_in (len_le_size p p.skLen .matrix) hb.1) (bytesAt_in (len_le ml) hb.2.1)
        (bytesAt_in (len_le cl) hb.2.2.1) (bytesAt_in (Nat.le_refl _) hb.2.2.2.1) h
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [matrixSignMessageDeterministicSig]
      exact det_out p (bytesAt_in (Nat.le_refl _) hb.2.2.2.1) h
  onLeak vs m₁ m₂ hlen hb := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [matrixSignMessageDeterministicSig]
      exact matrixLeak_congr (p := p) (len := p.skLen) (bytesAt_in (Nat.le_refl _) hb.1)
        (det_leak p (bytesAt_in (len_le_size p p.skLen .matrix) hb.1) (bytesAt_in (len_le ml) hb.2.1)
          (bytesAt_in (len_le cl) hb.2.2.1))

theorem matrixSignMessageDet_readsK (p : Params) (pb : Nat) :
    Reads pb (matrixSignMessageDeterministicSig p) (matrixPre7 p pb)
      (matrixSignMessageDetPostK p (matrixMessageZeros p) pb) (some (matrixSignMessageDetLeakC p pb)) where
  onPre := (matrixSignMessageDet_reads p pb).onPre
  onPost vs m₁ m₂ m' x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      exact ⟨(matrixSignMessageDet_reads p pb).onPost _ m₁ m₂ m' x rfl hb h.1, h.2⟩
  onExit vs m m₁ m₂ x hlen hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      refine ⟨(matrixSignMessageDet_reads p pb).onExit _ m m₁ m₂ x rfl hb h.1, ?_⟩
      bufs_at hb [matrixSignMessageDeterministicSig]
      exact (left_in hb.2.2.2.2).symm.trans h.2
  onLeak := (matrixSignMessageDet_reads p pb).onLeak

theorem matrixSignMessageDet_wipes (p : Params) (pb : Nat) :
    Wipes pb (matrixSignMessageDeterministicSig p) (signMessageDetPost p pb : (signMessageDeterministicSig p).Post pb)
      (matrixSignMessageDetPostK p (matrixMessageZeros p) pb) 6 (matrixMessageScratchWords p)
      (8 * matrixMessageScratchWords p) where
  params := ⟨(matrixSignMessageDeterministicSig p).params.dropLast, [], _, rfl, rfl⟩
  le := Nat.le_of_eq (Nat.mul_comm _ _)
  out vs m m₁ m₂ x hlen hpw hb h := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      bufs_at hb [matrixSignMessageDeterministicSig]
      simp only [matrixSignMessageDeterministicSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
      exact det_out p (bytesAt_in (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))) h
  wiped vs m m' x hlen h hz := by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ => exact ⟨h, left_zeros hz⟩

end VG.Proof.MlDsa.Sign.Wiped
