module

public import VerifiedGarbage.Proof.Sha3.AArch64.EntryS
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedSat
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Impl.MlDsa.AArch64.PkTr
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.MlDsa.AArch64.PkTr
import VerifiedGarbage.Proof.Sha3.AArch64.Scrub
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Verified
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.MlDsa.PreparedKeyContract
public import VerifiedGarbage.Impl.MlDsa.AArch64.Fn
import VerifiedGarbage.Proof.Framework.AArch64.SideFill
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedVerified
public import VerifiedGarbage.Impl.MlDsa.AArch64.Message
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Prepare
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Message
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedVerified
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.SignEntryTiming
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on AArch64, without secret residue

The postconditions of key generation, of `pk_tr` and of signing a message
(with a key or a prepared key) read the memory on return only within their
outputs, and those of verifying a message not at all (`Scrub.ScrubAllOk`,
as x86-64's `Proof/MlDsa/X86_64/Scrub.lean` proves them): each
implementation, generic over the Keccak-f[1600] implementation it calls,
returns with every register the calling convention does not preserve cleared
and its whole stack zeroed (`Impl.MlDsa.AArch64.Fn`). `pk_tr` as emitted is
`Impl.MlDsa.AArch64.Fn.pkTr`, whose registers are its own with those its
permutation states it writes. `Fn` below has the theorems, which the
registrations bind.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub VG.Spec.MlDsa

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

variable (p : Params)

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem keyGenOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (keyGenContract p (abi.withConsts (c₀ :: cs)) W) W ((keyGenSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := keyGenSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOk (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (pkTrContract p abi W) W ((pkTrSig p).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := pkTrSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h


/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem signMessageOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (signMessageContract p (abi.withConsts (c₀ :: cs)) W) W ((signMessageSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := signMessageSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem preparedSignMessageOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (preparedSignMessageContract p (abi.withConsts (c₀ :: cs)) W) W ((preparedSignMessageSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := preparedSignMessageSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem verifyMessageCachedOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (verifyMessageCachedContract p (abi.withConsts (c₀ :: cs)) W) W ((verifyMessageCachedSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := verifyMessageCachedSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem preparedVerifyMessageOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (preparedVerifyMessageContract p (abi.withConsts (c₀ :: cs)) W) W ((preparedVerifyMessageSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := preparedVerifyMessageSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h


/-! ## Signing and verifying `μ` -/

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem signOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (signContract p (abi.withConsts (c₀ :: cs)) W) W ((signSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := signSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      show Outcome (fun b => signMu p b (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
        (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem preparedSignOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (preparedSignContract p (abi.withConsts (c₀ :: cs)) W) W ((preparedSignSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := preparedSignSig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [Spec.MlDsa.preparedSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      show Outcome (fun b => signMu p b (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
        (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem verifyOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (verifyContract p (abi.withConsts (c₀ :: cs)) W) W ((verifySig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := verifySig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem preparedVerifyOk_consts (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W := by decide) :
    ScrubAllOk (preparedVerifyContract p (abi.withConsts (c₀ :: cs)) W) W ((preparedVerifySig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := preparedVerifySig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _) fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

open VG.Proof.MlDsa.AArch64.PreparedKey (rawSignK rawVerifyK)

theorem signPairedOk : ScrubAllOk
    (rawSignK p false (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) 64
    ((signSig p).retBits abi.ptrBits) := by
  rw [rawSignK, ite_eq_right Bool.false_ne_true, Proof.MlDsa.AArch64.Sign.pairedSignRootConsts_eq]
  exact signOk_consts p 64 _ _

theorem preparedSignPairedOk : ScrubAllOk
    (rawSignK p true (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) 64
    ((preparedSignSig p).retBits abi.ptrBits) := by
  rw [rawSignK, ite_eq_left rfl, Proof.MlDsa.AArch64.Sign.pairedSignRootConsts_eq]
  exact preparedSignOk_consts p 64 _ _

theorem verifySelectedOk : ScrubAllOk
    (rawVerifyK p false Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi) 64
    ((verifySig p).retBits abi.ptrBits) := by
  rw [rawVerifyK, ite_eq_right Bool.false_ne_true]
  exact verifyOk_consts p 64 _ _

theorem preparedVerifySelectedOk : ScrubAllOk
    (rawVerifyK p true Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi) 64
    ((preparedVerifySig p).retBits abi.ptrBits) := by
  rw [rawVerifyK, ite_eq_left rfl]
  exact preparedVerifyOk_consts p 64 _ _

/-! ## The entries the message functions call -/

/-- The message functions call the entries as emitted, scrubbed whole: that
code keeps `Message.DLe 4`, its frame of 64 bytes being 4 units, whatever
registers it clears. -/
theorem dle_scrubAll {c : Prog VG.AArch64.isa} (cl : VG.Impl.Scrub.AArch64.Clear)
    (h : VG.Proof.MlDsa.AArch64.Message.DLe 4 c) :
    VG.Proof.MlDsa.AArch64.Message.DLe 4 (VG.Impl.Scrub.AArch64.scrubAllC 64 32 cl c) := by
  refine ⟨?_, ?_⟩
  · have hl := h.le
    show Code.aarch64Depth (.seq (VG.Impl.Scrub.AArch64.withRet 32
      (.seq c (VG.Impl.Scrub.AArch64.clearCode true cl)))
      (VG.Impl.Scrub.AArch64.scrubTailG 64 (List.range 4))) ≤ 4
    simp only [VG.Impl.Scrub.AArch64.withRet, VG.Impl.Scrub.AArch64.scrubTailG, Code.aarch64Depth,
      depth_clearCode, Instr.frameUnits, Nat.max_le, Nat.zero_le, Nat.reduceDiv, Nat.zero_add, Nat.le_refl, and_true]
    exact hl
  · have hn := h.nd
    show Code.all (fun i => !i.touchesDit) (.seq (VG.Impl.Scrub.AArch64.withRet 32
      (.seq c (VG.Impl.Scrub.AArch64.clearCode true cl)))
      (VG.Impl.Scrub.AArch64.scrubTailG 64 (List.range 4))) = true
    have hcc : (VG.Impl.Scrub.AArch64.clearCode true cl).all (fun i => !i.touchesDit) = true :=
      Code.all_of_allInstrs (allInstrs_of_sideAll
        (sideAll_clearCode rfl rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl))
    simp only [VG.Impl.Scrub.AArch64.withRet, VG.Impl.Scrub.AArch64.scrubTailG, Code.all, hn, hcc,
      Bool.true_and]
    decide

open VG.Proof.MlDsa.AArch64.PreparedKey (MessageSignFn MessageVerifyFn message_sign_fn message_verify_fn)

/-- What a message signing function calls: the signing entry, scrubbed whole. -/
theorem message_sign_fn_scrub (v : Proof.Sha3.AArch64.Permutation) (hp : Proof.MlDsa.AArch64.Sign.Ok3 p)
    (name : String) (prepared : Bool) :
    MessageSignFn p prepared
      (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all
        (Proof.MlDsa.AArch64.PreparedKey.signCode v p name prepared)) := by
  obtain h := message_sign_fn v hp name prepared
  refine ⟨Verified.scrubAllC clearAll_wf h.ver (by decide) (by decide) ?_, dle_scrubAll _ h.dle⟩
  cases prepared
  · exact signPairedOk p
  · exact preparedSignPairedOk p

/-- What a message verification function calls: the verification entry, scrubbed whole. -/
theorem message_verify_fn_scrub (v : Proof.Sha3.AArch64.Permutation) (hp : Proof.MlDsa.AArch64.Sign.Ok3 p)
    (name : String) (prepared : Bool) :
    MessageVerifyFn p prepared
      (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all
        (Proof.MlDsa.AArch64.PreparedKey.verifyCode v p name prepared)) := by
  obtain h := message_verify_fn v hp name prepared
  refine ⟨Verified.scrubAllC clearAll_wf h.ver (by decide) (by decide) ?_, dle_scrubAll _ h.dle⟩
  cases prepared
  · exact verifySelectedOk p
  · exact preparedVerifySelectedOk p

/-! ## Preparing keys -/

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

/-- A prepared public key, in memories that agree on its buffer. -/
theorem public_congr {p : Params} {m₁ m₂ : Mem} {q : Addr}
    (hw : ∀ i < preparedPublicKeyBytes p, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i))
    (h : PreparedPublicKey p m₁ q) : PreparedPublicKey p m₂ q := fun i hi => by
  rw [bytesAt_congr (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hw]
  exact polyStored_congr (N := preparedPublicKeyBytes p)
    (by simp only [preparedPublicKeyBytes]
        have := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ p.k by omega_using [hi])
        rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]) hw (h i hi)

/-- A prepared private key, in memories that agree on its buffer. -/
theorem secret_congr {p : Params} {m₁ m₂ : Mem} {q : Addr}
    (hw : ∀ i < preparedSecretKeyBytes p, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i))
    (h : PreparedSecretKey p m₁ q) : PreparedSecretKey p m₂ q := fun i hi => by
  rw [bytesAt_congr (n := p.skLen) (by simp [preparedSecretKeyBytes]) hw]
  exact polyStored_congr (N := preparedSecretKeyBytes p)
    (by simp only [preparedSecretKeyBytes]
        have := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ p.ℓ + 2 * p.k by omega_using [hi])
        rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]) hw (h i hi)

theorem pub_bytes : ∀ p ∈ [mlDsa44, mlDsa65, mlDsa87], preparedPublicKeyBytes p < 2 ^ 64 := by decide
theorem sec_bytes : ∀ p ∈ [mlDsa44, mlDsa65, mlDsa87], preparedSecretKeyBytes p < 2 ^ 64 := by decide

theorem mem_of {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    p ∈ [mlDsa44, mlDsa65, mlDsa87] := by
  rcases hp with rfl | rfl | rfl <;> simp

theorem preparePublicOk {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (W : Nat)
    (hW : 0 < W := by decide) :
    ScrubAllOk (preparePublicKeyContract p abi W) W ((preparePublicKeySig p).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := preparePublicKeySig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have hw := agreeBuf (pub_bytes p (mem_of hp)) hb.2.1
      obtain ⟨h₁, h₂⟩ := h
      change Spec.Sha3.bytesAt m₁ prep p.pkLen = Spec.Sha3.bytesAt m pk p.pkLen at h₁
      change PreparedPublicKey p m₁ prep at h₂
      change Spec.Sha3.bytesAt m₂ prep p.pkLen = Spec.Sha3.bytesAt m pk p.pkLen ∧ PreparedPublicKey p m₂ prep
      exact ⟨(bytesAt_congr (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hw).trans h₁, public_congr hw h₂⟩

theorem prepareSecretOk {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (W : Nat)
    (hW : 0 < W := by decide) :
    ScrubAllOk (prepareSecretKeyContract p abi W) W ((prepareSecretKeySig p).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := prepareSecretKeySig p) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have hw := agreeBuf (sec_bytes p (mem_of hp)) hb.2.1
      obtain ⟨h₁, h₂⟩ := h
      change Spec.Sha3.bytesAt m₁ prep p.skLen = Spec.Sha3.bytesAt m sk p.skLen at h₁
      change PreparedSecretKey p m₁ prep at h₂
      change Spec.Sha3.bytesAt m₂ prep p.skLen = Spec.Sha3.bytesAt m sk p.skLen ∧ PreparedSecretKey p m₂ prep
      exact ⟨(bytesAt_congr (n := p.skLen) (by simp [preparedSecretKeyBytes]) hw).trans h₁, secret_congr hw h₂⟩

/-! ## What the cleanup needs of the code that prepares keys

`Scrub.scrubSide` of the two functions, with each parameter set:
evaluated here, by the kernel. -/

/-- Of preparing a verifying key. -/
theorem preparePublicSide {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    scrubSide (Impl.MlDsa.AArch64.PreparedKey.preparePublic p)
      80 ((preparePublicKeySig p).retBits abi.ptrBits) Impl.MlDsa.AArch64.Fn.preparePublicClear [] = true := by
  have e : ([mlDsa44, mlDsa65, mlDsa87].all fun p =>
      scrubSide (Impl.MlDsa.AArch64.PreparedKey.preparePublic p)
      80 ((preparePublicKeySig p).retBits abi.ptrBits) Impl.MlDsa.AArch64.Fn.preparePublicClear []) = true := by lit_decide
  exact List.all_eq_true.mp e p (mem_of hp)

/-- Of preparing a signing key. -/
theorem prepareSecretSide {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    scrubSide (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p)
      80 ((prepareSecretKeySig p).retBits abi.ptrBits) Impl.MlDsa.AArch64.Fn.prepareSecretClear [] = true := by
  have e : ([mlDsa44, mlDsa65, mlDsa87].all fun p =>
      scrubSide (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p)
      80 ((prepareSecretKeySig p).retBits abi.ptrBits) Impl.MlDsa.AArch64.Fn.prepareSecretClear []) = true := by lit_decide
  exact List.all_eq_true.mp e p (mem_of hp)

/-! ## `pk_tr`, with any implementation of the permutation

What the cleanup needs of `pk_tr`'s code is proved of its own instructions
once, with a permutation that does nothing in its place
(`Proof.Sha3.AArch64.Scrub.stub`), of the sponge's functions it calls in
`Proof.Sha3.AArch64.Scrub`, and of each implementation of the permutation
where it is defined (`Permutation.scrub`). -/

open VG.Proof.Sha3.AArch64.Scrub (stub absorbWith_side padWith_side squeezeWith_side)

private theorem pkTr_all {q : Instr → Bool} (c : Impl.Sha3.AArch64.Callee) (p : Params)
    (h0 : sideAll q (Impl.MlDsa.AArch64.PkTr.pkTrWith stub p) = true)
    (ha : sideAll q (Impl.Sha3.AArch64.Stream.absorbWith c) = true)
    (hp : sideAll q (Impl.Sha3.AArch64.Stream.padWith c) = true)
    (hs : sideAll q (Impl.Sha3.AArch64.Stream.squeezeWith c) = true) :
    sideAll q (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) = true := by
  simp only [Impl.MlDsa.AArch64.PkTr.pkTrWith, Impl.MlDsa.AArch64.KeyGen.shake256With,
    Impl.MlKem.AArch64.hashWith, Impl.MlKem.AArch64.hashFromWith, Impl.MlKem.AArch64.absorbsWith, Impl.MlKem.AArch64.squeezesWith, Impl.Sha3.AArch64.callAs,
    sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, ha, hp, hs, and_self]

/-- `pk_tr`'s own instructions write only the registers `Impl/` states
(`Impl.MlDsa.AArch64.Fn.pkTrOwn`), for any parameter set. -/
private theorem pkTr_own (p : Params) :
    calleeSide (Impl.MlDsa.AArch64.PkTr.pkTrWith stub p) Impl.MlDsa.AArch64.Fn.pkTrOwn = true := by
  kernel_rfl

theorem pkTr_side (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    scrubSide (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p) 16 0
      (Impl.MlDsa.AArch64.Fn.pkTrOwn.union v.callee.clear) [] = true := by
  refine scrubSide_union (by decide) ?_ (by decide)
    (pkTr_all v.callee p (sideAll_union_left (pkTr_own p)) (absorbWith_side v (by decide))
      (padWith_side v (by decide)) (squeezeWith_side v (by decide))) (by decide)
  simp only [Impl.MlDsa.AArch64.PkTr.pkTrWith, Impl.MlDsa.AArch64.KeyGen.shake256With,
    Impl.MlKem.AArch64.hashWith, Impl.MlKem.AArch64.hashFromWith, Impl.MlKem.AArch64.absorbsWith, Impl.MlKem.AArch64.squeezesWith, Impl.Sha3.AArch64.callAs,
    Code.aarch64Depth, v.absorb_depth, v.pad_depth, v.squeeze_depth]
  decide

end VG.Proof.MlDsa.AArch64.Scrub

/-! ## The functions

Of preparing a key, and of `vg_mldsa*_pk_tr` with the implementation `v` of
the permutation: the code that is emitted (`Impl.MlDsa.AArch64.Fn`) meets the
function's contract in constant time and returns without secret residue. -/

namespace VG.Proof.MlDsa.AArch64.Fn

open VG.AArch64 VG.AArch64.Scrub VG.Spec.MlDsa

theorem preparePublic {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic p) (preparePublicKeyContract p abi 80) 0 :=
  verifiedScrubbedAllC (api := preparePublicKeyApi p "" "")
    { code := Impl.MlDsa.AArch64.PreparedKey.preparePublic p,
      verified := Proof.MlDsa.AArch64.PreparedKey.preparePublic_verified p hp }
    _ (Scrub.preparePublicOk hp 80) (Scrub.preparePublicSide hp)

theorem preparePublic44 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa44) (preparePublicKeyContract mlDsa44 abi 80) 0 :=
  preparePublic (.inl rfl)

theorem preparePublic65 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa65) (preparePublicKeyContract mlDsa65 abi 80) 0 :=
  preparePublic (.inr (.inl rfl))

theorem preparePublic87 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa87) (preparePublicKeyContract mlDsa87 abi 80) 0 :=
  preparePublic (.inr (.inr rfl))

theorem prepareSecret {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret p) (prepareSecretKeyContract p abi 80) 0 :=
  verifiedScrubbedAllC (api := prepareSecretKeyApi p "" "")
    { code := Impl.MlDsa.AArch64.PreparedKey.prepareSecret p,
      verified := Proof.MlDsa.AArch64.PreparedKey.prepareSecret_verified p hp }
    _ (Scrub.prepareSecretOk hp 80) (Scrub.prepareSecretSide hp)

theorem prepareSecret44 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa44) (prepareSecretKeyContract mlDsa44 abi 80) 0 :=
  prepareSecret (.inl rfl)

theorem prepareSecret65 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa65) (prepareSecretKeyContract mlDsa65 abi 80) 0 :=
  prepareSecret (.inr (.inl rfl))

theorem prepareSecret87 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa87) (prepareSecretKeyContract mlDsa87 abi 80) 0 :=
  prepareSecret (.inr (.inr rfl))

theorem pkTr44 (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa44) (pkTrContract mlDsa44 abi 16) 0 :=
  verifiedScrubbedAllC (api := pkTr44Api)
    { code := Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee mlDsa44,
      verified := Proof.MlDsa.AArch64.PkTr.pkTr_verified v _ (.inl rfl) }
    _ (Scrub.pkTrOk _ 16) (Scrub.pkTr_side v _)

theorem pkTr65 (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa65) (pkTrContract mlDsa65 abi 16) 0 :=
  verifiedScrubbedAllC (api := pkTr65Api)
    { code := Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee mlDsa65,
      verified := Proof.MlDsa.AArch64.PkTr.pkTr_verified v _ (.inr (.inl rfl)) }
    _ (Scrub.pkTrOk _ 16) (Scrub.pkTr_side v _)

theorem pkTr87 (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa87) (pkTrContract mlDsa87 abi 16) 0 :=
  verifiedScrubbedAllC (api := pkTr87Api)
    { code := Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee mlDsa87,
      verified := Proof.MlDsa.AArch64.PkTr.pkTr_verified v _ (.inr (.inr rfl)) }
    _ (Scrub.pkTrOk _ 16) (Scrub.pkTr_side v _)

/-! ### Key generation, signing and verification, with any implementation of the permutation

Each function's code is the code built with the permutation's body empty and
a hole in the place of its backend's function for whole blocks, if it has one,
with those holes filled (`Code.fill2`): an equation the kernel checks with the implementation a
variable. What the cleanup needs of the code, that no instruction writes
PSTATE.DIT and nothing is called indirectly, and the depth of its frames,
are evaluated of that closed code, once for each parameter set and each kind
of paired sampler (`Callee.pairedSha3`), and hold for every implementation
(`side_depth_of_fill2`). -/

/-- The backend with the holes, of either kind of paired sampler, without a function for whole
blocks (`holed`) and with one (`holedB`). -/
private abbrev holed (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps : Bool) (ts : Bool := false) :
    Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, none, sfx, ts⟩

@[inherit_doc holed]
private abbrev holedB (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps : Bool) (ts : Bool := false) :
    Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, some ("", .seq (.block []) (.block [])), sfx, ts⟩

/-- What `side_depth_of_fill2` needs of the closed code `e`. -/
private noncomputable def sdB (e : Prog isa) (d : Nat) : Bool :=
  sideAll (fun i => !i.writesDit) e && Nat.ble (Code.aarch64Depth2 0 0 e) d

private noncomputable def sdP (c : Impl.Sha3.AArch64.Callee) (p : Params) : Bool :=
  sdB (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) 1 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 3 &&
  sdB (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) 3)

private noncomputable def sdC (c : Impl.Sha3.AArch64.Callee) : Bool :=
  (sdP c mlDsa44 && (sdP c mlDsa65 && sdP c mlDsa87)) &&
  (sdB (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)) 4 &&
   sdB (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)) 4)

/-- Signing with three states at a time (`Callee.threeStates`), which no other function has. -/
private noncomputable def sdT (c : Impl.Sha3.AArch64.Callee) : Bool :=
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa44) 3 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa65) 3 &&
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa87) 3)

/-- The code of every function, in one evaluation: the functions, the parameter sets and the kinds
of backend share most of it, which the kernel generates once. -/
private theorem sd_all (sfx : String) (cl : Impl.Scrub.AArch64.Clear) :
    (((sdC (holed sfx cl false) && sdC (holed sfx cl true)) &&
      (sdC (holedB sfx cl false) && sdC (holedB sfx cl true))) &&
      (sdT (holed sfx cl true true) && sdT (holedB sfx cl true true))) = true := by
  kernel_rfl

private theorem sdB_spec {e : Prog isa} {d : Nat} (h : sdB e d = true) :
    sideAll (fun i => !i.writesDit) e = true ∧ Nat.ble (Code.aarch64Depth2 0 0 e) d = true :=
  (Bool.and_eq_true _ _).mp h

private theorem sdC_ok (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps : Bool) :
    sdC (holed sfx cl ps) = true ∧ sdC (holedB sfx cl ps) = true := by
  have h := sd_all sfx cl
  simp only [Bool.and_eq_true] at h
  cases ps
  · exact ⟨h.1.1.1, h.1.2.1⟩
  · exact ⟨h.1.1.2, h.1.2.2⟩

private theorem sdT_params {c : Impl.Sha3.AArch64.Callee} (h : sdT c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 3 = true := by
  simp only [sdT, Bool.and_eq_true] at h
  rcases hp with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

private theorem sdC_params {c : Impl.Sha3.AArch64.Callee} (h : sdC c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) 1 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 3 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) 3 = true := by
  simp only [sdC, sdP, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  rcases hp with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

/-- The same of signing, of either kind. -/
private theorem sdS_ok (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps ts : Bool) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holed sfx cl ps (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holed sfx cl ps (ps && ts))) p) 3 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holedB sfx cl ps (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holedB sfx cl ps (ps && ts))) p) 3 = true := by
  have h := sdC_ok sfx cl ps
  have hT := sd_all sfx cl
  simp only [Bool.and_eq_true] at hT
  cases ps
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  cases ts
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  · exact ⟨sdT_params hT.2.1 hp, sdT_params hT.2.2 hp⟩

private theorem sdC_muHash {c : Impl.Sha3.AArch64.Callee} (h : sdC c = true) {tr : Impl.MlDsa.AArch64.Message.Arg}
    (htr : tr = .slotOff Impl.MlDsa.AArch64.Message.fKey 64 ∨ tr = .slot Impl.MlDsa.AArch64.Message.fRnd) :
    sdB (Impl.MlDsa.AArch64.Message.muHash c tr) 4 = true := by
  simp only [sdC, Bool.and_eq_true] at h
  rcases htr with rfl | rfl
  · exact h.2.1
  · exact h.2.2

private theorem keyGen_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) = true ∧
      (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p).aarch64Depth ≤ 1 := by
  rcases c with ⟨n, code, sfx, cl, ps, ao⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps).1 hp).1
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith (holed sfx cl ps) p)
      ?_ hb (Nat.le_of_eq hbd) rfl (Nat.le_refl _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps).2 hp).1
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith (holedB sfx cl ps) p)
      ?_ hb (Nat.le_of_eq hbd) (ho bn bc rfl) (Nat.le_of_eq (hod bn bc rfl)) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl

/-! The entries (`Sign.entry`, `Verify.entry`) only call the function that
works with the cached key, and the functions that take a message only hash
it (`Message.muHash`) and call an entry as emitted: so the code with holes is
evaluated of the functions with the cached key and of the hash alone, and
what holds of an entry and of a message function follows from the shape of
its code. -/

private theorem signWC_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
        (Impl.MlDsa.AArch64.Fn.signPrims c) p) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
        (Impl.MlDsa.AArch64.Fn.signPrims c) p).aarch64Depth ≤ 3 := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdS_ok sfx cl ps ts hp).1
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holed sfx cl ps (ps && ts))
        (Impl.MlDsa.AArch64.Fn.signPrims (holed sfx cl ps (ps && ts))) p)
      ?_ hb (Nat.le_of_eq hbd) rfl (Nat.le_refl _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases ps <;> cases ts <;> kernel_rfl
  · have h := sdB_spec (sdS_ok sfx cl ps ts hp).2
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holedB sfx cl ps (ps && ts))
        (Impl.MlDsa.AArch64.Fn.signPrims (holedB sfx cl ps (ps && ts))) p)
      ?_ hb (Nat.le_of_eq hbd) (ho bn bc rfl) (Nat.le_of_eq (hod bn bc rfl)) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases ps <;> cases ts <;> kernel_rfl

private theorem verifyWC_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
        (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
        (Impl.MlDsa.AArch64.KeyGen.primsWith c) p).aarch64Depth ≤ 3 := by
  rcases c with ⟨n, code, sfx, cl, ps, ao⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps).1 hp).2.2
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.PreparedKey.Verify.withCache (holed sfx cl ps)
        (Impl.MlDsa.AArch64.KeyGen.primsWith (holed sfx cl ps)) p)
      ?_ hb (Nat.le_of_eq hbd) rfl (Nat.le_refl _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps).2 hp).2.2
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.PreparedKey.Verify.withCache (holedB sfx cl ps)
        (Impl.MlDsa.AArch64.KeyGen.primsWith (holedB sfx cl ps)) p)
      ?_ hb (Nat.le_of_eq hbd) (ho bn bc rfl) (Nat.le_of_eq (hod bn bc rfl)) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl

private theorem muHash_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {tr : Impl.MlDsa.AArch64.Message.Arg}
    (htr : tr = .slotOff Impl.MlDsa.AArch64.Message.fKey 64 ∨ tr = .slot Impl.MlDsa.AArch64.Message.fRnd) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Message.muHash c tr) = true ∧
      (Impl.MlDsa.AArch64.Message.muHash c tr).aarch64Depth ≤ 4 := by
  rcases c with ⟨n, code, sfx, cl, ps, ao⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdC_muHash (sdC_ok sfx cl ps).1 htr)
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.Message.muHash (holed sfx cl ps) tr)
      ?_ hb (Nat.le_of_eq hbd) rfl (Nat.le_refl _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases htr with rfl | rfl <;> cases ps <;> kernel_rfl
  · have h := sdB_spec (sdC_muHash (sdC_ok sfx cl ps).2 htr)
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := 0) (db := 0)
      (e := Impl.MlDsa.AArch64.Message.muHash (holedB sfx cl ps) tr)
      ?_ hb (Nat.le_of_eq hbd) (ho bn bc rfl) (Nat.le_of_eq (hod bn bc rfl)) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases htr with rfl | rfl <;> cases ps <;> kernel_rfl

private theorem signEntry_sd {name : String} {code : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) {d : Nat}
    (h : sideAll (fun i => !i.writesDit) code = true ∧ code.aarch64Depth ≤ d) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name code p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name code p prepared).aarch64Depth ≤ d + 1 := by
  have hb : sideAll (fun i => !i.writesDit)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name (.block []) p prepared) = true := by
    rcases hp with rfl | rfl | rfl <;> cases prepared <;> kernel_rfl
  refine ⟨?_, ?_⟩
  · simp only [Impl.MlDsa.AArch64.PreparedKey.Sign.entry, sideAll, Bool.and_eq_true] at hb ⊢
    simp only [hb, h.1, and_self]
  · simp only [Impl.MlDsa.AArch64.PreparedKey.Sign.entry, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max]
    exact Nat.add_le_add_right h.2 1

private theorem verifyEntry_sd {name : String} {code : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) {d : Nat}
    (h : sideAll (fun i => !i.writesDit) code = true ∧ code.aarch64Depth ≤ d) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name code p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name code p prepared).aarch64Depth ≤ d + 1 := by
  have hb : sideAll (fun i => !i.writesDit)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name (.block []) p prepared) = true := by
    rcases hp with rfl | rfl | rfl <;> cases prepared <;> kernel_rfl
  refine ⟨?_, ?_⟩
  · simp only [Impl.MlDsa.AArch64.PreparedKey.Verify.entry, sideAll, Bool.and_eq_true] at hb ⊢
    simp only [hb, h.1, and_self]
  · simp only [Impl.MlDsa.AArch64.PreparedKey.Verify.entry, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max]
    exact Nat.add_le_add_right h.2 1

/-- The depth of a function as emitted, in a frame of 64 bytes: its code's,
if that is at most the frame's 4 units. -/
private theorem depth_scrubAll64 {c : Prog isa} (cl : VG.Impl.Scrub.AArch64.Clear)
    (h : c.aarch64Depth ≤ 4) : (VG.Impl.Scrub.AArch64.scrubAllC 64 32 cl c).aarch64Depth ≤ 4 := by
  show Code.aarch64Depth (.seq (VG.Impl.Scrub.AArch64.withRet 32
    (.seq c (VG.Impl.Scrub.AArch64.clearCode true cl)))
    (VG.Impl.Scrub.AArch64.scrubTailG 64 (List.range 4))) ≤ 4
  simp only [VG.Impl.Scrub.AArch64.withRet, VG.Impl.Scrub.AArch64.scrubTailG, Code.aarch64Depth,
    depth_clearCode, Instr.frameUnits, Nat.max_le, Nat.zero_le, Nat.reduceDiv, Nat.zero_add, Nat.le_refl, and_true]
  exact h

private theorem signMessage_of {c : Impl.Sha3.AArch64.Callee} {n : String} {f : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {d : Nat}
    (hm : sideAll (fun i => !i.writesDit)
        (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)) = true ∧
      (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)).aarch64Depth ≤ d)
    (hf : sideAll (fun i => !i.writesDit) f = true ∧ f.aarch64Depth ≤ d) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Message.signMessage c n f p) = true ∧
      (Impl.MlDsa.AArch64.Message.signMessage c n f p).aarch64Depth ≤ d := by
  have hb : sideAll (fun i => !i.writesDit)
      (Impl.MlDsa.AArch64.Message.signMessage (holed "" ⟨[], [], []⟩ false) n (.block []) p) = true := by
    rcases hp with rfl | rfl | rfl <;> kernel_rfl
  refine ⟨?_, ?_⟩
  · simp only [Impl.MlDsa.AArch64.Message.signMessage, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, Impl.Sha3.AArch64.callAs, sideAll, Bool.and_eq_true] at hb ⊢
    simp only [hb, hm.1, hf.1, and_self]
  · simp only [Impl.MlDsa.AArch64.Message.signMessage, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, Impl.Sha3.AArch64.callAs, Code.aarch64Depth, Nat.max_le, Nat.zero_le, true_and, and_true]
    exact ⟨hm.2, hf.2⟩

private theorem verifyMessage_of {c : Impl.Sha3.AArch64.Callee} {n : String} {f : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {d : Nat}
    (hm : sideAll (fun i => !i.writesDit)
        (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)) = true ∧
      (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)).aarch64Depth ≤ d)
    (hf : sideAll (fun i => !i.writesDit) f = true ∧ f.aarch64Depth ≤ d) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n f p) = true ∧
      (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n f p).aarch64Depth ≤ d := by
  have hb : sideAll (fun i => !i.writesDit)
      (Impl.MlDsa.AArch64.Optimized.verifyMessageCached (holed "" ⟨[], [], []⟩ false) n (.block []) p) = true := by
    rcases hp with rfl | rfl | rfl <;> kernel_rfl
  refine ⟨?_, ?_⟩
  · simp only [Impl.MlDsa.AArch64.Optimized.verifyMessageCached, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, Impl.Sha3.AArch64.callAs, sideAll, Bool.and_eq_true] at hb ⊢
    simp only [hb, hm.1, hf.1, and_self]
  · simp only [Impl.MlDsa.AArch64.Optimized.verifyMessageCached, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, Impl.Sha3.AArch64.callAs, Code.aarch64Depth, Nat.max_le, Nat.zero_le, true_and, and_true]
    exact ⟨hm.2, hf.2⟩

private theorem sign_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (name : String) (prepared : Bool) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
          (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
          (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared).aarch64Depth ≤ 4 :=
  signEntry_sd hp prepared (signWC_sd c hb hbd ho hod hp)

private theorem verify_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (name : String) (prepared : Bool) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
          (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
          (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared).aarch64Depth ≤ 4 :=
  verifyEntry_sd hp prepared (verifyWC_sd c hb hbd ho hod hp)

private theorem signMessage_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (name name' : String) (prepared : Bool) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Message.signMessage c name'
        (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name
          (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
            (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared)) p) = true ∧
      (Impl.MlDsa.AArch64.Message.signMessage c name'
        (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name
          (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
            (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared)) p).aarch64Depth ≤ 4 := by
  obtain ⟨hs, hd⟩ := sign_sd c hb hbd ho hod hp name prepared
  exact signMessage_of hp (muHash_sd c hb hbd ho hod (.inl rfl)) ⟨sideAll_scrubAllC hs, depth_scrubAll64 _ hd⟩

private theorem verifyMessage_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth = 0)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth = 0) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (name name' : String) (prepared : Bool) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c name'
        (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
          (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
            (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared)) p) = true ∧
      (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c name'
        (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
          (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
            (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared)) p).aarch64Depth ≤ 4 := by
  obtain ⟨hs, hd⟩ := verify_sd c hb hbd ho hod hp name prepared
  exact verifyMessage_of hp (muHash_sd c hb hbd ho hod (.inr rfl)) ⟨sideAll_scrubAllC hs, depth_scrubAll64 _ hd⟩

section
variable (v : Proof.Sha3.AArch64.Permutation)

private theorem perm_side : sideAll (fun i => !i.writesDit) v.callee.code = true :=
  sideAll_noDit_of_calleeSide v.scrub

private theorem blocks_side (n : String) (code : Prog isa) (h : v.callee.blocks = some (n, code)) :
    sideAll (fun i => !i.writesDit) code = true := sideAll_noDit_of_calleeSide (v.blocksScrub n code h)

private theorem blocks_depth (n : String) (code : Prog isa) (h : v.callee.blocks = some (n, code)) :
    code.aarch64Depth = 0 := Proof.Sha3.AArch64.fdepth_of_noFrames (v.blocksNoFrames n code h)

/-! `vg_mldsa<n>_keygen`'s code as generated, which calls functions by their
addresses in its frame, and the form that calls them by name (`Via`). -/

section Via
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG.Impl.MlDsa.AArch64.Call VG.Impl.MlDsa.AArch64.Optimized
open VG.Impl.MlKem.AArch64 (Piece absorbsWith squeezesWith)
open VG.Proof.Sha3.AArch64 (Via)

variable {L : List String} {d : Nat}

private theorem via_as (k : Nat) {n : String} {b : Prog isa} (via : Bool) (h : via = true → L[k]? = some n) :
    Via L 0 (Impl.Sha3.AArch64.callAs false (8 * k) n b) (Impl.Sha3.AArch64.callAs via (8 * k) n b) := by
  cases via
  · exact .refl
  · have := Via.byAddr (L := L) (d := 0) (b := b) (h rfl)
    rwa [Nat.zero_add] at this

private theorem via_seqR {f g : Nat → Prog isa} (h : ∀ i, Via L d (f i) (g i)) :
    ∀ n a, Via L d (seqR f a n) (seqR g a n)
  | 0, _ => .refl
  | n + 1, a => .seq (h a) (via_seqR h n (a + 1))

/-- `L` holds the functions of the sponge where it calls them by address. -/
def SpongeIn (L : List String) (sfx : String) : Prop :=
  L[2]? = some ("vg_keccak_absorb_scratch" ++ sfx) ∧ L[3]? = some ("vg_keccak_pad_scratch" ++ sfx) ∧
    L[4]? = some ("vg_keccak_squeeze_scratch" ++ sfx)

variable (c : Impl.Sha3.AArch64.Callee) (hs : SpongeIn L c.suffix)
include hs

private theorem via_absorbs {sc : Reg} {st wk rate : Nat} (ps : List Piece) (first : Bool) :
    Via L 0 (absorbsWith c sc st wk rate first ps) (absorbsWith c sc st wk rate first ps true) := by
  induction ps generalizing first with
  | nil => exact .refl
  | cons _ _ ih =>
    have h₂ := via_as (b := Impl.Sha3.AArch64.Stream.absorbWith c) 2 true fun _ => hs.1
    exact Via.seq Via.refl (Via.seq h₂ (ih false))

private theorem via_squeezes {sc : Reg} {st wk rate : Nat} (ps : List Piece) (first : Bool) :
    Via L 0 (squeezesWith c sc st wk rate first ps) (squeezesWith c sc st wk rate first ps true) := by
  induction ps generalizing first with
  | nil => exact .refl
  | cons _ _ ih =>
    have h₂ := via_as (b := Impl.Sha3.AArch64.Stream.squeezeWith c) 4 true fun _ => hs.2.2
    exact Via.seq Via.refl (Via.seq h₂ (ih false))

private theorem via_shake (ins outs : List Piece) :
    Via L 0 (shake256With c ins outs) (shake256With c ins outs true) :=
  .seq .refl (.seq (via_absorbs c hs ins true) (.seq .refl
    (.seq (via_as 3 true fun _ => hs.2.1) (via_squeezes c hs outs true))))

omit hs in
private theorem via_bounded (h : L[0]? = some (Impl.Sha3.AArch64.Neon.X2.name c.pairedSha3)) (η : Nat) :
    Via L 0 (BoundedFour.sampler c.pairedSha3 true η) (BoundedFour.sampler c.pairedSha3 true η true) :=
  have x {p r : Reg} {o : Nat} : Via L 0 (Impl.Sha3.AArch64.Neon.X2.call c.pairedSha3 p r o)
      (Impl.Sha3.AArch64.Neon.X2.call c.pairedSha3 p r o true) :=
    .seq .refl (.seq (via_as 0 true fun _ => h) .refl)
  have q {p a b : Reg} : Via L 0 (BoundedFour.pair c.pairedSha3 p a b) (BoundedFour.pair c.pairedSha3 p a b true) :=
    .seq x .refl
  have two : Via L 0 (BoundedFour.squeezeTwo c.pairedSha3) (BoundedFour.squeezeTwo c.pairedSha3 true) :=
    .seq .refl (.loop (.seq q (.seq q .refl)))
  .seq .refl (.seq .refl (.seq (.loop (.seq two .refl)) .refl))

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
omit hs in
private theorem keyGen_via {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Via (keyGenAddrs c p) 0 (keyGenWith c p) (keyGenWith c p true) := by
  have h₀ : (keyGenAddrs c p)[0]? = some (Impl.Sha3.AArch64.Neon.X2.name c.pairedSha3) := rfl
  have h₁ : (keyGenAddrs c p)[1]? = some ("vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix) := rfl
  have hs : SpongeIn (keyGenAddrs c p) c.suffix := ⟨rfl, rfl, rfl⟩
  have hb : ∀ r : Nat, Via (keyGenAddrs c p) 0
      (callAt (boundedFourSymbol p.η) (BoundedFour.sampler c.pairedSha3 true p.η)
        [(.x0,.ptr (sc 1408)),(.x1,.ptr (sP p r)),(.x2,.ptr (sc (oR4 p)))])
      (callAt (boundedFourSymbol p.η) (BoundedFour.sampler c.pairedSha3 true p.η true)
        [(.x0,.ptr (sc 1408)),(.x1,.ptr (sP p r)),(.x2,.ptr (sc (oR4 p)))]) :=
    fun _ => .seq .refl (.call (via_bounded c h₀ p.η))
  have hsec : Via (keyGenAddrs c p) 0 (secretsWith c p) (secretsWith c p true) := by
    refine .seq (via_seqR (fun g => .seq .refl (.seq (hb (4 * g)) .refl)) _ _) ?_
    split
    · exact .seq .refl (.seq (hb _) .refl)
    · exact .refl
  have hmat : Via (keyGenAddrs c p) 0 (expAll (primitives c) p) (expAll (primitives c) p true) := by
    refine .seq .refl (.seq (via_seqR (fun g => .seq .refl (.seq (.seq .refl (via_as 1 true fun _ => h₁)) .refl)) _ _) ?_)
    rcases hp with rfl | rfl | rfl
    · exact via_seqR (fun e => .seq .refl (.seq (.seq .refl (via_as 5 true fun _ => rfl)) .refl)) _ _
    · exact .refl
    · exact via_seqR (fun e => .seq .refl (.seq (.seq .refl (via_as 5 true fun _ => rfl)) .refl)) _ _
  exact .seq (.seq .refl (.seq (.seq .refl (.seq (via_shake c hs _ _) .refl)) (.seq hmat hsec)))
    (.seq (.seq .refl (.seq .refl (.seq .refl (.seq .refl (via_shake c hs _ _))))) .refl)

open VG.Impl.MlDsa.AArch64.Fn (messageAddrs) in
omit hs in
private theorem muHash_via (f : String) (tr : Impl.MlDsa.AArch64.Message.Arg) :
    Via (messageAddrs c f) 0 (Impl.MlDsa.AArch64.Message.muHash c tr)
      (Impl.MlDsa.AArch64.Message.muHash c tr true) :=
  have a {src len pos : Impl.MlDsa.AArch64.Message.Arg} : Via (messageAddrs c f) 0
      (Impl.MlDsa.AArch64.Message.kabs c src len pos) (Impl.MlDsa.AArch64.Message.kabs c src len pos true) :=
    .seq .refl (via_as 0 true fun _ => rfl)
  .seq .refl (.seq a (.seq a (.seq a (.seq a (.seq (.seq .refl (via_as 1 true fun _ => rfl))
    (.seq .refl (via_as 2 true fun _ => rfl)))))))

open VG.Impl.MlDsa.AArch64.Fn (messageAddrs) in
omit hs in
private theorem signMessage_via (f : String) (b : Prog isa) (p : Params) :
    Via (messageAddrs c f) 0 (Impl.MlDsa.AArch64.Message.signMessage c f b p)
      (Impl.MlDsa.AArch64.Message.signMessage c f b p true) :=
  .seq .refl (.ite .refl (.seq .refl (.seq (.seq (muHash_via c f _)
    (.seq .refl (via_as 3 true fun _ => rfl))) .refl)))

open VG.Impl.MlDsa.AArch64.Fn (messageAddrs) in
omit hs in
private theorem verifyMessage_via (f : String) (b : Prog isa) (p : Params) :
    Via (messageAddrs c f) 0 (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c f b p)
      (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c f b p true) :=
  .seq .refl (.ite .refl (.seq .refl (.seq (.seq (muHash_via c f _)
    (.seq .refl (via_as 3 true fun _ => rfl))) .refl)))

end Via

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
/-- `vg_mldsa<n>_keygen` over `v`, as emitted. -/
theorem keyGen {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {f : String} {fs : List String}
    (ha : keyGenAddrs v.callee p = f :: fs)
    (hF : 16 + Impl.Sha3.AArch64.frameDS (keyGenAddrs v.callee p).length 0 = 80) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee p)
      (keyGenContract p ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (f :: fs)) (80)) 32 := by
  obtain ⟨hs, hd⟩ := keyGen_sd v.callee (perm_side v) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
    (blocks_side v) (blocks_depth v) hp
  have hv := Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_verified v hp
  have hF' : Impl.Sha3.AArch64.frameDS (keyGenAddrs v.callee p).length 0 < 4096 := by omega
  have hsat := Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_sat hp (.inr rfl)
  have hsat' : (keyGenContract p (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts)
      (16 + Impl.Sha3.AArch64.frameDS (keyGenAddrs v.callee p).length 0)).pre
        (Proof.MlDsa.AArch64.KeyGen.Optimized.keyGenSat p) := by rw [hF]; exact hsat
  have hlen : 8 * (keyGenAddrs v.callee p).length ≤ 64 := by
    have := Proof.Sha3.AArch64.frameDS_ge (keyGenAddrs v.callee p).length 0
    omega
  have hvia := keyGen_via v.callee hp
  have hr := Proof.Sha3.AArch64.Verified.via (L := keyGenAddrs v.callee p)
    (Proof.Sha3.AArch64.Verified.dL_nil hv) hvia (Proof.Sha3.AArch64.okI_of_sideAll hs) (by omega)
    ⟨_, Proof.Sha3.AArch64.f_bodyPreK (R := []) (by simp) (Nat.le_of_ble_eq_true rfl) rfl hF'
      (s := Proof.MlDsa.AArch64.KeyGen.Optimized.keyGenSat p) (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h) hsat'⟩
  have he := Proof.Sha3.AArch64.Verified.entryS
    (name := s!"vg_mldsa{10 * p.k + p.ℓ}_keygen_core")
    (R := []) (f := f) (fs := fs) ha (by simp) hr (Nat.le_of_ble_eq_true rfl) rfl hF'
    (by rw [hvia.depth]; omega)
    (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h)
    (fun vs m₁ m₂ m' x hlen hb h => by
      match vs, hlen with
      | [seed, pk, sk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have h' : Outcome (fun b => keyGenInternal p b (Spec.Sha3.bytesAt m₁ seed 32)) x
          (Spec.Sha3.bytesAt m' pk p.pkLen, Spec.Sha3.bytesAt m' sk p.skLen) := h
        rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.1] at h'
        exact h')
    (fun vs m m₁ m₂ x hlen _ hb h => by
      match vs, hlen with
      | [seed, pk, sk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have h' : Outcome (fun b => keyGenInternal p b (Spec.Sha3.bytesAt m seed 32)) x
          (Spec.Sha3.bytesAt m₁ pk p.pkLen, Spec.Sha3.bytesAt m₁ sk p.skLen) := h
        rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.2.1, ← Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1] at h'
        exact h')
    (Proof.Sha3.AArch64.sat_fnsA ⟨_, hsat'⟩)
    (fun vs m₁ m₂ hlen hb => by
      match vs, hlen with
      | [seed, pk, sk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e : Spec.Sha3.bytesAt m₂ seed 32 = Spec.Sha3.bytesAt m₁ seed 32 :=
          Scrub.bytesAt_of (Nat.le_refl _) hb.1
        exact (congrArg (keyGenLeak p) e).symm)
  exact Proof.Sha3.AArch64.verifiedScrubbedEntryS AArch64.Scrub.clearAll_wf (AArch64.Scrub.clearAll_keeps _) hvia (hF ▸ he)
    (let h := Scrub.keyGenOk_consts p (80) _ _ (by decide)
     ⟨h.sp, h.post, fun _ _ hp => h.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩) (by decide)
    (by omega) hs (by decide) (fun s₁ s₂ hp m hm => (Proof.Sha3.AArch64.pub_fnsA hp).2 m (ha ▸ hm))

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
theorem keyGen44 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa44)
      (keyGenContract mlDsa44 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa44)) 80) 32 :=
  keyGen v (.inl rfl) rfl (by rw [show (keyGenAddrs v.callee mlDsa44).length = 6 from rfl]; decide)

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
theorem keyGen65 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa65)
      (keyGenContract mlDsa65 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa65)) 80) 32 :=
  keyGen v (.inr (.inl rfl)) rfl (by rw [show (keyGenAddrs v.callee mlDsa65).length = 5 from rfl]; decide)

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
theorem keyGen87 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa87)
      (keyGenContract mlDsa87 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa87)) 80) 32 :=
  keyGen v (.inr (.inr rfl)) rfl (by rw [show (keyGenAddrs v.callee mlDsa87).length = 6 from rfl]; decide)

open VG.Proof.MlDsa.AArch64.PreparedKey (rawSignK rawVerifyK messageSignK messageVerifyK)

/-- `vg_<module>_sign` (or `_sign_prepared`) over `v`, as emitted. -/
theorem sign {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee p module prepared)
      (rawSignK p prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) 32 := by
  obtain ⟨hs, hd⟩ := sign_sd v.callee (perm_side v) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
    (blocks_side v) (blocks_depth v) hp
    (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) prepared
  cases prepared
  · exact verifiedScrubbedClearAllC (Proof.MlDsa.AArch64.PreparedKey.sign_entry_verified v hp _ false)
      (Scrub.signPairedOk p) (by decide) (Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide)) hs (by decide)
  · exact verifiedScrubbedClearAllC (Proof.MlDsa.AArch64.PreparedKey.sign_entry_verified v hp _ true)
      (Scrub.preparedSignPairedOk p) (by decide) (Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide)) hs (by decide)

/-- `vg_<module>_verify` (or `_verify_prepared`) over `v`, as emitted. -/
theorem verify {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee p module prepared)
      (rawVerifyK p prepared Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi) 32 := by
  obtain ⟨hs, hd⟩ := verify_sd v.callee (perm_side v) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
    (blocks_side v) (blocks_depth v) hp
    (s!"vg_{module}_verify_with_cache" ++ v.callee.fnSuffix) prepared
  cases prepared
  · exact verifiedScrubbedClearAllC (Proof.MlDsa.AArch64.PreparedKey.verify_entry_verified v hp _ false)
      (Scrub.verifySelectedOk p) (by decide) (Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide)) hs (by decide)
  · exact verifiedScrubbedClearAllC (Proof.MlDsa.AArch64.PreparedKey.verify_entry_verified v hp _ true)
      (Scrub.preparedVerifySelectedOk p) (by decide) (Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide)) hs (by decide)

/-- A message's function as emitted: the entry of the code of which `c` is the
form that calls functions by name. -/
private theorem messageEntry {sg : Sig} {pre : Curry (sg.words abi.ptrBits) (Mem → Prop)}
    {post : sg.Post abi.ptrBits} {leak : Option (Curry (sg.words abi.ptrBits) (Mem → List Nat))}
    {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {cl : Impl.Sha3.AArch64.Callee} {f name : String} {c c' : Prog isa}
    (hv : Verified target c (sg.contract (abi.withConsts (c₀ :: cs)) pre post true 64 leak))
    (hsd : sideAll (fun i => !i.writesDit) c = true ∧ c.aarch64Depth ≤ 4)
    (hvia : Proof.Sha3.AArch64.Via (Impl.MlDsa.AArch64.Fn.messageAddrs cl f) 0 c c')
    (hk : (sg.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sg.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) pre vs m₁ → Curry.apply (sg.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sg.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sg.words abi.ptrBits).length →
      (Sig.bufs sg.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m m₁ x → Curry.apply (sg.words abi.ptrBits) post vs m m₂ x)
    (hleak : Sig.LeakLocal abi.ptrBits sg leak)
    (hsat : ∃ s, (sg.contract (abi.withConsts (c₀ :: cs)) pre post true 112 leak).pre s)
    (hok : Scrub.ScrubAllOk (sg.contract (abi.withConsts (c₀ :: cs)) pre post true 112 leak) 112 32) :
    VerifiedScrubbed target
      (VG.Impl.Scrub.AArch64.scrubAllC 112 32 VG.Impl.Scrub.AArch64.Clear.all
        (Impl.Sha3.AArch64.entryS (Impl.MlDsa.AArch64.Fn.messageAddrs cl f) [] name c'))
      (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (Impl.MlDsa.AArch64.Fn.messageAddrs cl f)) pre post true 112 leak) 32 := by
  obtain ⟨hs, hd⟩ := hsd
  obtain ⟨s, hs'⟩ := hsat
  have hF : Impl.Sha3.AArch64.frameDS (Impl.MlDsa.AArch64.Fn.messageAddrs cl f).length 0 = 48 := by
    rw [show (Impl.MlDsa.AArch64.Fn.messageAddrs cl f).length = 4 from rfl]; decide
  have hF' : Impl.Sha3.AArch64.frameDS (Impl.MlDsa.AArch64.Fn.messageAddrs cl f).length 0 < 4096 := by
    rw [hF]; decide
  have hsat' : (sg.contract (abi.withConsts (c₀ :: cs)) pre post true
      (64 + Impl.Sha3.AArch64.frameDS (Impl.MlDsa.AArch64.Fn.messageAddrs cl f).length 0) leak).pre s := by
    rw [hF]; exact hs'
  have hr := Proof.Sha3.AArch64.Verified.via (L := Impl.MlDsa.AArch64.Fn.messageAddrs cl f)
    (Proof.Sha3.AArch64.Verified.dL_nil hv) hvia (Proof.Sha3.AArch64.okI_of_sideAll hs)
    (by show 16 * c.aarch64Depth + 8 * 4 ≤ 32768; omega_using [hd])
    ⟨_, Proof.Sha3.AArch64.f_bodyPreK (R := []) (stack := 64) (by simp) hk hl hF' (s := s) hpre hsat'⟩
  have he := Proof.Sha3.AArch64.Verified.entryS (name := name) (R := []) (stack := 64)
    (S := Impl.MlDsa.AArch64.Fn.messageAddrs cl f) rfl (by simp) hr hk hl hF'
    (by rw [hvia.depth]; omega_using [hd]) hpre hpost hpostR (Proof.Sha3.AArch64.sat_fnsA ⟨_, hsat'⟩) hleak
  simp only [List.length_nil, hF] at he
  exact Proof.Sha3.AArch64.verifiedScrubbedEntryS AArch64.Scrub.clearAll_wf (AArch64.Scrub.clearAll_keeps _) hvia he
    ⟨hok.sp, hok.post, fun _ _ hp => hok.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩ (by decide)
    (by rw [hF]; omega_using [hd]) hs (by decide)
    (fun s₁ s₂ hp m hm => (Proof.Sha3.AArch64.pub_fnsA hp).2 m hm)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPost (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

/-- The postcondition of verifying a message's signature, of the bytes it reads. -/
private def VerifyPost (p : Params) (pk msg ctx sg : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2
  | some M' =>
    let v := fun b => verifyInternal p b pk M' sg
    (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true)

open VG.Impl.MlDsa.AArch64.Fn (messageAddrs signName verifyName)

/-- `vg_<module>_sign_message` (or `_sign_message_prepared`) over `v`, as
emitted: it calls `sign` as emitted. -/
theorem signMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee p module prepared)
      (messageSignK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module prepared))) 112) 32 := by
  have hsd := signMessage_sd v.callee (perm_side v)
    (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (blocks_side v) (blocks_depth v) hp
    (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) (signName v.callee module prepared) prepared
  have hv := Proof.MlDsa.AArch64.PreparedKey.message_sign_verified v hp (n := signName v.callee module prepared)
    (Scrub.message_sign_fn_scrub p v hp (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) prepared)
  have hsat := Proof.MlDsa.AArch64.PreparedKey.message_sign_sat hp prepared (.inr rfl)
  have hvia := signMessage_via v.callee (signName v.callee module prepared)
    (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all
      (Proof.MlDsa.AArch64.PreparedKey.signCode v p (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) prepared)) p
  rw [Proof.MlDsa.AArch64.Sign.pairedSignRootConsts_eq] at hv hsat ⊢
  cases prepared
  · refine messageEntry (sg := signMessageSig p) hv hsd hvia (Nat.le_of_ble_eq_true rfl) rfl
      (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h) ?_ ?_ ?_ hsat (Scrub.signMessageOk_consts p 112 _ _)
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e₅ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e₁, ← e₂, ← e₃, ← e₄, ← e₅] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e₁, e₂, e₃, e₄]
  · refine messageEntry (sg := preparedSignMessageSig p) hv hsd hvia (Nat.le_of_ble_eq_true rfl) rfl
      (fun vs m₁ m₂ hlen hb h => by
        match vs, hlen with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          exact Scrub.secret_congr (Scrub.agreeBuf (Scrub.sec_bytes p (Scrub.mem_of hp)) hb.1) h) ?_ ?_ ?_ hsat (Scrub.preparedSignMessageOk_consts p 112 _ _)
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e₅ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e₁, ← e₂, ← e₃, ← e₄, ← e₅] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e₁, e₂, e₃, e₄]

/-- `vg_<module>_verify_message_cached` (or `_verify_message_prepared`) over
`v`, as emitted: it calls `verify` as emitted. -/
theorem verifyMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee p module prepared)
      (messageVerifyK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (verifyName v.callee module prepared))) 112) 32 := by
  have hsd := verifyMessage_sd v.callee (perm_side v)
    (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (blocks_side v) (blocks_depth v) hp
    (s!"vg_{module}_verify_with_cache" ++ v.callee.fnSuffix) (verifyName v.callee module prepared) prepared
  have hv := Proof.MlDsa.AArch64.PreparedKey.message_verify_verified v hp (n := verifyName v.callee module prepared)
    (Scrub.message_verify_fn_scrub p v hp (s!"vg_{module}_verify_with_cache" ++ v.callee.fnSuffix) prepared)
  have hsat := Proof.MlDsa.AArch64.PreparedKey.message_verify_sat hp prepared (.inr rfl)
  have hvia := verifyMessage_via v.callee (verifyName v.callee module prepared)
    (VG.Impl.Scrub.AArch64.scrubAllC 64 32 VG.Impl.Scrub.AArch64.Clear.all
      (Proof.MlDsa.AArch64.PreparedKey.verifyCode v p (s!"vg_{module}_verify_with_cache" ++ v.callee.fnSuffix) prepared)) p
  rw [Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi, Proof.MlDsa.AArch64.Sign.signRootConsts_eq] at hv hsat
  rw [Proof.MlDsa.AArch64.Sign.signRootConsts_eq]
  cases prepared
  · refine messageEntry (sg := verifyMessageCachedSig p) hv hsd hvia (Nat.le_of_ble_eq_true rfl) rfl
      (fun vs m₁ m₂ hlen hb h => by
        match vs, hlen with
        | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
          simp only [verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          have h' : (Spec.Sha3.bytesAt m₁ tr 64) = pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
          rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1] at h'
          exact h') ?_ ?_ ?_ hsat (Scrub.verifyMessageCachedOk_consts p 112 _ _)
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        simp only [verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : VerifyPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e₁, ← e₂, ← e₃, ← e₄] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ _ h
      match vs, hlen with
      | [_, _, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        simp only [verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++
          (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e₁, e₂, e₃, e₄]
  · refine messageEntry (sg := preparedVerifyMessageSig p) hv hsd hvia (Nat.le_of_ble_eq_true rfl) rfl
      (fun vs m₁ m₂ hlen hb h => by
        match vs, hlen with
        | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
          simp only [preparedVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          have h' : PreparedPublicKey p m₁ pk ∧ (Spec.Sha3.bytesAt m₁ tr 64) = pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
          rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1] at h'
          exact ⟨Scrub.public_congr (Scrub.agreeBuf (Scrub.pub_bytes p (Scrub.mem_of hp)) hb.1) h'.1, h'.2⟩) ?_ ?_ ?_ hsat (Scrub.preparedVerifyMessageOk_consts p 112 _ _)
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        simp only [preparedVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : VerifyPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e₁, ← e₂, ← e₃, ← e₄] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ _ h
      match vs, hlen with
      | [_, _, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        simp only [preparedVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e₂ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e₄ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++
          (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e₁, e₂, e₃, e₄]

theorem sign44 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa44 "mldsa44" prepared)
      (rawSignK mlDsa44 prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) 32 :=
  sign v (.inl rfl) "mldsa44" prepared

theorem sign65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa65 "mldsa65" prepared)
      (rawSignK mlDsa65 prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) 32 :=
  sign v (.inr (.inl rfl)) "mldsa65" prepared

theorem sign87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa87 "mldsa87" prepared)
      (rawSignK mlDsa87 prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) 32 :=
  sign v (.inr (.inr rfl)) "mldsa87" prepared

theorem verify44 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa44 "mldsa44" prepared)
      (rawVerifyK mlDsa44 prepared Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi) 32 :=
  verify v (.inl rfl) "mldsa44" prepared

theorem verify65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa65 "mldsa65" prepared)
      (rawVerifyK mlDsa65 prepared Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi) 32 :=
  verify v (.inr (.inl rfl)) "mldsa65" prepared

theorem verify87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa87 "mldsa87" prepared)
      (rawVerifyK mlDsa87 prepared Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi) 32 :=
  verify v (.inr (.inr rfl)) "mldsa87" prepared

theorem signMessage44 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa44 "mldsa44" prepared)
      (messageSignK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa44" prepared))) 112) 32 :=
  signMessage v (.inl rfl) "mldsa44" prepared

theorem signMessage65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa65 "mldsa65" prepared)
      (messageSignK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa65" prepared))) 112) 32 :=
  signMessage v (.inr (.inl rfl)) "mldsa65" prepared

theorem signMessage87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa87 "mldsa87" prepared)
      (messageSignK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa87" prepared))) 112) 32 :=
  signMessage v (.inr (.inr rfl)) "mldsa87" prepared

theorem verifyMessage44 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa44 "mldsa44" prepared)
      (messageVerifyK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (verifyName v.callee "mldsa44" prepared))) 112) 32 :=
  verifyMessage v (.inl rfl) "mldsa44" prepared

theorem verifyMessage65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa65 "mldsa65" prepared)
      (messageVerifyK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (verifyName v.callee "mldsa65" prepared))) 112) 32 :=
  verifyMessage v (.inr (.inl rfl)) "mldsa65" prepared

theorem verifyMessage87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa87 "mldsa87" prepared)
      (messageVerifyK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (verifyName v.callee "mldsa87" prepared))) 112) 32 :=
  verifyMessage v (.inr (.inr rfl)) "mldsa87" prepared

end

end VG.Proof.MlDsa.AArch64.Fn
