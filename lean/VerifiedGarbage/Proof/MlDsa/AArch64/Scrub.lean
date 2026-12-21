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
import VerifiedGarbage.Proof.Sha3.AArch64.Link
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Verified
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.MlDsa.PreparedKeyContract
public import VerifiedGarbage.Impl.MlDsa.AArch64.Fn
public import VerifiedGarbage.Impl.MlDsa.AArch64.Deterministic
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Deterministic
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
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedTableMemory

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

theorem pkTrOk {W N : Nat} (hW : 0 < W) (hN : W ≤ N) :
    ScrubAllOk (pkTrContract p abi N) W ((pkTrSig p).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := pkTrSig p) (Nat.le_of_ble_eq_true rfl) hW hN fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h


/-! ## Signing and verifying `μ` -/

/-- `ScrubAllOk` of the contract, for code that takes tables of constants. -/
theorem signOk_consts {W N : Nat} (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W) (hN : W ≤ N) :
    ScrubAllOk (signContract p (abi.withConsts (c₀ :: cs)) N) W ((signSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := signSig p) (Nat.le_of_ble_eq_true rfl) hW hN fun vs m m₁ m₂ r hlen hb h => by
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
theorem preparedSignOk_consts {W N : Nat} (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (hW : 0 < W) (hN : W ≤ N) :
    ScrubAllOk (preparedSignContract p (abi.withConsts (c₀ :: cs)) N) W ((preparedSignSig p).retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := preparedSignSig p) (Nat.le_of_ble_eq_true rfl) hW hN fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [Spec.MlDsa.preparedSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      show Outcome (fun b => signMu p b (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
        (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

open VG.Proof.MlDsa.AArch64.PreparedKey (rawSignK)

theorem signPairedOk (prepared : Bool) {W : Nat} (hW : 0 < W) (hN : W ≤ 144) : ScrubAllOk
    (rawSignK p prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) W 32 := by
  rw [rawSignK, Proof.MlDsa.AArch64.Sign.pairedSignRootConsts_eq]
  cases prepared
  · exact signOk_consts p _ _ hW hN
  · exact preparedSignOk_consts p _ _ hW hN

/-- The stack signing a message representative takes, and cleans up: Go's has no frame record of its own. -/
abbrev signW (fr : Impl.Frame.AArch64.Frames) : Nat := if fr = .go then 96 else 144

theorem signW_ok (fr : Impl.Frame.AArch64.Frames) : 0 < signW fr ∧ signW fr < 4096 ∧ signW fr % 16 = 0 := by cases fr <;> decide
theorem signW_le (fr : Impl.Frame.AArch64.Frames) : signW fr ≤ 144 := by cases fr <;> decide

/-- The depth of the frames of signing with its cleanup is that without. -/
theorem depth_sign {c : Prog isa} {fr : Impl.Frame.AArch64.Frames} (cl : VG.Impl.Scrub.AArch64.Clear)
    (h : c.aarch64Depth ≤ (if fr = .go then 5 else 8) + 1) :
    (VG.Impl.Scrub.AArch64.scrubAllC (signW fr) 32 cl c).aarch64Depth ≤ (if fr = .go then 5 else 8) + 1 := by
  have h' := depth_scrubAllC (cl := cl) (rb := 32) (c := c) (W := signW fr)
    (Nat.le_trans (Nat.mul_le_mul_left 16 h) (by cases fr <;> decide))
  cases fr <;> simp only [signW, reduceCtorEq, ↓reduceIte] at h' ⊢ <;> omega_using [h']

/-! ## The entries the message functions call -/

/-- The message functions call the entries as emitted, scrubbed whole: that
code keeps `Message.DLe 9`, its frame of 144 bytes being 9 units, whatever
registers it clears. -/
theorem dle_scrubAll {c : Prog VG.AArch64.isa} (cl : VG.Impl.Scrub.AArch64.Clear) (fr : Impl.Frame.AArch64.Frames)
    (h : VG.Proof.MlDsa.AArch64.Message.DLe 9 c) :
    VG.Proof.MlDsa.AArch64.Message.DLe 9 (VG.Impl.Scrub.AArch64.scrubAllC (signW fr) 32 cl c) := by
  refine ⟨?_, ?_⟩
  · have hl := h.le
    have ht := depth_scrubTail (signW fr)
    have hW := signW_le fr
    rw [scrubAllC_eq (signW_ok fr)]
    simp only [VG.Impl.Scrub.AArch64.withRet, Code.aarch64Depth, depth_clearCode]
    omega_using [hl, ht, hW]
  have hn := h.nd
  have hcc : (VG.Impl.Scrub.AArch64.clearCode true cl).all (fun i => !i.touchesDit) = true :=
    all_of_recAll (recAll_of_sideAll
      (sideAll_clearCode (.inl rfl) rfl rfl (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl)) (depth_clearCode ..)
  rw [scrubAllC_eq (signW_ok fr)]
  simp only [VG.Impl.Scrub.AArch64.withRet, Code.all, hn, hcc,
    Bool.true_and]
  cases fr <;> decide

open VG.Proof.MlDsa.AArch64.PreparedKey (MessageSignFn message_sign_fn)

/-- What a message signing function calls: the signing entry, scrubbed whole. -/
theorem message_sign_fn_scrub (v : Proof.Sha3.AArch64.Permutation) (hp : Proof.MlDsa.AArch64.Sign.Ok3 p)
    (name : String) (prepared : Bool) :
    MessageSignFn p prepared
      (VG.Impl.Scrub.AArch64.scrubAllC (signW v.callee.frames) 32 VG.Impl.Scrub.AArch64.Clear.all
        (Proof.MlDsa.AArch64.PreparedKey.signCode v p name prepared)) := by
  obtain h := message_sign_fn v hp name prepared
  exact ⟨Verified.scrubAllC clearAll_wf h.ver (signW_ok _) (by decide)
    (signPairedOk p prepared (signW_ok _).1 (signW_le _)), dle_scrubAll _ _ h.dle⟩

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

theorem preparePublicOk {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {W N : Nat}
    (hW : 0 < W) (hN : W ≤ N) :
    ScrubAllOk (preparePublicKeyContract p abi N) W ((preparePublicKeySig p).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := preparePublicKeySig p) (Nat.le_of_ble_eq_true rfl) hW hN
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

theorem prepareSecretOk {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {W N : Nat}
    (hW : 0 < W) (hN : W ≤ N) :
    ScrubAllOk (prepareSecretKeyContract p abi N) W ((prepareSecretKeySig p).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := prepareSecretKeySig p) (Nat.le_of_ble_eq_true rfl) hW hN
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
theorem preparePublicSide {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Impl.Frame.AArch64.Frames) :
    scrubSide (Impl.Sha3.AArch64.link fr (Impl.MlDsa.AArch64.PreparedKey.preparePublic p))
      (if fr = .go then 80 else 96) 0 Impl.MlDsa.AArch64.Fn.preparePublicClear [] = true := by
  have e : ([mlDsa44, mlDsa65, mlDsa87].all fun p => ([.go, .rust] : List Impl.Frame.AArch64.Frames).all fun fr =>
      scrubSide (Impl.Sha3.AArch64.link fr (Impl.MlDsa.AArch64.PreparedKey.preparePublic p))
        (if fr = .go then 80 else 96) 0 Impl.MlDsa.AArch64.Fn.preparePublicClear []) = true := by lit_decide
  exact List.all_eq_true.mp (List.all_eq_true.mp e p (mem_of hp)) fr (by cases fr <;> decide)

/-- Of preparing a signing key. -/
theorem prepareSecretSide {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Impl.Frame.AArch64.Frames) :
    scrubSide (Impl.Sha3.AArch64.link fr (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p))
      (if fr = .go then 80 else 96) 0 Impl.MlDsa.AArch64.Fn.prepareSecretClear [] = true := by
  have e : ([mlDsa44, mlDsa65, mlDsa87].all fun p => ([.go, .rust] : List Impl.Frame.AArch64.Frames).all fun fr =>
      scrubSide (Impl.Sha3.AArch64.link fr (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p))
        (if fr = .go then 80 else 96) 0 Impl.MlDsa.AArch64.Fn.prepareSecretClear []) = true := by lit_decide
  exact List.all_eq_true.mp (List.all_eq_true.mp e p (mem_of hp)) fr (by cases fr <;> decide)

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
    scrubSide (Impl.Sha3.AArch64.link v.callee.frames (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p))
      (if v.callee.frames = .go then 48 else 80) 0
      (Impl.MlDsa.AArch64.Fn.pkTrOwn.union v.callee.clear) [] = true := by
  refine scrubSide_union (by cases v.callee.frames <;> decide) ?_ (by decide)
    ((Proof.Sha3.AArch64.sideAll_link _ _).trans (pkTr_all v.callee p (sideAll_union_left (pkTr_own p))
      (absorbWith_side v (by decide)) (padWith_side v (by decide)) (squeezeWith_side v (by decide)))) (by decide)
  suffices h : (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p).aarch64Depth ≤ (if v.callee.frames = .go then 2 else 3) + 1 by
    rw [Proof.Sha3.AArch64.depth_link]
    cases hg : v.callee.frames <;> simp only [hg, reduceCtorEq, ↓reduceIte] at h ⊢ <;> omega_using [h]
  simp only [Impl.MlDsa.AArch64.PkTr.pkTrWith, Impl.MlDsa.AArch64.KeyGen.shake256With,
    Impl.MlKem.AArch64.hashWith, Impl.MlKem.AArch64.hashFromWith, Impl.MlKem.AArch64.absorbsWith, Impl.MlKem.AArch64.squeezesWith, Impl.Sha3.AArch64.callAs,
    Code.aarch64Depth]
  have := v.absorb_depthOf; have := v.pad_depthOf; have := v.squeeze_depthOf
  omega

end VG.Proof.MlDsa.AArch64.Scrub

/-! ## The functions

Of preparing a key, and of `vg_mldsa*_pk_tr` with the implementation `v` of
the permutation: the code that is emitted (`Impl.MlDsa.AArch64.Fn`) meets the
function's contract in constant time and returns without secret residue. -/

namespace VG.Proof.MlDsa.AArch64.Fn

open VG.AArch64 VG.AArch64.Scrub VG.Spec.MlDsa

/-- Code in `link` with its cleanup, of a function that takes no table of constants. -/
private theorem linkedLeaf {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {n W : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {c : Prog isa} {fr : Impl.Frame.AArch64.Frames}
    {cl : Impl.Scrub.AArch64.Clear} (hv : Verified target c (sig.contract abi pre post wa n leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hW : 0 < W)
    (hok : ScrubAllOk (sig.contract abi pre post wa n leak) 16 0)
    (hok' : ScrubAllOk (sig.contract abi pre post wa (n + 16) leak) W 0)
    (hs : scrubSide (Impl.Sha3.AArch64.link fr c) W 0 cl [] = true)
    (hsat : ∃ s, (sig.contract abi pre post wa (n + 16) leak).pre s) :
    VerifiedScrubbed target (Impl.Scrub.AArch64.scrubAllC W 0 cl (Impl.Sha3.AArch64.link fr c))
      (sig.contract abi pre post wa (n + 16) leak) 0 := by
  have h := Proof.Sha3.AArch64.Verified.link .abi hk fr hv
    (FrameAbi.abi.kept_of_scrub hk (Nat.le_refl _) hok.scrubOk) hsat
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  have hs' := hs
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hs'
  exact ⟨Verified.scrubAllCOfV h hok' hs,
    noResidue_scrubAllC hwf hkp h ⟨hW, hs'.1.1.1.1.1.1.1, hs'.1.1.1.1.1.1.2⟩ hok'.room
      hs'.1.1.1.1.1.2 hdit (fun _ _ _ n hn => absurd (of_decide_eq_true (List.all_eq_true.mp hs'.1.1.1.1.2 n hn)) (by simp [tableFns])) hrb,
    (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAllC hdit hok'.room (depth_of_side hs)⟩

theorem preparePublic {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Impl.Frame.AArch64.Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic p fr) (preparePublicKeyContract p abi 96) 0 :=
  linkedLeaf (sig := preparePublicKeySig p) (n := 80)
    (Proof.MlDsa.AArch64.PreparedKey.preparePublic_verified p hp) (Nat.le_of_ble_eq_true rfl) (by cases fr <;> decide)
    (Scrub.preparePublicOk hp (by decide) (by decide)) (Scrub.preparePublicOk hp (by cases fr <;> decide) (by cases fr <;> decide))
    (Scrub.preparePublicSide hp fr) (Proof.MlDsa.AArch64.PreparedKey.public_sat hp)

theorem preparePublic44 (fr : Impl.Frame.AArch64.Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa44 fr) (preparePublicKeyContract mlDsa44 abi 96) 0 :=
  preparePublic (.inl rfl) fr

theorem preparePublic65 (fr : Impl.Frame.AArch64.Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa65 fr) (preparePublicKeyContract mlDsa65 abi 96) 0 :=
  preparePublic (.inr (.inl rfl)) fr

theorem preparePublic87 (fr : Impl.Frame.AArch64.Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa87 fr) (preparePublicKeyContract mlDsa87 abi 96) 0 :=
  preparePublic (.inr (.inr rfl)) fr

theorem prepareSecret {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Impl.Frame.AArch64.Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret p fr) (prepareSecretKeyContract p abi 96) 0 :=
  linkedLeaf (sig := prepareSecretKeySig p) (n := 80)
    (Proof.MlDsa.AArch64.PreparedKey.prepareSecret_verified p hp) (Nat.le_of_ble_eq_true rfl) (by cases fr <;> decide)
    (Scrub.prepareSecretOk hp (by decide) (by decide)) (Scrub.prepareSecretOk hp (by cases fr <;> decide) (by cases fr <;> decide))
    (Scrub.prepareSecretSide hp fr) (Proof.MlDsa.AArch64.PreparedKey.secret_sat hp)

theorem prepareSecret44 (fr : Impl.Frame.AArch64.Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa44 fr) (prepareSecretKeyContract mlDsa44 abi 96) 0 :=
  prepareSecret (.inl rfl) fr

theorem prepareSecret65 (fr : Impl.Frame.AArch64.Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa65 fr) (prepareSecretKeyContract mlDsa65 abi 96) 0 :=
  prepareSecret (.inr (.inl rfl)) fr

theorem prepareSecret87 (fr : Impl.Frame.AArch64.Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa87 fr) (prepareSecretKeyContract mlDsa87 abi 96) 0 :=
  prepareSecret (.inr (.inr rfl)) fr

private theorem pkTrOf (v : Proof.Sha3.AArch64.Permutation) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee p) (pkTrContract p abi 80) 0 :=
  linkedLeaf (sig := pkTrSig p) (n := 64)
    (Proof.MlDsa.AArch64.PkTr.pkTr_verified v _ hp) (Nat.le_of_ble_eq_true rfl) (by cases v.callee.frames <;> decide)
    (Scrub.pkTrOk _ (by decide) (by decide)) (Scrub.pkTrOk _ (by cases v.callee.frames <;> decide) (by cases v.callee.frames <;> decide))
    (Scrub.pkTr_side v _) ⟨_, Proof.MlDsa.AArch64.PkTr.pkTrSat_pre hp (by decide)⟩

theorem pkTr44 (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa44) (pkTrContract mlDsa44 abi 80) 0 :=
  pkTrOf v (.inl rfl)

theorem pkTr65 (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa65) (pkTrContract mlDsa65 abi 80) 0 :=
  pkTrOf v (.inr (.inl rfl))

theorem pkTr87 (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa87) (pkTrContract mlDsa87 abi 80) 0 :=
  pkTrOf v (.inr (.inr rfl))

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
private abbrev holed (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps : Bool) (fr : Impl.Frame.AArch64.Frames) (ts : Bool := false) :
    Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, none, sfx, ts, fr⟩

@[inherit_doc holed]
private abbrev holedB (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps : Bool) (fr : Impl.Frame.AArch64.Frames) (ts : Bool := false) :
    Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, some ("", .seq (.block []) (.block [])), sfx, ts, fr⟩

/-- The depth of the permutation's frames, and of its function for whole blocks: Go's save no frame record. -/
private abbrev pmD (fr : Impl.Frame.AArch64.Frames) : Nat := if fr = .go then 2 else 3

/-- What `side_depth_of_fill2` needs of the closed code `e`. -/
private noncomputable def sdB (fr : Impl.Frame.AArch64.Frames) (e : Prog isa) (d : Nat) : Bool :=
  sideAll (fun i => !i.writesDit) e && Nat.ble (Code.aarch64Depth2 (pmD fr) (pmD fr) e) d

/-- The depth of the frames of key generation, and of the code that signs and verifies: Go's functions have no
frame records but those that take the place of a saved link register. -/
private abbrev kgD (fr : Impl.Frame.AArch64.Frames) : Nat := if fr = .go then 3 else 5

@[inherit_doc kgD]
private abbrev wcD (fr : Impl.Frame.AArch64.Frames) : Nat := if fr = .go then 5 else 8

/-- The depth of the frames of the hash of a message. -/
private abbrev muD (fr : Impl.Frame.AArch64.Frames) : Nat := if fr = .go then 4 else 5

private noncomputable def sdP (c : Impl.Sha3.AArch64.Callee) (p : Params) : Bool :=
  sdB c.frames (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) (kgD c.frames) && (
  sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) p) (wcD c.frames) &&
  sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) (wcD c.frames))

private noncomputable def sdC (c : Impl.Sha3.AArch64.Callee) : Bool :=
  (sdP c mlDsa44 && (sdP c mlDsa65 && sdP c mlDsa87)) &&
  (sdB c.frames (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)) (muD c.frames) &&
   sdB c.frames (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)) (muD c.frames))

/-- Signing with three states at a time (`Callee.threeStates`), which no other function has. -/
private noncomputable def sdT (c : Impl.Sha3.AArch64.Callee) : Bool :=
  sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa44) (wcD c.frames) && (
  sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa65) (wcD c.frames) &&
  sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa87) (wcD c.frames))

/-- The code of every function, in one evaluation: the functions, the parameter sets and the kinds
of backend share most of it, which the kernel generates once. -/
private theorem sd_all (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (fr : Impl.Frame.AArch64.Frames) :
    (((sdC (holed sfx cl false fr) && sdC (holed sfx cl true fr)) &&
      (sdC (holedB sfx cl false fr) && sdC (holedB sfx cl true fr))) &&
      (sdT (holed sfx cl true fr true) && sdT (holedB sfx cl true fr true))) = true := by
  cases fr <;> kernel_rfl

private theorem sdB_spec {fr : Impl.Frame.AArch64.Frames} {e : Prog isa} {d : Nat} (h : sdB fr e d = true) :
    sideAll (fun i => !i.writesDit) e = true ∧ Nat.ble (Code.aarch64Depth2 (pmD fr) (pmD fr) e) d = true :=
  (Bool.and_eq_true _ _).mp h

private theorem sdC_ok (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps : Bool) (fr : Impl.Frame.AArch64.Frames) :
    sdC (holed sfx cl ps fr) = true ∧ sdC (holedB sfx cl ps fr) = true := by
  have h := sd_all sfx cl fr
  simp only [Bool.and_eq_true] at h
  cases ps
  · exact ⟨h.1.1.1, h.1.2.1⟩
  · exact ⟨h.1.1.2, h.1.2.2⟩

private theorem sdT_params {c : Impl.Sha3.AArch64.Callee} (h : sdT c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) p) (wcD c.frames) = true := by
  simp only [sdT, Bool.and_eq_true] at h
  rcases hp with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

private theorem sdC_params {c : Impl.Sha3.AArch64.Callee} (h : sdC c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB c.frames (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) (kgD c.frames) = true ∧
    sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c (Impl.MlDsa.AArch64.Fn.signPrims c) p) (wcD c.frames) = true ∧
    sdB c.frames (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) (wcD c.frames) = true := by
  simp only [sdC, sdP, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  rcases hp with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

/-- The same of signing, of either kind. -/
private theorem sdS_ok (sfx : String) (cl : Impl.Scrub.AArch64.Clear) (ps : Bool) (fr : Impl.Frame.AArch64.Frames) (ts : Bool) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB fr (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holed sfx cl ps fr (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holed sfx cl ps fr (ps && ts))) p) (wcD fr) = true ∧
    sdB fr (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holedB sfx cl ps fr (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holedB sfx cl ps fr (ps && ts))) p) (wcD fr) = true := by
  have h := sdC_ok sfx cl ps fr
  have hT := sd_all sfx cl fr
  simp only [Bool.and_eq_true] at hT
  cases ps
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  cases ts
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  · exact ⟨sdT_params hT.2.1 hp, sdT_params hT.2.2 hp⟩

private theorem sdC_muHash {c : Impl.Sha3.AArch64.Callee} (h : sdC c = true) {tr : Impl.MlDsa.AArch64.Message.Arg}
    (htr : tr = .slotOff Impl.MlDsa.AArch64.Message.fKey 64 ∨ tr = .slot Impl.MlDsa.AArch64.Message.fRnd) :
    sdB c.frames (Impl.MlDsa.AArch64.Message.muHash c tr) (muD c.frames) = true := by
  simp only [sdC, Bool.and_eq_true] at h
  rcases htr with rfl | rfl
  · exact h.2.1
  · exact h.2.2

private theorem keyGen_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth ≤ pmD c.frames)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ pmD c.frames) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) = true ∧
      (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p).aarch64Depth ≤ kgD c.frames := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts, fr⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps fr).1 hp).1
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith (holed sfx cl ps fr) p)
      ?_ hb hbd rfl (Nat.zero_le _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases fr <;> cases ps <;> kernel_rfl
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps fr).2 hp).1
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith (holedB sfx cl ps fr) p)
      ?_ hb hbd (ho bn bc rfl) (hod bn bc rfl) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases fr <;> cases ps <;> kernel_rfl

/-! The entries (`Sign.entry`, `Verify.entry`) only call the function that
works with the cached key, and the functions that take a message only hash
it (`Message.muHash`) and call an entry as emitted: so the code with holes is
evaluated of the functions with the cached key and of the hash alone, and
what holds of an entry and of a message function follows from the shape of
its code. -/

private theorem signWC_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth ≤ pmD c.frames)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ pmD c.frames) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
        (Impl.MlDsa.AArch64.Fn.signPrims c) p) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
        (Impl.MlDsa.AArch64.Fn.signPrims c) p).aarch64Depth ≤ wcD c.frames := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts, fr⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdS_ok sfx cl ps fr ts hp).1
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holed sfx cl ps fr (ps && ts))
        (Impl.MlDsa.AArch64.Fn.signPrims (holed sfx cl ps fr (ps && ts))) p)
      ?_ hb hbd rfl (Nat.zero_le _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases fr <;> cases ps <;> cases ts <;> kernel_rfl
  · have h := sdB_spec (sdS_ok sfx cl ps fr ts hp).2
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.PreparedKey.Sign.withCache (holedB sfx cl ps fr (ps && ts))
        (Impl.MlDsa.AArch64.Fn.signPrims (holedB sfx cl ps fr (ps && ts))) p)
      ?_ hb hbd (ho bn bc rfl) (hod bn bc rfl) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases fr <;> cases ps <;> cases ts <;> kernel_rfl

private theorem verifyWC_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth ≤ pmD c.frames)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ pmD c.frames) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
        (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
        (Impl.MlDsa.AArch64.KeyGen.primsWith c) p).aarch64Depth ≤ wcD c.frames := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts, fr⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps fr).1 hp).2.2
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.PreparedKey.Verify.withCache (holed sfx cl ps fr)
        (Impl.MlDsa.AArch64.KeyGen.primsWith (holed sfx cl ps fr)) p)
      ?_ hb hbd rfl (Nat.zero_le _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases fr <;> cases ps <;> kernel_rfl
  · have h := sdB_spec (sdC_params (sdC_ok sfx cl ps fr).2 hp).2.2
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.PreparedKey.Verify.withCache (holedB sfx cl ps fr)
        (Impl.MlDsa.AArch64.KeyGen.primsWith (holedB sfx cl ps fr)) p)
      ?_ hb hbd (ho bn bc rfl) (hod bn bc rfl) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases hp with rfl | rfl | rfl <;> cases fr <;> cases ps <;> kernel_rfl

private theorem muHash_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth ≤ pmD c.frames)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ pmD c.frames) {tr : Impl.MlDsa.AArch64.Message.Arg}
    (htr : tr = .slotOff Impl.MlDsa.AArch64.Message.fKey 64 ∨ tr = .slot Impl.MlDsa.AArch64.Message.fRnd) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Message.muHash c tr) = true ∧
      (Impl.MlDsa.AArch64.Message.muHash c tr).aarch64Depth ≤ muD c.frames := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts, fr⟩
  rcases ao with _ | ⟨bn, bc⟩
  · have h := sdB_spec (sdC_muHash (sdC_ok sfx cl ps fr).1 htr)
    refine side_depth_of_fill2 (a := .call n code) (b := .block []) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.Message.muHash (holed sfx cl ps fr) tr)
      ?_ hb hbd rfl (Nat.zero_le _) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases htr with rfl | rfl <;> cases fr <;> cases ps <;> kernel_rfl
  · have h := sdB_spec (sdC_muHash (sdC_ok sfx cl ps fr).2 htr)
    refine side_depth_of_fill2 (a := .call n code) (b := .call bn bc) (da := pmD fr) (db := pmD fr)
      (e := Impl.MlDsa.AArch64.Message.muHash (holedB sfx cl ps fr) tr)
      ?_ hb hbd (ho bn bc rfl) (hod bn bc rfl) h.1 (Nat.le_of_ble_eq_true h.2)
    rcases htr with rfl | rfl <;> cases fr <;> cases ps <;> kernel_rfl

private theorem signEntry_sd {fr : Impl.Frame.AArch64.Frames} {name : String} {code : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) {d : Nat}
    (h : sideAll (fun i => !i.writesDit) code = true ∧ code.aarch64Depth ≤ d) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Sign.entry fr name code p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry fr name code p prepared).aarch64Depth ≤ d + 1 := by
  refine ⟨?_, ?_⟩
  · have hb : sideAll (fun i => !i.writesDit)
        (Impl.MlDsa.AArch64.PreparedKey.Sign.entry fr name (.block []) p prepared) = true := by
      rcases hp with rfl | rfl | rfl <;> cases fr <;> cases prepared <;> kernel_rfl
    cases fr
    · simp only [Impl.MlDsa.AArch64.PreparedKey.Sign.entry, Impl.Sha3.AArch64.Stream.linkFrame, sideAll_framed,
        sideAll, Bool.and_eq_true] at hb ⊢
      exact ⟨hb.1, h.1⟩
    · simp only [Impl.MlDsa.AArch64.PreparedKey.Sign.entry, Impl.Sha3.AArch64.Stream.linkFrame,
        Impl.StackScratch.AArch64.saving, sideAll, Bool.and_eq_true] at hb ⊢
      simp only [hb, h.1, and_self]
  · rw [Impl.MlDsa.AArch64.PreparedKey.Sign.entry, Proof.Sha3.AArch64.linkFrame_depth]
    simp only [Code.aarch64Depth, Nat.zero_max]
    exact Nat.add_le_add_right h.2 1

private theorem verifyEntry_sd {fr : Impl.Frame.AArch64.Frames} {name : String} {code : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) {d : Nat}
    (h : sideAll (fun i => !i.writesDit) code = true ∧ code.aarch64Depth ≤ d) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name code p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name code p prepared).aarch64Depth ≤ d + 1 := by
  refine ⟨?_, ?_⟩
  · have hb : sideAll (fun i => !i.writesDit)
        (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name (.block []) p prepared) = true := by
      rcases hp with rfl | rfl | rfl <;> cases fr <;> cases prepared <;> kernel_rfl
    cases fr
    · simp only [Impl.MlDsa.AArch64.PreparedKey.Verify.entry, Impl.Sha3.AArch64.Stream.linkFrame, sideAll_framed,
        sideAll, Bool.and_eq_true] at hb ⊢
      exact ⟨hb.1, h.1⟩
    · simp only [Impl.MlDsa.AArch64.PreparedKey.Verify.entry, Impl.Sha3.AArch64.Stream.linkFrame,
        Impl.StackScratch.AArch64.saving, sideAll, Bool.and_eq_true] at hb ⊢
      simp only [hb, h.1, and_self]
  · rw [Impl.MlDsa.AArch64.PreparedKey.Verify.entry, Proof.Sha3.AArch64.linkFrame_depth]
    simp only [Code.aarch64Depth, Nat.zero_max]
    exact Nat.add_le_add_right h.2 1

private theorem signMessage_of {c : Impl.Sha3.AArch64.Callee} {n : String} {f : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {d : Nat}
    (hm : sideAll (fun i => !i.writesDit)
        (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)) = true ∧
      (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)).aarch64Depth ≤ d)
    (hf : sideAll (fun i => !i.writesDit) f = true ∧ f.aarch64Depth ≤ d) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Message.signMessage c n f p) = true ∧
      (Impl.MlDsa.AArch64.Message.signMessage c n f p).aarch64Depth ≤ d := by
  have hb : sideAll (fun i => !i.writesDit)
      (Impl.MlDsa.AArch64.Message.signMessage (holed "" ⟨[], [], []⟩ false .rust) n (.block []) p) = true := by
    rcases hp with rfl | rfl | rfl <;> kernel_rfl
  refine ⟨?_, ?_⟩
  · simp only [Impl.MlDsa.AArch64.Message.signMessage, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, sideAll, Bool.and_eq_true] at hb ⊢
    simp only [hb, hm.1, hf.1, and_self]
  · simp only [Impl.MlDsa.AArch64.Message.signMessage, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, Code.aarch64Depth, Nat.max_le, Nat.zero_le, true_and, and_true]
    exact ⟨hm.2, hf.2⟩

private theorem sign_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth ≤ pmD c.frames)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ pmD c.frames) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (name : String) (prepared : Bool) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Sign.entry c.frames name
        (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
          (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry c.frames name
        (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
          (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared).aarch64Depth ≤ wcD c.frames + 1 :=
  signEntry_sd hp prepared (signWC_sd c hb hbd ho hod hp)

private theorem verify_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth ≤ pmD c.frames)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ pmD c.frames) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (name : String) (prepared : Bool) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.PreparedKey.Verify.entry c.frames name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
          (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared) = true ∧
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry c.frames name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache c
          (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared).aarch64Depth ≤ wcD c.frames + 1 :=
  verifyEntry_sd hp prepared (verifyWC_sd c hb hbd ho hod hp)

/-- No instruction of verification's entry, in the form that calls functions
by name, touches PSTATE.DIT. -/
private theorem verifyEntry_nd (v : Proof.Sha3.AArch64.Permutation) (p : Params) (name : String) (prepared : Bool) :
    (Impl.MlDsa.AArch64.PreparedKey.Verify.entry v.callee.frames name
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache v.callee
        (Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) p prepared).all (fun i => !i.touchesDit) = true := by
  rw [Impl.MlDsa.AArch64.PreparedKey.Verify.entry, Proof.Sha3.AArch64.linkFrame_noDit]
  simp only [Code.all, (Proof.MlDsa.AArch64.PreparedKey.verify_withCache_dle v p).nd, Bool.and_true]
  split <;> simp only [List.all_append, VG.Proof.MlDsa.AArch64.lea_noDit, VG.Proof.MlDsa.AArch64.movV_noDit] <;> rfl

private theorem signMessage_sd (c : Impl.Sha3.AArch64.Callee)
    (hb : sideAll (fun i => !i.writesDit) c.code = true) (hbd : c.code.aarch64Depth ≤ pmD c.frames)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true)
    (hod : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ pmD c.frames) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (name name' : String) (prepared : Bool) :
    sideAll (fun i => !i.writesDit) (Impl.MlDsa.AArch64.Message.signMessage c name'
        (VG.Impl.Scrub.AArch64.scrubAllC (Scrub.signW c.frames) 32 VG.Impl.Scrub.AArch64.Clear.all (Impl.MlDsa.AArch64.PreparedKey.Sign.entry c.frames name
          (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
            (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared)) p) = true ∧
      (Impl.MlDsa.AArch64.Message.signMessage c name'
        (VG.Impl.Scrub.AArch64.scrubAllC (Scrub.signW c.frames) 32 VG.Impl.Scrub.AArch64.Clear.all (Impl.MlDsa.AArch64.PreparedKey.Sign.entry c.frames name
          (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache c
            (Impl.MlDsa.AArch64.Fn.signPrims c) p) p prepared)) p).aarch64Depth ≤ wcD c.frames + 1 := by
  obtain ⟨hs, hd⟩ := sign_sd c hb hbd ho hod hp name prepared
  obtain hm := muHash_sd c hb hbd ho hod (.inl rfl)
  exact signMessage_of hp ⟨hm.1, Nat.le_trans hm.2 (by cases c.frames <;> decide)⟩ ⟨sideAll_scrubAllC hs, Scrub.depth_sign _ hd⟩

/-! ### Code that calls a function that calls others by their addresses

`vg_<module>_verify_message_cached` calls `vg_<module>_verify` as emitted,
which calls the functions of `verifyAddrs` by their addresses: so its code
calls functions indirectly, which `sideAll` does not admit. What the cleanup
and `Verified.via` need of it is then stated as it is: no instruction writes
PSTATE.DIT (`Code.all`), each indirect call is of one function
(`Code.okI`), and the functions it calls indirectly are those it holds the
addresses of. -/

section Indirect
open VG.Proof.Sha3.AArch64 (Via)
open VG.Impl.Scrub.AArch64

private theorem via_all {q : Instr → Bool} (hl : ∀ off, q (.ldrSp .x16 off) = true) (hb : q (.blr .x16) = true)
    {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c') (h : c.all q = true) :
    c'.all q = true := by
  induction hv with
  | refl => exact h
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop _ ih | call _ ih => exact ih h
  | frame _ _ ih =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih h.1.2⟩, h.2⟩
  | byAddr _ =>
    simp only [Impl.Sha3.AArch64.callS, Code.all, List.all_cons, List.all_nil, hl, hb, Bool.true_and,
      Bool.and_true]
    exact h

private theorem via_okI {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c')
    (h : Proof.Sha3.AArch64.Code.okI c = true) : Proof.Sha3.AArch64.Code.okI c' = true := by
  induction hv with
  | refl => exact h
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    simp only [Proof.Sha3.AArch64.Code.okI, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop _ ih | call _ ih | frame _ _ ih => exact ih h
  | byAddr _ =>
    simp only [Impl.Sha3.AArch64.callS, Proof.Sha3.AArch64.Code.okI, Bool.true_and, Bool.and_true]
    exact h

/-- `Via.inames`, for code that already calls functions of `S` indirectly. -/
private theorem via_inames {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c')
    (h : ∀ m ∈ inames c, m ∈ S) : ∀ m ∈ inames c', m ∈ S := by
  induction hv with
  | refl => exact h
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    intro m hm
    simp only [inames, List.mem_append] at hm
    exact hm.elim (iha (fun x hx => h x (List.mem_append_left _ hx)) m)
      (ihb (fun x hx => h x (List.mem_append_right _ hx)) m)
  | loop _ ih | call _ ih | frame _ _ ih => exact ih h
  | @byAddr _ n b k hk =>
    intro m hm
    simp only [Impl.Sha3.AArch64.callS, inames, List.nil_append, List.append_nil, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact List.mem_of_getElem? hk
    · exact h m hm

/-- The instructions of `entryS` around its body touch no PSTATE.DIT. -/
private theorem entryS_all {q : Instr → Bool} (hq : ∀ i, i.touchesDit = false → q i = true)
    {S : List String} {n : String} {b : Prog isa} (h : b.all q = true) :
    (Impl.Sha3.AArch64.entryS S [] n b).all q = true := by
  simp only [Impl.Sha3.AArch64.entryS, Impl.Sha3.AArch64.enterS, Impl.Sha3.AArch64.leaveDS,
    Impl.Sha3.AArch64.saveRegs, Impl.Sha3.AArch64.restoreRegs, Code.all, List.all_cons, List.all_append,
    List.all_nil, Proof.Sha3.AArch64.putAddrs_all (p := q) (fun _ => hq _ rfl) (fun _ => hq _ rfl),
    h, hq (.alloc _) rfl, hq (.free _) rfl, hq (.strSp .x30 _) rfl, hq (.ldrSp .x30 _) rfl, Bool.and_true]

open VG.Impl.Sha3.AArch64 (link viaSAt entryS frameDS)

/-- What the cleanup and the functions that call it need of the code `c`: no instruction writes PSTATE.DIT, each
indirect call is of one function, one of `S`, and its frames take at most `16 * d` bytes. -/
private structure CodeOk (S : List String) (d : Nat) (c : Prog isa) : Prop where
  noDit : recAll (fun i => !i.writesDit) c = true
  okI : Proof.Sha3.AArch64.Code.okI c = true
  names : ∀ m ∈ inames c, m ∈ S
  depth : c.aarch64Depth ≤ d

private theorem CodeOk.of_side {S : List String} {d : Nat} {c : Prog isa}
    (h : sideAll (fun i => !i.writesDit) c = true ∧ c.aarch64Depth ≤ d) : CodeOk S d c :=
  ⟨recAll_of_sideAll h.1, Proof.Sha3.AArch64.okI_of_sideAll h.1,
    fun m hm => by rw [inames_of_noIcall (noIcall_of_sideAll h.1)] at hm; exact (nomatch hm), h.2⟩

private theorem okI_link (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) :
    Proof.Sha3.AArch64.Code.okI (link fr c) = Proof.Sha3.AArch64.Code.okI c := by
  cases fr
  · simp only [link, Impl.Frame.AArch64.framed, Proof.Sha3.AArch64.Code.okI, Bool.true_and]
  · rfl

private theorem CodeOk.link {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) (fr : Impl.Frame.AArch64.Frames) :
    CodeOk S (d + if fr = .go then 0 else 1) (link fr c) :=
  ⟨(Proof.Sha3.AArch64.recAll_link _ _).trans h.noDit, (okI_link _ _).trans h.okI,
    by rw [Proof.Sha3.AArch64.inames_link]; exact h.names,
    by rw [Proof.Sha3.AArch64.depth_link]; exact Nat.add_le_add_right h.depth _⟩

/-- `c`'s entry, which calls the functions of `S` by their addresses, in a frame of `16 * F` bytes. -/
private theorem CodeOk.entryS {S : List String} {d F : Nat} {c : Prog isa} (h : CodeOk S d c) {name : String}
    (hF : frameDS S.length 0 = 16 * F) : CodeOk S (d + F) (entryS S [] name (viaSAt S 0 c)) := by
  refine ⟨Proof.Sha3.AArch64.recAll_entryS (Proof.Sha3.AArch64.via_viaSAt _ _ _) h.noDit, ?_, fun m hm => ?_, ?_⟩
  · simp only [Impl.Sha3.AArch64.entryS, Proof.Sha3.AArch64.Code.okI,
      via_okI (Proof.Sha3.AArch64.via_viaSAt _ _ _) h.okI, Bool.and_self]
  · simp only [Impl.Sha3.AArch64.entryS, inames, List.append_nil, List.nil_append] at hm
    exact via_inames (Proof.Sha3.AArch64.via_viaSAt _ _ _) h.names m hm
  · simp only [Impl.Sha3.AArch64.entryS, Code.aarch64Depth, Instr.frameUnits, List.length_nil, hF,
      (Proof.Sha3.AArch64.via_viaSAt _ _ _).depth]
    have := h.depth
    omega_using [this]

private theorem CodeOk.mono {S S' : List String} {d d' : Nat} {c : Prog isa} (h : CodeOk S d c)
    (hS : ∀ m ∈ S, m ∈ S') (hd : d ≤ d') : CodeOk S' d' c :=
  ⟨h.noDit, h.okI, fun m hm => hS m (h.names m hm), Nat.le_trans h.depth hd⟩

/-- A function's code with its cleanup, for the functions that call it. -/
private theorem CodeOk.scrub {S : List String} {d W : Nat} {c : Prog isa} (h : CodeOk S d c) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hd : 16 * d ≤ W) : CodeOk S (W / 16) (scrubAllC W 32 Clear.all c) := by
  have hco : Proof.Sha3.AArch64.Code.okI (clearCode true Clear.all) = true :=
    Proof.Sha3.AArch64.okI_of_sideAll (sideAll_clearCode (p := fun i => !i.touchesDit) (.inl rfl) rfl rfl
      (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl)
  refine ⟨recAll_scrubAllC h.noDit, ?_, fun m hm => h.names m (by rwa [inames_scrubAllC] at hm),
    (Nat.le_div_iff_mul_le (by decide)).mpr (by
      have := depth_scrubAllC (cl := Clear.all) (rb := 32) (c := c) (W := W)
        (Nat.le_trans (Nat.mul_le_mul_left 16 h.depth) hd)
      omega_using [this])⟩
  have ht : Proof.Sha3.AArch64.Code.okI (scrubTail W) = true := by unfold scrubTail; split <;> rfl
  rw [scrubAllC_eq hW]
  simp only [withRet, Proof.Sha3.AArch64.Code.okI, hco, h.okI, ht, Bool.and_self]

/-- No instruction of a function touches PSTATE.DIT, if those of the form `c` of its body do not. -/
private theorem linked_nd {S : List String} {W : Nat} {c : Prog isa} (h : c.all (fun i => !i.touchesDit) = true)
    (fr : Impl.Frame.AArch64.Frames) {name : String} (hW : (scrubTail W).all (fun i => !i.touchesDit) = true) (hW' : 0 < W ∧ W < 4096 ∧ W % 16 = 0) :
    (scrubAllC W 32 Clear.all (link fr (entryS S [] name (viaSAt S 0 c)))).all
      (fun i => !i.touchesDit) = true := by
  have hcc : (clearCode true Clear.all).all (fun i => !i.touchesDit) = true :=
    all_of_recAll (recAll_of_sideAll (sideAll_clearCode (.inl rfl) rfl rfl
      (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl))
      (depth_clearCode ..)
  have he : (link fr (entryS S [] name (viaSAt S 0 c))).all (fun i => !i.touchesDit) = true :=
    (Proof.Sha3.AArch64.noDit_link _ _).trans (entryS_all (fun _ h => by rw [h]; rfl)
      (via_all (fun _ => rfl) rfl (Proof.Sha3.AArch64.via_viaSAt _ _ _) h))
  rw [scrubAllC_eq hW']
  simp only [withRet, Code.all, he, hcc, hW, Bool.true_and]
  decide

/-- The cleanup of code that calls the functions of `S` by their addresses. -/
private theorem scrubbedFns {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {n W d : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {S : List String} {f : String} {fs : List String} {c : Prog isa} (hS : S = f :: fs)
    (h : Verified target c (sig.contract (A.withFns (f :: fs)) pre post wa n leak) ∧
      ∀ W, 0 < W → W ≤ n → ScrubAllOk (sig.contract A pre post wa n leak) W 32)
    (hc : CodeOk S d c) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * d ≤ W) (hWn : W ≤ n) :
    VerifiedScrubbed target (scrubAllC W 32 Clear.all c) (sig.contract (A.withFns (f :: fs)) pre post wa n leak) 32 := by
  subst hS
  obtain ⟨hv, hok⟩ := h
  have hok := hok W hW.1 hWn
  have hok : ScrubAllOk (sig.contract (A.withFns (f :: fs)) pre post wa n leak) W 32 :=
    ⟨hok.room, hok.post, fun _ _ hp => hok.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩
  have hdc := Nat.le_trans (Nat.mul_le_mul_left 16 hc.depth) hd
  exact ⟨Verified.scrubAllC clearAll_wf hv hW (by decide) hok,
    noResidue_scrubAllC clearAll_wf (clearAll_keeps _) hv hW hok.room hdc hc.noDit
      (fun s₁ s₂ hp m hm => (Proof.Sha3.AArch64.pub_fnsA hp).2 m (hc.names m hm)) (by decide),
    (fun ty _ h => by cases ty <;> cases h),
    fpSafe_scrubAllC hc.noDit hok.room hdc⟩

/-- Code verified for runs that agree on the addresses of `f :: fs`, which its
frame holds among those of `S`, is verified for runs that agree on `S`'s. -/
private theorem verified_dS_fns {sig : Sig} {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} {S : List String}
    {f : String} {fs : List String} (hsub : ∀ m ∈ f :: fs, m ∈ S)
    (h : Verified target c (Proof.Sha3.AArch64.Contract.dS S (Proof.Sha3.AArch64.Contract.dL []
      (sig.contract (A.withFns (f :: fs)) pre post wa st leak)))) :
    Verified target c (Proof.Sha3.AArch64.Contract.dS S (Proof.Sha3.AArch64.Contract.dL []
      (sig.contract A pre post wa st leak))) := by
  obtain ⟨hok, hct, hsat⟩ := h
  exact ⟨hok, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ ⟨⟨hb, hl⟩, hsp, hy⟩ =>
    hct s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂
      ⟨⟨Proof.Sha3.AArch64.pub_fnsA_mk hb fun g hg => hy g (hsub g hg), hl⟩, hsp, hy⟩, hsat⟩

/-- **A function's code before its cleanup**, from the contract its body `c` meets, in the form that calls functions by
name: its entry in its frame record, which holds the addresses of the functions of `S`, by which the body calls them.
The body's contract may have the addresses of some of them public. With it, what the cleanup needs of the contract. -/
private theorem entryVerified
    {sg : Sig} {pre : Curry (sg.words abi.ptrBits) (Mem → Prop)}
    {post : sg.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sg.words abi.ptrBits) (Mem → List Nat))}
    {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} (fr : Impl.Frame.AArch64.Frames) {S : List String}
    {f name L₀ : String} {fs Ls : List String} {c : Prog isa} {n F d N : Nat} (hS : S = f :: fs)
    (hv : Verified target c (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (L₀ :: Ls)) pre post wa n leak))
    (hsub : ∀ m ∈ L₀ :: Ls, m ∈ S) (hc : CodeOk S d c)
    (hF : frameDS S.length 0 = 16 * F) (hF' : F < 200) (hN : n + 16 * F + 16 = N) (hd : 16 * d ≤ n)
    (hn : n < 4080) (hk : (sg.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sg.params = true)
    (hrb : sg.retBits abi.ptrBits = 32)
    (hpre : ∀ vs m₁ m₂, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) pre vs m₁ → Curry.apply (sg.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sg.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m m₁ x → Curry.apply (sg.words abi.ptrBits) post vs m m₂ x)
    (hleak : Sig.LeakLocal abi.ptrBits sg leak)
    (hsat : ∃ s, (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa N leak).pre s) :
    Verified target (link fr (entryS S [] name (viaSAt S 0 c)))
        (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa N leak) ∧
      ∀ W, 0 < W → W ≤ N → ScrubAllOk (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa N leak) W 32 := by
  subst hN hS
  refine ⟨?_, fun W hW hWN => hrb ▸ scrubAllOk_consts hk hW hWN hpostR⟩
  have hA : FrameAbi (abi.withConsts (c₀ :: cs)) := .withConsts .abi _
  have hF₁ : frameDS (f :: fs).length 0 < 4096 := by rw [hF]; omega_using [hF']
  have hdc := Nat.le_trans (Nat.mul_le_mul_left 16 hc.depth) hd
  obtain ⟨s, hs⟩ := hsat
  have hs' : (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa (n + frameDS (f :: fs).length 0) leak).pre s :=
    hA.preMono hk (by rw [hF]; omega_using []) hs
  have h₂ := Proof.Sha3.AArch64.Verified.via (L := f :: fs) (Proof.Sha3.AArch64.Verified.dL_nil hv)
    (Proof.Sha3.AArch64.via_viaSAt _ (f := fun _ m => m) c 0) hc.okI
    (by
      have := Proof.Sha3.AArch64.frameDS_ge (f :: fs).length 0
      omega_using [hdc, this, hF₁, hn])
    ⟨_, Proof.Sha3.AArch64.f_bodyPreK (R := []) (S := f :: fs) (stack := n) (by simp) hk hl hF₁ (s := s) hpre hs'⟩
  have h₃ := Proof.Sha3.AArch64.Verified.entryS (name := name) (R := []) (stack := n) (S := f :: fs) rfl (by simp)
    (verified_dS_fns hsub h₂) hk hl hF₁ (by rw [(Proof.Sha3.AArch64.via_viaSAt _ _ _).depth]; exact hdc) hpre hpost
    (fun vs m m₁ m₂ x hl _ => hpostR vs m m₁ m₂ x hl) (Proof.Sha3.AArch64.sat_fnsA ⟨_, hs'⟩) hleak
  simp only [List.length_nil, hF] at h₃
  exact Proof.Sha3.AArch64.Verified.link (hA.withFns _) hk fr h₃
    ((hA.withFns _).kept_of_out hk fun vs m m₁ m₂ r hv _ ha hq => hpostR vs m m₁ m₂ r hv ha hq)
    (Proof.Sha3.AArch64.sat_fnsA ⟨s, hs⟩)

/-- `entryVerified` for a body in a frame record of its own. -/
private theorem entryVerifiedLink
    {sg : Sig} {pre : Curry (sg.words abi.ptrBits) (Mem → Prop)}
    {post : sg.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sg.words abi.ptrBits) (Mem → List Nat))}
    {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} (fr : Impl.Frame.AArch64.Frames) {S : List String}
    {f name L₀ : String} {fs Ls : List String} {c : Prog isa} {n F d N : Nat} (hS : S = f :: fs)
    (hv : Verified target c (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (L₀ :: Ls)) pre post wa n leak))
    (hsub : ∀ m ∈ L₀ :: Ls, m ∈ S) (hc : CodeOk S d c)
    (hF : frameDS S.length 0 = 16 * F) (hF' : F < 200) (hN : n + 16 * F + 32 = N) (hd : 16 * d ≤ n)
    (hn : n < 4064) (hk : (sg.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sg.params = true)
    (hrb : sg.retBits abi.ptrBits = 32)
    (hpre : ∀ vs m₁ m₂, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) pre vs m₁ → Curry.apply (sg.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sg.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sg.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m m₁ x → Curry.apply (sg.words abi.ptrBits) post vs m m₂ x)
    (hleak : Sig.LeakLocal abi.ptrBits sg leak)
    (hsat : ∃ s, (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa N leak).pre s) :
    Verified target (link fr (entryS S [] name (viaSAt S 0 (link fr c))))
        (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa N leak) ∧
      ∀ W, 0 < W → W ≤ N → ScrubAllOk (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa N leak) W 32 := by
  have hA : FrameAbi (abi.withConsts (c₀ :: cs)) := .withConsts .abi _
  exact entryVerified fr hS (Proof.Sha3.AArch64.Verified.link (hA.withFns _) hk fr hv
      ((hA.withFns _).kept_of_out hk fun vs m m₁ m₂ r hv _ ha hq => hpostR vs m m₁ m₂ r hv ha hq)
      (Proof.Sha3.AArch64.sat_fnsA (hsat.imp fun s h => hA.preMono hk (by omega_using [hN]) h)))
    hsub (hc.link fr) hF hF' (by omega_using [hN]) (by split <;> omega_using [hd]) (by omega_using [hn]) hk hl hrb
    hpre hpost hpostR hleak hsat

/-- Code verified for runs that agree on the public inputs is for those that agree on functions' addresses too. -/
private theorem verified_fns {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} (f : String) (fs : List String)
    (h : Verified target c (sig.contract A pre post wa st leak)) :
    Verified target c (sig.contract (A.withFns (f :: fs)) pre post wa st leak) :=
  ⟨h.1, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp => h.2.1 s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ (Proof.Sha3.AArch64.pub_fnsA hp).1, h.2.2⟩

/-- What the cleanup needs of the code of verifying a message that calls `f`, from what it needs of `f`. -/
private theorem verifyMessage_ofS {c : Impl.Sha3.AArch64.Callee} {n : String} {f : Prog isa} {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {S : List String} {d : Nat}
    (hm : sideAll (fun i => !i.writesDit)
        (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)) = true ∧
      (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)).aarch64Depth ≤ d)
    (hf : CodeOk S d f) : CodeOk S d (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n f p) := by
  have hb : sideAll (fun i => !i.writesDit)
      (Impl.MlDsa.AArch64.Optimized.verifyMessageCached (holed "" ⟨[], [], []⟩ false .rust) n (.block []) p) = true := by
    rcases hp with rfl | rfl | rfl <;> kernel_rfl
  have hb' := recAll_of_sideAll hb
  have hma := recAll_of_sideAll hm.1
  obtain ⟨ha, ho, hn, hd⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Impl.MlDsa.AArch64.Optimized.verifyMessageCached, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, recAll, Bool.and_eq_true] at hb' hma ⊢
    simp only [hb', hma, ha, and_self]
  · simp only [Impl.MlDsa.AArch64.Optimized.verifyMessageCached, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, Proof.Sha3.AArch64.Code.okI,
      Proof.Sha3.AArch64.okI_of_sideAll hm.1, ho, Bool.and_self]
  · intro m hm'
    simp only [Impl.MlDsa.AArch64.Optimized.verifyMessageCached, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, inames,
      inames_of_noIcall (noIcall_of_sideAll hm.1), List.nil_append, List.append_nil] at hm'
    exact hn m hm'
  · simp only [Impl.MlDsa.AArch64.Optimized.verifyMessageCached, Impl.MlDsa.AArch64.Message.top,
      Impl.MlDsa.AArch64.Message.callA, Code.aarch64Depth, Nat.max_le, Nat.zero_le,
      true_and, and_true]
    exact ⟨hm.2, hd⟩

end Indirect

section
variable (v : Proof.Sha3.AArch64.Permutation)

private theorem perm_side : sideAll (fun i => !i.writesDit) v.callee.code = true :=
  sideAll_noDit_of_calleeSide v.scrub

private theorem blocks_side (n : String) (code : Prog isa) (h : v.callee.blocks = some (n, code)) :
    sideAll (fun i => !i.writesDit) code = true := sideAll_noDit_of_calleeSide (v.blocksScrub n code h)

private theorem blocks_depth (n : String) (code : Prog isa) (h : v.callee.blocks = some (n, code)) :
    code.aarch64Depth ≤ pmD v.callee.frames := v.blocksDepthOf n code h

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
/-- `vg_mldsa<n>_keygen` over `v`, as emitted. -/
theorem keyGen {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {f : String} {fs : List String}
    (ha : keyGenAddrs v.callee p = f :: fs)
    (hF : Impl.Sha3.AArch64.frameDS (keyGenAddrs v.callee p).length 0 = 16 * 4) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee p)
      (keyGenContract p ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (f :: fs)) 176)
      32 := by
  have hc : CodeOk (keyGenAddrs v.callee p) _ _ :=
    .of_side (keyGen_sd v.callee (perm_side v) v.depthOf (blocks_side v) (blocks_depth v) hp)
  refine scrubbedFns ha (entryVerifiedLink v.callee.frames (sg := keyGenSig p) ha
      (verified_fns f [] (Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_verified v hp))
      (fun m h => by rw [List.mem_singleton.mp h, ha]; exact List.mem_cons_self ..) hc hF (by decide)
      rfl (by cases v.callee.frames <;> decide) (by decide) (Nat.le_of_ble_eq_true rfl) rfl rfl
      (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h)
      (fun vs m₁ m₂ m' x hlen hb h => ?_) (fun vs m m₁ m₂ x hlen hb h => ?_) (fun vs m₁ m₂ hlen hb => ?_)
      ⟨_, Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_sat hp (.inr rfl)⟩)
    (((hc.link _).entryS hF).link _) (by cases v.callee.frames <;> decide) (by cases v.callee.frames <;> decide)
    (by cases v.callee.frames <;> decide)
  all_goals
    match vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      first
        | have h' : Outcome (fun b => keyGenInternal p b (Spec.Sha3.bytesAt m₁ seed 32)) x
            (Spec.Sha3.bytesAt m' pk p.pkLen, Spec.Sha3.bytesAt m' sk p.skLen) := h
          rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.1] at h'
          exact h'
        | have h' : Outcome (fun b => keyGenInternal p b (Spec.Sha3.bytesAt m seed 32)) x
            (Spec.Sha3.bytesAt m₁ pk p.pkLen, Spec.Sha3.bytesAt m₁ sk p.skLen) := h
          rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.2.1, ← Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1] at h'
          exact h'
        | have e : Spec.Sha3.bytesAt m₂ seed 32 = Spec.Sha3.bytesAt m₁ seed 32 :=
            Scrub.bytesAt_of (Nat.le_refl _) hb.1
          exact (congrArg (keyGenLeak p) e).symm

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
theorem keyGen44 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa44)
      (keyGenContract mlDsa44 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa44)) 176) 32 :=
  keyGen v (.inl rfl) rfl (by rw [show (keyGenAddrs v.callee mlDsa44).length = 6 from rfl]; decide)

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
theorem keyGen65 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa65)
      (keyGenContract mlDsa65 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa65)) 176) 32 :=
  keyGen v (.inr (.inl rfl)) rfl (by rw [show (keyGenAddrs v.callee mlDsa65).length = 5 from rfl]; decide)

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs) in
theorem keyGen87 :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa87)
      (keyGenContract mlDsa87 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa87)) 176) 32 :=
  keyGen v (.inr (.inr rfl)) rfl (by rw [show (keyGenAddrs v.callee mlDsa87).length = 6 from rfl]; decide)

open VG.Proof.MlDsa.AArch64.PreparedKey (rawSignK rawVerifyK messageSignK messageVerifyK)

/-- `vg_<module>_sign` (or `_sign_prepared`) over `v`, as emitted. -/
theorem sign {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee p module prepared)
      (rawSignK p prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) 32 := by
  obtain ⟨hs, hd⟩ := sign_sd v.callee (perm_side v) v.depthOf
    (blocks_side v) (blocks_depth v) hp
    (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) prepared
  exact verifiedScrubbedClearAllC (Proof.MlDsa.AArch64.PreparedKey.sign_entry_verified v hp _ prepared)
    (Scrub.signPairedOk p prepared (Scrub.signW_ok _).1 (Scrub.signW_le _)) (Scrub.signW_ok _)
    (Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by cases v.callee.frames <;> decide)) hs (by decide)

/-- The postcondition of verifying a message representative's signature, of the bytes it reads. -/
private def VerifyMuPost (p : Params) (pk mu sg : List Byte) (r : BitVec 32) : Prop :=
  let v := fun b => verifyMu p b pk mu sg
  (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true)

/-- The frame of verification's entry. -/
private theorem verifyAddrs_frame (c : Impl.Sha3.AArch64.Callee) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Impl.Sha3.AArch64.frameDS (Impl.MlDsa.AArch64.Fn.verifyAddrs c p).length 0 = 16 * 4 := by
  rcases hp with rfl | rfl | rfl
  · rw [show (Impl.MlDsa.AArch64.Fn.verifyAddrs c mlDsa44).length = 6 from rfl]; decide
  · rw [show (Impl.MlDsa.AArch64.Fn.verifyAddrs c mlDsa65).length = 5 from rfl]; decide
  · rw [show (Impl.MlDsa.AArch64.Fn.verifyAddrs c mlDsa87).length = 6 from rfl]; decide

open VG.Impl.MlDsa.AArch64.Fn (verifyAddrs) in
/-- `vg_<module>_verify` (or `_verify_prepared`) over `v`, as emitted: it
calls the functions of `verifyAddrs` by their addresses. -/
theorem verify {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee p module prepared)
      (rawVerifyK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee p)) 224) 32 := by
  have hc : CodeOk (verifyAddrs v.callee p) _ _ := .of_side (verify_sd v.callee (perm_side v) v.depthOf
    (blocks_side v) (blocks_depth v) hp s!"vg_{module}_verify_with_cache" prepared)
  have hv := Proof.MlDsa.AArch64.PreparedKey.verify_entry_verified v hp s!"vg_{module}_verify_with_cache" prepared
  have hsat := Proof.MlDsa.AArch64.PreparedKey.raw_verify_constants_sat hp prepared (W := 224) (.inr rfl)
  have hF := verifyAddrs_frame v.callee hp
  rw [show Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi =
    abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts from rfl] at hv
  cases prepared
  · simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at hv hsat ⊢
    refine scrubbedFns rfl (entryVerified v.callee.frames (sg := verifySig p) rfl
        (verified_fns ("vg_mldsa_sample_in_ball" ++ v.callee.suffix) [] hv)
        (fun m h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..) hc hF (by decide) rfl
        (by cases v.callee.frames <;> decide) (by decide) (Nat.le_of_ble_eq_true rfl) rfl rfl
        (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h) ?_ ?_ ?_ hsat)
      ((hc.entryS hF).link _) (by cases v.callee.frames <;> decide) (by cases v.callee.frames <;> decide)
      (by cases v.callee.frames <;> decide)
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e₂ := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        have h' : VerifyMuPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64)
          (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e₁, ← e₂, ← e₃] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match vs, hlen with
      | [_, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e₂ := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        show leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ mu 64 ++
          Spec.Sha3.bytesAt m₁ sig p.sigLen) = leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++
          Spec.Sha3.bytesAt m₂ mu 64 ++ Spec.Sha3.bytesAt m₂ sig p.sigLen)
        rw [e₁, e₂, e₃]
  · simp only [rawVerifyK, ↓reduceIte] at hv hsat ⊢
    refine scrubbedFns rfl (entryVerified v.callee.frames (sg := preparedVerifySig p) rfl
        (verified_fns ("vg_mldsa_sample_in_ball" ++ v.callee.suffix) [] hv)
        (fun m h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..) hc hF (by decide) rfl
        (by cases v.callee.frames <;> decide) (by decide) (Nat.le_of_ble_eq_true rfl) rfl rfl ?_ ?_ ?_ ?_ hsat)
      ((hc.entryS hF).link _) (by cases v.callee.frames <;> decide) (by cases v.callee.frames <;> decide)
      (by cases v.callee.frames <;> decide)
    · intro vs m₁ m₂ hlen hb h
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        simp only [VG.Spec.MlDsa.preparedVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have h' : PreparedPublicKey p m₁ pk := h
        exact Scrub.public_congr (Scrub.agreeBuf (Scrub.pub_bytes p (Scrub.mem_of hp)) hb.1) h'
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        simp only [VG.Spec.MlDsa.preparedVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e₂ := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        have h' : VerifyMuPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64)
          (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e₁, ← e₂, ← e₃] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match vs, hlen with
      | [_, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        simp only [VG.Spec.MlDsa.preparedVerifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e₁ := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e₂ := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e₃ := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        show leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ mu 64 ++
          Spec.Sha3.bytesAt m₁ sig p.sigLen) = leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++
          Spec.Sha3.bytesAt m₂ mu 64 ++ Spec.Sha3.bytesAt m₂ sig p.sigLen)
        rw [e₁, e₂, e₃]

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

open VG.Impl.MlDsa.AArch64.Fn (messageAddrs signName verifyName verifyAddrs verifyMessageAddrs)

/-- The frame of the entry of signing a message. -/
private theorem messageAddrs_frame (c : Impl.Sha3.AArch64.Callee) (f : String) :
    Impl.Sha3.AArch64.frameDS (messageAddrs c f).length 0 = 16 * 3 := by
  rw [show (messageAddrs c f).length = 4 from rfl]; decide

/-- What the cleanup needs of the entry of signing a message. -/
private theorem signMessageEntry_ok {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    CodeOk (messageAddrs v.callee (signName v.callee module prepared)) (if v.callee.frames = .go then 9 else 14)
      (Impl.MlDsa.AArch64.Fn.signMessageEntry v.callee p module prepared) := by
  have hc : CodeOk (messageAddrs v.callee (signName v.callee module prepared)) _ _ :=
    .of_side (signMessage_sd v.callee (perm_side v) v.depthOf (blocks_side v) (blocks_depth v) hp
      (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) (signName v.callee module prepared) prepared)
  exact (((hc.link _).entryS (messageAddrs_frame _ _)).link _).mono (fun _ h => h)
    (by cases v.callee.frames <;> decide)

/-- The entry of `vg_<module>_sign_message` (or `_sign_message_prepared`)
over `v`, before its cleanup: it calls its core, which calls `sign` as
emitted. The deterministic functions run it too (`signMessageDet`). -/
theorem signMessageEntryV {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    Verified target (Impl.MlDsa.AArch64.Fn.signMessageEntry v.callee p module prepared)
        (messageSignK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
          (messageAddrs v.callee (signName v.callee module prepared))) 224) ∧
      ∀ W, 0 < W → W ≤ 224 → ScrubAllOk (messageSignK p prepared
        (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) 224) W 32 := by
  have hc : CodeOk (messageAddrs v.callee (signName v.callee module prepared)) _ _ :=
    .of_side (signMessage_sd v.callee (perm_side v) v.depthOf (blocks_side v) (blocks_depth v) hp
      (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) (signName v.callee module prepared) prepared)
  have hv := Proof.MlDsa.AArch64.PreparedKey.message_sign_verified v hp (n := signName v.callee module prepared)
    (Scrub.message_sign_fn_scrub p v hp (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) prepared)
  have hsat := Proof.MlDsa.AArch64.PreparedKey.message_sign_sat hp prepared (Nat.le_refl 224)
  rw [Proof.MlDsa.AArch64.Sign.pairedSignRootConsts_eq] at hv hsat ⊢
  cases prepared <;> simp only [Proof.MlDsa.AArch64.PreparedKey.messageSignK, Bool.false_eq_true, ↓reduceIte]
    at hv hsat ⊢
  · refine entryVerifiedLink v.callee.frames (sg := signMessageSig p) rfl
      (verified_fns ("vg_keccak_absorb_scratch" ++ v.callee.suffix) [] hv)
      (fun m h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..) hc (messageAddrs_frame _ _) (by decide)
      rfl (by cases v.callee.frames <;> decide) (by decide) (Nat.le_of_ble_eq_true rfl) rfl rfl
      (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h) ?_ ?_ ?_ hsat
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
    · intro vs m m₁ m₂ x hlen hb h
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
  · refine entryVerifiedLink v.callee.frames (sg := preparedSignMessageSig p) rfl
      (verified_fns ("vg_keccak_absorb_scratch" ++ v.callee.suffix) [] hv)
      (fun m h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..) hc (messageAddrs_frame _ _) (by decide)
      rfl (by cases v.callee.frames <;> decide) (by decide) (Nat.le_of_ble_eq_true rfl) rfl rfl
      (fun vs m₁ m₂ hlen hb h => by
        match vs, hlen with
        | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
          simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          exact Scrub.secret_congr (Scrub.agreeBuf (Scrub.sec_bytes p (Scrub.mem_of hp)) hb.1) h) ?_ ?_ ?_ hsat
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
    · intro vs m m₁ m₂ x hlen hb h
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

/-- `vg_<module>_sign_message` (or `_sign_message_prepared`) over `v`, as
emitted: its entry (`signMessageEntryV`), then the cleanup. -/
theorem signMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee p module prepared)
      (messageSignK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module prepared))) 224) 32 := by
  have he := signMessageEntryV v hp module prepared
  have hc := signMessageEntry_ok v hp module prepared
  cases prepared <;> simp only [messageSignK, Bool.false_eq_true, ↓reduceIte] at he ⊢ <;>
    exact scrubbedFns rfl he hc (by cases v.callee.frames <;> decide) (by cases v.callee.frames <;> decide)
      (by cases v.callee.frames <;> decide)

/-- The frame of the entry of verifying a message, and all its stack. -/
private theorem verifyMessageAddrs_frame (c : Impl.Sha3.AArch64.Callee) (f : String) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ F, Impl.Sha3.AArch64.frameDS (verifyMessageAddrs c f p).length 0 = 16 * F ∧
      F < 200 ∧ 224 + 16 * F + 32 = Impl.MlDsa.AArch64.Fn.verifyMessageStack .rust p := by
  rcases hp with rfl | rfl | rfl
  · exact ⟨5, by rw [show (verifyMessageAddrs c f mlDsa44).length = 7 from rfl]; decide, by decide, by decide⟩
  · exact ⟨4, by rw [show (verifyMessageAddrs c f mlDsa65).length = 6 from rfl]; decide, by decide, by decide⟩
  · exact ⟨5, by rw [show (verifyMessageAddrs c f mlDsa87).length = 7 from rfl]; decide, by decide, by decide⟩

/-- `vg_<module>_verify_message_cached` (or `_verify_message_prepared`) over
`v`, as emitted: it calls `verify` as emitted. -/
theorem verifyMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee p module prepared)
      (messageVerifyK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee module prepared) p))
        (Impl.MlDsa.AArch64.Fn.verifyMessageStack .rust p)) 32 := by
  have hF := verifyAddrs_frame v.callee hp
  have hE : CodeOk (verifyAddrs v.callee p) _ _ := .of_side (verify_sd v.callee (perm_side v) v.depthOf
    (blocks_side v) (blocks_depth v) hp s!"vg_{module}_verify_with_cache" prepared)
  have hf : CodeOk (verifyAddrs v.callee p) (if v.callee.frames = .go then 10 else 14)
      (Impl.MlDsa.AArch64.Fn.verify v.callee p module prepared) :=
    (((hE.entryS hF).link _).scrub (W := if v.callee.frames = .go then 160 else 224) (by cases v.callee.frames <;> decide)
      (by cases v.callee.frames <;> decide)).mono (fun _ h => h) (by cases v.callee.frames <;> decide)
  have hsub : ∀ m ∈ verifyAddrs v.callee p,
      m ∈ verifyMessageAddrs v.callee (verifyName v.callee module prepared) p := by
    intro m hm
    simp only [verifyAddrs, verifyMessageAddrs, Impl.MlDsa.AArch64.Fn.messageAddrs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm ⊢
    rcases hm with (rfl | rfl | rfl | rfl | rfl) | hm
    all_goals first | simp only [true_or, or_true] | exact Or.inr hm
  have hV : Proof.MlDsa.AArch64.PreparedKey.MessageVerifyFn p prepared _ _
      (Impl.MlDsa.AArch64.Fn.verify v.callee p module prepared) :=
    ⟨(verify v hp module prepared).verified, ⟨Nat.le_trans hf.depth (by cases v.callee.frames <;> decide),
      linked_nd (verifyEntry_nd v p s!"vg_{module}_verify_with_cache" prepared) _ (by cases v.callee.frames <;> decide)
        (by cases v.callee.frames <;> decide)⟩⟩
  have hv := Proof.MlDsa.AArch64.PreparedKey.message_verify_verified v hp (n := verifyName v.callee module prepared) hV
  have hm := muHash_sd v.callee (perm_side v) v.depthOf (blocks_side v) (blocks_depth v) (.inr rfl)
  have hc := verifyMessage_ofS (n := verifyName v.callee module prepared) hp
    ⟨hm.1, Nat.le_trans hm.2 (by cases v.callee.frames <;> decide)⟩ (hf.mono hsub (Nat.le_refl _))
  have hsat := Proof.MlDsa.AArch64.PreparedKey.message_verify_sat hp prepared
    (W := Impl.MlDsa.AArch64.Fn.verifyMessageStack .rust p) (by rcases hp with rfl | rfl | rfl <;> decide)
  obtain ⟨F, hF, hF', hN⟩ := verifyMessageAddrs_frame v.callee (verifyName v.callee module prepared) hp
  have hW : 0 < Impl.MlDsa.AArch64.Fn.verifyMessageStack v.callee.frames p ∧
      Impl.MlDsa.AArch64.Fn.verifyMessageStack v.callee.frames p < 4096 ∧
      Impl.MlDsa.AArch64.Fn.verifyMessageStack v.callee.frames p % 16 = 0 := by
    cases v.callee.frames <;> rcases hp with rfl | rfl | rfl <;> decide
  have hWN : Impl.MlDsa.AArch64.Fn.verifyMessageStack v.callee.frames p ≤ Impl.MlDsa.AArch64.Fn.verifyMessageStack .rust p := by
    cases v.callee.frames <;> rcases hp with rfl | rfl | rfl <;> decide
  have hdW : 16 * ((if v.callee.frames = .go then 10 else 14) + (if v.callee.frames = .go then 0 else 1) + F +
      (if v.callee.frames = .go then 0 else 1)) ≤ Impl.MlDsa.AArch64.Fn.verifyMessageStack v.callee.frames p := by
    simp only [Impl.MlDsa.AArch64.Fn.verifyMessageStack, reduceCtorEq, ↓reduceIte] at hN ⊢
    cases v.callee.frames <;> simp only [reduceCtorEq, ↓reduceIte] <;> omega_using [hN]
  rw [Proof.MlDsa.AArch64.Verify.OptimizedSelected.selectedAbi, Proof.MlDsa.AArch64.Sign.signRootConsts_eq] at hv hsat
  rw [Proof.MlDsa.AArch64.Sign.signRootConsts_eq]
  cases prepared <;> simp only [messageVerifyK, Bool.false_eq_true, ↓reduceIte] at hv hsat ⊢
  · refine scrubbedFns rfl (entryVerifiedLink v.callee.frames (sg := verifyMessageCachedSig p) rfl hv hsub hc hF hF' hN
      (by cases v.callee.frames <;> decide) (by decide) (Nat.le_of_ble_eq_true rfl) rfl rfl
      (fun vs m₁ m₂ hlen hb h => by
        match vs, hlen with
        | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
          simp only [verifyMessageCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          have h' : (Spec.Sha3.bytesAt m₁ tr 64) = pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
          rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1] at h'
          exact h') ?_ ?_ ?_ hsat)
      (((hc.link _).entryS hF).link _) hW hdW hWN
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
    · intro vs m m₁ m₂ x hlen _ h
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
  · refine scrubbedFns rfl (entryVerifiedLink v.callee.frames (sg := preparedVerifyMessageSig p) rfl hv hsub hc hF hF' hN
      (by cases v.callee.frames <;> decide) (by decide) (Nat.le_of_ble_eq_true rfl) rfl rfl
      (fun vs m₁ m₂ hlen hb h => by
        match vs, hlen with
        | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
          simp only [preparedVerifyMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb
          have h' : PreparedPublicKey p m₁ pk ∧ (Spec.Sha3.bytesAt m₁ tr 64) = pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
          rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1] at h'
          exact ⟨Scrub.public_congr (Scrub.agreeBuf (Scrub.pub_bytes p (Scrub.mem_of hp)) hb.1) h'.1, h'.2⟩) ?_ ?_ ?_ hsat)
      (((hc.link _).entryS hF).link _) hW hdW hWN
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
    · intro vs m m₁ m₂ x hlen _ h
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
      (rawVerifyK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (VG.Impl.MlDsa.AArch64.Fn.verifyAddrs v.callee mlDsa44)) 224) 32 :=
  verify v (.inl rfl) "mldsa44" prepared

theorem verify65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa65 "mldsa65" prepared)
      (rawVerifyK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (VG.Impl.MlDsa.AArch64.Fn.verifyAddrs v.callee mlDsa65)) 224) 32 :=
  verify v (.inr (.inl rfl)) "mldsa65" prepared

theorem verify87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa87 "mldsa87" prepared)
      (rawVerifyK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (VG.Impl.MlDsa.AArch64.Fn.verifyAddrs v.callee mlDsa87)) 224) 32 :=
  verify v (.inr (.inr rfl)) "mldsa87" prepared

theorem signMessage44 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa44 "mldsa44" prepared)
      (messageSignK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa44" prepared))) 224) 32 :=
  signMessage v (.inl rfl) "mldsa44" prepared

theorem signMessage65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa65 "mldsa65" prepared)
      (messageSignK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa65" prepared))) 224) 32 :=
  signMessage v (.inr (.inl rfl)) "mldsa65" prepared

theorem signMessage87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa87 "mldsa87" prepared)
      (messageSignK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa87" prepared))) 224) 32 :=
  signMessage v (.inr (.inr rfl)) "mldsa87" prepared

theorem verifyMessage44 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa44 "mldsa44" prepared)
      (messageVerifyK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa44" prepared) mlDsa44))
        (Impl.MlDsa.AArch64.Fn.verifyMessageStack .rust mlDsa44)) 32 :=
  verifyMessage v (.inl rfl) "mldsa44" prepared

theorem verifyMessage65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa65 "mldsa65" prepared)
      (messageVerifyK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa65" prepared) mlDsa65))
        (Impl.MlDsa.AArch64.Fn.verifyMessageStack .rust mlDsa65)) 32 :=
  verifyMessage v (.inr (.inl rfl)) "mldsa65" prepared

theorem verifyMessage87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa87 "mldsa87" prepared)
      (messageVerifyK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa87" prepared) mlDsa87))
        (Impl.MlDsa.AArch64.Fn.verifyMessageStack .rust mlDsa87)) 32 :=
  verifyMessage v (.inr (.inr rfl)) "mldsa87" prepared

/-! ## Deterministic message signing -/

end

/-- The deterministic functions' contract, with a key or a prepared key. -/
def messageDetK (p : Params) (prepared : Bool) (A : Abi isa) (W : Nat) : Contract isa :=
  if prepared then preparedSignMessageDeterministicContract p A W else signMessageDeterministicContract p A W

open VG.Proof.MlDsa.Det (zeroRnd) in
open VG.Proof.MlDsa.AArch64.Sign VG.Proof.MlDsa.AArch64.Optimized VG.Proof.MlDsa.AArch64.PreparedKey in
/-- The deterministic contract can be met. -/
theorem detMessage_sat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) {W : Nat}
    (hW : W = 224) :
    ∃ s, (messageDetK p prepared (abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) W).pre s := by
  obtain roots := pairedRoots_entry (by decide) (pairedSign_sat hp)
  let m := (pairedSignSat p).mem
  obtain ⟨_,t,he,_,post⟩ := secret_correct hp (prepSecretWithTables p m) (prepSecretWithTables_pre hp m)
  sig_post [prepareSecretKeyContract,prepareSecretKeySig,abi,VG.AArch64.argRegs] at post
  obtain forward := secret_preparation_preserves_roots hp he (base := 1048576) (.inl rfl)
  obtain inverse := secret_preparation_preserves_roots hp he (base := 1052480) (.inr (.inl rfl))
  obtain pair := secret_preparation_preserves_roots hp he (base := 1056384) (.inr (.inr rfl))
  have hs := messageSignSat_pre hp prepared t.mem hW
    (fun i hi' => (forward i (by omega_using [hi'])).trans (roots.2.1.forward.held i hi'))
    (fun i hi' => (inverse i (by omega_using [hi'])).trans (roots.2.1.inverse.held i hi'))
    (fun i hi' => (pair i hi').trans (roots.2.2.held i hi')) post.2
  rw [pairedSignRootConsts_eq] at hs ⊢
  cases prepared <;> simp only [messageSignK, messageDetK, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  · exact Proof.MlDsa.AArch64.Det.sat_of_hed (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) hs
      (by decide) (by simp [messageSignSat]) (by rcases hp with rfl | rfl | rfl <;>
        (intro R hR
         simp [messageSignSat, AArch64.constRegs, Abi.constRegions,
           Proof.MlDsa.AArch64.Optimized.TableConstants.staticNttWords_length,
           Proof.MlDsa.AArch64.Optimized.InverseTable.expandedWords_length,
           Proof.MlDsa.AArch64.Optimized.PairedTable.expandedWords_length] at hR ⊢
         rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))) (fun _ _ _ => trivial)
  · exact Proof.MlDsa.AArch64.Det.sat_of_hed (k := preparedSecretKeyBytes p) (L := p.sigLen)
      (W := messageScratchWords p) hs (by decide) (by simp [messageSignSat]) (by rcases hp with rfl | rfl | rfl <;>
        (intro R hR
         simp [messageSignSat, AArch64.constRegs, Abi.constRegions,
           Proof.MlDsa.AArch64.Optimized.TableConstants.staticNttWords_length,
           Proof.MlDsa.AArch64.Optimized.InverseTable.expandedWords_length,
           Proof.MlDsa.AArch64.Optimized.PairedTable.expandedWords_length] at hR ⊢
         rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)))
      (fun m' hm h => Scrub.secret_congr (Scrub.agreeBuf (Scrub.sec_bytes p (Scrub.mem_of hp))
        fun a ha => (hm _ (List.mem_cons_self ..) a (by simpa [Elem.size, ArgWord.ofRaw] using ha)).symm) h)


section
variable (v : Proof.Sha3.AArch64.Permutation)

/-- `ScrubAllOk` of the deterministic contract, for code that takes tables of constants. -/
theorem detMessageOk_consts (p : Params) (prepared : Bool) {W N : Nat} (c₀ : String × List (BitVec 64))
    (cs : List (String × List (BitVec 64))) (hW : 0 < W) (hN : W ≤ N) :
    ScrubAllOk (messageDetK p prepared (abi.withConsts (c₀ :: cs)) N) W 32 := by
  cases prepared
  · show ScrubAllOk (signMessageDeterministicContract p (abi.withConsts (c₀ :: cs)) N) W 32
    exact scrubAllOk_consts (sig := signMessageDeterministicSig p) (Nat.le_of_ble_eq_true rfl) hW hN
      fun vs m m₁ m₂ r hlen hb h => by
        match vs, hlen with
        | [sk, msg, ml, ctx, cl, sig, sc], _ =>
          simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
            (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
          rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
          exact h'
  · show ScrubAllOk (preparedSignMessageDeterministicContract p (abi.withConsts (c₀ :: cs)) N) W 32
    exact scrubAllOk_consts (sig := preparedSignMessageDeterministicSig p) (Nat.le_of_ble_eq_true rfl) hW
      hN fun vs m m₁ m₂ r hlen hb h => by
        match vs, hlen with
        | [sk, msg, ml, ctx, cl, sig, sc], _ =>
          simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
          have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
            (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
          rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
          exact h'

/-- What the cleanup needs of code after `setup`, which only moves registers. -/
private theorem CodeOk.setup {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) :
    CodeOk S d (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) c) :=
  ⟨by rw [recAll, h.noDit]; rfl, by rw [Proof.Sha3.AArch64.Code.okI, h.okI]; rfl, h.names, by
    show max 0 c.aarch64Depth ≤ d
    rw [Nat.zero_max]; exact h.depth⟩

open VG.Impl.MlDsa.AArch64.Fn (messageAddrs signName) in
open VG.Proof.MlDsa.Det (zeroRnd ins bytesAt_zero) in
/-- `vg_<module>_sign_message_deterministic` (or `_sign_message_prepared_deterministic`)
over `v`, as emitted: `setup`, then `vg_<module>_sign_message`'s entry
(`signMessageEntryV`), which calls the same core, then the cleanup. -/
theorem signMessageDet {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee p module prepared)
      (messageDetK p prepared ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module prepared))) 224) 32 := by
  have he := (signMessageEntryV v hp module prepared).1
  have hc := signMessageEntry_ok v hp module prepared
  have hsat := detMessage_sat hp prepared (W := 224) rfl
  have hok : ∀ W, 0 < W → W ≤ 224 → _ := fun W hW hN =>
    detMessageOk_consts p prepared zeroRnd Proof.MlDsa.AArch64.Sign.pairedSignRootConsts hW hN
  rw [Proof.MlDsa.AArch64.Sign.pairedSignRootConsts_eq] at he hsat hok ⊢
  cases prepared <;> simp only [messageDetK, Proof.MlDsa.AArch64.PreparedKey.messageSignK, Bool.false_eq_true,
    ↓reduceIte] at he hsat hok ⊢
  · have hv' := Proof.MlDsa.AArch64.Det.verifiedF (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) he
      (fun vs z m hl _ _ => by
        match vs, hl with
        | [_, _, _, _, _, _, _], _ => trivial)
      (fun vs z m m' r hl hz h => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
            (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h
          rw [bytesAt_zero hz] at h'
          exact h')
      (fun vs z m hl hz => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
            signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          rw [bytesAt_zero hz]) hsat
    exact scrubbedFns rfl ⟨hv', hok⟩ hc.setup (by cases v.callee.frames <;> decide) (by cases v.callee.frames <;> decide)
      (by cases v.callee.frames <;> decide)

  · have hv' := Proof.MlDsa.AArch64.Det.verifiedF (k := preparedSecretKeyBytes p) (L := p.sigLen)
      (W := messageScratchWords p) he
      (fun vs z m hl _ h => by
        match vs, hl with
        | [_, _, _, _, _, _, _], _ => exact h)
      (fun vs z m m' r hl hz h => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
            (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h
          rw [bytesAt_zero hz] at h'
          exact h')
      (fun vs z m hl hz => by
        match vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
            signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          rw [bytesAt_zero hz]) hsat
    exact scrubbedFns rfl ⟨hv', hok⟩ hc.setup (by cases v.callee.frames <;> decide) (by cases v.callee.frames <;> decide)
      (by cases v.callee.frames <;> decide)

theorem signMessageDet44 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa44 "mldsa44" prepared)
      (messageDetK mlDsa44 prepared ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (Impl.MlDsa.AArch64.Fn.messageAddrs v.callee (Impl.MlDsa.AArch64.Fn.signName v.callee "mldsa44" prepared))) 224) 32 :=
  signMessageDet v (.inl rfl) "mldsa44" prepared

theorem signMessageDet65 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa65 "mldsa65" prepared)
      (messageDetK mlDsa65 prepared ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (Impl.MlDsa.AArch64.Fn.messageAddrs v.callee (Impl.MlDsa.AArch64.Fn.signName v.callee "mldsa65" prepared))) 224) 32 :=
  signMessageDet v (.inr (.inl rfl)) "mldsa65" prepared

theorem signMessageDet87 (prepared : Bool) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa87 "mldsa87" prepared)
      (messageDetK mlDsa87 prepared ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (Impl.MlDsa.AArch64.Fn.messageAddrs v.callee (Impl.MlDsa.AArch64.Fn.signName v.callee "mldsa87" prepared))) 224) 32 :=
  signMessageDet v (.inr (.inr rfl)) "mldsa87" prepared

end

end VG.Proof.MlDsa.AArch64.Fn
