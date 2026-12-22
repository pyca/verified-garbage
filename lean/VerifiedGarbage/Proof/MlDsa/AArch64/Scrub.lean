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
import VerifiedGarbage.Proof.Framework.AArch64.GoEntry
import VerifiedGarbage.Proof.Framework.AArch64.GoFill
import VerifiedGarbage.Proof.Sha3.AArch64.GoEntryS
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
and its whole stack zeroed (`Impl.MlDsa.AArch64.Fn`), or as a function of Go's
(`goEntry`), each of whose functions zeroes its own data. `pk_tr` as emitted is
`Impl.MlDsa.AArch64.Fn.pkTr`, whose registers are its own with those its
permutation states it writes. `Fn` below has the theorems, which the
registrations bind.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Scrub
open VG.Impl.Frame.AArch64 (Frames)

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

`Scrub.scrubSide` of the two functions, with each parameter set, with the
frame record and without it, and what Go's frames need of the code
(`goable`): evaluated here, by the kernel. -/

open VG.Impl.Frame.AArch64 (framed goable) in
/-- Of preparing a verifying key. -/
theorem preparePublicSide {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (scrubSide (framed (Impl.MlDsa.AArch64.PreparedKey.preparePublic p)) 96 0 Impl.MlDsa.AArch64.Fn.preparePublicClear [] &&
      (scrubSide (Impl.MlDsa.AArch64.PreparedKey.preparePublic p) 80 0 Impl.MlDsa.AArch64.Fn.preparePublicClear [] &&
        goable (Impl.MlDsa.AArch64.PreparedKey.preparePublic p))) = true := by
  have e : ([mlDsa44, mlDsa65, mlDsa87].all fun p =>
      scrubSide (framed (Impl.MlDsa.AArch64.PreparedKey.preparePublic p)) 96 0 Impl.MlDsa.AArch64.Fn.preparePublicClear [] &&
      (scrubSide (Impl.MlDsa.AArch64.PreparedKey.preparePublic p) 80 0 Impl.MlDsa.AArch64.Fn.preparePublicClear [] &&
        goable (Impl.MlDsa.AArch64.PreparedKey.preparePublic p))) = true := by lit_decide
  exact List.all_eq_true.mp e p (mem_of hp)

open VG.Impl.Frame.AArch64 (framed goable) in
/-- Of preparing a signing key. -/
theorem prepareSecretSide {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (scrubSide (framed (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p)) 96 0 Impl.MlDsa.AArch64.Fn.prepareSecretClear [] &&
      (scrubSide (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p) 80 0 Impl.MlDsa.AArch64.Fn.prepareSecretClear [] &&
        goable (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p))) = true := by
  have e : ([mlDsa44, mlDsa65, mlDsa87].all fun p =>
      scrubSide (framed (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p)) 96 0 Impl.MlDsa.AArch64.Fn.prepareSecretClear [] &&
      (scrubSide (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p) 80 0 Impl.MlDsa.AArch64.Fn.prepareSecretClear [] &&
        goable (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p))) = true := by lit_decide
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
    scrubSide (Impl.Frame.AArch64.framed (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p)) 80 0
        (Impl.MlDsa.AArch64.Fn.pkTrOwn.union v.callee.clear) [] = true ∧
      scrubSide (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p) 64 0
        (Impl.MlDsa.AArch64.Fn.pkTrOwn.union v.callee.clear) [] = true := by
  have hs := pkTr_all v.callee p (sideAll_union_left (a := Impl.MlDsa.AArch64.Fn.pkTrOwn) (b := v.callee.clear) (pkTr_own p))
    (absorbWith_side v (by decide)) (padWith_side v (by decide)) (squeezeWith_side v (by decide))
  have h : (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p).aarch64Depth ≤ 4 := by
    simp only [Impl.MlDsa.AArch64.PkTr.pkTrWith, Impl.MlDsa.AArch64.KeyGen.shake256With,
      Impl.MlKem.AArch64.hashWith, Impl.MlKem.AArch64.hashFromWith, Impl.MlKem.AArch64.absorbsWith, Impl.MlKem.AArch64.squeezesWith, Impl.Sha3.AArch64.callAs,
      Code.aarch64Depth]
    have := v.absorb_depth; have := v.pad_depth; have := v.squeeze_depth
    omega
  exact ⟨scrubSide_union (by decide) (by rw [depth_framed]; omega_using [h]) (by decide) ((sideAll_framed _).trans hs) (by decide),
    scrubSide_union (by decide) (by omega_using [h]) (by decide) hs (by decide)⟩

end VG.Proof.MlDsa.AArch64.Scrub

/-! ## The functions

Each function as emitted (`Impl.MlDsa.AArch64.Fn`), with its frame record and
its cleanup or, for Go (`go`), with the frames Go's assembler writes, meets
its contract in constant time and returns without secret residue. -/

namespace VG.Proof.MlDsa.AArch64.Fn
open VG.Impl.Frame.AArch64 (Frames)

open VG.AArch64 VG.AArch64.Scrub VG.Spec.MlDsa
open VG.Impl.Frame.AArch64 (framed framedData goable goBody goEntry goOk dataOf)
open VG.Impl.Scrub.AArch64 (scrubAll scrubTail clearCode Clear)

private theorem inames_of_side {c : Prog isa} {W : Nat} {cl : Clear} (hW : 0 < W) (hs : scrubSide c W 0 cl [] = true) :
    ∀ m ∈ inames c, False := fun m hm => by
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true] at hs
  exact absurd (of_decide_eq_true (List.all_eq_true.mp hs.1.1.1.1.2 m hm)) (by simp [tableFns])

/-- A function that calls nothing by address and takes no table of constants, in its frame record. -/
private theorem leafR {sig : Sig} {K : Nat → Contract isa} {n W : Nat} {c : Prog isa} {cl : Clear}
    (hl : LocalContract abi sig K) (hk : (sig.words abi.ptrBits).length ≤ 8) (hv : Verified target c (K n))
    (hok : ∀ W N, 0 < W → W ≤ N → ScrubAllOk (K N) W 0) (hW : n + 16 = W)
    (hs : scrubSide (framed c) W 0 cl [] = true) (hsat : ∃ s, (K W).pre s) :
    VerifiedScrubbed target (scrubAll W 0 cl (framed c)) (K W) 0 := by
  subst hW
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  have h0 : 0 < n + 16 := Nat.add_pos_right n (by decide)
  have hW : 0 < n + 16 ∧ n + 16 < 4096 ∧ (n + 16) % 16 = 0 := by
    simp only [scrubSide, Nat.pos_iff_ne_zero.mp h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact ⟨h0, hs.1.1.1.1.1.1.1, hs.1.1.1.1.1.1.2⟩
  have h := VG.Verified.framedL .abi hl hv hk hsat
  have hok' := hok (n + 16) (n + 16) h0 (Nat.le_refl _)
  exact ⟨Verified.scrubAllOfV h hok' hs,
    noResidue_scrubAll hwf hkp h hW hok'.room (depth_of_side hs) hdit (fun _ _ _ m hm => (inames_of_side h0 hs m hm).elim) hrb,
    (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAll hwf hdit hok'.room (depth_of_side hs)⟩

/-- `leafR`, with Go's frames. -/
private theorem leafG {sig : Sig} {K : Nat → Contract isa} {n M : Nat} {c : Prog isa} {cl : Clear}
    (hl : LocalContract abi sig K) (hk : (sig.words abi.ptrBits).length ≤ 8) (hv : Verified target c (K n))
    (hok : ∀ W N, 0 < W → W ≤ N → ScrubAllOk (K N) W 0) (hn : 0 < n) (hs : scrubSide c n 0 cl [] = true)
    (hg : goable c = true) (hM : n + 16 ≤ M) (hN : 16 * c.aarch64Depth + (if dataOf c = 0 then 32 else 48) ≤ M)
    (hsat : ∃ s, (K M).pre s) : VerifiedScrubbed target (goEntry 0 cl c) (K M) 0 := by
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  exact goVerified .abi (fun hl hN hs => RecAbi.abi.ghostOk hl hN hs) hl hv.lr hwf hkp hrb (hok n n hn (Nat.le_refl _)) hdit
    (depth_of_side hs) (fun _ _ _ m hm => (inames_of_side hn hs m hm).elim) hk hg hN hM hsat

private theorem preparePublicKey_local (p : Params) : LocalContract abi (preparePublicKeySig p) fun n => preparePublicKeyContract p abi n := by
  entry_local [preparePublicKeySig, PreparedPublicKey, PolyStored, preparedPublicKeyBytes]
  all_goals
    simp only [preparedPublicKeyBytes, show ∀ x, 4 * Spec.MlDsa.n * x = 1024 * x from fun _ => rfl]
    have hn : Spec.MlDsa.n = 256 := rfl
    omega

private theorem prepareSecretKey_local (p : Params) : LocalContract abi (prepareSecretKeySig p) fun n => prepareSecretKeyContract p abi n := by
  entry_local [prepareSecretKeySig, PreparedSecretKey, PolyStored, preparedSecretKeyBytes]
  all_goals
    simp only [preparedSecretKeyBytes, show ∀ x, 4 * Spec.MlDsa.n * x = 1024 * x from fun _ => rfl]
    have hn : Spec.MlDsa.n = 256 := rfl
    omega

private theorem pkTr_local (p : Params) : LocalContract abi (pkTrSig p) fun n => pkTrContract p abi n := by
  entry_local [pkTrSig]

theorem preparePublic {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic p fr) (preparePublicKeyContract p abi (if fr = .go then 128 else 96)) 0 := by
  have h := Scrub.preparePublicSide hp
  simp only [Bool.and_eq_true] at h
  have hd := depth_of_side h.2.1
  have hv := Proof.MlDsa.AArch64.PreparedKey.preparePublic_verified p hp
  have hsat := Proof.MlDsa.AArch64.PreparedKey.public_sat hp
  cases fr
  · exact leafR (K := fun n => preparePublicKeyContract p abi n) (preparePublicKey_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.preparePublicOk hp h h') rfl h.1
      (FrameAbi.abi.stackMono (Nat.le_of_ble_eq_true rfl) (by decide) hsat)
  · exact leafG (M := 128) (K := fun n => preparePublicKeyContract p abi n) (preparePublicKey_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.preparePublicOk hp h h') (by decide) h.2.1 h.2.2 (by decide)
      (by split <;> omega_using [hd]) hsat

theorem preparePublic44 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa44 fr) (preparePublicKeyContract mlDsa44 abi (if fr = .go then 128 else 96)) 0 :=
  preparePublic (.inl rfl) fr

theorem preparePublic65 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa65 fr) (preparePublicKeyContract mlDsa65 abi (if fr = .go then 128 else 96)) 0 :=
  preparePublic (.inr (.inl rfl)) fr

theorem preparePublic87 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.preparePublic mlDsa87 fr) (preparePublicKeyContract mlDsa87 abi (if fr = .go then 128 else 96)) 0 :=
  preparePublic (.inr (.inr rfl)) fr

theorem prepareSecret {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret p fr) (prepareSecretKeyContract p abi (if fr = .go then 128 else 96)) 0 := by
  have h := Scrub.prepareSecretSide hp
  simp only [Bool.and_eq_true] at h
  have hd := depth_of_side h.2.1
  have hv := Proof.MlDsa.AArch64.PreparedKey.prepareSecret_verified p hp
  have hsat := Proof.MlDsa.AArch64.PreparedKey.secret_sat hp
  cases fr
  · exact leafR (K := fun n => prepareSecretKeyContract p abi n) (prepareSecretKey_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.prepareSecretOk hp h h') rfl h.1
      (FrameAbi.abi.stackMono (Nat.le_of_ble_eq_true rfl) (by decide) hsat)
  · exact leafG (M := 128) (K := fun n => prepareSecretKeyContract p abi n) (prepareSecretKey_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.prepareSecretOk hp h h') (by decide) h.2.1 h.2.2 (by decide)
      (by split <;> omega_using [hd]) hsat

theorem prepareSecret44 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa44 fr) (prepareSecretKeyContract mlDsa44 abi (if fr = .go then 128 else 96)) 0 :=
  prepareSecret (.inl rfl) fr

theorem prepareSecret65 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa65 fr) (prepareSecretKeyContract mlDsa65 abi (if fr = .go then 128 else 96)) 0 :=
  prepareSecret (.inr (.inl rfl)) fr

theorem prepareSecret87 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepareSecret mlDsa87 fr) (prepareSecretKeyContract mlDsa87 abi (if fr = .go then 128 else 96)) 0 :=
  prepareSecret (.inr (.inr rfl)) fr

/-! ### The code, with any implementation of the permutation

Each function's code is the code built with the permutation's body empty and
a hole in the place of its backend's function for whole blocks, if it has one,
with those holes filled (`Code.fill2`): an equation the kernel checks with the implementation a
variable. What the cleanup and Go's frames need of the code (`BodyOk`) is
evaluated of that closed code, once for each parameter set and each kind
of paired sampler (`Callee.pairedSha3`), and holds for every implementation. -/

/-- What is needed of code that calls nothing by address: no instruction writes PSTATE.DIT, its frames
take at most `16 * d` bytes and hold `n` bytes of data, and `toGo` knows them. -/
private structure BodyOk (d n : Nat) (c : Prog isa) : Prop where
  side : sideAll (fun i => !i.writesDit) c = true
  depth : c.aarch64Depth ≤ d
  data : dataOf c = n
  go : goOk n c = true

/-- The same of the functions of a backend. -/
private structure CallsOk (c : Impl.Sha3.AArch64.Callee) : Prop where
  side : sideAll (fun i => !i.writesDit) c.code = true
  depth : c.code.aarch64Depth ≤ 3
  go : goOk 0 (.call c.name c.code) = true
  sideB : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true
  depthB : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ 3
  goB : ∀ n code, c.blocks = some (n, code) → goOk 0 (.call n code) = true

private theorem callsOk (v : Proof.Sha3.AArch64.Permutation) : CallsOk v.callee :=
  ⟨sideAll_noDit_of_calleeSide v.scrub, v.depth, v.goOk,
    fun n code h => sideAll_noDit_of_calleeSide (v.blocksScrub n code h), v.blocksDepth, v.blocksGoOk⟩

/-- The backend with the holes, of either kind of paired sampler, without a function for whole
blocks (`holed`) and with one (`holedB`). -/
private abbrev holed (sfx : String) (cl : Clear) (ps : Bool) (ts : Bool := false) : Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, none, sfx, ts⟩

@[inherit_doc holed]
private abbrev holedB (sfx : String) (cl : Clear) (ps : Bool) (ts : Bool := false) : Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, some ("", .seq (.block []) (.block [])), sfx, ts⟩

/-- `BodyOk`, of the closed code `e`. -/
private noncomputable def sdB (e : Prog isa) (d n : Nat) : Bool :=
  (sideAll (fun i => !i.writesDit) e && Nat.ble (Code.aarch64Depth2 3 3 e) d) && (Nat.beq (dataOf e) n && goOk n e)

private theorem bodyOk_of {c e : Prog isa} {d n : Nat} {nm : String} {code b : Prog isa} (hc : c = Code.fill2 (.call nm code) b e)
    (h : sdB e d n = true) (hs : sideAll (fun i => !i.writesDit) code = true) (hd : code.aarch64Depth ≤ 3)
    (hg : goOk 0 (.call nm code) = true) (hsb : sideAll (fun i => !i.writesDit) b = true) (hdb : b.aarch64Depth ≤ 3)
    (hgb : goOk 0 b = true) (hbb : dataOf b = 0) : BodyOk d n c := by
  simp only [sdB, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  obtain ⟨g₁, g₂⟩ := side_depth_of_fill2 (a := .call nm code) hc hs hd hsb hdb h₁ (Nat.le_of_ble_eq_true h₂)
  subst hc
  exact ⟨g₁, g₂, (dataOf_fill2 rfl hbb e).trans (Nat.eq_of_beq_eq_true h₃), goOk_fill2 hg hgb rfl hbb e n h₄⟩

/-- `BodyOk` of the code `F` builds with the backend `c`, from the code it builds with holes. -/
private theorem bodyOk_fill {F : Impl.Sha3.AArch64.Callee → Prog isa} {d n : Nat} {nm : String} {code : Prog isa}
    {sfx : String} {cl : Clear} {ps : Bool} {ao : Option (String × Prog isa)} {fs : String} {ts ts' : Bool}
    (hc : CallsOk ⟨nm, code, sfx, cl, ps, ao, fs, ts⟩)
    (h₁ : F ⟨nm, code, sfx, cl, ps, none, fs, ts⟩ = Code.fill2 (.call nm code) (.block []) (F (holed sfx cl ps ts')))
    (h₂ : ∀ bn bc, F ⟨nm, code, sfx, cl, ps, some (bn, bc), fs, ts⟩ =
      Code.fill2 (.call nm code) (.call bn bc) (F (holedB sfx cl ps ts')))
    (h : sdB (F (holed sfx cl ps ts')) d n = true ∧ sdB (F (holedB sfx cl ps ts')) d n = true) :
    BodyOk d n (F ⟨nm, code, sfx, cl, ps, ao, fs, ts⟩) := by
  rcases ao with _ | ⟨bn, bc⟩
  · exact bodyOk_of h₁ h.1 hc.side hc.depth hc.go rfl (Nat.zero_le _) rfl rfl
  · exact bodyOk_of (h₂ bn bc) h.2 hc.side hc.depth hc.go (hc.sideB bn bc rfl) (hc.depthB bn bc rfl) (hc.goB bn bc rfl) rfl

private noncomputable def sdP (c : Impl.Sha3.AArch64.Callee) (p : Params) : Bool :=
  sdB (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) 5 0 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 7 32 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) 7 32 &&
  sdB (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) 5 0))

private noncomputable def sdC (c : Impl.Sha3.AArch64.Callee) : Bool :=
  (sdP c mlDsa44 && (sdP c mlDsa65 && sdP c mlDsa87)) &&
  (sdB (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)) 5 0 &&
   sdB (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)) 5 0)

/-- Signing with three states at a time (`Callee.threeStates`), which no other function has. -/
private noncomputable def sdT (c : Impl.Sha3.AArch64.Callee) : Bool :=
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa44) 7 32 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa65) 7 32 &&
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa87) 7 32)

/-- The code of every function, in one evaluation: the functions, the parameter sets and the kinds
of backend share most of it, which the kernel generates once. -/
private theorem sd_all (sfx : String) (cl : Clear) :
    (((sdC (holed sfx cl false) && sdC (holed sfx cl true)) &&
      (sdC (holedB sfx cl false) && sdC (holedB sfx cl true))) &&
      (sdT (holed sfx cl true true) && sdT (holedB sfx cl true true))) = true := by
  kernel_rfl

private theorem sdC_ok (sfx : String) (cl : Clear) (ps : Bool) :
    sdC (holed sfx cl ps) = true ∧ sdC (holedB sfx cl ps) = true := by
  have h := sd_all sfx cl
  simp only [Bool.and_eq_true] at h
  cases ps
  · exact ⟨h.1.1.1, h.1.2.1⟩
  · exact ⟨h.1.1.2, h.1.2.2⟩

private theorem sdT_params {c : Impl.Sha3.AArch64.Callee} (h : sdT c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 7 32 = true := by
  simp only [sdT, Bool.and_eq_true] at h
  rcases hp with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

private theorem sdC_params {c : Impl.Sha3.AArch64.Callee} (h : sdC c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) 5 0 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 7 32 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) 7 32 = true ∧
    sdB (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) 5 0 = true := by
  simp only [sdC, sdP, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  rcases hp with rfl | rfl | rfl
  exacts [h1, h2, h3]

/-- The same of signing, of either kind. -/
private theorem sdS_ok (sfx : String) (cl : Clear) (ps ts : Bool) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain (holed sfx cl ps (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holed sfx cl ps (ps && ts))) p) 7 32 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain (holedB sfx cl ps (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holedB sfx cl ps (ps && ts))) p) 7 32 = true := by
  have h := sdC_ok sfx cl ps
  have hT := sd_all sfx cl
  simp only [Bool.and_eq_true] at hT
  cases ps
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  cases ts
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  · exact ⟨sdT_params hT.2.1 hp, sdT_params hT.2.2 hp⟩

private theorem keyGen_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 5 0 (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) (ts' := false) hc ?_ (fun _ _ => ?_)
    ⟨(sdC_params h.1 hp).1, (sdC_params h.2 hp).1⟩ <;>
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl

private theorem signWC_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 7 32 (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p)
    (ts' := ps && ts) hc ?_ (fun _ _ => ?_) (sdS_ok sfx cl ps ts hp) <;>
    rcases hp with rfl | rfl | rfl <;> cases ps <;> cases ts <;> kernel_rfl

private theorem verifyWC_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 7 32 (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p)
    (ts' := false) hc ?_ (fun _ _ => ?_) ⟨(sdC_params h.1 hp).2.2.1, (sdC_params h.2 hp).2.2.1⟩ <;>
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl

private theorem pkTr_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 5 0 (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.PkTr.pkTrWith c p)
    (ts' := false) hc ?_ (fun _ _ => ?_) ⟨(sdC_params h.1 hp).2.2.2, (sdC_params h.2 hp).2.2.2⟩ <;>
    rcases hp with rfl | rfl | rfl <;> kernel_rfl

private theorem muHash_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {tr : Impl.MlDsa.AArch64.Message.Arg}
    (htr : tr = .slotOff Impl.MlDsa.AArch64.Message.fKey 64 ∨ tr = .slot Impl.MlDsa.AArch64.Message.fRnd) :
    BodyOk 5 0 (Impl.MlDsa.AArch64.Message.muHash c tr) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  simp only [sdC, Bool.and_eq_true] at h
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.Message.muHash c tr) (ts' := false) hc ?_ (fun _ _ => ?_) ?_
  · rcases htr with rfl | rfl <;> kernel_rfl
  · rcases htr with rfl | rfl <;> kernel_rfl
  · rcases htr with rfl | rfl
    exacts [⟨h.1.2.1, h.2.2.1⟩, ⟨h.1.2.2, h.2.2.2⟩]

theorem pkTr (v : Proof.Sha3.AArch64.Permutation) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee p fr) (pkTrContract p abi (if fr = .go then 128 else 80)) 0 := by
  have hs := Scrub.pkTr_side v p
  have hb := pkTr_ok (callsOk v) hp
  have hv := Proof.MlDsa.AArch64.PkTr.pkTr_verified v _ hp
  have hd := depth_of_side hs.2
  cases fr
  · exact leafR (K := fun n => pkTrContract p abi n) (pkTr_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.pkTrOk p h h') rfl hs.1 ⟨_, Proof.MlDsa.AArch64.PkTr.pkTrSat_pre hp (by decide)⟩
  · exact leafG (M := 128) (K := fun n => pkTrContract p abi n) (pkTr_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.pkTrOk p h h') (by decide) hs.2 (by rw [goable, hb.data, hb.go]; rfl) (by decide)
      (by rw [ite_eq_left hb.data]; omega_using [hd]) ⟨_, Proof.MlDsa.AArch64.PkTr.pkTrSat_pre hp (by decide)⟩

theorem pkTr44 (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa44 fr) (pkTrContract mlDsa44 abi (if fr = .go then 128 else 80)) 0 :=
  pkTr v (.inl rfl) fr

theorem pkTr65 (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa65 fr) (pkTrContract mlDsa65 abi (if fr = .go then 128 else 80)) 0 :=
  pkTr v (.inr (.inl rfl)) fr

theorem pkTr87 (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa87 fr) (pkTrContract mlDsa87 abi (if fr = .go then 128 else 80)) 0 :=
  pkTr v (.inr (.inr rfl)) fr

/-! ### Code that calls functions by their addresses

What the cleanup, Go's frames and `Verified.via` need of code that may call functions indirectly, which `sideAll`
does not admit, is stated as it is: no instruction writes PSTATE.DIT, each indirect call is of one function
(`Code.okI`), and the functions it calls indirectly are those it holds the addresses of. -/

section Indirect
open VG.Proof.Sha3.AArch64 (Via)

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

open VG.Impl.Sha3.AArch64 (viaSAt entryS frameDS)

/-- What the cleanup and the functions that call it need of the code `c`: no instruction writes PSTATE.DIT, each
indirect call is of one function, one of `S`, and its frames take at most `16 * d` bytes. -/
private structure CodeOk (S : List String) (d : Nat) (c : Prog isa) : Prop where
  noDit : recAll (fun i => !i.writesDit) c = true
  okI : Proof.Sha3.AArch64.Code.okI c = true
  names : ∀ m ∈ inames c, m ∈ S
  depth : c.aarch64Depth ≤ d

private theorem CodeOk.of_side {S : List String} {d : Nat} {c : Prog isa}
    (h : sideAll (fun i => !i.writesDit) c = true) (hd : c.aarch64Depth ≤ d) : CodeOk S d c :=
  ⟨recAll_of_sideAll h, Proof.Sha3.AArch64.okI_of_sideAll h,
    fun m hm => by rw [inames_of_noIcall (noIcall_of_sideAll h)] at hm; exact (nomatch hm), hd⟩

private theorem CodeOk.framed {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) :
    CodeOk S (d + 1) (framed c) :=
  ⟨(recAll_framed _).trans h.noDit, by
      simp only [Impl.Frame.AArch64.framed, Proof.Sha3.AArch64.Code.okI, Bool.true_and]; exact h.okI,
    h.names, by rw [depth_framed]; exact Nat.add_le_add_right h.depth 1⟩

private theorem CodeOk.framedData {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) (fr : Frames) :
    CodeOk S (d + if fr = .go then 2 else 1) (framedData fr c) := by
  cases fr
  · exact h.framed
  · exact h.framed.framed

private theorem CodeOk.framedIf {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) (data : Bool) :
    CodeOk S (d + if data then 2 else 1)
      (if data then Impl.Frame.AArch64.framed (Impl.Frame.AArch64.framed c) else Impl.Frame.AArch64.framed c) := by
  cases data
  · exact h.framed
  · exact h.framed.framed

private theorem CodeOk.mono {S S' : List String} {d d' : Nat} {c : Prog isa} (h : CodeOk S d c)
    (hS : ∀ m ∈ S, m ∈ S') (hd : d ≤ d') : CodeOk S' d' c :=
  ⟨h.noDit, h.okI, fun m hm => hS m (h.names m hm), Nat.le_trans h.depth hd⟩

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

private theorem okI_clearCode (b : Bool) : Proof.Sha3.AArch64.Code.okI (clearCode b Clear.all) = true :=
  Proof.Sha3.AArch64.okI_of_sideAll (sideAll_clearCode (p := fun i => !i.touchesDit) (.inr clearAll_wf) rfl rfl
    (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl)

private theorem noDit_clearCode (b : Bool) : (clearCode b Clear.all).all (fun i => !i.touchesDit) = true :=
  all_of_recAll (recAll_of_sideAll (sideAll_clearCode (.inr clearAll_wf) rfl rfl
    (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl))
    (depth_clearCode ..)

/-- A function's code with its cleanup, for the functions that call it: Rust's, and Go's, with the frame records
its base code has. -/
private theorem CodeOk.callee {S : List String} {d W : Nat} {c : Prog isa} (h : CodeOk S d c) (fr : Frames) (data : Bool)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : fr = .rust → 16 * (d + 1) ≤ W) :
    CodeOk S (if fr = .go then d + (if data then 2 else 1) else W / 16) (Impl.MlDsa.AArch64.Fn.callee fr W c data) := by
  cases fr
  · have h' := h.framed
    refine ⟨recAll_scrubAll clearAll_wf h'.noDit, ?_, fun m hm => h.names m (inames_scrubAll (cl := Clear.all) (c := Impl.Frame.AArch64.framed c) (W := W) (rb := 32) ▸ hm),
      (Nat.le_div_iff_mul_le (by decide)).mpr (by
        have := depth_scrubAll (cl := Clear.all) (rb := 32) (c := Impl.Frame.AArch64.framed c) (W := W)
          (Nat.le_trans (Nat.mul_le_mul_left 16 h'.depth) (hd rfl))
        exact Nat.mul_comm .. ▸ this)⟩
    have ht : Proof.Sha3.AArch64.Code.okI (scrubTail W) = true := by unfold scrubTail; split <;> rfl
    show Proof.Sha3.AArch64.Code.okI (scrubAll W 32 Clear.all (Impl.Frame.AArch64.framed c)) = true
    rw [scrubAll_eq hW]
    simp only [Impl.Scrub.AArch64.withRet, Proof.Sha3.AArch64.Code.okI, okI_clearCode, h'.okI, ht, Bool.and_self]
  · refine CodeOk.framedIf (d := d) ⟨?_, ?_, fun m hm => h.names m (by rwa [inames_goBody] at hm), ?_⟩ data
    · have hl : recAll (fun i => !i.writesDit) (clearCode false Clear.all) = true :=
        recAll_of_sideAll (sideAll_clearCode (.inr clearAll_wf) rfl rfl
          (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl)
      simp only [goBody, Impl.Scrub.AArch64.withRet, recAll, h.noDit, hl, Bool.true_and]
      decide
    · simp only [goBody, Impl.Scrub.AArch64.withRet, Proof.Sha3.AArch64.Code.okI, okI_clearCode, h.okI, Bool.and_self]
    · simp only [goBody, Impl.Scrub.AArch64.withRet, Code.aarch64Depth, depth_clearCode, Nat.max_zero]
      exact h.depth

/-- No instruction of a function touches PSTATE.DIT, if those of its code but for the cleanup and the frame do not. -/
private theorem callee_nd {W : Nat} {c : Prog isa} (h : c.all (fun i => !i.touchesDit) = true) (fr : Frames) (data : Bool)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hT : (scrubTail W).all (fun i => !i.touchesDit) = true) :
    (Impl.MlDsa.AArch64.Fn.callee fr W c data).all (fun i => !i.touchesDit) = true := by
  cases fr
  · show (scrubAll W 32 Clear.all (framed c)).all (fun i => !i.touchesDit) = true
    rw [scrubAll_eq hW]
    show ((((framed c).all (fun i => !i.touchesDit) && (clearCode false Clear.all).all (fun i => !i.touchesDit)) &&
      (Impl.Scrub.AArch64.retFix 32).all (fun i => !i.touchesDit)) && (scrubTail W).all (fun i => !i.touchesDit)) = true
    rw [Proof.Sha3.AArch64.noDit_framed, h, noDit_clearCode, hT]
    rfl
  · show (if data then framed (framed (goBody 32 Clear.all c)) else framed (goBody 32 Clear.all c)).all
      (fun i => !i.touchesDit) = true
    rw [show (if data then framed (framed (goBody 32 Clear.all c)) else framed (goBody 32 Clear.all c)) =
      framedData (if data then .go else .rust) (goBody 32 Clear.all c) by cases data <;> rfl,
      Proof.Sha3.AArch64.noDit_framedData]
    show ((c.all (fun i => !i.touchesDit) && (clearCode false Clear.all).all (fun i => !i.touchesDit)) &&
      (Impl.Scrub.AArch64.retFix 32).all (fun i => !i.touchesDit)) = true
    rw [h, noDit_clearCode]
    rfl

/-- Go's function can be called by code that is given Go's frames. -/
private theorem goFnOk_callee {W : Nat} {c : Prog isa} (h : goable c = true) (data : Bool)
    (hdt : data = false → dataOf c = 0) : goFnOk (Impl.MlDsa.AArch64.Fn.callee .go W c data) = true := by
  simp only [goable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hg := goOk_goBody (rb := 32) (cl := Clear.all) clearAll_wf h.2
  cases data
  · rw [hdt rfl] at hg
    exact goFnOk_one ((dataOf_goBody ..).trans (hdt rfl)) hg
  · exact goFnOk_two (by rw [dataOf_goBody]; exact h.1.1) (by rw [dataOf_goBody]; exact h.1.2) (by rw [dataOf_goBody]; exact hg)

/-! ### The contracts -/

/-- What the cleanup and the frames need of a contract, `K n` with `n` bytes of stack, of code that calls the
functions of `S` by their addresses. -/
private structure KOk (A : Abi isa) (S : List String) (K : Nat → Contract isa) : Prop where
  frame : FrameAbi A
  recs : RecAbi A
  loc : ∃ sig, LocalContract A sig K ∧ (sig.words A.ptrBits).length ≤ 8
  scrub : ∀ n W, 0 < W → W ≤ n → ScrubAllOk (K n) W 32
  syms : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ m ∈ S, s₁.syms m = s₂.syms m

section
variable {A : Abi isa} {S : List String} {K : Nat → Contract isa}

private theorem KOk.pubSyms (h : KOk A S K) {n : Nat} {s₁ s₂ : State} (hp : (K n).pub s₁ s₂) :
    ∀ m ∈ S, s₁.syms m = s₂.syms m := by
  obtain ⟨sig, ⟨pre, post, wa, leak, hK, -⟩, -⟩ := h.loc
  rw [hK] at hp
  exact h.syms _ _ (contract_pub hp)

private theorem KOk.sat (h : KOk A S K) {n N : Nat} (hn : n ≤ N) (hs : ∃ s, (K N).pre s) : ∃ s, (K n).pre s := by
  obtain ⟨sig, ⟨pre, post, wa, leak, hK, -⟩, hk⟩ := h.loc
  rw [hK] at hs ⊢
  exact h.frame.stackMono hk hn hs

private theorem KOk.mono (h : KOk A S K) {n N : Nat} (hn : n ≤ N) {c : Prog isa} (hv : Verified target c (K n))
    (hs : ∃ s, (K N).pre s) : Verified target c (K N) := by
  obtain ⟨sig, ⟨pre, post, wa, leak, hK, -⟩, hk⟩ := h.loc
  rw [hK] at hs hv ⊢
  exact ⟨fun s hs => hv.1 s (h.frame.preMono hk hn hs), fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    hv.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (h.frame.preMono hk hn p₁) (h.frame.preMono hk hn p₂) hp e₁ e₂, hs⟩

private theorem KOk.framed (h : KOk A S K) {n : Nat} {c : Prog isa} (hv : VerifiedLr c (K n))
    (hs : ∃ s, (K (n + 16)).pre s) : Verified target (framed c) (K (n + 16)) :=
  let ⟨_, hl, hk⟩ := h.loc
  hv.framedL h.frame hl hk hs

/-- **A function as emitted**, Rust's or Go's, from the contract its code meets. -/
private theorem emittedV (fr : Frames) (h : KOk A S K) {n W R M d : Nat} {c : Prog isa} (hv : VerifiedLr c (K n))
    (hc : CodeOk S d c) (hg : fr = .go → goable c = true) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hd : fr = .rust → 16 * (d + 1) ≤ W) (hWR : W ≤ R) (hnR : n + 16 = R) (hdn : fr = .go → 0 < n ∧ 16 * d ≤ n)
    (hM : n + 16 ≤ M) (hdM : fr = .go → dataOf c = 0 ∧ 16 * d + 32 ≤ M ∨ 16 * d + 48 ≤ M)
    (hs : ∃ s, (K (if fr = .go then M else R)).pre s) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.emitted fr W c) (K (if fr = .go then M else R)) 32 := by
  subst hnR
  cases fr
  · have h' := hc.framed
    have hv' := h.framed hv hs
    have hok := h.scrub (n + 16) W hW.1 hWR
    have hdc := Nat.le_trans (Nat.mul_le_mul_left 16 h'.depth) (hd rfl)
    exact ⟨Verified.scrubAll clearAll_wf hv' hW (by decide) hok,
      noResidue_scrubAll clearAll_wf (clearAll_keeps _) hv' hW hok.room hdc h'.noDit
        (fun s₁ s₂ hp m hm => h.pubSyms hp m (h'.names m hm)) (by decide),
      (fun ty _ h => by cases ty <;> cases h),
      fpSafe_scrubAll clearAll_wf h'.noDit hok.room hdc⟩
  · simp only [↓reduceIte] at hs ⊢
    obtain ⟨sig, hl, hk⟩ := h.loc
    obtain ⟨h0, hdn⟩ := hdn rfl
    have hdc := Nat.mul_le_mul_left 16 hc.depth
    refine goVerified h.frame (fun hl hN hs => h.recs.ghostOk hl hN hs) hl hv clearAll_wf (clearAll_keeps _) (by decide)
      (h.scrub n n h0 (Nat.le_refl _)) hc.noDit (Nat.le_trans hdc hdn) ?_ hk (hg rfl) ?_ hM hs
    · intro s₁ s₂ hp m hm
      exact h.syms s₁ s₂ hp m (hc.names m hm)
    · rcases hdM rfl with ⟨h₀, h₁⟩ | h₁
      · rw [ite_eq_left h₀]; omega_using [hdc, h₁]
      · split <;> omega_using [hdc, h₁]

/-- **A function in the code of one that calls it**, with a contract that is Rust's and Go's. -/
private theorem calleeV (fr : Frames) (data : Bool) (h : KOk A S K) {n W N d : Nat} {c : Prog isa} (hv : VerifiedLr c (K n))
    (hc : CodeOk S d c) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hd : fr = .rust → 16 * (d + 1) ≤ W) (hWR : W ≤ n + 16) (h0 : 0 < n) (hN : n + (if data then 32 else 16) = N)
    (hs : ∃ s, (K N).pre s) :
    Verified target (Impl.MlDsa.AArch64.Fn.callee fr W c data) (K N) := by
  have hn : n + 16 ≤ N := by rw [← hN]; split <;> omega_using []
  have hs' := h.sat hn hs
  cases fr
  · exact h.mono hn (emittedV .rust h (M := n + 16) hv hc (nofun) hW hd hWR rfl (nofun) (Nat.le_refl _) (nofun) hs').verified hs
  · have hok : ScrubAllOk (K n) 0 32 :=
      have hok := h.scrub n n h0 (Nat.le_refl _)
      ⟨fun s hs => (hok.room s hs).mono (Nat.zero_le _),
        fun s u u' hs hq hm hr => hok.post s u u' hs hq (fun a _ => hm a (Nat.not_lt_zero _)) hr, hok.pub⟩
    have h₁ := h.framed (VerifiedLr.scrubAllG0 (b := false) (rb := 32) clearAll_wf hv (by decide) hok) hs'
    subst hN
    cases data
    · exact h₁
    · exact h.framed h₁.lr hs

end

end Indirect

open VG.Proof.MlDsa.AArch64.PreparedKey (rawSignK rawVerifyK messageSignK messageVerifyK)

/-! ### The contracts read the memory only within the functions' buffers -/

/-- What a function's precondition, postcondition and leakage read of the memory, for `Proof.Sha3.AArch64.Verified.entryS`
and `LocalContract`. -/
private structure Bufs (sg : Sig) (pre : Curry (sg.words abi.ptrBits) (Mem → Prop)) (post : sg.Post abi.ptrBits)
    (leak : Option (Curry (sg.words abi.ptrBits) (Mem → List Nat))) : Prop where
  args : (sg.words abi.ptrBits).length ≤ 8
  lists : Sig.noLists sg.params = true
  ret : sg.retBits abi.ptrBits = 32
  onPre : ∀ vs m₁ m₂, vs.length = (sg.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words abi.ptrBits) pre vs m₁ → Curry.apply (sg.words abi.ptrBits) pre vs m₂
  onPost : ∀ vs m₁ m₂ m' x, vs.length = (sg.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sg.words abi.ptrBits) post vs m₂ m' x
  onExit : ∀ vs m m₁ m₂ x, vs.length = (sg.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words abi.ptrBits) post vs m m₁ x → Curry.apply (sg.words abi.ptrBits) post vs m m₂ x
  onLeak : Sig.LeakLocal abi.ptrBits sg leak

/-- The contract `K A n`, with the tables of constants `C` and any functions called by their addresses, is one that
reads the memory only within the function's buffers. -/
private def BufsK (C : List (String × List (BitVec 64))) (K : Abi isa → Nat → Contract isa) : Prop :=
  ∃ c₀ cs sg pre post wa leak, C = c₀ :: cs ∧ Bufs sg pre post leak ∧
    (∀ n, K (abi.withConsts (c₀ :: cs)) n = sg.contract (abi.withConsts (c₀ :: cs)) pre post wa n leak) ∧
    ∀ f fs n, K ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) n =
      sg.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa n leak

/-- The memories agree on a function's buffers. -/
local macro "bufs_at " h:ident "[" s:ident "]" : tactic => `(tactic|
  simp only [$s:ident, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Elem.size, Nat.mul_one] at $h:ident)

/-- The postconditions, of the bytes they read. -/
private def KeyGenPost (p : Params) (seed pk sk : List Byte) (r : BitVec 32) : Prop :=
  Outcome (fun b => keyGenInternal p b seed) r (pk, sk)

@[inherit_doc KeyGenPost]
private def SignMuPost (p : Params) (sk mu rnd sg : List Byte) (r : BitVec 32) : Prop :=
  Outcome (fun b => signMu p b sk mu rnd) r sg

@[inherit_doc KeyGenPost]
private def VerifyMuPost (p : Params) (pk mu sg : List Byte) (r : BitVec 32) : Prop :=
  let v := fun b => verifyMu p b pk mu sg
  (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true)

@[inherit_doc KeyGenPost]
private def SignPost (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

@[inherit_doc KeyGenPost]
private def SignDetPost (p : Params) (sk msg ctx sg sg' : List Byte) (r : BitVec 32) : Prop :=
  SignPost p sk msg ctx deterministicRnd sg sg' r

@[inherit_doc KeyGenPost]
private def VerifyPost (p : Params) (pk msg ctx sg : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2
  | some M' =>
    let v := fun b => verifyInternal p b pk M' sg
    (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true)

private theorem bufs_keyGen {p : Params} :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => keyGenContract p A n := by
  · refine ⟨_, _, keyGenSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [seed, pk, sk, sc], _ =>
        bufs_at hb [keyGenSig]
        have h' : KeyGenPost p (Spec.Sha3.bytesAt m₁ seed 32) (Spec.Sha3.bytesAt m' pk p.pkLen)
          (Spec.Sha3.bytesAt m' sk p.skLen) x := h
        rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.1] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match vs, hlen with
      | [seed, pk, sk, sc], _ =>
        bufs_at hb [keyGenSig]
        have h' : KeyGenPost p (Spec.Sha3.bytesAt m seed 32) (Spec.Sha3.bytesAt m₁ pk p.pkLen)
          (Spec.Sha3.bytesAt m₁ sk p.skLen) x := h
        rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.2.1, ← Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [seed, pk, sk, sc], _ =>
        bufs_at hb [keyGenSig]
        exact (congrArg (keyGenLeak p) (Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.1)).symm

private theorem bufs_sign {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) :
    BufsK Proof.MlDsa.AArch64.Sign.pairedSignRootConsts fun A n => rawSignK p prepared A n := by
  cases prepared
  · show BufsK Proof.MlDsa.AArch64.Sign.pairedSignRootConsts fun A n => signContract p A n
    refine ⟨_, _, signSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) = signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3]
  · show BufsK Proof.MlDsa.AArch64.Sign.pairedSignRootConsts fun A n => preparedSignContract p A n
    refine ⟨_, _, VG.Spec.MlDsa.preparedSignSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [VG.Spec.MlDsa.preparedSignSig]
        exact Scrub.secret_congr (Scrub.agreeBuf (Scrub.sec_bytes p (Scrub.mem_of hp)) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [VG.Spec.MlDsa.preparedSignSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [VG.Spec.MlDsa.preparedSignSig]
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [VG.Spec.MlDsa.preparedSignSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) = signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3]

private theorem bufs_verify {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => rawVerifyK p prepared A n := by
  cases prepared
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => verifyContract p A n
    refine ⟨_, _, verifySig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [verifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        have h' : VerifyMuPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match vs, hlen with
      | [_, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [verifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ mu 64) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ mu 64) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3]
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => preparedVerifyContract p A n
    refine ⟨_, _, preparedVerifySig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [VG.Spec.MlDsa.preparedVerifySig]
        exact Scrub.public_congr (Scrub.agreeBuf (Scrub.pub_bytes p (Scrub.mem_of hp)) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [VG.Spec.MlDsa.preparedVerifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        have h' : VerifyMuPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match vs, hlen with
      | [_, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [VG.Spec.MlDsa.preparedVerifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ mu 64) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ mu 64) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3]

private theorem bufs_signMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) :
    BufsK Proof.MlDsa.AArch64.Sign.pairedSignRootConsts fun A n => messageSignK p prepared A n := by
  cases prepared
  · show BufsK Proof.MlDsa.AArch64.Sign.pairedSignRootConsts fun A n => signMessageContract p A n
    refine ⟨_, _, signMessageSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4, ← e5] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3, e4]
  · show BufsK Proof.MlDsa.AArch64.Sign.pairedSignRootConsts fun A n => preparedSignMessageContract p A n
    refine ⟨_, _, preparedSignMessageSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [preparedSignMessageSig]
        exact Scrub.secret_congr (Scrub.agreeBuf (Scrub.sec_bytes p (Scrub.mem_of hp)) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [preparedSignMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4, ← e5] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [preparedSignMessageSig]
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [preparedSignMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3, e4]

/-- The deterministic functions' contract, with a key or a prepared key. -/
def messageDetK (p : Params) (prepared : Bool) (A : Abi isa) (W : Nat) : Contract isa :=
  if prepared then preparedSignMessageDeterministicContract p A W else signMessageDeterministicContract p A W

private theorem bufs_signMessageDet {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) :
    BufsK (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) fun A n => messageDetK p prepared A n := by
  cases prepared
  · show BufsK (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) fun A n => signMessageDeterministicContract p A n
    refine ⟨_, _, signMessageDeterministicSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : SignDetPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [e1, e2, e3]
  · show BufsK (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) fun A n => preparedSignMessageDeterministicContract p A n
    refine ⟨_, _, preparedSignMessageDeterministicSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [preparedSignMessageDeterministicSig]
        exact Scrub.secret_congr (Scrub.agreeBuf (Scrub.sec_bytes p (Scrub.mem_of hp)) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [preparedSignMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : SignDetPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [preparedSignMessageDeterministicSig]
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [preparedSignMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (by simp [preparedSecretKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [e1, e2, e3]

private theorem bufs_verifyMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => messageVerifyK p prepared A n := by
  cases prepared
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => verifyMessageCachedContract p A n
    refine ⟨_, _, verifyMessageCachedSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [verifyMessageCachedSig]
        have h' : (Spec.Sha3.bytesAt m₁ tr 64) = VG.Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
        rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1] at h'
        exact h'
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [verifyMessageCachedSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : VerifyPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match vs, hlen with
      | [_, _, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [verifyMessageCachedSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3, e4]
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => preparedVerifyMessageContract p A n
    refine ⟨_, _, preparedVerifyMessageSig p, _, _, _, _, rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [preparedVerifyMessageSig]
        have h' : PreparedPublicKey p m₁ pk ∧ (Spec.Sha3.bytesAt m₁ tr 64) = VG.Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
        rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1] at h'
        exact ⟨Scrub.public_congr (Scrub.agreeBuf (Scrub.pub_bytes p (Scrub.mem_of hp)) hb.1) h'.1, h'.2⟩
    · intro vs m₁ m₂ m' x hlen hb h
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [preparedVerifyMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : VerifyPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match vs, hlen with
      | [_, _, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [preparedVerifyMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3, e4]

/-! ### An entry that calls functions by their addresses -/

section Entry
open VG.Impl.Sha3.AArch64 (viaSAt entryS frameDS)

variable {C : List (String × List (BitVec 64))} {K : Abi isa → Nat → Contract isa}

private theorem BufsK.ok (h : BufsK C K) (S : List String) :
    KOk ((abi.withConsts C).withFns S) S (K ((abi.withConsts C).withFns S)) := by
  obtain ⟨c₀, cs, sg, pre, post, wa, leak, rfl, hb, h₁, h₂⟩ := h
  have hF : FrameAbi (abi.withConsts (c₀ :: cs)) := .withConsts .abi _
  have hR : RecAbi (abi.withConsts (c₀ :: cs)) := .withConsts .abi _
  have hs : ∀ n W, 0 < W → W ≤ n → ScrubAllOk (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa n leak) W 32 :=
    fun n W hW hn => hb.ret ▸ scrubAllOk_consts hb.args hW hn hb.onExit
  cases S with
  | nil =>
    refine ⟨hF, hR, ⟨sg, ?_, hb.args⟩, fun n W hW hn => (h₁ n).symm ▸ hs n W hW hn, fun _ _ _ m hm => nomatch hm⟩
    have := LocalContract.of_bufs (A := abi.withConsts (c₀ :: cs)) (wa := wa) hb.onPre hb.onPost
      (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) hb.onLeak
    rwa [← funext h₁] at this
  | cons f fs =>
    refine ⟨hF.withFns _, hR.withFns _, ⟨sg, ?_, hb.args⟩, fun n W hW hn => ?_, fun _ _ hp => hp.2⟩
    · have := LocalContract.of_bufs (A := (abi.withConsts (c₀ :: cs)).withFns (f :: fs)) (wa := wa) hb.onPre hb.onPost
        (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) hb.onLeak
      rwa [← funext (h₂ f fs)] at this
    · have hok := hs n W hW hn
      rw [h₂]
      exact ⟨hok.room, hok.post, fun _ _ hp => hok.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩

/-- With the addresses of more functions public, which the precondition and the postcondition do not see. -/
private theorem BufsK.sat (h : BufsK C K) (S : List String) {n : Nat} (hs : ∃ s, (K (abi.withConsts C) n).pre s) :
    ∃ s, (K ((abi.withConsts C).withFns S) n).pre s := by
  obtain ⟨c₀, cs, sg, pre, post, wa, leak, rfl, hb, h₁, h₂⟩ := h
  cases S with
  | nil => exact hs
  | cons f fs => rw [h₁] at hs; rw [h₂]; exact Proof.Sha3.AArch64.sat_fnsA hs

private theorem BufsK.sub (h : BufsK C K) {L S : List String} (hL : ∀ m ∈ L, m ∈ S) {n : Nat} {c : Prog isa}
    (hv : VerifiedLr c (K ((abi.withConsts C).withFns L) n)) : VerifiedLr c (K ((abi.withConsts C).withFns S) n) := by
  obtain ⟨c₀, cs, sg, pre, post, wa, leak, rfl, hb, h₁, h₂⟩ := h
  cases L with
  | nil =>
    cases S with
    | nil => exact hv
    | cons f fs =>
      have hv : VerifiedLr c (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa n leak) := h₁ n ▸ hv
      rw [h₂]
      exact ⟨hv.1, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp => hv.2.1 s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ (Proof.Sha3.AArch64.pub_fnsA hp).1, hv.2.2⟩
  | cons l ls =>
    cases S with
    | nil => exact nomatch hL l (List.mem_cons_self ..)
    | cons f fs =>
      rw [h₂] at hv ⊢
      exact ⟨hv.1, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp => hv.2.1 s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂
        (Proof.Sha3.AArch64.pub_fnsA_mk (Proof.Sha3.AArch64.pub_fnsA hp).1 fun g hg =>
          (Proof.Sha3.AArch64.pub_fnsA hp).2 g (hL g hg)), hv.2.2⟩

/-- Code verified for runs that agree on the addresses of `S`, which its frame holds, is verified for runs that agree
on what the frame holds. -/
private theorem verified_dS_fns {sig : Sig} {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} {f : String} {fs : List String}
    (h : Verified target c (Proof.Sha3.AArch64.Contract.dS (f :: fs) (Proof.Sha3.AArch64.Contract.dL []
      (sig.contract (A.withFns (f :: fs)) pre post wa st leak)))) :
    Verified target c (Proof.Sha3.AArch64.Contract.dS (f :: fs) (Proof.Sha3.AArch64.Contract.dL []
      (sig.contract A pre post wa st leak))) := by
  obtain ⟨hok, hct, hsat⟩ := h
  exact ⟨hok, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ ⟨⟨hb, hl⟩, hsp, hy⟩ =>
    hct s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ ⟨⟨Proof.Sha3.AArch64.pub_fnsA_mk hb hy, hl⟩, hsp, hy⟩, hsat⟩

/-- **A function's code but for its frame record and cleanup**, from the contract its body `c` meets, in the form that
calls functions by name: its entry, whose frame of `16 * F` bytes holds the addresses of the functions of `S`, by
which the body calls them. The body's contract may have the addresses of some of them public (`L`). -/
private theorem entryV (h : BufsK C K) {S L : List String} {f name : String} {fs : List String} {c : Prog isa}
    {n F d N : Nat} (hS : S = f :: fs) (hv : VerifiedLr c (K ((abi.withConsts C).withFns L) n))
    (hL : ∀ m ∈ L, m ∈ S) (hc : CodeOk S d c) (hF : frameDS S.length 0 = 16 * F) (hF' : F < 200)
    (hN : n + 16 + 16 * F = N) (hd : 16 * d ≤ n) (hn : n < 4064) (hsat : ∃ s, (K (abi.withConsts C) N).pre s) :
    Verified target (entryS S [] name (viaSAt S 0 (framed c))) (K ((abi.withConsts C).withFns S) N) := by
  have hK := h.ok S
  have hv := h.sub hL hv
  have hv₁ := hK.framed hv (hK.sat (by omega_using [hN]) (h.sat S hsat))
  have hc := hc.framed
  obtain ⟨c₀, cs, sg, pre, post, wa, leak, rfl, hb, h₁, h₂⟩ := h
  subst hN hS
  rw [h₂] at hv₁ ⊢
  rw [h₁] at hsat
  have hA : FrameAbi (abi.withConsts (c₀ :: cs)) := .withConsts .abi _
  have hF₁ : frameDS (f :: fs).length 0 < 4096 := by rw [hF]; omega_using [hF']
  have hdc : 16 * (Impl.Frame.AArch64.framed c).aarch64Depth ≤ n + 16 := by have := hc.depth; omega_using [this, hd]
  obtain ⟨s, hs⟩ := hsat
  have hs' : (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa (n + 16 + frameDS (f :: fs).length 0) leak).pre s := by
    rw [hF]; exact hs
  have h₂ := Proof.Sha3.AArch64.Verified.via (L := f :: fs) (Proof.Sha3.AArch64.Verified.dL_nil hv₁)
    (Proof.Sha3.AArch64.via_viaSAt _ (f := fun _ m => m) (Impl.Frame.AArch64.framed c) 0) hc.okI
    (by
      have := Proof.Sha3.AArch64.frameDS_ge (f :: fs).length 0
      omega_using [hdc, this, hF₁, hn])
    ⟨_, Proof.Sha3.AArch64.f_bodyPreK (R := []) (S := f :: fs) (stack := n + 16) (by simp) hb.args hb.lists hF₁ (s := s) hb.onPre hs'⟩
  have h₃ := Proof.Sha3.AArch64.Verified.entryS (name := name) (R := []) (stack := n + 16) (S := f :: fs) rfl (by simp)
    (verified_dS_fns h₂) hb.args hb.lists hF₁ (by rw [(Proof.Sha3.AArch64.via_viaSAt _ _ _).depth]; exact hdc) hb.onPre hb.onPost
    (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) (Proof.Sha3.AArch64.sat_fnsA ⟨_, hs'⟩) hb.onLeak
  simp only [List.length_nil, hF] at h₃
  exact h₃

/-- Go's frames can be given to the entry of code they can be given to. -/
private theorem goable_entryS {S : List String} {c : Prog isa} {name : String} {F : Nat}
    (hF : frameDS S.length 0 = 16 * F) (hF' : F ≤ 10)
    (h₀ : dataOf c = 0) (hg : goOk 0 c = true) (hd : c.aarch64Depth ≤ 100) :
    goable (entryS S [] name (viaSAt S 0 (framed c))) = true := by
  have hS : S.length ≤ 20 := by
    have := Proof.Sha3.AArch64.frameDS_ge S.length 0
    omega_using [this, hF, hF']
  exact Proof.Sha3.AArch64.goOk_entryS hS (show goFnOk (framed (viaSAt S 16 c)) = true from
    goFnOk_one ((Proof.Sha3.AArch64.dataOf_viaSAt c 16).trans h₀)
      (Proof.Sha3.AArch64.goOk_viaSAt c 0 16 hg (by omega_using [hd, hS])))

end Entry

/-! ### Key generation, signing and verification, with any implementation of the permutation

The entries (`Sign.entry`, `Verify.entry`) only call the function that works with the cached key, and the functions
that take a message only hash it (`Message.muHash`) and call another: so what holds of them follows from the
shape of their code. -/

private theorem withCache_ok {c : Prog isa} (h : BodyOk 7 32 c) (fr : Frames) :
    CodeOk [] (if fr = .go then 9 else 8) (framedData fr c) ∧ (fr = .go → goFnOk (framedData fr c) = true) := by
  have hc := (CodeOk.of_side (S := []) h.side h.depth).framedData fr
  refine ⟨hc.mono (fun _ h => h) (by cases fr <;> decide), fun hg => ?_⟩
  subst hg
  exact goFnOk_two (by rw [h.data]) (by rw [h.data]; decide) (by rw [h.data]; exact h.go)

/-- `is`, then a call of `f`. -/
private theorem call_ok {S : List String} {d : Nat} {is : List Instr} {n : String} {f : Prog isa} {fr : Frames}
    (hi : is.all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true)
    (h : CodeOk S d f ∧ (fr = .go → goFnOk f = true)) :
    CodeOk S d (.seq (.block is) (.call n f)) ∧ dataOf (.seq (.block is) (.call n f) : Prog isa) = 0 ∧
      (fr = .go → goOk 0 (.seq (.block is) (.call n f)) = true) := by
  have h₁ : is.all (fun i => !i.writesDit) = true := by
    rw [List.all_eq_true] at hi ⊢; exact fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).1
  have h₂ : is.all Impl.Frame.AArch64.slotI = true := by
    rw [List.all_eq_true] at hi ⊢; exact fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).2
  refine ⟨⟨?_, ?_, h.1.names, ?_⟩, rfl, fun hg => ?_⟩
  · have h₀ : recAll (fun i => !i.writesDit) (.block is : Prog isa) = true := recAll_of_all h₁
    simp only [recAll, h.1.noDit, Bool.and_true] at h₀ ⊢; exact h₀
  · simp only [Proof.Sha3.AArch64.Code.okI, h.1.okI, Bool.and_self]
  · simp only [Code.aarch64Depth, Nat.zero_max]; exact h.1.depth
  · show (is.all Impl.Frame.AArch64.slotI && goOk 0 (.call n f) && (_ || _)) = true
    rw [h₂, goOk_call, h.2 hg]
    rfl

private theorem signEntry_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String) (prepared : Bool) :
    CodeOk [] (if fr = .go then 9 else 8) (Impl.MlDsa.AArch64.Fn.signEntry fr c p module prepared) ∧
      dataOf (Impl.MlDsa.AArch64.Fn.signEntry fr c p module prepared) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Fn.signEntry fr c p module prepared) = true) :=
  call_ok (by rcases hp with rfl | rfl | rfl <;> cases prepared <;> decide) (withCache_ok (signWC_ok hc hp) fr)

private theorem verifyBody_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (name : String) (prepared : Bool) :
    CodeOk [] (if fr = .go then 9 else 8) (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared) ∧
      dataOf (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p prepared) = true) :=
  call_ok (by rcases hp with rfl | rfl | rfl <;> cases prepared <;> decide) (withCache_ok (verifyWC_ok hc hp) fr)

/-- The functions that take a message: they hash it (`m`), then call `f`. -/
private theorem top_ok {S : List String} {d : Nat} {ent : List Instr} {as : List (Reg × Impl.MlDsa.AArch64.Message.Arg)}
    {n : String} {m f : Prog isa} {fr : Frames} (hm : BodyOk 5 0 m) (hd : 5 ≤ d)
    (h : CodeOk S d f ∧ (fr = .go → goFnOk f = true))
    (hi : (Impl.MlDsa.AArch64.Message.setArgs as).all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true)
    (he : ent.all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true) :
    CodeOk S d (Impl.MlDsa.AArch64.Message.top ent (.seq m (Impl.MlDsa.AArch64.Message.callA n f as))) ∧
      dataOf (Impl.MlDsa.AArch64.Message.top ent (.seq m (Impl.MlDsa.AArch64.Message.callA n f as))) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Message.top ent (.seq m (Impl.MlDsa.AArch64.Message.callA n f as))) = true) := by
  obtain ⟨h₁, h₂, h₃⟩ := call_ok (n := n) hi h
  have split : ∀ is : List Instr, is.all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true →
      is.all (fun i => !i.writesDit) = true ∧ is.all Impl.Frame.AArch64.slotI = true := fun is hi => by
    rw [List.all_eq_true] at hi
    exact ⟨List.all_eq_true.mpr fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).1,
      List.all_eq_true.mpr fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).2⟩
  obtain ⟨e₁, e₂⟩ := split ent he
  have hr : recAll (fun i => !i.writesDit) (.block ent : Prog isa) = true := recAll_of_all e₁
  have hmr := recAll_of_sideAll hm.side
  refine ⟨⟨?_, ?_, fun m' hm' => h₁.names m' ?_, ?_⟩, ?_, fun hg => ?_⟩
  · simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA]
    have := h₁.noDit
    simp only [recAll, Bool.and_eq_true] at hr hmr this ⊢
    simp only [hr, hmr, this, and_true, true_and]
    decide
  · have := h₁.okI
    simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, Proof.Sha3.AArch64.Code.okI,
      Proof.Sha3.AArch64.okI_of_sideAll hm.side, Bool.true_and, Bool.and_true] at this ⊢
    exact this
  · simpa only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, inames,
      inames_of_noIcall (noIcall_of_sideAll hm.side), List.nil_append, List.append_nil] using hm'
  · have := h₁.depth
    simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, Code.aarch64Depth, Nat.max_le,
      Nat.zero_le, true_and, and_true] at this ⊢
    exact ⟨Nat.le_trans hm.depth hd, this⟩
  · simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, dataOf, hm.data, Nat.max_self]
  · have := h₃ hg
    simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, goOk, dataOf, hm.data, hm.go,
      Bool.and_eq_true] at this ⊢
    simp only [e₂, this]
    decide

private theorem signMessage_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String) (prepared : Bool) (n : String) :
    CodeOk [] (if fr = .go then 10 else 9) (Impl.MlDsa.AArch64.Message.signMessage c n
        (Impl.MlDsa.AArch64.Fn.callee fr 144 (Impl.MlDsa.AArch64.Fn.signEntry fr c p module prepared) false) p) ∧
      dataOf (Impl.MlDsa.AArch64.Message.signMessage c n
        (Impl.MlDsa.AArch64.Fn.callee fr 144 (Impl.MlDsa.AArch64.Fn.signEntry fr c p module prepared) false) p) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Message.signMessage c n
        (Impl.MlDsa.AArch64.Fn.callee fr 144 (Impl.MlDsa.AArch64.Fn.signEntry fr c p module prepared) false) p) = true) := by
  obtain ⟨h₁, h₂, h₃⟩ := signEntry_ok hc hp fr module prepared
  refine top_ok (muHash_ok hc (.inl rfl)) (by cases fr <;> decide)
    ⟨(h₁.callee fr false (W := 144) (by decide) (by intro h; subst h; decide)).mono (fun _ h => h) (by cases fr <;> decide),
      fun hg => ?_⟩ (by decide) (by rcases hp with rfl | rfl | rfl <;> kernel_rfl)
  subst hg
  exact goFnOk_callee (by rw [goable, h₂, h₃ rfl]; rfl) _ fun _ => h₂

private theorem verifyMessage_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (n : String) {S : List String} {f : Prog isa}
    (h : CodeOk S (if fr = .go then 14 else 13) f) (hg : fr = .go → goable f = true) :
    CodeOk S (if fr = .go then 16 else 14) (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n
        (Impl.MlDsa.AArch64.Fn.callee fr 224 f true) p) ∧
      dataOf (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n
        (Impl.MlDsa.AArch64.Fn.callee fr 224 f true) p) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n
        (Impl.MlDsa.AArch64.Fn.callee fr 224 f true) p) = true) := by
  refine top_ok (muHash_ok hc (.inr rfl)) (by cases fr <;> decide)
    ⟨(h.callee fr true (W := 224) (by decide) (by intro h; subst h; decide)).mono (fun _ h => h) (by cases fr <;> decide),
      fun hg' => ?_⟩ (by decide) (by rcases hp with rfl | rfl | rfl <;> kernel_rfl)
  subst hg'
  exact goFnOk_callee (hg rfl) _ nofun

open VG.Impl.MlDsa.AArch64.Fn (keyGenAddrs signName verifyName messageAddrs verifyAddrs verifyMessageAddrs)

section
variable (v : Proof.Sha3.AArch64.Permutation)

/-- `vg_mldsa<n>_keygen` over `v`, as emitted. -/
theorem keyGen {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) {f : String} {fs : List String}
    (ha : keyGenAddrs v.callee p = f :: fs)
    (hF : Impl.Sha3.AArch64.frameDS (keyGenAddrs v.callee p).length 0 = 16 * 4) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee p fr)
      (keyGenContract p ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (keyGenAddrs v.callee p))
        (if fr = .go then 256 else 176)) 32 := by
  have hb := keyGen_ok (callsOk v) hp
  have hB := bufs_keyGen (p := p)
  have hsat := fun N (hN : N ≤ 256) => (hB.ok []).sat hN ⟨_, Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_sat hp (.inr rfl)⟩
  have hc := CodeOk.of_side (S := keyGenAddrs v.callee p) hb.side hb.depth
  refine emittedV fr (hB.ok _) (entryV (L := []) hB ha (Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_verified v hp).lr
      nofun hc hF (by decide) rfl (by decide) (by decide) (hsat _ (by decide))).lr (hc.framed.entryS hF)
    (fun _ => goable_entryS hF (by decide) hb.data hb.go (Nat.le_trans hb.depth (by decide)))
    (by decide) (fun _ => by decide) (by decide) rfl (fun _ => by decide) (by decide) (fun _ => .inr (by decide))
    (hB.sat _ (hsat _ (by cases fr <;> decide)))

/-- `vg_<module>_sign` (or `_sign_prepared`) over `v`, as emitted. -/
theorem sign {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee p module prepared fr)
      (rawSignK p prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) (if fr = .go then 224 else 160)) 32 := by
  obtain ⟨h₁, h₂, h₃⟩ := signEntry_ok (callsOk v) hp fr module prepared
  exact emittedV fr ((bufs_sign hp prepared).ok [])
    (Proof.MlDsa.AArch64.PreparedKey.sign_entry_verified v fr hp (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) prepared) h₁
    (fun hg => by rw [goable, h₂, h₃ hg]; rfl) (by decide) (by intro h; subst h; decide) (by decide) rfl
    (by intro h; subst h; decide) (by decide) (by intro h; subst h; exact .inl ⟨h₂, by decide⟩)
    (Proof.MlDsa.AArch64.PreparedKey.raw_sign_sat hp prepared (by cases fr <;> decide))

/-- `sign` in the code of the functions that call it. -/
private theorem sign_fn {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (prepared : Bool) : Proof.MlDsa.AArch64.PreparedKey.MessageSignFn p prepared
      (Impl.MlDsa.AArch64.Fn.callee fr 144 (Impl.MlDsa.AArch64.Fn.signEntry fr v.callee p module prepared) false) := by
  obtain ⟨h₁, h₂, h₃⟩ := signEntry_ok (callsOk v) hp fr module prepared
  have hd : fr = .rust → 16 * ((if fr = .go then 9 else 8) + 1) ≤ 144 := by intro h; subst h; decide
  refine ⟨calleeV fr false ((bufs_sign hp prepared).ok [])
      (Proof.MlDsa.AArch64.PreparedKey.sign_entry_verified v fr hp (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) prepared)
      h₁ (by decide) hd (by decide) (by decide) rfl
      (Proof.MlDsa.AArch64.PreparedKey.raw_sign_sat hp prepared (by decide)),
    Nat.le_trans (h₁.callee fr false (by decide) hd).depth (by cases fr <;> decide),
    callee_nd ?_ fr false (by decide) (by decide)⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_, (Proof.MlDsa.AArch64.PreparedKey.sign_withCache_dle v fr hp).nd⟩
  rcases hp with rfl | rfl | rfl <;> cases prepared <;> decide

/-- The frame of verification's entry. -/
private theorem verifyAddrs_frame (c : Impl.Sha3.AArch64.Callee) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Impl.Sha3.AArch64.frameDS (verifyAddrs c p).length 0 = 16 * 4 := by
  rcases hp with rfl | rfl | rfl
  · rw [show (verifyAddrs c mlDsa44).length = 6 from rfl]; decide
  · rw [show (verifyAddrs c mlDsa65).length = 5 from rfl]; decide
  · rw [show (verifyAddrs c mlDsa87).length = 6 from rfl]; decide

/-- `verify`, but for its frame record and cleanup. -/
private theorem verifyEntryV {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (prepared : Bool) :
    Verified target (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module prepared)
        (rawVerifyK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (verifyAddrs v.callee p)) 224) ∧
      CodeOk (verifyAddrs v.callee p) (if fr = .go then 14 else 13) (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module prepared) ∧
      (fr = .go → goable (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module prepared) = true) := by
  have hF := verifyAddrs_frame v.callee hp
  obtain ⟨h₁, h₂, h₃⟩ := verifyBody_ok (callsOk v) hp fr s!"vg_{module}_verify_with_cache" prepared
  have hc := h₁.mono (S' := verifyAddrs v.callee p) nofun (Nat.le_refl _)
  exact ⟨entryV (L := []) (bufs_verify hp prepared) rfl
      (Proof.MlDsa.AArch64.PreparedKey.verify_entry_verified v fr hp s!"vg_{module}_verify_with_cache" prepared)
      nofun hc hF (by decide) rfl (by cases fr <;> decide) (by decide)
      (Proof.MlDsa.AArch64.PreparedKey.raw_verify_constants_sat hp prepared (by decide)),
    (hc.framed.entryS hF).mono (fun _ h => h) (by cases fr <;> decide),
    fun hg => goable_entryS hF (by decide) h₂ (h₃ hg) (Nat.le_trans h₁.depth (by cases fr <;> decide))⟩

/-- `vg_<module>_verify` (or `_verify_prepared`) over `v`, as emitted: it
calls the functions of `verifyAddrs` by their addresses. -/
theorem verify {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee p module prepared fr)
      (rawVerifyK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee p)) (if fr = .go then 320 else 240)) 32 := by
  obtain ⟨hv, hc, hg⟩ := verifyEntryV v hp fr module prepared
  exact emittedV fr ((bufs_verify hp prepared).ok _) hv.lr hc hg (by decide) (by intro h; subst h; decide) (by decide) rfl
    (by intro h; subst h; decide) (by decide) (by intro h; subst h; exact .inr (by decide))
    ((bufs_verify hp prepared).sat _ (Proof.MlDsa.AArch64.PreparedKey.raw_verify_constants_sat hp prepared (by cases fr <;> decide)))

/-- The frame of the entry of signing a message. -/
private theorem messageAddrs_frame (c : Impl.Sha3.AArch64.Callee) (f : String) :
    Impl.Sha3.AArch64.frameDS (messageAddrs c f).length 0 = 16 * 3 := by
  rw [show (messageAddrs c f).length = 4 from rfl]; decide

/-- `vg_<module>_sign_message` (or `_sign_message_prepared`) over `v`, but for its frame record and cleanup: it calls
its core, which calls `sign`. The deterministic functions run it too (`signMessageDet`). -/
private theorem signMessageEntryV {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (prepared : Bool) :
    Verified target (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module prepared)
        (messageSignK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
          (messageAddrs v.callee (signName v.callee module prepared))) 224) ∧
      CodeOk (messageAddrs v.callee (signName v.callee module prepared)) (if fr = .go then 14 else 13)
        (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module prepared) ∧
      (fr = .go → goable (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module prepared) = true) := by
  have hF := messageAddrs_frame v.callee (signName v.callee module prepared)
  obtain ⟨h₁, h₂, h₃⟩ := signMessage_ok (callsOk v) hp fr module prepared (signName v.callee module prepared)
  have hc := h₁.mono (S' := messageAddrs v.callee (signName v.callee module prepared)) nofun (Nat.le_refl _)
  exact ⟨entryV (L := []) (bufs_signMessage hp prepared) rfl
      (Proof.MlDsa.AArch64.PreparedKey.message_sign_verified v hp (n := signName v.callee module prepared)
        (sign_fn v hp fr module prepared)).lr
      nofun hc hF (by decide) rfl (by cases fr <;> decide) (by decide)
      (Proof.MlDsa.AArch64.PreparedKey.message_sign_sat hp prepared (by decide)),
    (hc.framed.entryS hF).mono (fun _ h => h) (by cases fr <;> decide),
    fun hg => goable_entryS hF (by decide) h₂ (h₃ hg) (Nat.le_trans h₁.depth (by cases fr <;> decide))⟩

/-- `vg_<module>_sign_message` (or `_sign_message_prepared`) over `v`, as emitted. -/
theorem signMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee p module prepared fr)
      (messageSignK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module prepared))) (if fr = .go then 336 else 240)) 32 := by
  obtain ⟨hv, hc, hg⟩ := signMessageEntryV v hp fr module prepared
  exact emittedV fr ((bufs_signMessage hp prepared).ok _) hv.lr hc hg (by decide) (by intro h; subst h; decide) (by decide) rfl
    (by intro h; subst h; decide) (by decide) (by intro h; subst h; exact .inr (by decide))
    ((bufs_signMessage hp prepared).sat _ (Proof.MlDsa.AArch64.PreparedKey.message_sign_sat hp prepared (by cases fr <;> decide)))

/-- The frame of the entry of verifying a message, and all its stack. -/
private theorem verifyMessageAddrs_frame (c : Impl.Sha3.AArch64.Callee) (f : String) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ F, Impl.Sha3.AArch64.frameDS (verifyMessageAddrs c f p).length 0 = 16 * F ∧
      F < 6 ∧ 256 + 16 * F = Impl.MlDsa.AArch64.Fn.verifyMessageStack p := by
  rcases hp with rfl | rfl | rfl
  · exact ⟨5, by rw [show (verifyMessageAddrs c f mlDsa44).length = 7 from rfl]; decide, by decide, by decide⟩
  · exact ⟨4, by rw [show (verifyMessageAddrs c f mlDsa65).length = 6 from rfl]; decide, by decide, by decide⟩
  · exact ⟨5, by rw [show (verifyMessageAddrs c f mlDsa87).length = 7 from rfl]; decide, by decide, by decide⟩

/-- `verify` in the code of the functions that call it. -/
private theorem verify_fn {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (prepared : Bool) : Proof.MlDsa.AArch64.PreparedKey.MessageVerifyFn p prepared ("vg_mldsa_sample_in_ball" ++ v.callee.suffix)
      (verifyAddrs v.callee p).tail
      (Impl.MlDsa.AArch64.Fn.callee fr 224 (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module prepared) true) := by
  obtain ⟨hv, hc, hg⟩ := verifyEntryV v hp fr module prepared
  have hd : fr = .rust → 16 * ((if fr = .go then 14 else 13) + 1) ≤ 224 := by intro h; subst h; decide
  refine ⟨calleeV fr true ((bufs_verify hp prepared).ok (verifyAddrs v.callee p)) hv.lr hc (by decide) hd (by decide) (by decide) rfl
      ((bufs_verify hp prepared).sat _ (Proof.MlDsa.AArch64.PreparedKey.raw_verify_constants_sat hp prepared (by decide))),
    Nat.le_trans (hc.callee fr true (by decide) hd).depth (by cases fr <;> decide),
    callee_nd (entryS_all (fun _ h => by rw [h]; rfl) (via_all (fun _ => rfl) rfl (Proof.Sha3.AArch64.via_viaSAt _ _ _) ?_))
      fr true (by decide) (by decide)⟩
  rw [Proof.Sha3.AArch64.noDit_framed]
  refine (Bool.and_eq_true _ _).mpr ⟨?_, (Proof.MlDsa.AArch64.PreparedKey.verify_withCache_dle v fr p).nd⟩
  rcases hp with rfl | rfl | rfl <;> cases prepared <;> decide

/-- `vg_<module>_verify_message_cached` (or `_verify_message_prepared`) over
`v`, as emitted: it calls `verify`. -/
theorem verifyMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee p module prepared fr)
      (messageVerifyK p prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee module prepared) p))
        (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack p + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack p + 32)) 32 := by
  have hsub : ∀ m ∈ verifyAddrs v.callee p,
      m ∈ verifyMessageAddrs v.callee (verifyName v.callee module prepared) p := by
    intro m hm
    simp only [verifyAddrs, verifyMessageAddrs, messageAddrs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm ⊢
    rcases hm with (rfl | rfl | rfl | rfl | rfl) | hm
    all_goals first | simp only [true_or, or_true] | exact Or.inr hm
  obtain ⟨-, hE, hEg⟩ := verifyEntryV v hp fr module prepared
  obtain ⟨F, hF, hF', hN⟩ := verifyMessageAddrs_frame v.callee (verifyName v.callee module prepared) hp
  obtain ⟨h₁, h₂, h₃⟩ := verifyMessage_ok (callsOk v) hp fr (verifyName v.callee module prepared) hE hEg
  have hc := h₁.mono hsub (Nat.le_refl _)
  have hB := bufs_verifyMessage hp prepared
  have hsat := fun N (h : N ≤ 464) => Proof.MlDsa.AArch64.PreparedKey.message_verify_sat hp prepared h
  have hv := entryV (N := 272 + 16 * F) (name := s!"vg_{module}_verify_message_core") hB rfl
    (Proof.MlDsa.AArch64.PreparedKey.message_verify_verified v hp (n := verifyName v.callee module prepared)
      (verify_fn v hp fr module prepared)).lr hsub hc hF (by omega_using [hF']) rfl (by cases fr <;> decide) (by decide)
    (hsat _ (by omega_using [hF']))
  refine emittedV fr (hB.ok _) (W := Impl.MlDsa.AArch64.Fn.verifyMessageStack p) hv.lr (hc.framed.entryS hF)
    (fun hg => goable_entryS hF (by omega_using [hF']) h₂ (h₃ hg) (Nat.le_trans h₁.depth (by cases fr <;> decide)))
    ⟨by omega_using [hN], by omega_using [hF', hN], by omega_using [hN]⟩ ?_ (by omega_using []) (by omega_using [hN])
    ?_ (by omega_using [hN]) ?_ (hB.sat _ (hsat _ (by split <;> omega_using [hF', hN])))
  · intro h; subst h; simp only [reduceCtorEq, ↓reduceIte]; omega_using [hN]
  · intro h; subst h; simp only [↓reduceIte]; omega_using []
  · intro h; subst h; simp only [↓reduceIte]; right; omega_using [hN]

end

/-! ### For each parameter set -/

section
variable (v : Proof.Sha3.AArch64.Permutation)

theorem keyGen44 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa44 fr)
      (keyGenContract mlDsa44 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa44)) (if fr = .go then 256 else 176)) 32 :=
  keyGen v (.inl rfl) fr rfl (by rw [show (keyGenAddrs v.callee mlDsa44).length = 6 from rfl]; decide)

theorem keyGen65 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa65 fr)
      (keyGenContract mlDsa65 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa65)) (if fr = .go then 256 else 176)) 32 :=
  keyGen v (.inr (.inl rfl)) fr rfl (by rw [show (keyGenAddrs v.callee mlDsa65).length = 5 from rfl]; decide)

theorem keyGen87 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa87 fr)
      (keyGenContract mlDsa87 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee mlDsa87)) (if fr = .go then 256 else 176)) 32 :=
  keyGen v (.inr (.inr rfl)) fr rfl (by rw [show (keyGenAddrs v.callee mlDsa87).length = 6 from rfl]; decide)

theorem sign44 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa44 "mldsa44" prepared fr)
      (rawSignK mlDsa44 prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) (if fr = .go then 224 else 160)) 32 :=
  sign v (.inl rfl) "mldsa44" prepared fr

theorem sign65 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa65 "mldsa65" prepared fr)
      (rawSignK mlDsa65 prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) (if fr = .go then 224 else 160)) 32 :=
  sign v (.inr (.inl rfl)) "mldsa65" prepared fr

theorem sign87 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa87 "mldsa87" prepared fr)
      (rawSignK mlDsa87 prepared (abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts) (if fr = .go then 224 else 160)) 32 :=
  sign v (.inr (.inr rfl)) "mldsa87" prepared fr

theorem verify44 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa44 "mldsa44" prepared fr)
      (rawVerifyK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee mlDsa44)) (if fr = .go then 320 else 240)) 32 :=
  verify v (.inl rfl) "mldsa44" prepared fr

theorem verify65 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa65 "mldsa65" prepared fr)
      (rawVerifyK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee mlDsa65)) (if fr = .go then 320 else 240)) 32 :=
  verify v (.inr (.inl rfl)) "mldsa65" prepared fr

theorem verify87 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa87 "mldsa87" prepared fr)
      (rawVerifyK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee mlDsa87)) (if fr = .go then 320 else 240)) 32 :=
  verify v (.inr (.inr rfl)) "mldsa87" prepared fr

theorem signMessage44 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa44 "mldsa44" prepared fr)
      (messageSignK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa44" prepared))) (if fr = .go then 336 else 240)) 32 :=
  signMessage v (.inl rfl) "mldsa44" prepared fr

theorem signMessage65 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa65 "mldsa65" prepared fr)
      (messageSignK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa65" prepared))) (if fr = .go then 336 else 240)) 32 :=
  signMessage v (.inr (.inl rfl)) "mldsa65" prepared fr

theorem signMessage87 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa87 "mldsa87" prepared fr)
      (messageSignK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.pairedSignRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa87" prepared))) (if fr = .go then 336 else 240)) 32 :=
  signMessage v (.inr (.inr rfl)) "mldsa87" prepared fr

theorem verifyMessage44 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa44 "mldsa44" prepared fr)
      (messageVerifyK mlDsa44 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa44" prepared) mlDsa44)) (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa44 + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa44 + 32)) 32 :=
  verifyMessage v (.inl rfl) "mldsa44" prepared fr

theorem verifyMessage65 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa65 "mldsa65" prepared fr)
      (messageVerifyK mlDsa65 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa65" prepared) mlDsa65)) (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa65 + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa65 + 32)) 32 :=
  verifyMessage v (.inr (.inl rfl)) "mldsa65" prepared fr

theorem verifyMessage87 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa87 "mldsa87" prepared fr)
      (messageVerifyK mlDsa87 prepared ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa87" prepared) mlDsa87)) (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa87 + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa87 + 32)) 32 :=
  verifyMessage v (.inr (.inr rfl)) "mldsa87" prepared fr

/-! ## Deterministic message signing -/

end

open VG.Proof.MlDsa.Det (zeroRnd) in
open VG.Proof.MlDsa.AArch64.Sign VG.Proof.MlDsa.AArch64.Optimized VG.Proof.MlDsa.AArch64.PreparedKey in
/-- The deterministic contract can be met. -/
theorem detMessage_sat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (prepared : Bool) {W : Nat}
    (hW : W ≤ 336) :
    ∃ s, (messageDetK p prepared (abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)) W).pre s := by
  refine ((bufs_signMessageDet hp prepared).ok []).sat hW ?_
  obtain roots := pairedRoots_entry (by decide) (pairedSign_sat hp)
  let m := (pairedSignSat p).mem
  obtain ⟨_,t,he,_,post⟩ := secret_correct hp (prepSecretWithTables p m) (prepSecretWithTables_pre hp m)
  sig_post [prepareSecretKeyContract,prepareSecretKeySig,abi,VG.AArch64.argRegs] at post
  obtain forward := secret_preparation_preserves_roots hp he (base := 1048576) (.inl rfl)
  obtain inverse := secret_preparation_preserves_roots hp he (base := 1052480) (.inr (.inl rfl))
  obtain pair := secret_preparation_preserves_roots hp he (base := 1056384) (.inr (.inr rfl))
  have hs := messageSignSat_pre hp prepared t.mem rfl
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

private theorem setup_ok {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) :
    CodeOk S d (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) c) :=
  ⟨by rw [recAll, h.noDit]; rfl, by rw [Proof.Sha3.AArch64.Code.okI, h.okI]; rfl, h.names, by
    show max 0 c.aarch64Depth ≤ d
    rw [Nat.zero_max]; exact h.depth⟩

private theorem setup_goable {c : Prog isa} (h : goable c = true) :
    goable (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) c) = true := by
  have e : dataOf (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) c : Prog isa) = dataOf c := Nat.zero_max _
  rw [goable, Bool.and_eq_true] at h ⊢
  rw [e]
  refine ⟨h.1, ?_⟩
  show (true && goOk (dataOf c) c && true) = true
  rw [h.2]; rfl

open VG.Proof.MlDsa.Det (zeroRnd ins bytesAt_zero) in
/-- `vg_<module>_sign_message_deterministic` (or `_sign_message_prepared_deterministic`)
over `v`, as emitted: `setup`, then `vg_<module>_sign_message`'s code
(`signMessageEntryV`), which calls the same core. -/
theorem signMessageDet {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (prepared : Bool) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee p module prepared fr)
      (messageDetK p prepared ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module prepared))) (if fr = .go then 336 else 240)) 32 := by
  obtain ⟨he, hc, hg⟩ := signMessageEntryV v hp fr module prepared
  have hB := bufs_signMessageDet hp prepared
  suffices hv : Verified target (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup)
      (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module prepared))
      (messageDetK p prepared ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module prepared))) 224) from
    emittedV fr (hB.ok _) hv.lr (setup_ok hc) (fun h => setup_goable (hg h)) (by decide) (by intro h; subst h; decide)
      (by decide) rfl (by intro h; subst h; decide) (by decide) (by intro h; subst h; exact .inr (by decide))
      (hB.sat _ (detMessage_sat hp prepared (by cases fr <;> decide)))
  have hsat := detMessage_sat hp prepared (W := 224) (by decide)
  rw [Proof.MlDsa.AArch64.Sign.pairedSignRootConsts_eq] at he hsat ⊢
  cases prepared <;> simp only [messageDetK, Proof.MlDsa.AArch64.PreparedKey.messageSignK, Bool.false_eq_true,
    ↓reduceIte] at he hsat ⊢
  · exact Proof.MlDsa.AArch64.Det.verifiedF (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) he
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

  · exact Proof.MlDsa.AArch64.Det.verifiedF (k := preparedSecretKeyBytes p) (L := p.sigLen)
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

theorem signMessageDet44 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa44 "mldsa44" prepared fr)
      (messageDetK mlDsa44 prepared ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee "mldsa44" prepared))) (if fr = .go then 336 else 240)) 32 :=
  signMessageDet v (.inl rfl) "mldsa44" prepared fr

theorem signMessageDet65 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa65 "mldsa65" prepared fr)
      (messageDetK mlDsa65 prepared ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee "mldsa65" prepared))) (if fr = .go then 336 else 240)) 32 :=
  signMessageDet v (.inr (.inl rfl)) "mldsa65" prepared fr

theorem signMessageDet87 (prepared : Bool) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa87 "mldsa87" prepared fr)
      (messageDetK mlDsa87 prepared ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.pairedSignRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee "mldsa87" prepared))) (if fr = .go then 336 else 240)) 32 :=
  signMessageDet v (.inr (.inr rfl)) "mldsa87" prepared fr

end
end VG.Proof.MlDsa.AArch64.Fn
