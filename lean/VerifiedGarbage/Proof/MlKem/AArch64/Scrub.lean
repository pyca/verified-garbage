module

public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Inst
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Hole
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Prf
public import VerifiedGarbage.Proof.Framework.QualifiedName
public import VerifiedGarbage.Impl.MlKem.AArch64.Fn
import VerifiedGarbage.Proof.Framework.AArch64.SideFillI
import VerifiedGarbage.Proof.Sha3.AArch64.Entry
import VerifiedGarbage.Proof.MlKem.AArch64.CallWipe
import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Matrix
import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.DecapsMatTop
public import VerifiedGarbage.Proof.MlKem.MatrixRead
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Consts
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.WidenArg
import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Readonly

/-!
# ML-KEM on AArch64, without secret residue

The postconditions of key generation, encapsulation (hashing the key, or
with `H(ek)` given) and decapsulation of ML-KEM-768 and ML-KEM-1024 read the
memory on return only within their outputs and their scratch space
(`Scrub.ScrubAllOk`, as x86-64's `Proof/MlKem/X86_64/CallWipe.lean` proves
them): each implementation, generic over the Keccak-f[1600] implementations
it calls, returns with every register it may write cleared and its whole
stack zeroed (`Impl.MlKem.AArch64.Fn`, whose theorems are at the end).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub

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

/-- `Outcome` of one output holds of another equal to it. -/
theorem outcome_of {α : Type} {f : Nat → Option α} {r : BitVec 32} {x y : α} (e : x = y)
    (h : Spec.MlKem.Outcome f r y) : Spec.MlKem.Outcome f r x := e ▸ h

/-- `Outcome` of a pair of outputs holds of another pair equal to it. -/
theorem outcome_of₂ {α β : Type} {f : Nat → Option (α × β)} {r : BitVec 32} {a₁ a₂ : α} {b₁ b₂ : β}
    (ea : a₁ = a₂) (eb : b₁ = b₂) (h : Spec.MlKem.Outcome f r (a₂, b₂)) :
    Spec.MlKem.Outcome f r (a₁, b₁) := ea ▸ eb ▸ h

variable (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))

theorem keyGenOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGenContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.keyGenSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.keyGenSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, ek, dk, sc], _ =>
      simp only [Spec.MlKem.keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

theorem keyGen1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGen1024Contract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem1024.keyGenSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.keyGenSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, ek, dk, sc], _ =>
      simp only [Spec.MlKem1024.keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

theorem encapsOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.encapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.encapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem.encapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) h1

theorem encaps1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encaps1024Contract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem1024.encapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.encapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem1024.encapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) h1

theorem encapsHOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsHContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.encapsHSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.encapsHSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ek, hek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h1

theorem encapsH1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsH1024Contract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem1024.encapsHSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.encapsHSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ek, hek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h1

theorem decapsOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decapsContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.decapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.decapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [dk, ct, key, sc], _ =>
      simp only [Spec.MlKem.decapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

theorem decaps1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decaps1024Contract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem1024.decapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.decapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [dk, ct, key, sc], _ =>
      simp only [Spec.MlKem1024.decapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

theorem keyGenMatrixWriteOk (F : List Byte → List Byte → List Byte) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGenMatrixWriteContract (abi.withConsts (c₀ :: cs)) W 32768 F) W
      (Spec.MlKem.keyGenMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.keyGenMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, ek, dk, sc], _ =>
      simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨⟨h1, ht, hl⟩, h2⟩ := h
      have e : Spec.Sha3.bytesAt m₂ (ArgWord.addr.ofRaw dk + 2400) 4616 = Spec.Sha3.bytesAt m₁ (ArgWord.addr.ofRaw dk + 2400) 4616 :=
        (Proof.MlKem.AArch64.Wipe.bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)).symm
      refine ⟨⟨outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.1) (bytesAt_of (by decide) hb.2.2.1) h1, ?_, fun hx => ?_⟩,
        Scrubbed.wiped_congr hb.2.2.2 h2⟩
      · rw [e]; exact ht
      · rw [e]; exact hl hx

theorem keyGenMatrix1024WriteOk (F : List Byte → List Byte → List Byte) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGenMatrix1024WriteContract (abi.withConsts (c₀ :: cs)) W 49152 F) W
      (Spec.MlKem1024.keyGenMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.keyGenMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, ek, dk, sc], _ =>
      simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨⟨h1, ht, hl⟩, h2⟩ := h
      have e : Spec.Sha3.bytesAt m₂ (ArgWord.addr.ofRaw dk + 3168) 8200 = Spec.Sha3.bytesAt m₁ (ArgWord.addr.ofRaw dk + 3168) 8200 :=
        (Proof.MlKem.AArch64.Wipe.bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)).symm
      refine ⟨⟨outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.1) (bytesAt_of (by decide) hb.2.2.1) h1, ?_, fun hx => ?_⟩,
        Scrubbed.wiped_congr hb.2.2.2 h2⟩
      · rw [e]; exact ht
      · rw [e]; exact hl hx

theorem decapsMatrixOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decapsMatrixContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.decapsMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.decapsMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [dk, ct, key, sc], _ =>
      simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

theorem decapsMatrix1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decapsMatrix1024Contract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem1024.decapsMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.decapsMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [dk, ct, key, sc], _ =>
      simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

/-! ## With the implementations' tables -/

section
open VG.Proof.MlKem.AArch64.Optimized (constants)

theorem keyGenOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGenContract (abi.withConsts constants) W) W (Spec.MlKem.keyGenSig.retBits abi.ptrBits) :=
  keyGenOk W _ _ hW

theorem keyGen1024Ok_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGen1024Contract (abi.withConsts constants) W) W (Spec.MlKem1024.keyGenSig.retBits abi.ptrBits) :=
  keyGen1024Ok W _ _ hW

theorem encapsOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsContract (abi.withConsts constants) W) W (Spec.MlKem.encapsSig.retBits abi.ptrBits) :=
  encapsOk W _ _ hW

theorem encaps1024Ok_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encaps1024Contract (abi.withConsts constants) W) W (Spec.MlKem1024.encapsSig.retBits abi.ptrBits) :=
  encaps1024Ok W _ _ hW

theorem encapsHOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsHContract (abi.withConsts constants) W) W (Spec.MlKem.encapsHSig.retBits abi.ptrBits) :=
  encapsHOk W _ _ hW

theorem encapsH1024Ok_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsH1024Contract (abi.withConsts constants) W) W (Spec.MlKem1024.encapsHSig.retBits abi.ptrBits) :=
  encapsH1024Ok W _ _ hW

theorem decapsOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decapsContract (abi.withConsts constants) W) W (Spec.MlKem.decapsSig.retBits abi.ptrBits) :=
  decapsOk W _ _ hW

theorem decaps1024Ok_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decaps1024Contract (abi.withConsts constants) W) W (Spec.MlKem1024.decapsSig.retBits abi.ptrBits) :=
  decaps1024Ok W _ _ hW

end

/-! ## The functions, as emitted

Each function with its cleanup (`Impl.MlKem.AArch64.Fn`) meets its contract
in constant time and returns without secret residue, whatever the Keccak
implementations it calls: what its registration binds. Its code is the code
built with the single-state permutation's body empty, with those holes
filled (`Code.fillCalls`); what the cleanup needs of the code is evaluated
of that closed code, by the kernel, once for the baseline two-state functions
and once for the SHA-3 extension's (`Scrub.verifiedScrubbedOfFill`). -/

section Fns

/-- `ScrubAllOk` of a contract under `A.withFns (n :: L)`, from that under `A`. -/
theorem fnsOk {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {st W rb : Nat} {n : String} {L : List String}
    (h : ScrubAllOk (sig.contract A pre post wa st leak) W rb) :
    ScrubAllOk (sig.contract (A.withFns (n :: L)) pre post wa st leak) W rb :=
  ⟨h.sp, h.post, fun _ _ hp => h.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩

open VG.Proof.MlKem.AArch64.FixedHash (hole fixedHash prfW)
open VG.Proof.MlKem.AArch64.FixedHash.Inst (parts)
open VG.Proof.MlKem.AArch64.Optimized (constants)
open VG.Impl.MlKem.AArch64 (lay768)
open VG.Impl.MlKem1024.AArch64 (lay1024)
open VG.Impl.MlKem.AArch64.Fn (perms)

/-! What the cleanups need of the closed code of every function, that no
instruction of it writes PSTATE.DIT, in one evaluation: the functions, and
the two kinds of paired sampler, share most of their code, which the kernel
generates once. -/

private abbrev keyGenE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.keyGen sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) hole lay768)

private abbrev encapsE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encaps sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encapsG (via := true) sha3 (Impl.MlKem.AArch64.Fn.prf hole) lay768)

private abbrev encapsHE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encapsH sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encapsHG (via := true) sha3 (Impl.MlKem.AArch64.Fn.prf hole) lay768)

private abbrev decapsE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.decaps sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay768)

private abbrev keyGen1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.keyGen1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) hole lay1024)

private abbrev encaps1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encaps1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encaps (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay1024)

private abbrev encapsH1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encapsH1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encapsH (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay1024)

private abbrev decaps1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.decaps1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay1024)

private abbrev keyGenME (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.keyGenM sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.keyGenM (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) hole lay768)

private abbrev decapsME (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.decapsM sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.decapsM (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) hole lay768)

private abbrev keyGenM1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.keyGenM1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.keyGenM (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) hole lay1024)

private abbrev decapsM1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.decapsM1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.decapsM (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) hole lay1024)

private noncomputable def noDits (sha3 : Bool) (sfx n : String) : Bool :=
  sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encapsE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encapsHE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (decapsE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (keyGen1024E sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encaps1024E sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encapsH1024E sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (decaps1024E sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenME sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (decapsME sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenM1024E sha3 sfx n) &&
  sideAllI (perms sha3) (fun i => !i.writesDit) (decapsM1024E sha3 sfx n)))))))))))

private theorem noDits_both (sfx n : String) : (noDits false sfx n && noDits true sfx n) = true := by
  kernel_rfl

private theorem noDits_spec (sha3 : Bool) (sfx n : String) :
    sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encapsE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encapsHE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (decapsE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (keyGen1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encaps1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encapsH1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (decaps1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenME sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (decapsME sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenM1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (decapsM1024E sha3 sfx n) = true := by
  have h := noDits_both sfx n
  simp only [noDits, Bool.and_eq_true] at h
  cases sha3
  · exact h.1
  · exact h.2

private theorem keyGen_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.keyGen sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (fixedHash v.callee) v.callee Impl.MlKem.AArch64.lay768)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGenE false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGenE true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

private theorem keyGen_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen sfx sha3 v.callee)
      (Scrubbed.keyGenContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 :=
  keyGen_ofK sha3 v sfx (Proof.MlKem.AArch64.Wipe.keyGenP768_scrubbed v sfx) (fnsOk (keyGenOk_tables 192))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `keyGen_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.keyGenContract`). -/
theorem keyGen_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.keyGenContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  keyGen_of x2.sha3 v _

/-- `vg_mlkem768_keygen` over `x2` and `v`, as emitted. -/
theorem keyGen_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.keyGenContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.keyGen_spec (keyGen_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem keyGen_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.keyGenOut.Of abi (Impl.MlKem.AArch64.Fn.keyGen (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.keyGenContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.keyGen_public (keyGen_wiped x2 v)

private theorem encaps_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps sfx sha3 v.callee)
      (Scrubbed.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsE false sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsG768_scrubbed v sfx) (fnsOk (encapsOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsE true sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsG768_scrubbed v sfx) (fnsOk (encapsOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `encaps_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsContract`). -/
theorem encaps_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  encaps_of x2.sha3 v _

/-- `vg_mlkem768_encaps` over `x2` and `v`, as emitted. -/
theorem encaps_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.encaps_spec (encaps_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem encaps_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.encapsOut.Of abi (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.encaps_public (encaps_wiped x2 v)

private theorem encapsH_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH sfx sha3 v.callee)
      (Scrubbed.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsHE false sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsHG768_scrubbed v sfx) (fnsOk (encapsHOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsHE true sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsHG768_scrubbed v sfx) (fnsOk (encapsHOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `encapsH_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsHContract`). -/
theorem encapsH_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  encapsH_of x2.sha3 v _

/-- `vg_mlkem768_encaps_h` over `x2` and `v`, as emitted. -/
theorem encapsH_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.encapsH_spec (encapsH_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem encapsH_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.encapsHOut.Of abi (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.encapsH_public (encapsH_wiped x2 v)

private theorem decaps_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.decaps sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decapsE false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decapsE true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

private theorem decaps_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps sfx sha3 v.callee)
      (Scrubbed.decapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 :=
  decaps_ofK sha3 v sfx (Proof.MlKem.AArch64.Wipe.decapsP768_scrubbed v sfx) (fnsOk (decapsOk_tables 192))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `decaps_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.decapsContract`). -/
theorem decaps_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.decapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  decaps_of x2.sha3 v _

/-- `vg_mlkem768_decaps` over `x2` and `v`, as emitted. -/
theorem decaps_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.decapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.decaps_spec (decaps_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem decaps_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.decapsOut.Of abi (Impl.MlKem.AArch64.Fn.decaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.decapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.decaps_public (decaps_wiped x2 v)

private theorem keyGen1024_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.keyGen1024 sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen1024 sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGen1024E false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGen1024E true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

private theorem keyGen1024_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen1024 sfx sha3 v.callee)
      (Scrubbed.keyGen1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 :=
  keyGen1024_ofK sha3 v sfx (Proof.MlKem.AArch64.Wipe.keyGenP1024_scrubbed v sfx) (fnsOk (keyGen1024Ok_tables 192))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `keyGen1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.keyGen1024Contract`). -/
theorem keyGen1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.keyGen1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  keyGen1024_of x2.sha3 v _

/-- `vg_mlkem1024_keygen` over `x2` and `v`, as emitted. -/
theorem keyGen1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGen1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.keyGenContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.keyGen1024_spec (keyGen1024_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem keyGen1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem1024.keyGenOut.Of abi (Impl.MlKem.AArch64.Fn.keyGen1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.keyGenContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.keyGen1024_public (keyGen1024_wiped x2 v)

private theorem encaps1024_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps1024 sfx sha3 v.callee)
      (Scrubbed.encaps1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encaps1024E false sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsP1024_scrubbed v sfx) (fnsOk (encaps1024Ok_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encaps1024E true sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsP1024_scrubbed v sfx) (fnsOk (encaps1024Ok_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `encaps1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encaps1024Contract`). -/
theorem encaps1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.encaps1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  encaps1024_of x2.sha3 v _

/-- `vg_mlkem1024_encaps` over `x2` and `v`, as emitted. -/
theorem encaps1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.encaps1024_spec (encaps1024_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem encaps1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem1024.encapsOut.Of abi (Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.encaps1024_public (encaps1024_wiped x2 v)

private theorem encapsH1024_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH1024 sfx sha3 v.callee)
      (Scrubbed.encapsH1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsH1024E false sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsHP1024_scrubbed v sfx) (fnsOk (encapsH1024Ok_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsH1024E true sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsHP1024_scrubbed v sfx) (fnsOk (encapsH1024Ok_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `encapsH1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsH1024Contract`). -/
theorem encapsH1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.encapsH1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  encapsH1024_of x2.sha3 v _

/-- `vg_mlkem1024_encaps_h` over `x2` and `v`, as emitted. -/
theorem encapsH1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.encapsH1024_spec (encapsH1024_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem encapsH1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem1024.encapsHOut.Of abi (Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.encapsH1024_public (encapsH1024_wiped x2 v)

private theorem decaps1024_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.decaps1024 sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps1024 sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decaps1024E false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decaps1024E true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

private theorem decaps1024_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps1024 sfx sha3 v.callee)
      (Scrubbed.decaps1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 :=
  decaps1024_ofK sha3 v sfx (Proof.MlKem.AArch64.Wipe.decapsP1024_scrubbed v sfx) (fnsOk (decaps1024Ok_tables 192))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `decaps1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.decaps1024Contract`). -/
theorem decaps1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.decaps1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  decaps1024_of x2.sha3 v _

/-- `vg_mlkem1024_decaps` over `x2` and `v`, as emitted. -/
theorem decaps1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.decapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.decaps1024_spec (decaps1024_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem decaps1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem1024.decapsOut.Of abi (Impl.MlKem.AArch64.Fn.decaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem1024.decapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.decaps1024_public (decaps1024_wiped x2 v)

/-! ## Keeping the matrix

Each parameter set's `keygen_matrix` keeps `Â` after the key (`Kem16P.keyGenM`),
and its `decaps_matrix` reads it from there where the flag after it is set
(`Kem16P.decapsM`), each under the cleanup of the function it extends
(`keyGenM_ofK`, `decapsM_ofK`, and ML-KEM-1024's `keyGenM1024_ofK`,
`decapsM1024_ofK`). -/

/-- The tables' memory of the states below holds zeros below the tables. -/
theorem tableMem_low {a : Addr} (h : a.toNat < 0x200000) : Optimized.tableMem a = 0 := by
  unfold Optimized.tableMem constMem
  have h1 : a.toNat < 0x210000 := by omega
  have h0 : (0x200000 : Addr).toNat = 0x200000 := rfl
  have h2 : ¬ (a - 0x200000).toNat < 8 * Impl.MlKem.AArch64.Rej8.tableWords.length := by
    rw [Proof.MlKem.AArch64.Rej8.tableWords_length, BitVec.toNat_sub, h0]; omega
  simp only [h1, h2, ↓reduceIte]

/-- The flag of the bytes after the key is zero, in the tables' memory, below the tables. -/
theorem flagZero_tables (p : Spec.MlKem.Params) (a : Addr) (n : Nat) (hn : n = p.matrixLen + 8)
    (ha : a.toNat + n ≤ 0x200000) : Spec.MlKem.MatrixFlagZero p (Spec.Sha3.bytesAt Optimized.tableMem a n) := by
  have : Spec.Sha3.bytesAt Optimized.tableMem a n = Spec.Sha3.bytesAt (fun _ => 0) a n := by
    unfold Spec.Sha3.bytesAt
    refine List.map_congr_left fun i hi => tableMem_low ?_
    have := List.mem_range.mp hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using [this, ha]
  rw [this]
  exact Scrubbed.flagZero_zeros p a n hn

/-- A state for key generation with the longer `dk` of `dkLen` bytes. -/
def keyGenMatrixSat (ekLen dkLen scr : Nat) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x20000 | .x3 => 0x10000 | _ => 0
  sp := 0x100000
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x2000, ekLen⟩, ⟨0x20000, dkLen⟩, ⟨0x10000, scr⟩]

/-- A state for decapsulation with the longer `dk` of `dkLen` bytes. -/
def decapsMatrixSat (dkLen ctLen scr : Nat) : State where
  gpr r := match r with
    | .x0 => 0x20000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 0x10000 | _ => 0
  sp := 0x100000
  mem _ := 0
  rd := [⟨0x20000, dkLen⟩, ⟨0x2000, ctLen⟩]
  wr := [⟨0x3000, 32⟩, ⟨0x10000, scr⟩]

/-- A state for `keyGenM`'s body, with the tables. -/
private theorem keyGenM768_baseSat :
    Proof.MlKem.AArch64.KeyGen.keyGenM768Base.pre (Optimized.addTables (keyGenMatrixSat 1184 7016 32768)) := by
  unfold Proof.MlKem.AArch64.KeyGen.keyGenM768Base Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrixWriteBodyContract abi 128 (Proof.MlKem.matKeptF 3)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1184 7016 32768)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (keyGenMatrixSat 1184 7016 32768))
    wipe_consts (keyGenMatrixSat 1184 7016 32768).wr held Optimized.tableMem_held at 128

theorem keyGenM768_sat128 : ∃ s, (Scrubbed.keyGenMatrixWriteBodyContract abi 128 (Proof.MlKem.matKeptF 3)).pre s := by
  refine ⟨keyGenMatrixSat 1184 7016 32768, ?_⟩
  sig_pre [Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
  and_intros
  all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem keyGenM768_sat160 :
    ∃ s, (Scrubbed.keyGenMatrixWriteBodyContract (abi.withConsts Optimized.constants) 160 (Proof.MlKem.matKeptF 3)).pre s := by
  refine ⟨Optimized.addTables (keyGenMatrixSat 1184 7016 32768), ?_⟩
  unfold Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrixWriteBodyContract abi 160 (Proof.MlKem.matKeptF 3)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1184 7016 32768)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 160 (Optimized.addTables (keyGenMatrixSat 1184 7016 32768))
    wipe_consts (keyGenMatrixSat 1184 7016 32768).wr held Optimized.tableMem_held at 160

theorem keyGenM768_sat192 :
    ∃ s, (Scrubbed.keyGenMatrixWriteContract (abi.withConsts Optimized.constants) 192 32768 (Proof.MlKem.matKeptF 3)).pre s := by
  refine ⟨Optimized.addTables (keyGenMatrixSat 1184 7016 32768), ?_⟩
  unfold Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrixWriteContract abi 192 32768 (Proof.MlKem.matKeptF 3)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1184 7016 32768)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrixWriteContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 192 (Optimized.addTables (keyGenMatrixSat 1184 7016 32768))
    wipe_consts (keyGenMatrixSat 1184 7016 32768).wr held Optimized.tableMem_held at 192

/-- `vg_mlkem768_keygen_matrix` before its cleanup: `Kem16P.keyGenM`, which
keeps `Â` after the key (`KeyGen.keyGenM768_verified`), then a wipe of `scratch`. -/
private theorem keyGenMatrixW (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    Verified target (Impl.MlKem.AArch64.Wipe.keyGenM sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGenM (via := true) sha3 (fixedHash v.callee) v.callee lay768))
      (Scrubbed.keyGenMatrixWriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192 32768 (Proof.MlKem.matKeptF 3)) := by
  rw [Proof.MlKem.AArch64.Wipe.keyGenM768_via v]
  exact Proof.MlKem.AArch64.Wipe.keyGenMatrix_wipe (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts (Proof.MlKem.AArch64.Wipe.frame_eq sha3) (by decide)) sfx
    (Proof.MlKem.AArch64.KeyGen.keyGenM768_verified (sha3 := sha3) keyGenM768_sat128 v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (keyGenMatrixSat 1184 7016 32768))
        (show Proof.MlKem.AArch64.KeyGen.keyGenM768Base.pre ((Optimized.addTables (keyGenMatrixSat 1184 7016 32768)).setV .v8 _) from keyGenM768_baseSat)))
    ⟨Proof.MlKem.AArch64.Wipe.keyGenM768_okI (sha3 := sha3) v, Proof.MlKem.AArch64.Wipe.fits (Proof.MlKem.AArch64.Wipe.keyGenM768_depth (sha3 := sha3) v)⟩
    (Proof.MlKem.AArch64.Wipe.keyGenM768_depth (sha3 := sha3) v) keyGenM768_sat160 keyGenM768_sat192

private theorem keyGenM_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.keyGenM sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGenM (via := true) sha3 (fixedHash v.callee) v.callee lay768)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGenME false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGenME true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

/-- A state for `keyGenM`'s body for ML-KEM-1024, with the tables. -/
private theorem keyGenM1024_baseSat :
    Proof.MlKem.AArch64.KeyGen.keyGenM1024Base.pre (Optimized.addTables (keyGenMatrixSat 1568 11368 49152)) := by
  unfold Proof.MlKem.AArch64.KeyGen.keyGenM1024Base Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrix1024WriteBodyContract abi 128 (Proof.MlKem.matKeptF 4)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1568 11368 49152)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (keyGenMatrixSat 1568 11368 49152))
    wipe_consts (keyGenMatrixSat 1568 11368 49152).wr held Optimized.tableMem_held at 128

theorem keyGenM1024_sat128 : ∃ s, (Scrubbed.keyGenMatrix1024WriteBodyContract abi 128 (Proof.MlKem.matKeptF 4)).pre s := by
  refine ⟨keyGenMatrixSat 1568 11368 49152, ?_⟩
  sig_pre [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
  and_intros
  all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem keyGenM1024_sat160 :
    ∃ s, (Scrubbed.keyGenMatrix1024WriteBodyContract (abi.withConsts Optimized.constants) 160 (Proof.MlKem.matKeptF 4)).pre s := by
  refine ⟨Optimized.addTables (keyGenMatrixSat 1568 11368 49152), ?_⟩
  unfold Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrix1024WriteBodyContract abi 160 (Proof.MlKem.matKeptF 4)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1568 11368 49152)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 160 (Optimized.addTables (keyGenMatrixSat 1568 11368 49152))
    wipe_consts (keyGenMatrixSat 1568 11368 49152).wr held Optimized.tableMem_held at 160

theorem keyGenM1024_sat192 :
    ∃ s, (Scrubbed.keyGenMatrix1024WriteContract (abi.withConsts Optimized.constants) 192 49152 (Proof.MlKem.matKeptF 4)).pre s := by
  refine ⟨Optimized.addTables (keyGenMatrixSat 1568 11368 49152), ?_⟩
  unfold Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrix1024WriteContract abi 192 49152 (Proof.MlKem.matKeptF 4)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1568 11368 49152)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrix1024WriteContract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 192 (Optimized.addTables (keyGenMatrixSat 1568 11368 49152))
    wipe_consts (keyGenMatrixSat 1568 11368 49152).wr held Optimized.tableMem_held at 192

/-- `vg_mlkem1024_keygen_matrix` before its cleanup: `Kem16P.keyGenM`, which
keeps `Â` after the key (`KeyGen.keyGenM1024_verified`), then a wipe of `scratch`. -/
private theorem keyGenMatrix1024W (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    Verified target (Impl.MlKem.AArch64.Wipe.keyGenM1024 sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGenM (via := true) sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024))
      (Scrubbed.keyGenMatrix1024WriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192 49152 (Proof.MlKem.matKeptF 4)) := by
  rw [Proof.MlKem.AArch64.Wipe.keyGenM1024_via v]
  exact Proof.MlKem.AArch64.Wipe.keyGenMatrix1024_wipe (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts (Proof.MlKem.AArch64.Wipe.frame_eq sha3) (by decide)) sfx
    (Proof.MlKem.AArch64.KeyGen.keyGenM1024_verified (sha3 := sha3) keyGenM1024_sat128 v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (keyGenMatrixSat 1568 11368 49152))
        (show Proof.MlKem.AArch64.KeyGen.keyGenM1024Base.pre ((Optimized.addTables (keyGenMatrixSat 1568 11368 49152)).setV .v8 _) from keyGenM1024_baseSat)))
    ⟨Proof.MlKem.AArch64.Wipe.keyGenM1024_okI (sha3 := sha3) v, Proof.MlKem.AArch64.Wipe.fits (Proof.MlKem.AArch64.Wipe.keyGenM1024_depth (sha3 := sha3) v)⟩
    (Proof.MlKem.AArch64.Wipe.keyGenM1024_depth (sha3 := sha3) v) keyGenM1024_sat160 keyGenM1024_sat192

private theorem keyGenM1024_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.keyGenM1024 sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGenM (via := true) sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM1024 sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGenM1024E false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := keyGenM1024E true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

/-- A state for `decapsM`'s body, with the tables. -/
private theorem decapsM768_baseSat :
    (Scrubbed.decapsMatrixBodyContract (abi.withConsts Optimized.constants) 128).pre
      (Optimized.addTables (decapsMatrixSat 7016 1088 32768)) := by
  unfold Scrubbed.decapsMatrixBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrixBodyContract abi 128).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 7016 1088 32768)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (decapsMatrixSat 7016 1088 32768))
    wipe_consts (decapsMatrixSat 7016 1088 32768).wr held Optimized.tableMem_held at 128

theorem decapsM768_sat160 :
    ∃ s, (Scrubbed.decapsMatrixBodyContract (abi.withConsts Optimized.constants) 160).pre s := by
  refine ⟨Optimized.addTables (decapsMatrixSat 7016 1088 32768), ?_⟩
  unfold Scrubbed.decapsMatrixBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrixBodyContract abi 160).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 7016 1088 32768)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 160 (Optimized.addTables (decapsMatrixSat 7016 1088 32768))
    wipe_consts (decapsMatrixSat 7016 1088 32768).wr held Optimized.tableMem_held at 160

theorem decapsM768_sat192 :
    ∃ s, (Scrubbed.decapsMatrixBodyContract (abi.withConsts Optimized.constants) 192).pre s := by
  refine ⟨Optimized.addTables (decapsMatrixSat 7016 1088 32768), ?_⟩
  unfold Scrubbed.decapsMatrixBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrixBodyContract abi 192).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 7016 1088 32768)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 192 (Optimized.addTables (decapsMatrixSat 7016 1088 32768))
    wipe_consts (decapsMatrixSat 7016 1088 32768).wr held Optimized.tableMem_held at 192

/-- `vg_mlkem768_decaps_matrix` before its cleanup: `Kem16P.decapsM`, which
reads `Â` from after the key where the flag is set (`Kem16P.decapsM768_verified`),
then a wipe of `scratch`. -/
private theorem decapsMatrixW (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    Verified target (Impl.MlKem.AArch64.Wipe.decapsM sfx v.callee.name (perms sha3)
        (Impl.MlKem.AArch64.Kem16P.decapsM (via := true) sha3 (fixedHash v.callee) (prfW v.callee) v.callee lay768))
      (Scrubbed.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) := by
  rw [Proof.MlKem.AArch64.Wipe.decapsM768_via v]
  exact Proof.MlKem.AArch64.Wipe.decapsMatrix_wipe
    (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts (Proof.MlKem.AArch64.Wipe.frame_eq sha3) (by decide)) sfx
    (Proof.MlKem.AArch64.Kem16P.decapsM768_verified (sha3 := sha3) v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (decapsMatrixSat 7016 1088 32768))
        (show (Scrubbed.decapsMatrixBodyContract (abi.withConsts Optimized.constants) 128).pre
          ((Optimized.addTables (decapsMatrixSat 7016 1088 32768)).setV .v8 _) from decapsM768_baseSat)))
    ⟨Proof.MlKem.AArch64.Wipe.decapsM768_okI (sha3 := sha3) v,
      Proof.MlKem.AArch64.Wipe.fits (Proof.MlKem.AArch64.Wipe.decapsM768_depth (sha3 := sha3) v)⟩
    (Proof.MlKem.AArch64.Wipe.decapsM768_depth (sha3 := sha3) v) decapsM768_sat160 decapsM768_sat192

private theorem decapsM_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.decapsM sfx v.callee.name (perms sha3)
      (Impl.MlKem.AArch64.Kem16P.decapsM (via := true) sha3 (fixedHash v.callee) (prfW v.callee) v.callee lay768)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decapsME false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decapsME true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.2.2.2.2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

/-- A state for `decapsM`'s body for ML-KEM-1024, with the tables. -/
private theorem decapsM1024_baseSat :
    (Scrubbed.decapsMatrix1024BodyContract (abi.withConsts Optimized.constants) 128).pre
      (Optimized.addTables (decapsMatrixSat 11368 1568 49152)) := by
  unfold Scrubbed.decapsMatrix1024BodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrix1024BodyContract abi 128).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 11368 1568 49152)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (decapsMatrixSat 11368 1568 49152))
    wipe_consts (decapsMatrixSat 11368 1568 49152).wr held Optimized.tableMem_held at 128

theorem decapsM1024_sat160 :
    ∃ s, (Scrubbed.decapsMatrix1024BodyContract (abi.withConsts Optimized.constants) 160).pre s := by
  refine ⟨Optimized.addTables (decapsMatrixSat 11368 1568 49152), ?_⟩
  unfold Scrubbed.decapsMatrix1024BodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrix1024BodyContract abi 160).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 11368 1568 49152)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 160 (Optimized.addTables (decapsMatrixSat 11368 1568 49152))
    wipe_consts (decapsMatrixSat 11368 1568 49152).wr held Optimized.tableMem_held at 160

theorem decapsM1024_sat192 :
    ∃ s, (Scrubbed.decapsMatrix1024BodyContract (abi.withConsts Optimized.constants) 192).pre s := by
  refine ⟨Optimized.addTables (decapsMatrixSat 11368 1568 49152), ?_⟩
  unfold Scrubbed.decapsMatrix1024BodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrix1024BodyContract abi 192).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 11368 1568 49152)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 192 (Optimized.addTables (decapsMatrixSat 11368 1568 49152))
    wipe_consts (decapsMatrixSat 11368 1568 49152).wr held Optimized.tableMem_held at 192

/-- `vg_mlkem1024_decaps_matrix` before its cleanup: `Kem16P.decapsM`, which
reads `Â` from after the key where the flag is set (`Kem16P.decapsM1024_verified`),
then a wipe of `scratch`. -/
private theorem decapsMatrix1024W (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    Verified target (Impl.MlKem.AArch64.Wipe.decapsM1024 sfx v.callee.name (perms sha3)
        (Impl.MlKem.AArch64.Kem16P.decapsM (via := true) sha3 (fixedHash v.callee) (prfW v.callee) v.callee Impl.MlKem1024.AArch64.lay1024))
      (Scrubbed.decapsMatrix1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) := by
  rw [Proof.MlKem.AArch64.Wipe.decapsM1024_via v]
  exact Proof.MlKem.AArch64.Wipe.decapsMatrix1024_wipe
    (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts (Proof.MlKem.AArch64.Wipe.frame_eq sha3) (by decide)) sfx
    (Proof.MlKem.AArch64.Kem16P.decapsM1024_verified (sha3 := sha3) v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (decapsMatrixSat 11368 1568 49152))
        (show (Scrubbed.decapsMatrix1024BodyContract (abi.withConsts Optimized.constants) 128).pre
          ((Optimized.addTables (decapsMatrixSat 11368 1568 49152)).setV .v8 _) from decapsM1024_baseSat)))
    ⟨Proof.MlKem.AArch64.Wipe.decapsM1024_okI (sha3 := sha3) v,
      Proof.MlKem.AArch64.Wipe.fits (Proof.MlKem.AArch64.Wipe.decapsM1024_depth (sha3 := sha3) v)⟩
    (Proof.MlKem.AArch64.Wipe.decapsM1024_depth (sha3 := sha3) v) decapsM1024_sat160 decapsM1024_sat192

private theorem decapsM1024_ofK (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) {k : Contract isa}
    (hv : Verified target (Impl.MlKem.AArch64.Wipe.decapsM1024 sfx v.callee.name (perms sha3)
      (Impl.MlKem.AArch64.Kem16P.decapsM (via := true) sha3 (fixedHash v.callee) (prfW v.callee) v.callee Impl.MlKem1024.AArch64.lay1024)) k)
    (hok : ScrubAllOk k 192 32)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ v.callee.name :: perms sha3, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM1024 sfx sha3 v.callee) k 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decapsM1024E false sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.2.2.2.2.2.2.2.2.2
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := decapsM1024E true sfx v.callee.name)
      hv hok (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.2.2.2.2.2.2.2.2.2
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      hsy

/-- `keyGenMatrix_scrubbed`, with the bytes of `scratch` it zeroes and those
it leaves after the key. -/
theorem keyGenMatrix_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Scrubbed.keyGenMatrixWriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192 32768
        (Proof.MlKem.matKeptF 3)) 32 :=
  keyGenM_ofK x2.sha3 v _ (keyGenMatrixW x2.sha3 v _) (fnsOk (keyGenMatrixWriteOk 192 _ _ _))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `vg_mlkem768_keygen_matrix` over `x2` and `v`, as emitted. -/
theorem keyGenMatrix_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.keyGenMatrixWrite_spec (keyGenMatrix_wiped x2 v) id

/-- What it leaves in its outputs' working space is public. -/
theorem keyGenMatrix_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.keyGenMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.keyGenMatrixWrite_public (keyGenMatrix_wiped x2 v)

/-- `decapsMatrix_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Scrubbed.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  decapsM_ofK x2.sha3 v _ (decapsMatrixW x2.sha3 v _) (fnsOk (decapsMatrixOk 192 _ _))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `vg_mlkem768_decaps_matrix` over `x2` and `v`, as emitted. -/
theorem decapsMatrix_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.decapsMatrix_spec (decapsMatrix_wiped x2 v) id

/-- What it leaves in its outputs' working space is public. -/
theorem decapsMatrix_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.decapsMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.decapsMatrix_public (decapsMatrix_wiped x2 v)

/-- `keyGenMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem keyGenMatrix1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Scrubbed.keyGenMatrix1024WriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192 49152
        (Proof.MlKem.matKeptF 4)) 32 :=
  keyGenM1024_ofK x2.sha3 v _ (keyGenMatrix1024W x2.sha3 v _) (fnsOk (keyGenMatrix1024WriteOk 192 _ _ _))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `vg_mlkem1024_keygen_matrix` over `x2` and `v`, as emitted. -/
theorem keyGenMatrix1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem1024.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.keyGenMatrix1024Write_spec (keyGenMatrix1024_wiped x2 v) id

/-- What it leaves in its outputs' working space is public. -/
theorem keyGenMatrix1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem1024.keyGenMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem1024.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.keyGenMatrix1024Write_public (keyGenMatrix1024_wiped x2 v)

/-- `decapsMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Scrubbed.decapsMatrix1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  decapsM1024_ofK x2.sha3 v _ (decapsMatrix1024W x2.sha3 v _) (fnsOk (decapsMatrix1024Ok 192 _ _))
    (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `vg_mlkem1024_decaps_matrix` over `x2` and `v`, as emitted. -/
theorem decapsMatrix1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem1024.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.decapsMatrix1024_spec (decapsMatrix1024_wiped x2 v) id

/-- What it leaves in its outputs' working space is public. -/
theorem decapsMatrix1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem1024.decapsMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee)
      (Spec.MlKem1024.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.decapsMatrix1024_public (decapsMatrix1024_wiped x2 v)

end Fns

end VG.Proof.MlKem.AArch64.Scrub
