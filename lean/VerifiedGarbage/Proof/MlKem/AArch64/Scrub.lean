module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.MlKem1024.AArch64.KeyGen
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Proof.MlKem.AArch64.Short
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Inst
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Hole
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Prf
public import VerifiedGarbage.Proof.Framework.QualifiedName
public import VerifiedGarbage.Impl.MlKem.AArch64.Fn
import VerifiedGarbage.Proof.Framework.AArch64.SideFillI
import VerifiedGarbage.Proof.Sha3.AArch64.Entry
public import VerifiedGarbage.Proof.MlKem.AArch64.CallWipe
public import VerifiedGarbage.Proof.Framework.AArch64.GoEntry
public import VerifiedGarbage.Proof.Framework.AArch64.GoFill
public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Sha3.AArch64.GoEntryS
import VerifiedGarbage.Proof.Framework.AArch64.RecordedFill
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
open VG.Impl.Frame.AArch64 (Frames)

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

theorem encapsOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsContract (abi.withConsts (c₀ :: cs)) W 15360) W
      (Spec.MlKem.encapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.encapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem.encapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) h1

theorem encaps1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encaps1024Contract (abi.withConsts (c₀ :: cs)) W 20736) W
      (Spec.MlKem1024.encapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.encapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem1024.encapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) h1

theorem encapsHOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsHContract (abi.withConsts (c₀ :: cs)) W 15360) W
      (Spec.MlKem.encapsHSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.encapsHSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ek, hek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h1

theorem encapsH1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsH1024Contract (abi.withConsts (c₀ :: cs)) W 20736) W
      (Spec.MlKem1024.encapsHSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.encapsHSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ek, hek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h1

theorem keyGenMatrixWriteOk (F : List Byte → List Byte → List Byte) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGenMatrixWriteContract (abi.withConsts (c₀ :: cs)) W 15360 F) W
      (Spec.MlKem.keyGenMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.keyGenMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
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
    ScrubAllOk (Scrubbed.keyGenMatrix1024WriteContract (abi.withConsts (c₀ :: cs)) W 20736 F) W
      (Spec.MlKem1024.keyGenMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.keyGenMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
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
    ScrubAllOk (Scrubbed.decapsMatrixContract (abi.withConsts (c₀ :: cs)) W 15360) W
      (Spec.MlKem.decapsMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.decapsMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [dk, ct, key, sc], _ =>
      simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

theorem decapsMatrix1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decapsMatrix1024Contract (abi.withConsts (c₀ :: cs)) W 20736) W
      (Spec.MlKem1024.decapsMatrixSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.decapsMatrixSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [dk, ct, key, sc], _ =>
      simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

/-! ## With the implementations' tables -/

section
open VG.Proof.MlKem.AArch64.Optimized (constants)

theorem encapsOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsContract (abi.withConsts constants) W 15360) W (Spec.MlKem.encapsSig.retBits abi.ptrBits) :=
  encapsOk W _ _ hW

theorem encaps1024Ok_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encaps1024Contract (abi.withConsts constants) W 20736) W (Spec.MlKem1024.encapsSig.retBits abi.ptrBits) :=
  encaps1024Ok W _ _ hW

theorem encapsHOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsHContract (abi.withConsts constants) W 15360) W (Spec.MlKem.encapsHSig.retBits abi.ptrBits) :=
  encapsHOk W _ _ hW

theorem encapsH1024Ok_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsH1024Contract (abi.withConsts constants) W 20736) W (Spec.MlKem1024.encapsHSig.retBits abi.ptrBits) :=
  encapsH1024Ok W _ _ hW

end

/-! ## The functions, as emitted

Each function with its cleanup (`Impl.MlKem.AArch64.Fn`) meets its contract
in constant time and returns without secret residue, whatever the Keccak
implementations it calls: what its registration binds. What the cleanup needs
of the code follows from what `Wipe.BodyOk` says of its body (`wiped_ok`). -/

section Fns

/-- `ScrubAllOk` of a contract under `A.withFns (n :: L)`, from that under `A`. -/
theorem fnsOk {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {st W rb : Nat} {n : String} {L : List String}
    (h : ScrubAllOk (sig.contract A pre post wa st leak) W rb) :
    ScrubAllOk (sig.contract (A.withFns (n :: L)) pre post wa st leak) W rb :=
  ⟨h.room, h.post, fun _ _ hp => h.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩

open VG.Proof.MlKem.AArch64.FixedHash (hole fixedHash prfW)
open VG.Proof.MlKem.AArch64.FixedHash.Inst (parts)
open VG.Proof.MlKem.AArch64.Optimized (constants)
open VG.Impl.MlKem.AArch64 (lay768)
open VG.Impl.MlKem1024.AArch64 (lay1024)
open VG.Impl.MlKem.AArch64.Fn (perms)
open VG.Impl.Frame.AArch64 (framed dataOf goOk goable slotI recordFrom)

/-- The stack of a function but for its own frame. -/
abbrev bodyStack (fr : Frames) : Nat := 192 + Wipe.entryBytes fr + 32

/-- The stack of a function. -/
abbrev stack (fr : Frames) : Nat := if fr = .go then 336 else 288

/-! That these functions call others only in frames that hold a frame record (`Artifact.callsFramed`) follows from
`Wipe.BodyOk` too: `recOk`, already checked of each body, implies it (`rec_of_recOk`), so that the registrations need
not generate the bodies again to check it. -/

private theorem framed_of_recFn {b : Prog isa} (h : RecFn 0 b)
    (ih : ∀ b' : Prog isa, sizeOf b' ≤ sizeOf b → recOk 0 b' = true → CallsFramed.P true b') : CallsFramed.P false b := by
  cases h with
  | framed h =>
    exact CallsFramed.frame (CallsFramed.seq CallsFramed.block
      (ih _ (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega_arith) h))
  | leaf => rfl
  | plain h => exact CallsFramed.P_of_noCalls (h.resolve_right (Nat.lt_irrefl 0))

private theorem rec_of_recFn {d : Nat} {b : Prog isa} (h : RecFn (d + 1) b)
    (ih : ∀ b' : Prog isa, sizeOf b' ≤ sizeOf b → ∀ e, recOk e b' = true → CallsFramed.recFramed true e true b' = true) :
    (if Impl.Frame.AArch64.calls b && Impl.Frame.AArch64.plain b .rust true then CallsFramed.recFramed true d true b
      else CallsFramed.recFramed true (d + 1) false b) = true := by
  cases h with
  | @framed b h =>
    rw [show Impl.Frame.AArch64.plain (framed b) .rust true = false from rfl, Bool.and_false]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,
      ih _ (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega_arith) _ h⟩
  | leaf => rfl
  | plain h₁ h₂ =>
    cases hc : Impl.Frame.AArch64.calls b
    · exact CallsFramed.rec_of_P (CallsFramed.P_of_noCalls hc)
    · rw [plain_of_recOk h₂]
      exact ih b (Nat.le_refl _) d h₂

/-- Code whose functions `toGo` knows the frames of (`recOk`) calls others only in frames that hold a frame record, with
the records `recordCalls` adds. -/
theorem rec_of_recOk : ∀ (c : Prog isa) (d : Nat), recOk d c = true → CallsFramed.recFramed true d true c = true := by
  intro c
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro d h
  cases c with
  | block => cases d <;> rfl
  | seq a b =>
    rw [recOk, Bool.and_eq_true] at h
    have ha := ih _ (by simp only [Code.seq.sizeOf_spec]; omega_arith) a rfl d h.1
    have hb := ih _ (by simp only [Code.seq.sizeOf_spec]; omega_arith) b rfl d h.2
    cases d <;> exact Bool.and_eq_true_iff.mpr ⟨by simpa only [CallsFramed.rec_zero] using ha, by simpa only [CallsFramed.rec_zero] using hb⟩
  | ite x a b =>
    rw [recOk, Bool.and_eq_true, Bool.and_eq_true] at h
    have ha := ih _ (by simp only [Code.ite.sizeOf_spec]; omega_arith) a rfl d h.1.2
    have hb := ih _ (by simp only [Code.ite.sizeOf_spec]; omega_arith) b rfl d h.2
    cases d <;> exact Bool.and_eq_true_iff.mpr ⟨by simpa only [CallsFramed.rec_zero] using ha, by simpa only [CallsFramed.rec_zero] using hb⟩
  | loop b x =>
    rw [recOk, Bool.and_eq_true] at h
    have hb := ih _ (by simp only [Code.loop.sizeOf_spec]; omega_arith) b rfl d h.2
    cases d
    · rw [CallsFramed.rec_zero] at hb ⊢; exact hb
    · exact hb
  | frame => cases h
  | call n b =>
    have h := recFn_call h
    cases d with
    | zero =>
      rw [CallsFramed.rec_zero]
      exact CallsFramed.call (framed_of_recFn h fun b' hb' h' => CallsFramed.rec_zero.symm.trans
        (ih _ (by simp only [Code.call.sizeOf_spec]; omega_arith) b' rfl 0 h'))
    | succ d => exact rec_of_recFn h fun b' hb' => ih _ (by simp only [Code.call.sizeOf_spec]; omega_arith) b' rfl
  | icall i n b x =>
    obtain ⟨-, h₂, -, h₄⟩ := recFn_icall h
    have hx := ih _ (by simp only [Code.icall.sizeOf_spec]; omega_arith) x rfl d h₄
    cases d with
    | zero =>
      rw [CallsFramed.rec_zero] at hx ⊢
      exact CallsFramed.icall (framed_of_recFn h₂ fun b' hb' h' => CallsFramed.rec_zero.symm.trans
        (ih _ (by simp only [Code.icall.sizeOf_spec]; omega_arith) b' rfl 0 h')) hx
    | succ d =>
      exact Bool.and_eq_true_iff.mpr ⟨rec_of_recFn h₂ fun b' hb' =>
        ih _ (by simp only [Code.icall.sizeOf_spec]; omega_arith) b' rfl, hx⟩

/-- What the cleanup needs of the code `c` it cleans up after: its instructions, the functions it calls by address,
and its stack; that it calls functions in frames that hold a frame record; and that its frames can be Go's. -/
structure CodeOk (fr : Frames) (fs : List String) (c : Prog isa) : Prop where
  noDit : recAll (fun i => !i.writesDit) c = true
  names : ∀ m ∈ inames c, m ∈ fs
  depth : 16 * c.aarch64Depth ≤ bodyStack fr
  framed : CallsFramed.P true c
  frames : fr = .go → dataOf c = 32 ∧ goOk 32 c = true

theorem core_recAll (L : List String) {p : String} {c : Prog isa} (h : Wipe.BodyOk p c) :
    recAll (fun i => !i.writesDit) (Impl.MlKem.AArch64.Wipe.core L c) = true :=
  Proof.Sha3.AArch64.recAll_viaSAt (fun _ => rfl) rfl (AArch64.recAll_recorded h.noDit)

theorem core_inames (L : List String) {p : String} {c : Prog isa} (h : Wipe.BodyOk p c) :
    ∀ m ∈ inames (Impl.MlKem.AArch64.Wipe.core L c), m ∈ p :: L := by
  intro m hm
  refine (Proof.Sha3.AArch64.inames_viaSAt m hm).elim (fun h' => ?_) (List.mem_cons_of_mem _)
  exact List.mem_cons.mpr (.inl (h.names m ((recordCalls_inames (skip := []) (fr := .rust) (lf := true) (j := 0) 3 c) ▸ h')))

theorem core_goFnOk {L : List String} (hL : L.length ≤ 2) {p : String} {c : Prog isa} (h : Wipe.BodyOk p c) :
    goFnOk (Impl.MlKem.AArch64.Wipe.core L c) = true := by
  obtain ⟨h₁, h₂⟩ := goOk_recordFrom 3 0 (by decide) c h.recOk
  have hd : 16 * (recordFrom [] .rust true 3 0 c).aarch64Depth ≤ 192 := by
    have := Wipe.recorded_depth h
    rw [Impl.MlKem.AArch64.Wipe.recorded, depth_framed, Nat.mul_add] at this
    exact Nat.le_trans (Nat.le_add_right _ _) this
  exact goFnOk_one (b := Impl.Sha3.AArch64.viaSAt L 16 (recordFrom [] .rust true 3 0 c) Impl.MlKem.AArch64.Wipe.nested)
    ((Proof.Sha3.AArch64.dataOf_viaSAt _ _).trans h₁)
    (Proof.Sha3.AArch64.goOk_viaSAt _ 0 16 h₂ (by omega_using [hd, hL]))

theorem core_framed (L : List String) {p : String} {c : Prog isa} (h : Wipe.BodyOk p c) :
    CallsFramed.P false (Impl.MlKem.AArch64.Wipe.core L c) :=
  CallsFramed.viaSAt (CallsFramed.frame (CallsFramed.seq CallsFramed.block
    (CallsFramed.rec_ok (by decide) (rec_of_recOk c 3 h.recOk))))

/-- What the code that `callWipe` calls needs for `CodeOk`: the entry of a core, or that after a shuffle of the
arguments. -/
structure EntryOk (fs : List String) (c : Prog isa) : Prop where
  noDit : recAll (fun i => !i.writesDit) c = true
  names : ∀ m ∈ inames c, m ∈ fs
  depth : 16 * c.aarch64Depth ≤ 192 + 32
  framed : CallsFramed.P true c
  data : dataOf c = 32
  goOk : Impl.Frame.AArch64.goOk 32 c = true

theorem _root_.VG.Proof.MlKem.AArch64.Wipe.BodyOk.tail {p : String} {is : List Instr} {c : Prog isa}
    (h : Wipe.BodyOk p (.seq (.block is) c)) : Wipe.BodyOk p c :=
  ⟨(Bool.true_and _).symm.trans h.okI, (Bool.and_eq_true_iff.mp h.noDit).2, h.names,
    (Bool.and_eq_true_iff.mp (show (VG.AArch64.recOk 3 (.block is) && VG.AArch64.recOk 3 c) = true from h.recOk)).2,
    Nat.le_trans (Nat.le_max_right _ _) h.depth⟩

theorem entryS_ok (sha3 : Impl.Sha3.AArch64.PairKernel) {name p : String} {c : Prog isa} (h : Wipe.BodyOk p c) :
    EntryOk (p :: perms sha3) (Impl.Sha3.AArch64.entryS (perms sha3) [(p, .v8)] name
      (Impl.MlKem.AArch64.Wipe.core (perms sha3) c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : recAll (fun i => !i.writesDit) (.block (Impl.Sha3.AArch64.enterS (perms sha3) [(p, .v8)])) = true := by
      cases sha3 <;> rfl
    have l : recAll (fun i => !i.writesDit) (.block (Impl.Sha3.AArch64.leaveDS [(p, .v8)] (perms sha3).length)) = true := by
      cases sha3 <;> rfl
    show (true && (recAll _ (.block _) && (recAll _ (Impl.MlKem.AArch64.Wipe.core _ c) && recAll _ (.block _))) && true) = true
    rw [e, l, core_recAll _ h]; rfl
  · intro m hm
    exact core_inames (perms sha3) h m
      (by simpa only [Impl.Sha3.AArch64.entryS, inames, List.nil_append, List.append_nil] using hm)
  · have := Wipe.core_depth (perms sha3) h
    show 16 * (max 0 (max _ 0) + Impl.Sha3.AArch64.frameDS (perms sha3).length 1 / 16) ≤ _
    rw [Wipe.frame_eq, Nat.zero_max, Nat.max_zero]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_add 16 _ 2)) (Nat.add_le_add_right this 32)
  · exact CallsFramed.frame (CallsFramed.seq CallsFramed.block
      (CallsFramed.seq (CallsFramed.call (core_framed _ h)) CallsFramed.block))
  · show Impl.Sha3.AArch64.frameDS (perms sha3).length 1 + max 0 (max 0 0) = 32
    rw [Wipe.frame_eq]; rfl
  · have e : (Impl.Sha3.AArch64.enterS (perms sha3) [(p, .v8)]).all slotI = true := by cases sha3 <;> rfl
    have l : (Impl.Sha3.AArch64.leaveDS [(p, .v8)] (perms sha3).length).all slotI = true := by cases sha3 <;> rfl
    have hc : goOk 0 (.call name (Impl.MlKem.AArch64.Wipe.core (perms sha3) c)) = true := by
      rw [goOk_call, core_goFnOk (by cases sha3 <;> decide) h]; rfl
    show goOk 32 (.frame (.alloc (Impl.Sha3.AArch64.frameDS (perms sha3).length 1)) _
      (.free (Impl.Sha3.AArch64.frameDS (perms sha3).length 1))) = true
    rw [Wipe.frame_eq]
    simp only [goOk, Nat.sub_self, e, l, hc, dataOf]
    rfl

theorem hArgs_ok {fs : List String} {c : Prog isa} (h : EntryOk fs c) :
    EntryOk fs (.seq (.block Impl.MlKem.AArch64.hArgs) c) :=
  ⟨by rw [recAll, h.noDit]; rfl, h.names, by
    show 16 * max 0 c.aarch64Depth ≤ _
    rw [Nat.zero_max]; exact h.depth, CallsFramed.seq CallsFramed.block h.framed, by rw [dataOf, h.data]; rfl, by
    rw [Impl.Frame.AArch64.goOk, h.goOk]; rfl⟩

/-- `callWipe` of the code, with its frame record. -/
theorem callWipe_ok (fr : Frames) {r : Reg}
    (hr : recAll (fun i => !i.writesDit) (.block (Impl.CallWipe.AArch64.saveArg r)) = true) (hr' : r.isFp = false)
    (n : Nat) (name : String) {fs : List String} {c : Prog isa} (h : EntryOk fs c) :
    CodeOk fr fs (Impl.CallWipe.AArch64.callWipe r n name (Impl.Frame.AArch64.framedData fr c) "vg_zeroize"
      Impl.Zeroize.AArch64.zeroizeWide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have z : recAll (fun i => !i.writesDit) Impl.Zeroize.AArch64.zeroizeWide = true := recAll_of_sideAll (by lit_decide)
    have a : recAll (fun i => !i.writesDit) (.block (Impl.CallWipe.AArch64.zeroArgs n)) = true := by
      unfold Impl.CallWipe.AArch64.zeroArgs; split <;> rfl
    have t : recAll (fun i => !i.writesDit) (.block Impl.CallWipe.AArch64.restore) = true := rfl
    show (true && (recAll _ (.block _) && (recAll _ (Impl.Frame.AArch64.framedData fr c) && (recAll _ (.block _) &&
      (recAll _ Impl.Zeroize.AArch64.zeroizeWide && recAll _ (.block _))))) && true) = true
    rw [hr, z, a, t, Proof.Sha3.AArch64.recAll_framedData, h.noDit]; rfl
  · intro m hm
    refine h.names m ?_
    have z : inames Impl.Zeroize.AArch64.zeroizeWide = [] := inames_of_noIcall (by decide)
    simpa only [Impl.CallWipe.AArch64.callWipe, inames, Proof.Sha3.AArch64.inames_framedData, z, List.nil_append,
      List.append_nil] using hm
  · have l := Wipe.framedData_depth fr c
    have z := Wipe.zeroize_depth
    have d := h.depth
    show 16 * (max 0 (max (Impl.Frame.AArch64.framedData fr c).aarch64Depth
      (max 0 (max Impl.Zeroize.AArch64.zeroizeWide.aarch64Depth 0))) + 2) ≤ 192 + Wipe.entryBytes fr + 32
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left z (by decide)), Nat.zero_max, Nat.max_self, Nat.max_zero]
    omega_using [l, d]
  · have b : CallsFramed.P false (Impl.Frame.AArch64.framedData fr c) := by
      cases fr
      · exact CallsFramed.frame (CallsFramed.seq CallsFramed.block h.framed)
      · exact CallsFramed.frame (CallsFramed.seq CallsFramed.block
          (CallsFramed.frame (CallsFramed.seq CallsFramed.block h.framed)))
    exact CallsFramed.frame (CallsFramed.seq CallsFramed.block (CallsFramed.seq (CallsFramed.call b)
      (CallsFramed.seq CallsFramed.block (CallsFramed.seq
        (CallsFramed.call (CallsFramed.P_of_noCalls (by decide))) CallsFramed.block))))
  · rintro rfl
    have b : goOk 0 (.call name (Impl.Frame.AArch64.framedData .go c)) = true := by
      rw [goOk_call, show Impl.Frame.AArch64.framedData .go c = framed (framed c) from rfl,
        goFnOk_two (by rw [h.data]) (by rw [h.data]; decide) (by rw [h.data]; exact h.goOk)]
      rfl
    have z : goOk 0 (.call "vg_zeroize" Impl.Zeroize.AArch64.zeroizeWide) = true := by lit_decide
    have a : (Impl.CallWipe.AArch64.saveArg r).all slotI = true := by
      simp only [Impl.CallWipe.AArch64.saveArg, List.all_cons, slotI, hr']; rfl
    have za : (Impl.CallWipe.AArch64.zeroArgs n).all slotI = true := by
      unfold Impl.CallWipe.AArch64.zeroArgs; split <;> rfl
    refine ⟨rfl, ?_⟩
    simp only [Impl.CallWipe.AArch64.callWipe, goOk, Nat.sub_self, b, z, a, za, dataOf]
    rfl

theorem wiped_ok (fr : Frames) (sha3 : Impl.Sha3.AArch64.PairKernel) {r : Reg}
    (hr : recAll (fun i => !i.writesDit) (.block (Impl.CallWipe.AArch64.saveArg r)) = true) (hr' : r.isFp = false)
    (n : Nat) (fn sfx : String) {p : String} {c : Prog isa} (h : Wipe.BodyOk p c) :
    CodeOk fr (p :: perms sha3) (Impl.MlKem.AArch64.Wipe.wiped fr r n fn sfx p (perms sha3) c) :=
  callWipe_ok fr hr hr' _ _ (entryS_ok sha3 h)

theorem wipedH_ok (fr : Frames) (sha3 : Impl.Sha3.AArch64.PairKernel) (n : Nat) (fn sfx : String) {p : String} {c : Prog isa} (h : Wipe.BodyOk p c) :
    CodeOk fr (p :: perms sha3) (Impl.MlKem.AArch64.Wipe.wipedH fr n fn sfx p (perms sha3) c) := by
  unfold Impl.MlKem.AArch64.Wipe.wipedH
  split
  · split
    · exact callWipe_ok fr rfl rfl _ _ (hArgs_ok (entryS_ok sha3 h.tail))
    · exact wiped_ok fr sha3 rfl rfl _ _ _ h
  · exact wiped_ok fr sha3 rfl rfl _ _ _ h

/-- A function as emitted (`Fn.emitted`), from its contract without its cleanup and its own frame. -/
theorem emitted_ok (fr : Frames) {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {f : String} {fs : List String} {c : Prog isa}
    (hv : Verified target c (sig.contract ((abi.withConsts constants).withFns (f :: fs)) pre post wa (bodyStack fr) leak))
    (hl : LocalContract ((abi.withConsts constants).withFns (f :: fs)) sig
      fun W => sig.contract ((abi.withConsts constants).withFns (f :: fs)) pre post wa W leak)
    (hok : ScrubAllOk (sig.contract (abi.withConsts constants) pre post wa (bodyStack fr) leak) (bodyStack fr) 32)
    (hc : CodeOk fr (f :: fs) c) (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hsat : ∃ s, (sig.contract (abi.withConsts constants) pre post wa 336 leak).pre s) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.emitted fr c)
      (sig.contract ((abi.withConsts constants).withFns (f :: fs)) pre post wa (stack fr) leak) 32 := by
  have hok := fnsOk (n := f) (L := fs) hok
  have hA : FrameAbi ((abi.withConsts constants).withFns (f :: fs)) := (FrameAbi.abi.withConsts _).withFns _
  cases fr
  · have hW : 0 < bodyStack .rust ∧ bodyStack .rust < 4096 ∧ bodyStack .rust % 16 = 0 := by decide
    have h : VerifiedScrubbed target (Impl.Scrub.AArch64.scrubOfC (bodyStack .rust) 32 c)
        (sig.contract ((abi.withConsts constants).withFns (f :: fs)) pre post wa (bodyStack .rust) leak) 32 :=
      ⟨Verified.scrubAllC (Impl.Scrub.AArch64.Clear.of_wf _) hv hW (by decide) hok,
        noResidue_scrubAllC (Impl.Scrub.AArch64.Clear.of_wf _) (Impl.Scrub.AArch64.Clear.of_keeps _) hv hW hok.room hc.depth hc.noDit
          (fun s₁ s₂ hp m hm => (Proof.Sha3.AArch64.pub_fnsA hp).2 m (hc.names m hm)) (by decide),
        (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAllC hc.noDit hok.room hc.depth⟩
    exact framed_keptS hA h (fun s₁ s₂ hp m hm => hp.2 m (hc.names m (by rwa [Impl.Scrub.AArch64.scrubOfC, inames_scrubAllC] at hm))) hk
      (hA.kept_of_scrub hk (by decide) hok.scrubOk) ((RecAbi.abi.withConsts _).stackMono (by decide) hsat)
  · obtain ⟨hd, hg⟩ := hc.frames rfl
    exact goVerified hA (fun hl hN hs => ((RecAbi.abi.withConsts _).withFns _).ghostOk hl hN hs) hl hv.lr
      (Impl.Scrub.AArch64.Clear.of_wf _) (Impl.Scrub.AArch64.Clear.of_keeps _) (by decide) hok hc.noDit hc.depth
      (fun s₁ s₂ hp m hm => hp.2 m (hc.names m hm)) hk (by rw [goable, hd, hg]; rfl)
      (by have := hc.depth; rw [hd]; exact Nat.add_le_add_right this 48) (by decide) hsat

/-- A function as emitted calls others only in frames that hold a frame record. -/
theorem emitted_framed {fr : Frames} {fs : List String} {c : Prog isa} (h : CodeOk fr fs c) :
    CallsFramed (Impl.MlKem.AArch64.Fn.emitted fr c) := by
  constructor
  cases fr
  · refine CallsFramed.frame (CallsFramed.seq CallsFramed.block ?_)
    exact CallsFramed.seq (CallsFramed.seq (CallsFramed.seq h.framed (CallsFramed.seq CallsFramed.block
      (CallsFramed.ifs (CallsFramed.seq (CallsFramed.call rfl) CallsFramed.block)
        (CallsFramed.seq (CallsFramed.call rfl) CallsFramed.block)))) CallsFramed.block) (CallsFramed.P_of_noCalls rfl)
  · have hd := (h.frames rfl).1
    show CallsFramed.P false (Impl.Frame.AArch64.goEntry 32 _ c)
    rw [Impl.Frame.AArch64.goEntry, ite_eq_right (by rw [hd]; decide)]
    exact CallsFramed.goData (CallsFramed.toGo (CallsFramed.seq (CallsFramed.seq h.framed CallsFramed.block) CallsFramed.block))

section Framed
variable (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) (fr : Frames)

instance keyGenM_framed : CallsFramed (Impl.MlKem.AArch64.Fn.keyGenM sfx sha3 v.callee fr) :=
  emitted_framed (wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.keyGenM768_ok (sha3 := sha3) v))

instance encaps_framed : CallsFramed (Impl.MlKem.AArch64.Fn.encaps sfx sha3 v.callee fr) :=
  emitted_framed (wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.encapsG768_ok (sha3 := sha3) v))

instance encapsH_framed : CallsFramed (Impl.MlKem.AArch64.Fn.encapsH sfx sha3 v.callee fr) :=
  emitted_framed (wipedH_ok fr sha3 _ _ _ (Wipe.encapsHG768_ok (sha3 := sha3) v))

instance decapsM_framed : CallsFramed (Impl.MlKem.AArch64.Fn.decapsM sfx sha3 v.callee fr) :=
  emitted_framed (wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.decapsM768_ok (sha3 := sha3) v))

instance keyGenM1024_framed : CallsFramed (Impl.MlKem.AArch64.Fn.keyGenM1024 sfx sha3 v.callee fr) :=
  emitted_framed (wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.keyGenM1024_ok (sha3 := sha3) v))

instance encaps1024_framed : CallsFramed (Impl.MlKem.AArch64.Fn.encaps1024 sfx sha3 v.callee fr) :=
  emitted_framed (wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.encapsG1024_ok (sha3 := sha3) v))

instance encapsH1024_framed : CallsFramed (Impl.MlKem.AArch64.Fn.encapsH1024 sfx sha3 v.callee fr) :=
  emitted_framed (wipedH_ok fr sha3 _ _ _ (Wipe.encapsHG1024_ok (sha3 := sha3) v))

instance decapsM1024_framed : CallsFramed (Impl.MlKem.AArch64.Fn.decapsM1024 sfx sha3 v.callee fr) :=
  emitted_framed (wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.decapsM1024_ok (sha3 := sha3) v))

end Framed

/-! The contracts read the memory only within the functions' buffers. -/

private theorem encaps_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem.encapsSig fun W =>
      Scrubbed.encapsContract ((abi.withConsts constants).withFns fs) W 15360 := by
  entry_local [Spec.MlKem.encapsSig, Scrubbed.encapsPost]

private theorem encapsH_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem.encapsHSig fun W =>
      Scrubbed.encapsHContract ((abi.withConsts constants).withFns fs) W 15360 := by
  entry_local [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Scrubbed.encapsHPost]

private theorem encaps1024_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem1024.encapsSig fun W =>
      Scrubbed.encaps1024Contract ((abi.withConsts constants).withFns fs) W 20736 := by
  entry_local [Spec.MlKem1024.encapsSig, Scrubbed.encaps1024Post]

private theorem encapsH1024_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem1024.encapsHSig fun W =>
      Scrubbed.encapsH1024Contract ((abi.withConsts constants).withFns fs) W 20736 := by
  entry_local [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Scrubbed.encapsH1024Post]

private theorem keyGenMatrix_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem.keyGenMatrixSig fun W =>
      Scrubbed.keyGenMatrixWriteContract ((abi.withConsts constants).withFns fs) W 15360 (Proof.MlKem.matKeptF 3) := by
  entry_local [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Scrubbed.keyGenMatrixWritePost]

private theorem keyGenMatrix1024_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem1024.keyGenMatrixSig fun W =>
      Scrubbed.keyGenMatrix1024WriteContract ((abi.withConsts constants).withFns fs) W 20736 (Proof.MlKem.matKeptF 4) := by
  entry_local [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Scrubbed.keyGenMatrix1024WritePost]

private theorem decapsMatrix_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem.decapsMatrixSig fun W =>
      Scrubbed.decapsMatrixContract ((abi.withConsts constants).withFns fs) W 15360 := by
  entry_local [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Scrubbed.decapsPost]

private theorem decapsMatrix1024_local (fs : List String) :
    LocalContract ((abi.withConsts constants).withFns fs) Spec.MlKem1024.decapsMatrixSig fun W =>
      Scrubbed.decapsMatrix1024Contract ((abi.withConsts constants).withFns fs) W 20736 := by
  entry_local [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Scrubbed.decaps1024Post]

private theorem encaps_of (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps sfx sha3 v.callee fr)
      (Scrubbed.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (stack fr) 15360) 32 :=
  have hc := wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.encapsG768_ok (sha3 := sha3) v)
  emitted_ok fr
    (Short.encaps_widen hc.depth (by cases fr <;> decide) (Wipe.encapsG768_scrubbed v fr sfx)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) Wipe.encaps768_sat336))
    (encaps_local _) (encapsOk_tables _ (by cases fr <;> decide)) hc (by decide) Wipe.encaps768_sat336

/-- `encaps_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsContract`). -/
theorem encaps_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Scrubbed.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 15360) 32 :=
  encaps_of x2.sha3 v _ fr

/-- `vg_mlkem768_encaps` over `x2` and `v`, as emitted. -/
theorem encaps_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.encaps_spec (encaps_wiped x2 v fr) id

/-- What it leaves in `scratch` is public. -/
theorem encaps_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem.encapsOut.Of abi (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.encaps_public (encaps_wiped x2 v fr)

private theorem encapsH_of (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH sfx sha3 v.callee fr)
      (Scrubbed.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (stack fr) 15360) 32 :=
  have hc := wipedH_ok fr sha3 _ _ _ (Wipe.encapsHG768_ok (sha3 := sha3) v)
  emitted_ok fr
    (Short.encapsH_widen hc.depth (by cases fr <;> decide) (Wipe.encapsHG768_scrubbed v fr sfx)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) Wipe.encapsH768_sat336))
    (encapsH_local _) (encapsHOk_tables _ (by cases fr <;> decide)) hc (by decide) Wipe.encapsH768_sat336

/-- `encapsH_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsHContract`). -/
theorem encapsH_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Scrubbed.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 15360) 32 :=
  encapsH_of x2.sha3 v _ fr

/-- `vg_mlkem768_encaps_h` over `x2` and `v`, as emitted. -/
theorem encapsH_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.encapsH_spec (encapsH_wiped x2 v fr) id

/-- What it leaves in `scratch` is public. -/
theorem encapsH_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem.encapsHOut.Of abi (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.encapsH_public (encapsH_wiped x2 v fr)

private theorem encaps1024_of (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps1024 sfx sha3 v.callee fr)
      (Scrubbed.encaps1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (stack fr) 20736) 32 :=
  have hc := wiped_ok fr sha3 rfl rfl _ _ _ (Wipe.encapsG1024_ok (sha3 := sha3) v)
  emitted_ok fr
    (Short.encaps1024_widen hc.depth (by cases fr <;> decide) (Wipe.encapsG1024_scrubbed v fr sfx)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) Wipe.encaps1024_sat336))
    (encaps1024_local _) (encaps1024Ok_tables _ (by cases fr <;> decide)) hc (by decide) Wipe.encaps1024_sat336

/-- `encaps1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encaps1024Contract`). -/
theorem encaps1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Scrubbed.encaps1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 20736) 32 :=
  encaps1024_of x2.sha3 v _ fr

/-- `vg_mlkem1024_encaps` over `x2` and `v`, as emitted. -/
theorem encaps1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem1024.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.encaps1024_spec (encaps1024_wiped x2 v fr) id

/-- What it leaves in `scratch` is public. -/
theorem encaps1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem1024.encapsOut.Of abi (Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem1024.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.encaps1024_public (encaps1024_wiped x2 v fr)

private theorem encapsH1024_of (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH1024 sfx sha3 v.callee fr)
      (Scrubbed.encapsH1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (stack fr) 20736) 32 :=
  have hc := wipedH_ok fr sha3 _ _ _ (Wipe.encapsHG1024_ok (sha3 := sha3) v)
  emitted_ok fr
    (Short.encapsH1024_widen hc.depth (by cases fr <;> decide) (Wipe.encapsHG1024_scrubbed v fr sfx)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) Wipe.encapsH1024_sat336))
    (encapsH1024_local _) (encapsH1024Ok_tables _ (by cases fr <;> decide)) hc (by decide) Wipe.encapsH1024_sat336

/-- `encapsH1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsH1024Contract`). -/
theorem encapsH1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Scrubbed.encapsH1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 20736) 32 :=
  encapsH1024_of x2.sha3 v _ fr

/-- `vg_mlkem1024_encaps_h` over `x2` and `v`, as emitted. -/
theorem encapsH1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem1024.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.encapsH1024_spec (encapsH1024_wiped x2 v fr) id

/-- What it leaves in `scratch` is public. -/
theorem encapsH1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem1024.encapsHOut.Of abi (Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee fr)
      (Spec.MlKem1024.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.encapsH1024_public (encapsH1024_wiped x2 v fr)

/-! ## Keeping the matrix

Each parameter set's `keygen_matrix` keeps `Â` after the key (`Kem16P.keyGenM`),
and its `decaps_matrix` reads it from there where the flag after it is set
(`Kem16P.decapsM`). -/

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
    Proof.MlKem.AArch64.KeyGen.keyGenM768Base.pre (Optimized.addTables (keyGenMatrixSat 1184 7016 15360)) := by
  unfold Proof.MlKem.AArch64.KeyGen.keyGenM768Base Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Short.keyGenMatrixWriteBodyContract abi 128 (Proof.MlKem.matKeptF 3)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1184 7016 15360)))
    rw [Optimized.strip_addTables]
    sig_pre [Short.keyGenMatrixWriteBodyContract, Short.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (keyGenMatrixSat 1184 7016 15360))
    wipe_consts (keyGenMatrixSat 1184 7016 15360).wr held Optimized.tableMem_held at 128

theorem keyGenM768_sat128 : ∃ s, (Short.keyGenMatrixWriteBodyContract abi 128 (Proof.MlKem.matKeptF 3)).pre s := by
  refine ⟨keyGenMatrixSat 1184 7016 15360, ?_⟩
  sig_pre [Short.keyGenMatrixWriteBodyContract, Short.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
  and_intros
  all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem keyGenM768_sat336 :
    ∃ s, (Scrubbed.keyGenMatrixWriteContract (abi.withConsts Optimized.constants) 336 26624 (Proof.MlKem.matKeptF 3)).pre s := by
  refine ⟨Optimized.addTables (keyGenMatrixSat 1184 7016 26624), ?_⟩
  unfold Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrixWriteContract abi 336 26624 (Proof.MlKem.matKeptF 3)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1184 7016 26624)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrixWriteContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 336 (Optimized.addTables (keyGenMatrixSat 1184 7016 26624))
    wipe_consts (keyGenMatrixSat 1184 7016 26624).wr held Optimized.tableMem_held at 336

/-- `vg_mlkem768_keygen_matrix` before its cleanup: `Kem16P.keyGenM`, which
keeps `Â` after the key (`KeyGen.keyGenM768_verified`), then a wipe of `scratch`. -/
private theorem keyGenMatrixW (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames) (sfx : String)
    (hs : ∃ s, (Short.keyGenMatrixWriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr) (Proof.MlKem.matKeptF 3)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.keyGenM fr sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGenM sha3 (fixedHash v.callee) v.callee lay768))
      (Short.keyGenMatrixWriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr) (Proof.MlKem.matKeptF 3)) := by
  exact Proof.MlKem.AArch64.Wipe.keyGenMatrix_wipe (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts fr (Proof.MlKem.AArch64.Wipe.frame_eq sha3)) sfx
    (Proof.MlKem.AArch64.KeyGen.keyGenM768_verified (sha3 := sha3) keyGenM768_sat128 v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (keyGenMatrixSat 1184 7016 15360))
        (show Proof.MlKem.AArch64.KeyGen.keyGenM768Base.pre ((Optimized.addTables (keyGenMatrixSat 1184 7016 15360)).setV .v8 _) from keyGenM768_baseSat)))
    (Wipe.keyGenM768_ok (sha3 := sha3) v)
    hs

/-- A state for `keyGenM`'s body for ML-KEM-1024, with the tables. -/
private theorem keyGenM1024_baseSat :
    Proof.MlKem.AArch64.KeyGen.keyGenM1024Base.pre (Optimized.addTables (keyGenMatrixSat 1568 11368 20736)) := by
  unfold Proof.MlKem.AArch64.KeyGen.keyGenM1024Base Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Short.keyGenMatrix1024WriteBodyContract abi 128 (Proof.MlKem.matKeptF 4)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1568 11368 20736)))
    rw [Optimized.strip_addTables]
    sig_pre [Short.keyGenMatrix1024WriteBodyContract, Short.keyGenMatrix1024Sig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (keyGenMatrixSat 1568 11368 20736))
    wipe_consts (keyGenMatrixSat 1568 11368 20736).wr held Optimized.tableMem_held at 128

theorem keyGenM1024_sat128 : ∃ s, (Short.keyGenMatrix1024WriteBodyContract abi 128 (Proof.MlKem.matKeptF 4)).pre s := by
  refine ⟨keyGenMatrixSat 1568 11368 20736, ?_⟩
  sig_pre [Short.keyGenMatrix1024WriteBodyContract, Short.keyGenMatrix1024Sig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
  and_intros
  all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem keyGenM1024_sat336 :
    ∃ s, (Scrubbed.keyGenMatrix1024WriteContract (abi.withConsts Optimized.constants) 336 36352 (Proof.MlKem.matKeptF 4)).pre s := by
  refine ⟨Optimized.addTables (keyGenMatrixSat 1568 11368 36352), ?_⟩
  unfold Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.keyGenMatrix1024WriteContract abi 336 36352 (Proof.MlKem.matKeptF 4)).pre
      (stripConsts Optimized.constants (Optimized.addTables (keyGenMatrixSat 1568 11368 36352)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.keyGenMatrix1024WriteContract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact flagZero_tables _ _ _ rfl (by decide) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 336 (Optimized.addTables (keyGenMatrixSat 1568 11368 36352))
    wipe_consts (keyGenMatrixSat 1568 11368 36352).wr held Optimized.tableMem_held at 336

/-- `vg_mlkem1024_keygen_matrix` before its cleanup: `Kem16P.keyGenM`, which
keeps `Â` after the key (`KeyGen.keyGenM1024_verified`), then a wipe of `scratch`. -/
private theorem keyGenMatrix1024W (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames) (sfx : String)
    (hs : ∃ s, (Short.keyGenMatrix1024WriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr) (Proof.MlKem.matKeptF 4)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.keyGenM1024 fr sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.keyGenM sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024))
      (Short.keyGenMatrix1024WriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr) (Proof.MlKem.matKeptF 4)) := by
  exact Proof.MlKem.AArch64.Wipe.keyGenMatrix1024_wipe (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts fr (Proof.MlKem.AArch64.Wipe.frame_eq sha3)) sfx
    (Proof.MlKem.AArch64.KeyGen.keyGenM1024_verified (sha3 := sha3) keyGenM1024_sat128 v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (keyGenMatrixSat 1568 11368 20736))
        (show Proof.MlKem.AArch64.KeyGen.keyGenM1024Base.pre ((Optimized.addTables (keyGenMatrixSat 1568 11368 20736)).setV .v8 _) from keyGenM1024_baseSat)))
    (Wipe.keyGenM1024_ok (sha3 := sha3) v)
    hs

private theorem decapsM768_baseSat :
    (Short.decapsMatrixBodyContract (abi.withConsts Optimized.constants) 128).pre
      (Optimized.addTables (decapsMatrixSat 7016 1088 15360)) := by
  unfold Short.decapsMatrixBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Short.decapsMatrixBodyContract abi 128).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 7016 1088 15360)))
    rw [Optimized.strip_addTables]
    sig_pre [Short.decapsMatrixBodyContract, Short.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (decapsMatrixSat 7016 1088 15360))
    wipe_consts (decapsMatrixSat 7016 1088 15360).wr held Optimized.tableMem_held at 128

theorem decapsM768_sat336 :
    ∃ s, (Scrubbed.decapsMatrixBodyContract (abi.withConsts Optimized.constants) 336).pre s := by
  refine ⟨Optimized.addTables (decapsMatrixSat 7016 1088 26624), ?_⟩
  unfold Scrubbed.decapsMatrixBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrixBodyContract abi 336).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 7016 1088 26624)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 336 (Optimized.addTables (decapsMatrixSat 7016 1088 26624))
    wipe_consts (decapsMatrixSat 7016 1088 26624).wr held Optimized.tableMem_held at 336

/-- `vg_mlkem768_decaps_matrix` before its cleanup: `Kem16P.decapsM`, which
reads `Â` from after the key where the flag is set (`Kem16P.decapsM768_verified`),
then a wipe of `scratch`. -/
private theorem decapsMatrixW (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames) (sfx : String)
    (hs : ∃ s, (Short.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.decapsM fr sfx v.callee.name (perms sha3)
        (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (prfW v.callee) v.callee lay768))
      (Short.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr)) := by
  exact Proof.MlKem.AArch64.Wipe.decapsMatrix_wipe
    (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts fr (Proof.MlKem.AArch64.Wipe.frame_eq sha3)) sfx
    (Proof.MlKem.AArch64.Kem16P.decapsM768_verified (sha3 := sha3) v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (decapsMatrixSat 7016 1088 15360))
        (show (Short.decapsMatrixBodyContract (abi.withConsts Optimized.constants) 128).pre
          ((Optimized.addTables (decapsMatrixSat 7016 1088 15360)).setV .v8 _) from decapsM768_baseSat)))
    (Wipe.decapsM768_ok (sha3 := sha3) v)
    hs

/-- A state for `decapsM`'s body for ML-KEM-1024, with the tables. -/
private theorem decapsM1024_baseSat :
    (Short.decapsMatrix1024BodyContract (abi.withConsts Optimized.constants) 128).pre
      (Optimized.addTables (decapsMatrixSat 11368 1568 20736)) := by
  unfold Short.decapsMatrix1024BodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Short.decapsMatrix1024BodyContract abi 128).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 11368 1568 20736)))
    rw [Optimized.strip_addTables]
    sig_pre [Short.decapsMatrix1024BodyContract, Short.decapsMatrix1024Sig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 128 (Optimized.addTables (decapsMatrixSat 11368 1568 20736))
    wipe_consts (decapsMatrixSat 11368 1568 20736).wr held Optimized.tableMem_held at 128

theorem decapsM1024_sat336 :
    ∃ s, (Scrubbed.decapsMatrix1024BodyContract (abi.withConsts Optimized.constants) 336).pre s := by
  refine ⟨Optimized.addTables (decapsMatrixSat 11368 1568 36352), ?_⟩
  unfold Scrubbed.decapsMatrix1024BodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Scrubbed.decapsMatrix1024BodyContract abi 336).pre
      (stripConsts Optimized.constants (Optimized.addTables (decapsMatrixSat 11368 1568 36352)))
    rw [Optimized.strip_addTables]
    sig_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, abi, argRegs]
    and_intros
    all_goals first | exact .inl (flagZero_tables _ _ _ rfl (by decide)) | rfl | decide | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 336 (Optimized.addTables (decapsMatrixSat 11368 1568 36352))
    wipe_consts (decapsMatrixSat 11368 1568 36352).wr held Optimized.tableMem_held at 336

/-- `vg_mlkem1024_decaps_matrix` before its cleanup: `Kem16P.decapsM`, which
reads `Â` from after the key where the flag is set (`Kem16P.decapsM1024_verified`),
then a wipe of `scratch`. -/
private theorem decapsMatrix1024W (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames) (sfx : String)
    (hs : ∃ s, (Short.decapsMatrix1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.decapsM1024 fr sfx v.callee.name (perms sha3)
        (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (prfW v.callee) v.callee Impl.MlKem1024.AArch64.lay1024))
      (Short.decapsMatrix1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) (bodyStack fr)) := by
  exact Proof.MlKem.AArch64.Wipe.decapsMatrix1024_wipe
    (Proof.MlKem.AArch64.Wipe.callWipeSOk_consts fr (Proof.MlKem.AArch64.Wipe.frame_eq sha3)) sfx
    (Proof.MlKem.AArch64.Kem16P.decapsM1024_verified (sha3 := sha3) v
      (Proof.Sha3.AArch64.Contract.d8_sat (s := Optimized.addTables (decapsMatrixSat 11368 1568 20736))
        (show (Short.decapsMatrix1024BodyContract (abi.withConsts Optimized.constants) 128).pre
          ((Optimized.addTables (decapsMatrixSat 11368 1568 20736)).setV .v8 _) from decapsM1024_baseSat)))
    (Wipe.decapsM1024_ok (sha3 := sha3) v)
    hs

/-- `keyGenMatrix_scrubbed`, with the bytes of `scratch` it zeroes and those
it leaves after the key. -/
theorem keyGenMatrix_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Scrubbed.keyGenMatrixWriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 15360
        (Proof.MlKem.matKeptF 3)) 32 :=
  have hc := wiped_ok fr x2.sha3 rfl rfl _ _ _ (Wipe.keyGenM768_ok (sha3 := x2.sha3) v)
  emitted_ok fr
    (Short.keyGenMatrixWrite_widen hc.depth (by cases fr <;> decide) (keyGenMatrixW x2.sha3 v fr _)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) keyGenM768_sat336))
    (keyGenMatrix_local _) (keyGenMatrixWriteOk _ _ _ _ (by cases fr <;> decide)) hc (by decide) keyGenM768_sat336

/-- `vg_mlkem768_keygen_matrix` over `x2` and `v`, as emitted. -/
theorem keyGenMatrix_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.keyGenMatrixWrite_spec (keyGenMatrix_wiped x2 v fr) id

/-- What it leaves in its outputs' working space is public. -/
theorem keyGenMatrix_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem.keyGenMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.keyGenMatrixWrite_public (keyGenMatrix_wiped x2 v fr)

/-- `decapsMatrix_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Scrubbed.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 15360) 32 :=
  have hc := wiped_ok fr x2.sha3 rfl rfl _ _ _ (Wipe.decapsM768_ok (sha3 := x2.sha3) v)
  emitted_ok fr
    (Short.decapsMatrix_widen hc.depth (by cases fr <;> decide) (decapsMatrixW x2.sha3 v fr _)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) decapsM768_sat336))
    (decapsMatrix_local _) (decapsMatrixOk _ _ _ (by cases fr <;> decide)) hc (by decide) decapsM768_sat336

/-- `vg_mlkem768_decaps_matrix` over `x2` and `v`, as emitted. -/
theorem decapsMatrix_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.decapsMatrix_spec (decapsMatrix_wiped x2 v fr) id

/-- What it leaves in its outputs' working space is public. -/
theorem decapsMatrix_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem.decapsMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.decapsMatrix_public (decapsMatrix_wiped x2 v fr)

/-- `keyGenMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem keyGenMatrix1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Scrubbed.keyGenMatrix1024WriteContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 20736
        (Proof.MlKem.matKeptF 4)) 32 :=
  have hc := wiped_ok fr x2.sha3 rfl rfl _ _ _ (Wipe.keyGenM1024_ok (sha3 := x2.sha3) v)
  emitted_ok fr
    (Short.keyGenMatrix1024Write_widen hc.depth (by cases fr <;> decide) (keyGenMatrix1024W x2.sha3 v fr _)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) keyGenM1024_sat336))
    (keyGenMatrix1024_local _) (keyGenMatrix1024WriteOk _ _ _ _ (by cases fr <;> decide)) hc (by decide) keyGenM1024_sat336

/-- `vg_mlkem1024_keygen_matrix` over `x2` and `v`, as emitted. -/
theorem keyGenMatrix1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem1024.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.keyGenMatrix1024Write_spec (keyGenMatrix1024_wiped x2 v fr) id

/-- What it leaves in its outputs' working space is public. -/
theorem keyGenMatrix1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem1024.keyGenMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem1024.keyGenMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.keyGenMatrix1024Write_public (keyGenMatrix1024_wiped x2 v fr)

/-- `decapsMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix1024_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Scrubbed.decapsMatrix1024Contract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr) 20736) 32 :=
  have hc := wiped_ok fr x2.sha3 rfl rfl _ _ _ (Wipe.decapsM1024_ok (sha3 := x2.sha3) v)
  emitted_ok fr
    (Short.decapsMatrix1024_widen hc.depth (by cases fr <;> decide) (decapsMatrix1024W x2.sha3 v fr _)
      ((RecAbi.abi.withConsts _).stackMono (Wipe.stack_le fr) decapsM1024_sat336))
    (decapsMatrix1024_local _) (decapsMatrix1024Ok _ _ _ (by cases fr <;> decide)) hc (by decide) decapsM1024_sat336

/-- `vg_mlkem1024_decaps_matrix` over `x2` and `v`, as emitted. -/
theorem decapsMatrix1024_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem1024.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) 32 :=
  Scrubbed.decapsMatrix1024_spec (decapsMatrix1024_wiped x2 v fr) id

/-- What it leaves in its outputs' working space is public. -/
theorem decapsMatrix1024_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    Spec.MlKem1024.decapsMatrixOut.Of abi (Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee fr)
      (Spec.MlKem1024.decapsMatrixContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) (stack fr)) :=
  Scrubbed.decapsMatrix1024_public (decapsMatrix1024_wiped x2 v fr)

end Fns

end VG.Proof.MlKem.AArch64.Scrub
