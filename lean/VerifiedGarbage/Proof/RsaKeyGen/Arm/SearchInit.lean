module

public import VerifiedGarbage.Impl.RsaKeyGen.Arm.SearchInit
public import VerifiedGarbage.Proof.RsaKeyGen.SearchContract
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Slots
public import VerifiedGarbage.Proof.RsaKeyGen.InitWords
public import VerifiedGarbage.Proof.X25519.Arm.Instr
public import VerifiedGarbage.Proof.Bignum.Arm.Workspace
public import VerifiedGarbage.Proof.Framework.Arm.Contract
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Ffdh.Arm.Block
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.CountedLoop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Impl.RsaKeyGen.Arm.SearchInit
meta import VerifiedGarbage.Proof.RsaKeyGen.Arm.Slots
meta import VerifiedGarbage.Proof.X25519.Arm.Instr
meta import VerifiedGarbage.Proof.Bignum.Arm.Workspace
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.TCB.Arm.Target
meta import VerifiedGarbage.Proof.Ffdh.Arm.Block
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.CountedLoop
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.WriteBytes

/-! # `vg_rsa_prime_search_init` on ARMv7

Its checks, the words of `primeInit` as halves (`Slots`), and `e`'s
comparison with 3. Its timing depends only on the public arguments, which
its branches and its loop's count are: a taint check.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.SearchInit

open VG VG.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest)
open VG.Proof.Bignum.Arm (Workspace)
open VG.Proof.Ffdh.Arm (withRest_all)
open VG.Proof.RsaKeyGen.SearchInit (initValid primeInit_eq bytesAt_succ)
open VG.Impl.RsaKeyGen.Arm.SearchInit

/-! ## The words -/

/-- Zeros at the eight halves. -/
def zeros : List (Nat × BitVec 32) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)]

/-- The words but the first, for a width `L`. -/
def rest (L : Nat) : List (Nat × BitVec 32) :=
  [(1, 0), (3, 0), (5, 0), (7, 0), (2, BitVec.ofNat 32 L), (4, BitVec.ofNat 32 (32769 * L)),
    (6, BitVec.ofNat 32 (32 * L))]

structure Space (B : BitVec 32) (s : State) : Prop where
  space : Workspace s B 32
  ptr : s.gpr .r0 = B

theorem Space.addr {B : BitVec 32} {s : State} (h : Space B s) {d : Nat} (hd : d < 32) :
    State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr B) d := by
  rw [h.ptr]; exact VG.Arm.addr_add (by have := h.space.nowrap; omega_using [hd, this])

theorem Space.congr {B : BitVec 32} {s t : State} (h : Space B s) (hw : t.wr = s.wr)
    (h0 : t.gpr .r0 = s.gpr .r0) : Space B t :=
  ⟨h.space.congr hw, h0.trans h.ptr⟩

theorem clear_ok {B : BitVec 32} {s : State} (h : Space B s) :
    WP isa (.block clear) s fun t => t.gpr .r0 = 0 ∧ t.mem = writeSlots s.mem (State.addr B) zeros := by
  unfold clear zeros writeSlots
  ffrun [h.addr (d := 0) (by decide), h.addr (d := 4) (by decide), h.addr (d := 8) (by decide),
    h.addr (d := 12) (by decide), h.addr (d := 16) (by decide), h.addr (d := 20) (by decide),
    h.addr (d := 24) (by decide), h.addr (d := 28) (by decide),
    h.space.write (off := 0) (by decide), h.space.write (off := 4) (by decide),
    h.space.write (off := 8) (by decide), h.space.write (off := 12) (by decide),
    h.space.write (off := 16) (by decide), h.space.write (off := 20) (by decide),
    h.space.write (off := 24) (by decide), h.space.write (off := 28) (by decide)]
  rfl

theorem shl32 (L k : Nat) (h : L * 2 ^ k < 2 ^ 32) :
    BitVec.ofNat 32 L <<< k = BitVec.ofNat 32 (L * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hL : L < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-! ## The first word -/

theorem first_value (L : Nat) (hL : L ≤ 512) (c : Bool) :
    BitVec.ofNat 32 L <<< 6 - BitVec.ofNat 32 c.toNat *
      (BitVec.ofNat 32 L <<< 3 + BitVec.ofNat 32 L <<< 4) =
      BitVec.ofNat 32 (if c then 40 * L else 64 * L) := by
  rw [shl32 L 6 (by omega_using [hL]), shl32 L 3 (by omega_using [hL]), shl32 L 4 (by omega_using [hL]), ← BitVec.ofNat_add,
    ← BitVec.ofNat_mul]
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    rw [Bool.toNat_false, Nat.zero_mul, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [])]
    congr 1; omega_using []
  · simp only [ite_true]
    rw [Bool.toNat_true, Nat.one_mul, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega_using [hL]) (by omega_using [])]
    congr 1
    omega_using []

/-! ## The contract -/

def initPre (s : State) : Prop :=
  s.rd = [⟨State.addr (s.gpr .r2), (s.gpr .r3).toNat⟩] ∧ s.wr = [⟨State.addr (s.gpr .r0), 32⟩] ∧
    (s.gpr .r0).toNat + 32 ≤ 2 ^ 32 ∧ (s.gpr .r2).toNat + (s.gpr .r3).toNat ≤ 2 ^ 32 ∧
    (⟨State.addr (s.gpr .r0), 32⟩ : Region).Disjoint ⟨State.addr (s.gpr .r2), (s.gpr .r3).toNat⟩

def initPost (s t : State) : Prop :=
  match Spec.RsaKeyGen.primeInit (s.gpr .r1).toNat
      (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat) with
  | none => ((t.gpr .r1 ++ t.gpr .r0).setWidth 32).toNat = 0 ∧
      Spec.Rsa.wordsAt t.mem (State.addr (s.gpr .r0)) 4 = List.replicate 4 0
  | some values => ((t.gpr .r1 ++ t.gpr .r0).setWidth 32).toNat = 1 ∧
      ∃ first, Spec.Rsa.wordsAt t.mem (State.addr (s.gpr .r0)) 4 =
        (values ++ [first]).map (BitVec.ofNat 64) ∧
        Spec.Entropy.RequestValid (Spec.RsaKeyGen.primeEntropy (s.gpr .r1).toNat) 0 first

def initPub (s t : State) : Prop :=
  s.sp = t.sp ∧ s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1 ∧ s.gpr .r2 = t.gpr .r2 ∧
    s.gpr .r3 = t.gpr .r3

def initContract : Contract isa where
  pre := initPre
  post := initPost
  pub := initPub

theorem zeros_words (m : Mem) (B : Addr) :
    Spec.Rsa.wordsAt (writeSlots m B zeros) B 4 = List.replicate 4 0 := by
  have hs := slot_writeSlots m B (N := 8) (by decide) zeros (by
    simp only [zeros, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> decide)
  exact wordsAt_slots _ _ (a := 0) (b := 0) (c := 0) (d := 0) (by decide) (by decide) (by decide) (by decide)
    (hs 0 (by decide)) (hs 1 (by decide)) (hs 2 (by decide)) (hs 3 (by decide)) (hs 4 (by decide))
    (hs 5 (by decide)) (hs 6 (by decide)) (hs 7 (by decide))

end VG.Proof.RsaKeyGen.Arm.SearchInit
