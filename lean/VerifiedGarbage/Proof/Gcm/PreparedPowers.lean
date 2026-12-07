module

public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Spec.Gcm.Prepared

/-!
# AES-GCM with 48 or 16 prepared powers: the contracts the proofs target

Not trusted: the contracts of the `*_prepared` functions on a 1024-byte key
context that holds the 48 prepared powers (`PreparedPowersRepr`), or the first
16 (`PreparedPowers16Repr`), which the implementations that read them are
proven against; `Proof/AesGcm/Flag.lean` lifts them to the contracts of
`Spec/Gcm/Prepared.lean`, on a prepared key context whose count says which
powers are present.
-/

@[expose] public section

namespace VG.Proof.Gcm

open VG.Spec VG.Spec.Gcm

/-! ## x86-64's layout (`Layout.wide`)

The prepared key context's definitions on x86-64's layout, as they read with
its numbers, which the proofs about x86-64's code rewrite with rather than
unfold the layout. -/

theorem wide_words : Layout.wide.words = 129 := rfl
theorem wide_countAt : Layout.wide.countAt = 1024 := rfl

theorem wide_fixed : Layout.wide.fixed = none := rfl

/-- x86-64's layout fixes no count. -/
theorem wide_unfixed {m : Mem} {p : Addr} : ∀ n, Layout.wide.fixed = some n → powerCount m p = n :=
  fun _ h => by cases h

theorem powerCount_wide (m : Mem) (p : Addr) :
    powerCount m p = (m.readW (p + 1024) 64).toNat := rfl

theorem wipePreparedLen_wide (m : Mem) (p : Addr) :
    wipePreparedLen m p = if 48 ≤ powerCount m p then 1024 else if 16 ≤ powerCount m p then 512
      else if 8 ≤ powerCount m p then 384 else 256 := by
  simp only [wipePreparedLen, wide_countAt]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-! ## The first 16 powers -/

/-- A 1024-byte context, whose first 256 bytes are a key context. -/
def prepare16Sig : Sig where
  params := [("ctx", .array true .u64 128)]

/-- The existing round-count and length requirements, plus 16 prepared powers. -/
def openPrepared16Pre (pb : Nat) : Curry (Proof.Gcm.openPrecomputedSig.words pb) (Mem → Prop) :=
  fun ctx rounds _nonce _nonceLen _aad _aadLen _data _len _tag _tagLen m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      PreparedPowers16Repr m ctx

/-- The existing round-count and length requirements, plus 16 prepared powers. -/
def streamCryptPrepared16Pre (pb : Nat) : Curry (Proof.Gcm.streamCryptPrecomputedSig.words pb) (Mem → Prop) :=
  fun ctx rounds _state _aadLen _textLen _data _len m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      PreparedPowers16Repr m ctx

/-! ## All 48 powers -/

/-- Keeps the first 256 bytes, and writes the 48 prepared powers. -/
def preparePowersPost (pb : Nat) : prepare16Sig.Post pb := fun ctx m m' _ =>
  Aes.bytesAt m' ctx 256 = Aes.bytesAt m ctx 256 ∧ PreparedPowersRepr m' ctx

/-- `vg_aes_gcm_prepare` writing the powers, on a 1024-byte context. -/
def preparePowersContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  prepare16Sig.contract A (post := preparePowersPost A.ptrBits) (writeArgs := true) (stack := stack)

/-- The existing round-count and length requirements, plus the 48 prepared powers. -/
def openPowersPre (pb : Nat) : Curry (Proof.Gcm.openPrecomputedSig.words pb) (Mem → Prop) :=
  fun ctx rounds _nonce _nonceLen _aad _aadLen _data _len _tag _tagLen m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      PreparedPowersRepr m ctx

/-- The existing round-count and length requirements, plus the 48 prepared powers. -/
def streamCryptPowersPre (pb : Nat) : Curry (Proof.Gcm.streamCryptPrecomputedSig.words pb) (Mem → Prop) :=
  fun ctx rounds _state _aadLen _textLen _data _len m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      PreparedPowersRepr m ctx

end VG.Proof.Gcm
