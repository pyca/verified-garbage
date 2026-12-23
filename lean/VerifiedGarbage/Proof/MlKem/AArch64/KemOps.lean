module

public import VerifiedGarbage.Proof.MlKem.AArch64.KemCommon
import VerifiedGarbage.Proof.Framework.WriteBytes

/-!
# ML-KEM on AArch64: the building blocks of `encaps` and `decaps`

The buffers of `scratch`, and the widths `d_u` and `d_v` of the ciphertext (`Widths`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt Repr)

variable {P : KemLay} {L : Layout}

/-- The widths `d_u` and `d_v` of `P`, which the codecs of `VecCodec` cover. -/
structure Widths (P : KemLay) : Prop where
  du : P.du = 10 ∨ P.du = 11
  dv : P.dv = 4 ∨ P.dv = 5

/-- Buffer `o` of `scratch`. -/
abbrev sA (L : Layout) (s₀ : State) (o : Nat) : Addr := kA s₀ L.sc + BitVec.ofNat 64 o

/-- A polynomial buffer in `scratch`, past the NTT's working space and below the saved registers. -/
def PO (P : KemLay) (off : Nat) : Prop := AH ≤ off ∧ off + 1024 ≤ SV P

theorem PO.le {off : Nat} (h : PO P off) : off + 1024 ≤ SV P + 48 := by
  obtain ⟨-, h⟩ := h; omega_using [h]

theorem PO.safe {s₀ : State} (hp : Pre P L s₀) {off : Nat} (h : PO P off) :
    Safe P L s₀ (R (kA s₀) L.sc off 1024) :=
  safe_scr hp h.2

theorem PO.ns {s₀ : State} (hp : Pre P L s₀) {off : Nat} (h : PO P off) :
    (R (kA s₀) L.sc off 1024).Disjoint (R (kA s₀) L.sc NS 1024) :=
  sdisj hp h.le (by kom) (.inr (by obtain ⟨h, -⟩ := h; kom))

theorem e28 {s₀ s : State} (hk : KB P L s₀ s) (o : Nat) :
    s.gpr .x27 + BitVec.ofNat 64 o = sA L s₀ o := by rw [hk.x27]

/-- What `(prfCbdWith keccak.callee)` writes. -/
abbrev pcW (L : Layout) (s₀ : State) (off : Nat) : List Region :=
  [R (kA s₀) L.sc ST 200, R (kA s₀) L.sc WK 640, below s₀.sp 64, R (kA s₀) L.sc (RB + 32) 1,
    R (kA s₀) L.sc PB 128, R (kA s₀) L.sc off 1024]

theorem slot_ne {k : Nat} (hk : k < 4) (r : Reg) (hr : r ∈ [Reg.x0, .x1, .x2, .x3]) : r ≠ slotReg k := by
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
  rcases mem4 hr with rfl | rfl | rfl | rfl <;> decide

theorem slot_off {s₀ : State} (hp : Pre P L s₀) {k o l : Nat} (hk : k < 4) (f : o + l ≤ L.len (L.slot k)) :
    o < 65536 := by
  have := hp.args.len _ (hp.lt hk); omega_using [f, this]

end VG.Proof.MlKem.AArch64.Kem
