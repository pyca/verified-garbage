module
public import VerifiedGarbage.Impl.Bignum.X86_64.Adx
public import VerifiedGarbage.Proof.Bignum.Layout
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp

import VerifiedGarbage.Proof.Bignum.X86_64.AdxBlock
import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
import VerifiedGarbage.Proof.Bignum.X86_64.Row
import VerifiedGarbage.Proof.Bignum.X86_64.MulAdd
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Bignum.Math

/-!
# Multiword arithmetic on x86-64: a row of the BMI2/ADX multiplication

The blocks of a row (`blocks_ok`) add `a_i b + u m` to the window's `w` low
words and the carries, four words at a time.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Bignum.X86_64.Adx
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

/-! ## The row's start -/

theorem off_add16 (B : Addr) (q : Nat) : off B q + 16 = off B (q + 16) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]; rfl

/-! ## The row's end -/

theorem off_add8 (B : Addr) (q : Nat) : off B q + 8 = off B (q + 8) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]; rfl

theorem off_sub_beq (B : Addr) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (off B x - off B y == 0) = decide (x = y) := by
  rw [sub_beq_zero]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    apply h
    obtain ox := ofs_off B (d := x) (i := 0) (by omega_using [hx])
    obtain oy := ofs_off B (d := y) (i := 0) (by omega_using [hy])
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ox oy
    rw [← h', ox] at oy
    omega_using [oy]

/-! ## A row -/

/-- A number's low word and the rest. -/
theorem wv_low (m : Mem) (B : Addr) (d n : Nat) :
    wv m B d (n + 1) = (word m B d).toNat + 2 ^ 64 * wv m B (d + 8) n := by
  rw [Nat.add_comm n 1, wv_add]; simp [wv]

/-- The header, after changes above it. -/
theorem _root_.VG.Proof.Bignum.Hdr.of_outside {m m' : Mem} {B : Addr} {w : Nat} {minv : BitVec 64} (hH : Hdr m B w minv) {o n : Nat}
    (h : Outside B o n m m') (ho : hdrBytes ≤ o) : Hdr m' B w minv := by
  obtain hh : ∀ i < 32, word m' B (8 * i) = word m B (8 * i) := fun i hi =>
    h.word (Or.inl (by have := hdr_lt_slot w 0 hi; unfold slot at this; omega_using [ho, this])) (by omega_using [hi])
  exact ⟨(hh _ (by decide)).trans hH.hw, (hh _ (by decide)).trans hH.hminv,
    fun j hj => (hh _ (by unfold sArr; omega_using [hj])).trans (hH.harr j hj)⟩

end VG.Proof.Bignum.X86_64
