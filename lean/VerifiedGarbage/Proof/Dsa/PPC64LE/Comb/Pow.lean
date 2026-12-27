module

public import VerifiedGarbage.Proof.Dsa.PPC64LE.Ctx
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Load
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Verify
public import VerifiedGarbage.Proof.MillerRabin.PPC64LE.Table
public import VerifiedGarbage.Proof.Bignum.PPC64LE.WinPow
import VerifiedGarbage.Proof.Dsa.PPC64LE.Ptr
import VerifiedGarbage.Proof.Dsa.PPC64LE.Elem.Basic
import VerifiedGarbage.Proof.Bignum.PPC64LE.PubMinv
import VerifiedGarbage.Proof.Bignum.PPC64LE.PubPower
import VerifiedGarbage.Proof.Framework.Offset

/-!
# DSA verification on PPC64LE: the exponent's buffer in the P space

The octets of the buffer at `r24` are apart from the arrays, and unchanged
by what writes only those.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.MillerRabin.PPC64LE
open VG.Impl.Bignum VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE VG.Impl.Dsa.PPC64LE.Verify
open VG.Proof.Bignum (slot)

/-- A byte of the buffer is at its offset from `S`. -/
theorem combBufAt {L : Lay} (hL : L.Ok) {d : Nat} (hd : d < 2 * L.pl) :
    off L.Buf d = off L.S (L.bOff + d) ∧ ofs L.S (off L.Buf d) = L.bOff + d := by
  have hb := hL.buf_end
  have hw := hL.nowrap
  have e : off L.Buf d = off L.S (L.bOff + d) := by
    simp only [Lay.Buf, off, BitVec.add_assoc, BitVec.ofNat_add]
  exact ⟨e, by rw [e]; exact ofs_off0 L.S (by omega_arith)⟩

/-- The buffer's bytes are past the P space. -/
theorem combBufSepP {L : Lay} (hL : L.Ok) {o k : Nat} (hk : o + k ≤ 2 * L.pl) :
    ∀ i < k, ∀ x, ofs L.S x < L.qOff → off (off L.Buf o) i ≠ x := by
  intro i hi x hx e
  subst e
  rw [off_off, (combBufAt hL (by omega_arith)).2] at hx
  simp only [Lay.bOff] at hx
  omega_arith

/-- The buffer's bytes are readable. -/
theorem combBufRd {s : State} {L : Lay} (hL : L.Ok) (hs : ScrL s L) {o k : Nat} (hk : o + k ≤ 2 * L.pl) :
    ∀ i < k, InRegions (s.rd ++ s.wr) (off (off L.Buf o) i) 1 := by
  intro i hi
  have hb := hL.buf_end
  rw [off_off, (combBufAt hL (by omega_arith)).1]
  exact hs.ld (by omega_arith)

/-- The buffer's bytes, kept by a change before the Q space. -/
theorem combBufBytes {L : Lay} (hL : L.Ok) {a n : Nat} {m m' : Mem} (h : Outside L.S a n m m')
    (han : a + n ≤ L.qOff) {o k : Nat} (hk : o + k ≤ 2 * L.pl) :
    Spec.Rsa.bytesAt m' (off L.Buf o) k = Spec.Rsa.bytesAt m (off L.Buf o) k := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => h _ (Or.inr ?_)
  have hi := List.mem_range.mp hi
  rw [show off L.Buf o + BitVec.ofNat 64 i = off (off L.Buf o) i from rfl, off_off,
    (combBufAt hL (by omega_arith)).2]
  simp only [Lay.bOff]
  omega_arith

/-- The registers `powP` writes. -/
def combPowRegs : List Reg :=
  [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12, .r14, .r15, .r16, .r17, .r18, .r19, .r20, .r22, .r24,
    .r25, .r30, .r31]

end VG.Proof.Dsa.PPC64LE
