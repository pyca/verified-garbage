module

public import VerifiedGarbage.Proof.Bignum.ExponentCheckMath
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputedABI
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputedInputs
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Proof.Weierstrass.PointContract
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.RsaKeyGen
import VerifiedGarbage.Proof.Bignum.MemoryFrame
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.WordsFrame
import VerifiedGarbage.Proof.Bignum.X86.ExponentCheck
import VerifiedGarbage.Proof.Bignum.X86.PrecomputedResources
import VerifiedGarbage.Proof.Bignum.X86.PublicArgs
import VerifiedGarbage.Proof.Bignum.X86.PublicEntry
import VerifiedGarbage.Proof.Bignum.X86.PublicFailure
import VerifiedGarbage.Proof.Bignum.X86.PublicLayout
import VerifiedGarbage.Proof.Framework.X86.Wp


/-! # Scan the public exponent supplied through the cdecl argument slots -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.X86.Wp VG.Impl.Bignum.X86 VG.Proof.Mont.X86

theorem precomputedExponentScan_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PrecomputedInputs base bytes len args s) :
    WP isa (.seq (.block PublicFn.exponentArgs) exponentCheck) s fun t =>
      let e := Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)
      t.gpr .eax = BitVec.ofNat 32 (Spec.Rsa.exponentValid e).toNat ∧
      t.gpr .ebx = BitVec.ofNat 32 (e % 2 ^ 32) ∧ t.gpr .edx = BitVec.ofNat 32 (exponentHigh e) ∧
      t.mem = s.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  refine WP.seq (WP.mono (argumentPair_ok (by decide) (by decide)
    ((h.stack 4 (by decide)).readSrc) ((h.stack 5 (by decide)).readSrc)) fun u ⟨P, C, M, K⟩ => ?_)
  refine WP.mono (exponentCheck_words_ok u (eb := Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)
    (by rw [bytesAt_length]; exact h.ePositive)
    (by rw [bytesAt_length]; exact (args 5).isLt)
    (by rw [bytesAt_length]; exact h.eFit)
    (by rw [bytesAt_length, K.2.1, K.2.2]; exact h.eRead)
    (by intro i hi; rw [M]; simp only [Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range])
    P (by rw [bytesAt_length, BitVec.ofNat_toNat]; exact C))
    fun t ⟨E, Lo, Hi, Mt, T⟩ => ?_
  exact ⟨E, Lo, Hi, Mt.trans M, (K.mono (by decide)).trans (T.mono (by decide))⟩

end VG.Proof.Bignum.X86

end

/-! ### `Bignum.X86.PrecomputedPost`, which only this module used -/

section

/-! # Output obligations for every modulus represented by a packed key -/

@[expose] public section
namespace VG.Proof.Bignum.X86.PublicContext
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86

def PrecomputedPost (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (mem : Mem) (t : State) : Prop :=
  (∀ nB : List Byte, nB.length = len →
    Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt mem (byteAddr (args 2)) (2 * Spec.Rsa.modulusWords len)) →
    Spec.Rsa.written t.mem (byteAddr (args 0)) len (t.gpr .eax)
      (Spec.Rsa.publicOpChecked nB (Spec.Rsa.bytesAt mem (byteAddr (args 4)) (args 5).toNat)
        (Spec.Rsa.bytesAt mem (byteAddr (args 6)) len))) ∧
  Frame [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), len⟩] mem t.mem

theorem precomputedFailure_post {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PrecomputedInputs base bytes len args s)
    (failed : ∀ nB : List Byte, nB.length = len →
      Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt s.mem (byteAddr (args 2)) (2 * Spec.Rsa.modulusWords len)) →
      Spec.Rsa.publicOpChecked nB (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)
        (Spec.Rsa.bytesAt s.mem (byteAddr (args 6)) len) = none) :
    WP isa VG.Impl.Bignum.X86.PublicFn.failure s fun t => PrecomputedPost base bytes len args s.mem t ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have hl := h.lower
  have hu := h.upper
  refine WP.mono (publicFailure_ok (by omega_using [hl]) (by omega_using [hu]) h.outFit
    ((h.stack 0 (by decide)).readSrc)
    (by rw [← h.outLen]; exact (h.stack 1 (by decide)).readSrc) h.outWrite)
    fun t ⟨Y, B, O, K⟩ => ?_
  refine ⟨⟨?_, ?_⟩, K.mono (by decide)⟩
  · intro nB length key
    simp only [failed nB length key, Spec.Rsa.written]
    exact ⟨B, Y⟩
  · have F := outside_frame O (by omega_using [hu] : 0 + len ≤ 2 ^ 64)
    simp only [BitVec.add_zero] at F
    exact F.mono (by simp [byteAddr])

end VG.Proof.Bignum.X86.PublicContext

end

end

/-! # Scratch work preserves the original packed-key output obligation -/

@[expose] public section
namespace VG.Proof.Bignum.X86.PublicContext
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86

theorem precomputedPost_compose {s u t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PrecomputedInputs base bytes len args s) (O : Outside base 16 (bytes - 16) s.mem u.mem)
    (P : PrecomputedPost base bytes len args u.mem t) : PrecomputedPost base bytes len args s.mem t := by
  have nw := h.scratch.nowrap
  have sz := h.space
  have size := size_eq (Spec.Rsa.modulusWords len)
  have Os : Outside base 0 bytes s.mem u.mem := O.mono (by omega_using []) (by omega_using [sz, size])
  have dims := h.dimensions
  have W := scratch_words Os (by omega_using [nw]) (n := 2 * Spec.Rsa.modulusWords len) (by omega_using [dims])
    (by simpa only [show 8 * (2 * Spec.Rsa.modulusWords len) = 16 * Spec.Rsa.modulusWords len by omega_using []] using h.preApart)
  have E := scratch_bytes Os (by have := h.eBound; have := h.upper; omega_using []) h.eApart
  have X := scratch_bytes Os (by have := h.upper; omega_using [dims]) h.inApart
  refine ⟨?_, ((outside_frame O (by omega_using [nw])).mono (by simp)).trans P.2⟩
  intro nB length key
  have R := P.1 nB length (by rw [W]; exact key)
  rw [E, X] at R
  exact R

end VG.Proof.Bignum.X86.PublicContext

end

/-! # Install caller resources for checked public RSA with a packed key -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Impl.Bignum.X86

theorem PrecomputedABI.preBytes {s : State} (A : PrecomputedABI s) :
    (arg s 3).toNat * 8 = 16 * Spec.Rsa.modulusWords (arg s 1).toNat := by
  rw [A.preLength, Spec.Rsa.precomputedWords]
  omega_using []

theorem precomputedInstalled_ok {s : State} (A : PrecomputedABI s) :
    WP isa (.block PublicFn.entry) s fun t =>
      PrecomputedInputs (argumentPointer s 8) ((arg s 9).toNat * 8) (arg s 1).toNat (arg s) t ∧
      Spill.Saved t.mem (off (argumentPointer s 8)) s.gpr PublicFn.savedRegisters ∧
      Keeps [.eax, .edi] s t ∧
      Outside (argumentPointer s 8) 0 ((arg s 9).toNat * 8) s.mem t.mem := by
  refine WP.mono (publicEntry_ok (ptr := arg s 8)
    (A.stackArgument (by decide : 8 < 10)).readSrc rfl A.scratchBound
    (by have := A.used; omega_using [this]) (by rw [A.wr]; simp) A.stack) ?_
  intro t ⟨Sc, Saved, K, O⟩
  refine ⟨?_, Saved, K, O⟩
  refine ⟨Sc, A.lengths.1, A.lengths.2, A.space, ?_, ?_, ?_, ?_, A.ePositive,
    A.eLength, A.outBound, ?_, A.eBound, ?_, ?_, ?_, ?_, ?_, A.outScratch.symm, ?_, A.eScratch, ?_⟩
  · intro i hi
    exact (CallArgument.mk (A.stackArgument hi) rfl).keep K (by decide) O
  · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change arg s 3 = BitVec.ofNat 32 (Spec.Rsa.precomputedWords (arg s 1).toNat)
    rw [← A.preLength]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [← A.inLength, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [← A.preBytes]; exact A.preBound
  · rw [← A.inLength]; exact A.inBound
  · rw [K.2.2, A.wr]
    exact ⟨⟨argumentPointer s 0, (arg s 1).toNat⟩, List.mem_cons_self, Region.contains_self _ _⟩
  · rw [K.2.1, K.2.2, A.rd, A.wr, ← A.preBytes]
    exact ⟨⟨argumentPointer s 2, (arg s 3).toNat * 8⟩, by simp, Region.contains_self _ _⟩
  · rw [K.2.1, K.2.2, A.rd, A.wr]
    exact ⟨⟨argumentPointer s 4, (arg s 5).toNat⟩, by simp, Region.contains_self _ _⟩
  · rw [K.2.1, K.2.2, A.rd, A.wr, ← A.inLength]
    exact ⟨⟨argumentPointer s 6, (arg s 7).toNat⟩, by simp, Region.contains_self _ _⟩
  · rw [← A.preBytes]; exact A.preScratch
  · rw [← A.inLength]; exact A.inScratch

end VG.Proof.Bignum.X86
