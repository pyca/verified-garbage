module

import VerifiedGarbage.Proof.Framework.X86.KeepFp
meta import VerifiedGarbage.Proof.Framework.X86.KeepFp

public import VerifiedGarbage.Proof.Bignum.ExponentCheckMath
public import VerifiedGarbage.Proof.Bignum.ExportEncoding
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputedABI
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Load
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputedRt.Key
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Correct
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Double
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Exponentiate
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.MulEnv
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Top
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Mont.X86.Words
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Weierstrass.PointContract
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.RsaKeyGen
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.X86.Isa
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Set
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.MemoryFrame
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.WordsFrame
import VerifiedGarbage.Proof.Bignum.X86.PrecomputedResources
import VerifiedGarbage.Proof.Bignum.X86.PublicArgs
import VerifiedGarbage.Proof.Bignum.X86.PublicFailure
import VerifiedGarbage.Proof.Bignum.X86.PublicLayout
import VerifiedGarbage.Proof.Bignum.X86.PublicSave
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Mont.X86.ExponentShift
import VerifiedGarbage.Proof.Mont.X86.Rt.ScalarVerified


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
    (h : PrecomputedInputs base bytes len args s) (O : VG.Proof.Mont.Outside base 16 (bytes - 16) s.mem u.mem)
    (P : PrecomputedPost base bytes len args u.mem t) : PrecomputedPost base bytes len args s.mem t := by
  have nw := h.scratch.nowrap
  have sz := h.space
  have size := size_eq (Spec.Rsa.modulusWords len)
  have Os : VG.Proof.Mont.Outside base 0 bytes s.mem u.mem := O.mono (by omega_using []) (by omega_using [sz, size])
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
      VG.Proof.Mont.Outside (argumentPointer s 8) 0 ((arg s 9).toNat * 8) s.mem t.mem := by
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

end

/-! ### `Bignum.X86.PrecomputedRt.Checks`, which the modules that import this one used -/

section

/-! # The checks of the precomputed values

`checks`: ZF clear exactly if one (number 3) and `R² mod M` (number 4) are
below the modulus (number 0), and the modulus is odd (`checks_ok`). Their
outcome is public, as the values are.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputedRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt
open VG.Impl.Bignum.X86.PrecomputedRt VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt
open VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicRt

theorem and_one_zero (w : BitVec 32) : (w &&& 1 == 0) = !decide (w.toNat % 2 = 1) := by
  have hw : (w &&& 1).toNat = w.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases hp : w.toNat % 2 = 1
  · have ne : w &&& 1 ≠ 0 := fun h => by rw [h] at hw; simp at hw; omega_using [hp, hw]
    have e : (w &&& 1 == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact ne
    rw [e]; simp [hp]
  · have eq : w &&& 1 = 0 := BitVec.eq_of_toNat_eq (by rw [hw]; simp; omega_using [hp])
    have e : (w &&& 1 == 0) = true := by simp only [beq_iff_eq]; exact eq
    rw [e]; simp [hp]

theorem checks_zero (c₁ c₂ : Bool) (w : BitVec 32) :
    (cmask c₂ &&& cmask c₁ &&& (w &&& 1) == 0) = !(c₁ && c₂ && decide (w.toNat % 2 = 1)) := by
  cases c₁ <;> cases c₂
  · simp [cmask]
  · simp [cmask]
  · simp [cmask]
  · show (BitVec.allOnes 32 &&& BitVec.allOnes 32 &&& (w &&& 1) == 0) = !(true && true && decide (w.toNat % 2 = 1))
    rw [BitVec.allOnes_and, BitVec.allOnes_and, Bool.true_and, Bool.true_and]
    exact and_one_zero w

/-- The checks' outcome: one and `R² mod M` below `M`, and `M` odd. -/
def Accepted (M T : Nat) : Bool := decide (1 < M) && decide (T < M) && decide (M % 2 = 1)

theorem checks_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : RtIn base bytes len args s) (one : val32 s.mem base (numAt len 3) (nw len) = 1) :
    WP isa checks s fun u =>
      u.zf = some (!Accepted (val32 s.mem base (numAt len 0) (nw len)) (val32 s.mem base (numAt len 4) (nw len))) ∧
      Outside base checkOffset 4 s.mem u.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s u := by
  have f0 := (h.fits (j := 0) (by decide)).1
  have nw' := h.scratch.nowrap
  have dims := h.dimensions
  have n0 : numAt len 0 = 256 := by simp [numAt, numOff]
  have wl := wb_ge h.lower
  unfold checks
  refine WP.seq (WP.mono (compareAt_ok h (a := 3) (b := 0) (by decide) (by decide)) fun u₁ ⟨m₁, c₁, K₁⟩ => ?_)
  have h₁ := h.keep K₁ (by decide) (by decide) (by rw [m₁]; exact Outside.refl _ _ _ _)
  refine WP.seq (wp_storeS (h₁.scratch.ea (d := 148) (by rw [n0] at f0; omega_using [f0]))
    (h₁.scratch.write (d := 148) (n := 4) (by rw [n0] at f0; omega_using [f0])) fun u₂ m₂ => WP.block_nil ?_)
  have O₂ : Outside base 148 4 s.mem u₂.mem := by rw [m₂.mem, m₁]; exact writeW32_outside _ _ _ (by omega_using [])
  have h₂ := h₁.keep (m₂.keeps []) (by decide) (by decide) (by rw [m₂.mem]; exact (writeW32_outside _ _ _ (by omega_using [])).mono (by omega_using []) (by omega_using [f0, n0]))
  have V₀ : ∀ j, j ≤ 4 → val32 u₂.mem base (numAt len j) (nw len) = val32 s.mem base (numAt len j) (nw len) :=
    fun j hj => VG.Proof.Mont.Outside.val32 O₂ (.inr (by simp only [numAt, numOff]; omega_using [])) (by
      have := (h.fits (j := j) (by omega_using [hj])).1; simp only [nw, wb] at *; omega_using [nw', this])
  refine WP.seq (WP.mono (compareAt_ok h₂ (a := 4) (b := 0) (by decide) (by decide)) fun u₃ ⟨m₃, c₃, K₃⟩ => ?_)
  rw [V₀ 4 (by decide), V₀ 0 (by decide)] at c₃
  have h₃ := h₂.keep K₃ (by decide) (by decide) (by rw [m₃]; exact Outside.refl _ _ _ _)
  refine wp_movS (readSrc_sc h₃.scratch (d := 148) (by rw [n0] at f0; omega_using [f0])) fun u₄ e₄ _ => ?_
  refine wp_logicS (.inl rfl) rfl fun u₅ e₅ => ?_
  refine wp_movS (readSrc_sc ((h₃.scratch.of_keeps e₄.keeps (by decide) (by decide)).of_keeps e₅.keeps
    (by decide) (by decide)) (d := numOff) (by rw [n0] at f0; simp only [numOff]; omega_using [f0, wl])) fun u₆ e₆ _ => ?_
  refine wp_logicS (.inl rfl) rfl fun u₇ e₇ => ?_
  refine wp_logicS (.inl rfl) rfl fun u₈ e₈ => ?_
  refine wp_cmpS rfl fun t F z => WP.block_nil ⟨?_, ?_, ?_⟩
  · have mem₃ : u₃.mem = u₂.mem := m₃
    have edx₄ : u₄.gpr .edx = cmask (decide (1 < val32 s.mem base (numAt len 0) (nw len))) := by
      rw [e₄.gpr, mem₃, m₂.mem, Mem.readW_writeW_self32, c₁, one]
    have ecx₄ : u₄.gpr .ecx = cmask (decide (val32 s.mem base (numAt len 4) (nw len) <
        val32 s.mem base (numAt len 0) (nw len))) := by rw [e₄.other _ (by decide), c₃]
    have eax₇ : u₇.gpr .eax = u₂.mem.readW (off base numOff) 32 &&& 1 := by
      rw [e₇.gpr]
      show u₆.gpr .eax &&& 1 = _
      rw [e₆.gpr, e₅.mem, e₄.mem, mem₃]
    have ecx₇ : u₇.gpr .ecx = cmask (decide (val32 s.mem base (numAt len 4) (nw len) <
        val32 s.mem base (numAt len 0) (nw len))) &&& cmask (decide (1 < val32 s.mem base (numAt len 0) (nw len))) := by
      rw [e₇.other _ (by decide), e₆.other _ (by decide), e₅.gpr]
      show u₄.gpr .ecx &&& u₄.gpr .edx = _
      rw [ecx₄, edx₄]
    have par : (u₂.mem.readW (off base numOff) 32).toNat % 2 = val32 s.mem base (numAt len 0) (nw len) % 2 := by
      obtain ⟨k, hk⟩ : ∃ k, nw len = k + 1 := ⟨nw len - 1, by simp only [nw]; omega_using [dims]⟩
      have n0' : numAt len 0 = numOff := by simp [numAt]
      rw [← V₀ 0 (by decide), hk, VG.Proof.Mont.X86.Dynamic.val32_parity, n0']
    have e₈' : u₈.gpr .ecx = u₇.gpr .ecx &&& u₇.gpr .eax := e₈.gpr
    rw [z, e₈']
    have sz : ∀ x : BitVec 32, x - 0 = x := fun x => by simp
    rw [sz, ecx₇, eax₇, checks_zero, par]
    rfl
  · show Outside base 148 4 s.mem t.mem
    rw [F.mem, e₈.mem, e₇.mem, e₆.mem, e₅.mem, e₄.mem, m₃]
    exact O₂
  · exact (((((((((K₁.mono (by decide)).trans ((m₂.keeps []).mono (by decide))).trans (K₃.mono (by decide))).trans (e₄.keeps.mono (by decide))).trans
      (e₅.keeps.mono (by decide))).trans (e₆.keeps.mono (by decide))).trans (e₇.keeps.mono (by decide))).trans
      (e₈.keeps.mono (by decide))).trans (F.keeps _))

end VG.Proof.Bignum.X86.PrecomputedRt

end

end

/-! # The exponentiation from any `R²` below the modulus

`exponentiate` from any number 4 below `M` (`exponentiate_any_ok`): it ends,
in `Env`, changing only `Chg`. Its value is `exponentiate_ok`'s when number 4
is `R² mod M`, and unspecified otherwise, as when `pre` holds the values of
no modulus.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PublicRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86

/-- `y` with `y R ≡ X`, for `R` invertible modulo `M > 1`. -/
theorem exists_mont {R M : Nat} (hR : Nat.Coprime R M) (hM : 1 < M) (X : Nat) :
    ∃ y, X % M = y * R % M := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hR hM
  refine ⟨X * m, ?_⟩
  rw [Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm m R, hm, Nat.mul_one, Nat.mod_mod]

theorem exponentiate_any_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {M : Nat}
    (E : Env base bytes len args M s) (_hbase : (args 8).toNat = base.toNat) (hbytes : bytes = (args 9).toNat * 8)
    (hM1 : 1 < M) (hT : val32 s.mem base (numAt len 4) (nw len) < M)
    (hO : val32 s.mem base (numAt len 3) (nw len) = 1) :
    WP isa exponentiate s fun t =>
      Env base bytes len args M t ∧ Frame (Chg base len bytes (s.gpr .esp)) s.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have h := E.pi
  have nw' := h.scratch.nowrap
  have dims := h.dimensions
  have wbe := wb_eq len
  have f5 := (h.fits (j := 5) (by decide)).2
  have f1 := (h.fits (j := 1) (by decide)).1
  have f2 := (h.fits (j := 2) (by decide)).1
  have e1 : numAt len 1 = 256 + wb len := by simp only [numAt, numOff] <;> omega_using []
  have e2 : numAt len 2 = 256 + 2 * wb len := by simp only [numAt, numOff] <;> omega
  have e3 : numAt len 3 = 256 + 3 * wb len := by simp only [numAt, numOff] <;> omega
  have e4 : numAt len 4 = 256 + 4 * wb len := by simp only [numAt, numOff] <;> omega
  have e5 : numAt len 5 = 256 + 5 * wb len := by simp only [numAt, numOff] <;> omega
  have hR := E.coprime (32 * nw len)
  unfold exponentiate
  refine WP.seq (WP.mono (mulRaw_ok E hbytes (o := 1) (a := 1) (b := 4) (by decide) (by decide) (by decide)
    (by decide) hT) fun u₁ ⟨E₁, C₁, cs₁, F₁, L₁, _⟩ => ?_)
  have O₁ : val32 u₁.mem base (numAt len 3) (nw len) = val32 s.mem base (numAt len 3) (nw len) :=
    mulFrame_val32 E.room nw' F₁ (.inr (by omega_using [e1, e3])) (by omega_using [wbe, e3, e5]) (by omega_using [wbe, f5, e3, e5]) f1 f5
  refine WP.seq (WP.mono (seed_ok E₁ hbytes L₁ (by rw [O₁, hO]; exact hM1))
    fun u₂ ⟨E₂, C₂, cs₂, L₂, pv₂, _, _⟩ => ?_)
  have Y₂ : val32 u₂.mem base (numAt len 2) (nw len) < M := L₂
  have X₂ : val32 u₂.mem base (numAt len 1) (nw len) < M := by rw [pv₂ 1 (by decide) (by decide)]; exact L₁
  have O₂ := pv₂ 3 (by decide) (by decide)
  have sp₁ : u₁.gpr .esp = s.gpr .esp := cs₁.1 _ (by decide)
  have sp₂ : u₂.gpr .esp = s.gpr .esp := (cs₂.1 _ (by decide)).trans sp₁
  obtain ⟨y, hy⟩ := exists_mont hR hM1 (val32 u₂.mem base (numAt len 2) (nw len))
  obtain ⟨b, hb⟩ := exists_mont hR hM1 (val32 u₂.mem base (numAt len 1) (nw len))
  rw [Nat.mod_eq_of_lt Y₂] at hy
  rw [Nat.mod_eq_of_lt X₂] at hb
  have I₀ : LoopInv base bytes len args M ((y * b ^ val32 u₂.mem base 128 2) % M) u₂ u₂ :=
    ⟨E₂, Frame.refl _ _, ⟨y, b, hy, hb, rfl⟩, Keeps.refl _ _, rfl⟩
  refine WP.seq (WP.mono (sparseLoop_ok hbytes I₀) fun u₄ ⟨I, _⟩ => ?_)
  have O₄ : val32 u₄.mem base (numAt len 3) (nw len) = 1 := by rw [I.one, O₂, O₁, hO]
  refine WP.mono (mulRaw_ok I.env hbytes (o := 2) (a := 2) (b := 3) (by decide) (by decide) (by decide)
    (by decide) (by rw [O₄]; exact hM1)) fun t ⟨Et, Ct, cst, _, _, _⟩ => ?_
  have sp₄ : u₄.gpr .esp = s.gpr .esp := by rw [I.keeps.1 _ (by decide), sp₂]
  refine ⟨Et, ?_, ?_⟩
  · have G₂ : Frame (Chg base len bytes (s.gpr .esp)) u₁.mem u₂.mem := by rw [← sp₁]; exact C₂
    have G₄ : Frame (Chg base len bytes (s.gpr .esp)) u₂.mem u₄.mem := by
      have := I.frame; rwa [sp₂] at this
    have Gt : Frame (Chg base len bytes (s.gpr .esp)) u₄.mem t.mem := by rw [← sp₄]; exact Ct
    exact ((C₁.trans G₂).trans G₄).trans Gt
  · exact ((cs₁.mono (by decide)).trans (cs₂.mono (by decide))).trans (I.keeps.trans (cst.mono (by decide)))

/-- `exponentiate_ok`'s value when number 4 is `R² mod M`, from any number 4 below `M`. -/
theorem exponentiate_cond_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {M : Nat}
    (E : Env base bytes len args M s) (_hbase : (args 8).toNat = base.toNat) (hbytes : bytes = (args 9).toNat * 8)
    (hM1 : 1 < M) (hT : val32 s.mem base (numAt len 4) (nw len) < M)
    (hO : val32 s.mem base (numAt len 3) (nw len) = 1) :
    WP isa exponentiate s fun t =>
      Env base bytes len args M t ∧ Frame (Chg base len bytes (s.gpr .esp)) s.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t ∧
      (val32 s.mem base (numAt len 4) (nw len) = 2 ^ (32 * nw len) * 2 ^ (32 * nw len) % M →
        val32 t.mem base (numAt len 2) (nw len) =
          val32 s.mem base (numAt len 1) (nw len) ^ val32 s.mem base 128 2 % M) := by
  by_cases hx : val32 s.mem base (numAt len 4) (nw len) = 2 ^ (32 * nw len) * 2 ^ (32 * nw len) % M
  · exact WP.mono (exponentiate_ok E _hbase hbytes hM1 hx hO) fun _ ⟨a, b, c, d⟩ => ⟨a, b, d, fun _ => c⟩
  · exact WP.mono (exponentiate_any_ok E _hbase hbytes hM1 hT hO) fun _ ⟨a, b, d⟩ =>
      ⟨a, b, d, fun h => absurd h hx⟩

end VG.Proof.Bignum.X86.PublicRt

end

/-! # The operation from the precomputed values, once they pass the checks

`applyInput`: the input read and compared with `M`, `-M⁻¹ mod 2³²`, the
exponentiation, and the result cleared unless the input is below `M` and
written out (`applyInput_ok`). From any `R²` below `M` it ends; its result is
`x^e mod M` when number 4 is `R² mod M` and `M` fits the output.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputedRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt
open VG.Impl.Bignum.X86.PrecomputedRt VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt
open VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicRt

/-- The input read and compared with `M`, the acceptance and `-M⁻¹ mod 2³²`: `Env`, and what the
exponentiation and the output need. -/
theorem applyPrefix_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : RtIn base bytes len args s)
    (R : CallRoom (s.gpr .esp) base bytes) (top : (s.gpr .esp).toNat + 44 ≤ 2 ^ 32) {M e x : Nat}
    (N : val32 s.mem base (numAt len 0) (nw len) = M) (odd : M % 2 = 1)
    (exponent : val32 s.mem base 128 2 = e)
    (hx : Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 6)) len) = x) :
    WP isa applyPrefix s fun u =>
      Env base bytes len args M u ∧ u.mem.readW (off base 144) 32 = cmask (decide (x < M)) ∧
      val32 u.mem base (numAt len 4) (nw len) = val32 s.mem base (numAt len 4) (nw len) ∧
      val32 u.mem base (numAt len 3) (nw len) = val32 s.mem base (numAt len 3) (nw len) ∧
      val32 u.mem base (numAt len 1) (nw len) = x ∧ val32 u.mem base 128 2 = e ∧
      Outside base 16 (bytes - 16) s.mem u.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s u := by
  have dims := h.dimensions
  have nw' := h.scratch.nowrap
  obtain wbe := wb_eq len
  obtain f7 := h.fits (j := 7) (by decide)
  obtain wl := wb_ge h.lower
  obtain e1 : numAt len 1 = 256 + wb len := by simp only [numAt, numOff] <;> omega_arith
  obtain e2 : numAt len 2 = 256 + 2 * wb len := by simp only [numAt, numOff] <;> omega_arith
  obtain e3 : numAt len 3 = 256 + 3 * wb len := by simp only [numAt, numOff] <;> omega_arith
  obtain e4 : numAt len 4 = 256 + 4 * wb len := by simp only [numAt, numOff] <;> omega_arith
  obtain e5 : numAt len 5 = 256 + 5 * wb len := by simp only [numAt, numOff] <;> omega_arith
  obtain e7 : numAt len 7 = 256 + 7 * wb len := by simp only [numAt, numOff] <;> omega_arith
  obtain n0 : numAt len 0 = numOff := by simp [numAt]
  have h256 : numOff = 256 := rfl
  have ha : PublicFn.acceptanceOffset = 144 := rfl
  unfold applyPrefix
  -- The input.
  refine WP.seq (WP.mono (load_ok h (j := 1) (p := 6) (l := 7) (by decide) (by decide) (by decide) h.inLen h.inFit
    h.inRead h.inApart) fun u₂ ⟨X₂, O₂, K₂⟩ => ?_)
  rw [hx] at X₂
  obtain h₂ := h.keep K₂ (by decide) (by decide) (O₂.mono (by omega_arith) (by omega_arith))
  obtain N₂ : val32 u₂.mem base (numAt len 0) (nw len) = M := by
    rw [VG.Proof.Mont.Outside.val32 O₂ (d := numAt len 0) (k := nw len) (.inl (by omega_arith)) (by omega_arith), N]
  refine WP.seq (WP.mono (compare_ok h₂) fun u₃ ⟨M₃, C₃, K₃⟩ => ?_)
  rw [X₂, N₂] at C₃
  obtain h₃ := h₂.keep K₃ (by decide) (by decide) (by rw [M₃]; exact Outside.refl _ _ _ _)
  -- The acceptance and the inverse.
  refine WP.mono (setup_ok h₃ C₃ (by rw [M₃, ← n0, N₂]; exact odd)) fun u₄ ⟨A₄, I₄, O₄, K₄⟩ => ?_
  simp only [PublicFn.acceptanceOffset] at A₄
  obtain h₄ := h₃.keep K₄ (by decide) (by decide) (O₄.mono (by omega_arith) (by omega_arith))
  obtain M₄ : val32 u₄.mem base numOff (nw len) = M := by
    rw [Outside.val32 O₄ (.inr (by omega_arith)) (by omega_arith), M₃, ← n0, N₂]
  obtain K₁₄ : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s u₄ :=
    ((K₂.mono (by decide)).trans (K₃.mono (by decide))).trans (K₄.mono (by decide))
  obtain sp₄ : u₄.gpr .esp = s.gpr .esp := K₁₄.1 _ (by decide)
  obtain E₄ : Env base bytes len args M u₄ := ⟨h₄, by rw [sp₄]; exact R, M₄,
    by rw [M₃, ← n0, N₂] at I₄; exact I₄, by rw [sp₄]; exact top⟩
  obtain pv : ∀ d, d + 4 * nw len ≤ numAt len 1 ∨ numAt len 1 + wb len ≤ d → 140 + 16 ≤ d → d + 4 * nw len ≤ bytes →
      val32 u₄.mem base d (nw len) = val32 s.mem base d (nw len) := fun d hd hd' hb => by
    rw [Outside.val32 O₄ (.inr (by omega_arith)) (by omega_arith), M₃, VG.Proof.Mont.Outside.val32 O₂ hd (by omega_arith)]
  obtain T₄ := pv (numAt len 4) (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
  obtain One₄ := pv (numAt len 3) (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
  obtain X₄ : val32 u₄.mem base (numAt len 1) (nw len) = x := by
    rw [Outside.val32 O₄ (.inr (by omega_arith)) (by omega_arith), M₃, X₂]
  obtain W₄ : val32 u₄.mem base 128 2 = e := by
    rw [Outside.val32 O₄ (.inl (by omega_arith)) (by omega_arith), M₃, VG.Proof.Mont.Outside.val32 O₂ (.inl (by omega_arith)) (by omega_arith), exponent]
  obtain S₄ : Outside base 16 (bytes - 16) s.mem u₄.mem :=
    ((O₂.mono (by omega_arith) (by omega_arith)).trans (by rw [M₃]; exact Outside.refl _ _ _ _)).trans
      (O₄.mono (by omega_arith) (by omega_arith))
  exact ⟨E₄, A₄, T₄, One₄, X₄, W₄, S₄, K₁₄⟩

theorem applyInput_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : RtIn base bytes len args s) (hbase : (args 8).toNat = base.toNat)
    (hbytes : bytes = (args 9).toNat * 8) (R : CallRoom (s.gpr .esp) base bytes)
    (top : (s.gpr .esp).toNat + 44 ≤ 2 ^ 32) {M e x : Nat}
    (N : val32 s.mem base (numAt len 0) (nw len) = M) (odd : M % 2 = 1) (hM1 : 1 < M)
    (T : val32 s.mem base (numAt len 4) (nw len) < M) (one : val32 s.mem base (numAt len 3) (nw len) = 1)
    (exponent : val32 s.mem base 128 2 = e)
    (hx : Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 6)) len) = x) :
    WP isa applyInput s fun t =>
      (val32 s.mem base (numAt len 4) (nw len) = 2 ^ (32 * nw len) * 2 ^ (32 * nw len) % M → M < 2 ^ (8 * len) →
        Spec.Rsa.bytesAt t.mem (byteAddr (args 0)) len = Spec.Rsa.i2osp (if x < M then x ^ e % M else 0) len) ∧
      t.gpr .eax = BitVec.ofNat 32 (decide (x < M)).toNat ∧
      Frame [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), len⟩, below (s.gpr .esp) 96] s.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have dims := h.dimensions
  have nw' := h.scratch.nowrap
  obtain wbe := wb_eq len
  obtain f7 := h.fits (j := 7) (by decide)
  obtain wl := wb_ge h.lower
  obtain e1 : numAt len 1 = 256 + wb len := by simp only [numAt, numOff] <;> omega_using []
  obtain e2 : numAt len 2 = 256 + 2 * wb len := by simp only [numAt, numOff] <;> omega
  obtain e5 : numAt len 5 = 256 + 5 * wb len := by simp only [numAt, numOff] <;> omega
  have h256 : numOff = 256 := rfl
  have ha : PublicFn.acceptanceOffset = 144 := rfl
  unfold applyInput
  refine WP.seq (WP.mono (applyPrefix_ok h R top N odd exponent hx) fun u₄ ⟨E₄, A₄, T₄, One₄, X₄, W₄, S₄, K₁₄⟩ => ?_)
  obtain sp₄ : u₄.gpr .esp = s.gpr .esp := K₁₄.1 _ (by decide)
  -- The exponentiation.
  refine WP.seq (WP.mono (exponentiate_cond_ok E₄ hbase hbytes hM1 (by rw [T₄]; exact T) (by rw [One₄, one]))
    fun u₇ ⟨E₇, F₇, K₇, Y₇⟩ => ?_)
  rw [X₄, W₄, T₄] at Y₇
  rw [sp₄] at F₇
  obtain A₇ : u₇.mem.readW (off base 144) 32 = cmask (decide (x < M)) := by
    obtain a₇ : u₇.mem.readW (off base 144) 32 = u₄.mem.readW (off base 144) 32 := by
      simp only [Mem.readW]
      rw [frame_read F₇ R nw' (by omega_using [f7, e1, e5]) (d := 144) (k := 4) (by omega_using [f7, wl]) (.inr ⟨by decide, by omega_using [e1]⟩)]
    rw [a₇, A₄]
  -- The result cleared unless the input was accepted, and written out.
  refine WP.seq (WP.mono (maskOut_ok E₇.pi (c := decide (x < M)) A₇) fun u₈ ⟨O₈, V₈, K₈⟩ => ?_)
  obtain h₈ := E₇.pi.keep K₈ (by decide) (by decide) (O₈.mono (by omega_using []) (by omega_using [f7, e2, e5]))
  refine WP.mono (write_any_ok h₈) fun t ⟨B, Ax, Ft, Kt⟩ => ⟨?_, ?_, ?_, ?_⟩
  · intro hT fit
    obtain V := Y₇ hT
    rw [V] at V₈
    obtain fitv : val32 u₈.mem base (numAt len 2) (nw len) < 2 ^ (8 * len) := by
      rw [V₈]; split
      · exact Nat.lt_trans (Nat.mod_lt _ (by omega_using [odd])) fit
      · exact Nat.two_pow_pos _
    rw [B fitv, V₈]; simp only [decide_eq_true_eq]
  · have a₈ : u₈.mem.readW (off base PublicFn.acceptanceOffset) 32 = cmask (decide (x < M)) := by
      rw [← A₇]
      exact BitVec.eq_of_toNat_eq (O₈.w32 (.inl (by simp only [PublicFn.acceptanceOffset]; omega_using [e2])) (by
        simp only [PublicFn.acceptanceOffset]; omega_using []))
    rw [Ax, a₈]
    cases decide (x < M) <;> rfl
  · have G₄ := ((outside_frame S₄ (by omega_using [hbytes])).mono (rs' := [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), len⟩,
      below (s.gpr .esp) 96]) (by simp))
    obtain G₇ : Frame [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), len⟩, below (s.gpr .esp) 96] u₄.mem u₇.mem := by
      refine F₇.sub fun r hr => ?_
      simp only [Chg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., sub_off (by omega_using []) (by omega_using [f7, wl])⟩
      · exact ⟨_, List.mem_cons_self .., sub_off (by omega_using [e1]) (by omega_using [f7, e1, e5])⟩
      · exact ⟨below (s.gpr .esp) 96, by simp, fun _ h => h⟩
    obtain G₈ := ((outside_frame (O₈.mono (o' := 16) (n' := bytes - 16) (by omega_using [e2]) (by omega_using [f7, e2, e5])) (by omega_using [hbytes])).mono
      (rs' := [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), len⟩, below (s.gpr .esp) 96]) (by simp))
    exact ((G₄.trans G₇).trans G₈).trans (Ft.mono (by simp))
  · exact ((K₁₄.trans K₇).trans (K₈.mono (by decide))).trans (Kt.mono (by decide))

end VG.Proof.Bignum.X86.PrecomputedRt

end

/-! # Precomputed public RSA at a run-time width, from the values to the result

`sized`: the values copied in, checked, and the operation or the failure
(`sized_ok`), as the contract's postcondition says of every modulus whose
values `pre` holds (`Post`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputedRt

open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt
open VG.Impl.Bignum.X86.PrecomputedRt VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt
open VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicRt VG.Proof.Bignum.X86.PublicContext

/-- `PrecomputedPost`, with the stack below `sp` changed. -/
def Post (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (mem : Mem) (t : State) : Prop :=
  (∀ nB : List Byte, nB.length = len →
    Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt mem (byteAddr (args 2)) (2 * Spec.Rsa.modulusWords len)) →
    Spec.Rsa.written t.mem (byteAddr (args 0)) len (t.gpr .eax)
      (Spec.Rsa.publicOpChecked nB (Spec.Rsa.bytesAt mem (byteAddr (args 4)) (args 5).toNat)
        (Spec.Rsa.bytesAt mem (byteAddr (args 6)) len))) ∧
  Frame [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), len⟩, below sp 96] mem t.mem

theorem Post.of_old {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {sp : BitVec 32} {mem : Mem}
    {t : State} (P : PrecomputedPost base bytes len args mem t) : Post base bytes len args sp mem t :=
  ⟨P.1, P.2.mono (by simp)⟩

theorem val32_eq_wv (m : Mem) (P : Addr) (d W : Nat) : val32 m P d (2 * W) = wv m P d W := by
  rw [← VG.Proof.Dsa.X86.Pow.read_eq_val32, ← VG.Proof.Bignum.read_eq_wv, show 4 * (2 * W) = 8 * W by omega_using []]

theorem _root_.VG.Proof.Bignum.X86.PrecomputedInputs.pre {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PrecomputedInputs base bytes len args s) : PreIn base bytes len args s :=
  ⟨by have := h.preFit; simp only [wb]; omega_using [this], by have := h.preRead; simpa only [wb,
    show 2 * (8 * Spec.Rsa.modulusWords len) = 16 * Spec.Rsa.modulusWords len by omega_using []] using this,
    by have := h.preApart; simpa only [wb,
    show 2 * (8 * Spec.Rsa.modulusWords len) = 16 * Spec.Rsa.modulusWords len by omega_using []] using this⟩

theorem sized_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PrecomputedInputs base bytes len args s) (X : Room base bytes args s)
    (E : val32 s.mem base 128 2 = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat))
    (validE : Spec.Rsa.exponentValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)) = true) :
    WP isa PrecomputedRt.sized s fun t => Post base bytes len args (s.gpr .esp) s.mem t ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have hr := h.rt
  have P := h.pre
  have dims := hr.dimensions
  have nw' := hr.scratch.nowrap
  obtain wbe := wb_eq len
  obtain f7 := hr.fits (j := 7) (by decide)
  obtain wl := wb_ge h.lower
  obtain e3 : numAt len 3 = 256 + 3 * wb len := by simp only [numAt, numOff] <;> omega
  obtain e4 : numAt len 4 = 256 + 4 * wb len := by simp only [numAt, numOff] <;> omega
  obtain e5 : numAt len 5 = 256 + 5 * wb len := by simp only [numAt, numOff] <;> omega
  obtain n0 : numAt len 0 = 256 := by simp [numAt, numOff]
  have h256 : numOff = 256 := rfl
  unfold PrecomputedRt.sized
  refine WP.seq (WP.mono (importKey_ok hr P) fun u ⟨V0, V4, V3, O₁, K₁⟩ => ?_)
  obtain O₁' : Outside base 0 bytes s.mem u.mem := O₁.mono (by omega_using []) (by omega_using [f7, e5, h256])
  obtain hu := h.keep K₁ (by decide) (by decide) O₁'
  refine WP.seq (WP.mono (checks_ok hu.rt V3) fun v ⟨Z, O₂, K₂⟩ => ?_)
  simp only [checkOffset] at O₂
  obtain O₂' : Outside base 0 bytes u.mem v.mem := O₂.mono (by omega_using []) (by omega_using [f7, wl])
  obtain hv := hu.keep K₂ (by decide) (by decide) O₂'
  obtain Osv : Outside base 16 (bytes - 16) s.mem v.mem :=
    (O₁.mono (by omega_using [h256]) (by omega_using [f7, e5, h256])).trans (O₂.mono (by omega_using []) (by omega_using [f7, wl]))
  obtain Osv0 : Outside base 0 bytes s.mem v.mem := O₁'.trans O₂'
  obtain W := scratch_words Osv0 (by omega_using [nw']) (n := 2 * Spec.Rsa.modulusWords len) (by omega_using [dims])
    (by simpa only [show 8 * (2 * Spec.Rsa.modulusWords len) = 16 * Spec.Rsa.modulusWords len by omega_using []] using h.preApart)
  obtain Ksv : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s v := (K₁.mono (by decide)).trans (K₂.mono (by decide))
  obtain uv : ∀ j, j ≤ 4 → val32 v.mem base (numAt len j) (nw len) = val32 u.mem base (numAt len j) (nw len) :=
    fun j hj => VG.Proof.Mont.Outside.val32 O₂ (.inr (by simp only [numAt, numOff]; omega_using [])) (by
      have := (hr.fits (j := j) (by omega_using [hj])).1; simp only [nw, wb] at *; omega_using [nw', this])
  -- The values, as the modulus a key's values give.
  set M := val32 s.mem (byteAddr (args 2)) 0 (nw len) with hM
  set T := val32 s.mem (byteAddr (args 2)) (wb len) (nw len) with hT
  obtain key : ∀ nB : List Byte, nB.length = len →
      Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt s.mem (byteAddr (args 2)) (2 * Spec.Rsa.modulusWords len)) →
      Spec.Rsa.modulusValid (Spec.Rsa.os2ip nB) len = true ∧ M = Spec.Rsa.os2ip nB ∧
        T = 2 ^ (32 * nw len) * 2 ^ (32 * nw len) % M := by
    intro nB length k
    obtain ⟨valid, modulus, power⟩ := pre_of_some length h.lower k
    obtain mW : M = Spec.Rsa.os2ip nB := by rw [hM, val32_eq_wv]; exact modulus
    refine ⟨valid, mW, ?_⟩
    rw [hT, show wb len = 8 * ((len + 7) / 8) from rfl, val32_eq_wv]
    show wv s.mem _ (8 * ((len + 7) / 8)) ((len + 7) / 8) = _
    rw [power, mW, ← Nat.pow_add]
    congr 2
    simp only [nw, Spec.Rsa.modulusWords]
    omega_using []
  refine WP.ite (!Accepted M T) (by show v.zf = _; rw [Z, V0, V4]) ?_ ?_
  · intro bad
    obtain failed : ∀ nB : List Byte, nB.length = len →
        Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt v.mem (byteAddr (args 2)) (2 * Spec.Rsa.modulusWords len)) →
        Spec.Rsa.publicOpChecked nB (Spec.Rsa.bytesAt v.mem (byteAddr (args 4)) (args 5).toNat)
          (Spec.Rsa.bytesAt v.mem (byteAddr (args 6)) len) = none := by
      intro nB length kv
      rw [W] at kv
      obtain ⟨valid, mW, tW⟩ := key nB length kv
      obtain facts := valid_facts valid h.lower
      obtain acc : Accepted M T = true := by
        simp only [Accepted, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by omega_using [mW, facts], by rw [tW]; exact Nat.mod_lt _ (by omega_using [mW, facts])⟩, by omega_using [mW, facts]⟩
      rw [acc] at bad
      cases bad
    refine WP.mono (precomputedFailure_post hv failed) fun t ⟨Pt, Kt⟩ => ⟨Post.of_old ?_, Ksv.trans Kt⟩
    exact precomputedPost_compose h Osv Pt
  · intro good
    obtain acc : Accepted M T = true := by simpa using good
    simp only [Accepted, Bool.and_eq_true, decide_eq_true_eq] at acc
    obtain ⟨⟨hM1, hTM⟩, odd⟩ := acc
    obtain EB := scratch_bytes Osv0 (by have := h.eBound; have := h.upper; omega_using []) h.eApart
    obtain XB := scratch_bytes Osv0 (by have := h.upper; omega_using [dims]) h.inApart
    obtain spv : v.gpr .esp = s.gpr .esp := Ksv.1 _ (by decide)
    obtain Wv : val32 v.mem base 128 2 = val32 s.mem base 128 2 := by
      rw [VG.Proof.Mont.Outside.val32 O₂ (.inl (by decide)) (by decide), O₁.val32 (.inl (by decide)) (by decide)]
    refine WP.mono (applyInput_ok hv.rt X.hbase X.hbytes (by rw [spv]; exact X.room) (by rw [spv]; exact X.top)
      (M := M) (x := Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 6)) len))
      (e := Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat))
      (by rw [uv 0 (by decide), V0]) odd hM1 (by rw [uv 4 (by decide), V4]; exact hTM)
      (by rw [uv 3 (by decide), V3]) (by rw [Wv, E]) (by rw [XB])) fun t ⟨B, Ax, F, Kt⟩ => ⟨⟨?_, ?_⟩, Ksv.trans Kt⟩
    · intro nB length k
      obtain ⟨valid, mW, tW⟩ := key nB length k
      obtain fit : M < 2 ^ (8 * len) := by
        obtain B := os2ip_lt nB
        rw [length, pow256_eq] at B
        rw [mW]; exact B
      obtain Bv := B (by rw [uv 4 (by decide), V4]; exact tW) fit
      refine publicOutput_written length valid validE ?_ ?_
      · rw [Bv, powMod_eq, ← mW]
        split <;> simp_all only [i2osp_zero']
      · rw [Ax, ← mW]
    · rw [spv] at F
      exact ((outside_frame Osv (by omega_using [nw'])).mono (by simp)).trans F

end VG.Proof.Bignum.X86.PrecomputedRt

end

/-! # Functional correctness and cdecl preservation of precomputed public RSA at a run-time width

The exponent saved (`valid_ok`) and checked (`body_ok`) around `sized`, from
the entry, which saves the callee-saved registers in the working space, to
their restore (`operation_ok`), with the 96 bytes of stack below `esp` that
the calls use (`TopABI`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputedRt

open VG VG.X86 VG.X86.Wp VG.X86.Spill VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicContext
open VG.Proof.Bignum.X86.PublicRt (Room frame_saved frame_full ret_below)
open VG.Proof.Dsa.X86 (argumentPointer)

theorem Post.compose {s u t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {sp : BitVec 32}
    (h : PrecomputedInputs base bytes len args s) (O : Outside base 16 (bytes - 16) s.mem u.mem)
    (P : Post base bytes len args sp u.mem t) : Post base bytes len args sp s.mem t := by
  have nw := h.scratch.nowrap
  have sz := h.space
  have size := size_eq (Spec.Rsa.modulusWords len)
  have Os : Outside base 0 bytes s.mem u.mem := O.mono (by omega_using []) (by omega_using [sz, size])
  have W := scratch_words Os (by omega_using [nw]) (n := 2 * Spec.Rsa.modulusWords len) (by omega)
    (by simpa only [show 8 * (2 * Spec.Rsa.modulusWords len) = 16 * Spec.Rsa.modulusWords len by omega_using []] using h.preApart)
  have E := scratch_bytes Os (by have := h.eBound; have := h.upper; omega_using []) h.eApart
  have X := scratch_bytes Os (by have := h.upper; omega_using [this]) h.inApart
  refine ⟨?_, ((outside_frame O (by omega_using [nw])).mono (by simp)).trans P.2⟩
  intro nB length key
  have R := P.1 nB length (by rw [W]; exact key)
  rw [E, X] at R
  exact R

theorem valid_ok {s : State} {base : Addr} {bytes len e : Nat} {args : Nat → BitVec 32}
    (h : PrecomputedInputs base bytes len args s) (X : Room base bytes args s)
    (exponent : e = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat))
    (validE : Spec.Rsa.exponentValid e = true)
    (he : e < 2 ^ 33) (lo : s.gpr .ebx = BitVec.ofNat 32 (e % 2 ^ 32))
    (hi : s.gpr .edx = BitVec.ofNat 32 (VG.Proof.Bignum.exponentHigh e)) :
    WP isa PrecomputedRt.valid s fun t => Post base bytes len args (s.gpr .esp) s.mem t ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have sz := size_eq (Spec.Rsa.modulusWords len)
  have space := h.space
  have nw := h.scratch.nowrap
  unfold PrecomputedRt.valid
  refine WP.seq (WP.mono (saveExponent_ok h.scratch (by omega_using [sz, space]) he lo hi) fun v ⟨E, O, K⟩ => ?_)
  have O' : Outside base 0 bytes s.mem v.mem := O.mono (by omega_using []) (by omega_using [sz, space])
  have hv := h.keep K (by decide) (by decide) O'
  have EB := scratch_bytes O' (by have := h.eBound; have := h.upper; omega_using []) h.eApart
  have sp : v.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  refine WP.mono (sized_ok hv (X.keep K (by decide)) (by rw [E, EB, ← exponent])
    (by rw [EB, ← exponent]; exact validE)) fun t ⟨P, Kt⟩ => ?_
  rw [sp] at P
  exact ⟨Post.compose h (O.mono (by omega_using []) (by omega_using [sz, space])) P, (K.mono (by decide)).trans Kt⟩

theorem body_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PrecomputedInputs base bytes len args s) (X : Room base bytes args s) :
    WP isa PrecomputedRt.body s fun t => Post base bytes len args (s.gpr .esp) s.mem t ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  unfold PrecomputedRt.body
  refine WP.seq (WP.mono (precomputedExponentScan_ok h) fun u ⟨E, Lo, Hi, M, K⟩ => ?_)
  refine WP.seq (WP.mono (exponentFlag_ok _ E) fun v ⟨Z, Mv, Kv⟩ => ?_)
  have Ms : v.mem = s.mem := Mv.trans M
  have Ks : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s v := K.trans (Kv.mono (by decide))
  have hv := h.keep Ks (by decide) (by decide) (by rw [Ms]; exact Outside.refl _ _ _ _)
  have sp : v.gpr .esp = s.gpr .esp := Ks.1 _ (by decide)
  refine WP.ite (!Spec.Rsa.exponentValid
    (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat))) Z ?_ ?_
  · intro bad
    have invalid : Spec.Rsa.exponentValid
        (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)) = false := by simpa using bad
    refine WP.mono (precomputedFailure_post hv (by
      intro nB _ _
      simp only [Ms, Spec.Rsa.publicOpChecked, invalid, Bool.false_eq_true, ite_false])) fun t ⟨P, T⟩ => ?_
    exact ⟨Post.of_old (by simpa only [Ms] using P), Ks.trans T⟩
  · intro good
    have valid : Spec.Rsa.exponentValid
        (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)) = true := by simpa using good
    have bound : Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat) < 2 ^ 33 := by
      have H := valid
      simp only [Spec.Rsa.exponentValid, Bool.and_eq_true, decide_eq_true_eq] at H
      exact H.2
    refine WP.mono (valid_ok hv (X.keep Ks (by decide)) (by rw [Ms]) valid bound
      ((Kv.1 .ebx (by decide)).trans Lo) ((Kv.1 .edx (by decide)).trans Hi)) fun t ⟨R, T⟩ => ?_
    rw [Ms, sp] at R
    exact ⟨R, Ks.trans T⟩

/-- The contract's resources with 96 bytes of stack. -/
structure TopABI (s : State) : Prop where
  abi : PrecomputedABI s
  room : CallRoom (s.gpr .esp) (argumentPointer s 8) ((arg s 9).toNat * 8)
  outArgs : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argAddr s 0, 40⟩

theorem topABI_of {s : State} (h : (Proof.Rsa.publicPrecomputedCheckedContract abi 96).pre s) : TopABI s := by
  sig_pre [Proof.Rsa.publicPrecomputedCheckedContract, Proof.Rsa.publicPrecomputedSig, abi, argSlots, argVal,
    argBytes, stackBelow] at h
  sig_split h
  have low : 96 ≤ (s.gpr .esp).toNat := by with_reducible assumption
  have bs : Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - 96#64, 96⟩
      ⟨argumentPointer s 8, (arg s 9).toNat * 8⟩ := by with_reducible assumption
  refine ⟨?_, ⟨low, ?_⟩, by with_reducible assumption⟩
  · constructor <;> first
      | with_reducible assumption
      | omega
      | exact bs.sub_left (VG.X86.Taint.below_sub (by decide) (by decide))
  · simp only [below]
    rw [VG.X86.Taint.sub_setWidth low]
    exact bs

theorem operation_ok {s : State} (A : TopABI s) :
    WP isa PrecomputedRt.code s fun t =>
      (∀ nB : List Byte, nB.length = (arg s 1).toNat →
        Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt s.mem (argumentPointer s 2) (arg s 3).toNat) →
        Spec.Rsa.written t.mem (argumentPointer s 0) (arg s 1).toNat (t.gpr .eax)
          (Spec.Rsa.publicOpChecked nB
            (Spec.Rsa.bytesAt s.mem (argumentPointer s 4) (arg s 5).toNat)
            (Spec.Rsa.bytesAt s.mem (argumentPointer s 6) (arg s 1).toNat))) ∧ abiPreserved s t := by
  refine WP.of_fp (show noFp PrecomputedRt.code = true by lit_decide) ?_
  have B := A.abi
  have low : 16 ≤ (arg s 9).toNat * 8 := by have := B.used; omega_using [this]
  have high : (arg s 9).toNat * 8 ≤ 2 ^ 64 := by have := B.scratchBound; omega_using []
  unfold PrecomputedRt.code
  refine WP.seq (WP.mono (precomputedInstalled_ok B) fun u ⟨I, S, K, O⟩ => ?_)
  have espu : u.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  have X : Room (argumentPointer s 8) ((arg s 9).toNat * 8) (arg s) u :=
    ⟨(PublicRt.setWidth_toNat _).symm, rfl, by rw [espu]; exact A.room, by rw [espu]; exact B.stackBound⟩
  refine WP.seq (WP.mono (body_ok I X) fun v ⟨⟨V, F⟩, Kv⟩ => ?_)
  rw [espu] at F
  have Saved := frame_saved F I.outApart low high A.room.apart S
  have Whole : Frame [⟨argumentPointer s 8, (arg s 9).toNat * 8⟩,
      ⟨argumentPointer s 0, (arg s 1).toNat⟩, below (s.gpr .esp) 96] s.mem v.mem := by
    have Start := outside_frame O (by omega_using [])
    simp only [BitVec.add_zero] at Start
    exact (Start.mono (by intro r hr; simp only [List.mem_singleton] at hr; subst r; simp)).trans
      (frame_full F low)
  have Ret : v.mem.readW ((s.gpr .esp).setWidth 64) 32 =
      s.mem.readW ((s.gpr .esp).setWidth 64) 32 := by
    apply Whole.readW (Region.contains_self _ 4) ?_ (by decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact B.retScratch
    · exact B.retOut
    · exact ret_below A.room.low
  refine WP.mono (entryRestore_ok (I.scratch.of_keeps Kv (by decide) (by decide)) low Saved) fun t R hbp => ?_
  refine ⟨?_, publicRestored_abi R ((Kv.1 _ (by decide)).trans (K.1 _ (by decide))) hbp Ret⟩
  intro nB length key
  rw [R.mem, R.other .eax (by decide)]
  have W := scratch_words O high (n := (arg s 3).toNat)
    (by have := B.preBound; omega_using []) (by simpa only [Nat.mul_comm] using B.preScratch)
  have EB := scratch_bytes O (by have := (arg s 5).isLt; omega_using []) B.eScratch
  have XB := scratch_bytes (p := argumentPointer s 6) (len := (arg s 1).toNat) O (by have := B.lengths.2; omega_using [])
    (by rw [← B.inLength]; exact B.inScratch)
  have keyU : Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt u.mem (byteAddr (arg s 2))
      (2 * Spec.Rsa.modulusWords (arg s 1).toNat)) := by
    change Spec.Rsa.publicPrecompute nB = some (Spec.Rsa.wordsAt u.mem (argumentPointer s 2)
      (Spec.Rsa.precomputedWords (arg s 1).toNat))
    rw [← B.preLength, W]
    exact key
  have Result := V nB length keyU
  change Spec.Rsa.written v.mem (argumentPointer s 0) (arg s 1).toNat (v.gpr .eax)
    (Spec.Rsa.publicOpChecked nB (Spec.Rsa.bytesAt u.mem (argumentPointer s 4) (arg s 5).toNat)
      (Spec.Rsa.bytesAt u.mem (argumentPointer s 6) (arg s 1).toNat)) at Result
  rw [EB, XB] at Result
  exact Result

theorem correct (s : State) (h : (Proof.Rsa.publicPrecomputedCheckedContract abi 96).pre s) :
    ∃ trace t, Exec isa PrecomputedRt.code s trace t ∧ abiPreserved s t ∧
      (Proof.Rsa.publicPrecomputedCheckedContract abi 96).post s t := by
  obtain ⟨trace, t, E, V, A⟩ := operation_ok (topABI_of h)
  refine ⟨trace, t, E, A, ?_⟩
  sig_post [Proof.Rsa.publicPrecomputedCheckedContract, Proof.Rsa.publicPrecomputedSig, abi, argSlots, argVal,
    argBytes]
  rw [BitVec.setWidth_append_eq_right]
  exact V

end VG.Proof.Bignum.X86.PrecomputedRt
