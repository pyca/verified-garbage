module

public import VerifiedGarbage.Impl.Bignum.X86.PublicFn
public import VerifiedGarbage.Proof.Bignum.ExponentCheckMath
public import VerifiedGarbage.Proof.Bignum.ExponentWords
public import VerifiedGarbage.Proof.Bignum.MemoryFrame
public import VerifiedGarbage.Proof.Bignum.Octets
public import VerifiedGarbage.Proof.Bignum.PublicWritten
public import VerifiedGarbage.Proof.Bignum.Words
public import VerifiedGarbage.Proof.Bignum.X86.ModulusCheck
public import VerifiedGarbage.Proof.Bignum.X86.PublicArgs
public import VerifiedGarbage.Proof.Bignum.X86.PublicCall
public import VerifiedGarbage.Proof.Bignum.X86.PublicFailure
public import VerifiedGarbage.Proof.Bignum.X86.PublicLayout
public import VerifiedGarbage.Proof.Bignum.X86.PublicReturn
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Exponentiate
public import VerifiedGarbage.Proof.Bignum.X86.ReverseBytes
public import VerifiedGarbage.Proof.Dsa.X86.VerifyingABI
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Mont.X86.Inverse
public import VerifiedGarbage.Proof.Mont.X86.Words
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Weierstrass.PointContract
public import VerifiedGarbage.Spec.Rsa
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.RsaKeyGen
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.X86.Isa
import VerifiedGarbage.Impl.Bignum.X86.PublicContext
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.X86.ExponentCheck
import VerifiedGarbage.Proof.Bignum.X86.PublicEntry
import VerifiedGarbage.Proof.Dsa.X86.ABIResources
import VerifiedGarbage.Proof.Dsa.X86.StackArgument
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Weierstrass.X86.CallOps


/-! # The setup of public RSA at a run-time width

The modulus and the input read, the input's acceptance kept as a mask at
144 and `-M⁻¹ mod 2³²` at 152 (`setup_ok`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PublicRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86 VG.Proof.Mont.X86.Dynamic

/-- The acceptance mask and the inverse. -/
theorem setup_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : RtIn base bytes len args s) {c : Bool} (hc : s.gpr .ecx = cmask c)
    (hodd : val32 s.mem base numOff (nw len) % 2 = 1) :
    WP isa (.block (([.store (sc PublicFn.acceptanceOffset) .ecx] : List Instr) ++ VG.Impl.Mont.X86.Dynamic.setupInverse numOff invOff)) s fun t =>
      t.mem.readW (off base PublicFn.acceptanceOffset) 32 = cmask c ∧
      (val32 s.mem base numOff (nw len) * w32 t.mem base invOff + 1) % 2 ^ 32 = 0 ∧
      Outside base PublicFn.acceptanceOffset 12 s.mem t.mem ∧ Keeps clob s t := by
  have nw' := h.scratch.nowrap
  have f0 := (h.fits (j := 0) (by decide)).1
  have dims := h.dimensions
  have n0 : numAt len 0 = 256 := by simp [numAt, numOff]
  have wbe := wb_eq len
  rw [n0] at f0
  have b264 : 264 ≤ bytes := by have := dims.1; simp only [wb] at f0; omega_using [f0, dims]
  simp only [List.cons_append, List.nil_append, PublicFn.acceptanceOffset] at *
  refine wp_storeS (h.scratch.ea (d := 144) (by omega_using [f0])) (h.scratch.write (d := 144) (n := 4) (by omega_using [f0]))
    fun u m => ?_
  have hu : Scr u base bytes := h.scratch.of_keeps (m.keeps []) (by decide) (by decide)
  have O₁ : Outside base 144 4 s.mem u.mem := by rw [m.mem]; exact writeW32_outside _ _ _ (by omega_using [])
  have w₁ : w32 u.mem base numOff = w32 s.mem base numOff :=
    Outside.w32 O₁ (by simp only [numOff]; omega_using []) (by simp only [numOff]; omega_using [])
  have hodd' : w32 u.mem base numOff % 2 = 1 := by
    rw [w₁]
    obtain ⟨k, hk⟩ : ∃ k, nw len = k + 1 := ⟨nw len - 1, by simp only [nw]; omega_using [dims]⟩
    rw [hk, val32_parity] at hodd; exact hodd
  refine WP.mono (setupInverse_ok hu (mo := numOff) (inv := invOff) (by simp only [numOff]; omega_using [b264]) (by simp only [invOff]; omega_using [f0]) hodd')
    fun t ⟨I, O₂, K⟩ => ⟨?_, ?_, ?_, (m.keeps _).trans K⟩
  · have a₂ : t.mem.readW (off base 144) 32 = u.mem.readW (off base 144) 32 :=
      BitVec.eq_of_toNat_eq (Outside.w32 O₂ (by simp only [invOff]; omega_using []) (by omega_using []))
    rw [a₂, m.mem, Mem.readW_writeW_self32, hc]
  · rw [w₁] at I
    obtain ⟨k, hk⟩ : ∃ k, nw len = k + 1 := ⟨nw len - 1, by simp only [nw]; omega_using [dims]⟩
    rw [hk, val32, Nat.add_mul, Nat.mul_assoc, Nat.add_right_comm, Nat.add_mul_mod_self_left]
    exact I
  · exact (O₁.mono (by decide) (by decide)).trans (O₂.mono (by simp [invOff]) (by simp [invOff]))

end VG.Proof.Bignum.X86.PublicRt

end

/-! ### `Bignum.X86.PublicExponentArgs`, which this module and modules that import it used -/

section

/-! # Scan the public exponent supplied through the cdecl argument slots -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.X86.Wp VG.Impl.Bignum.X86 VG.Proof.Mont.X86

theorem exponentFlag_ok {s : State} (b : Bool)
    (value : s.gpr .eax = BitVec.ofNat 32 b.toNat) :
    WP isa (.block [.alu .cmp .eax (.imm 0)]) s fun t =>
      t.zf = some (!b) ∧ t.mem = s.mem ∧ Keeps [] s t := by
  refine wp_cmpS rfl fun t F Z => WP.block_nil ?_
  refine ⟨?_, F.mem, F.keeps []⟩
  rw [Z, value]
  cases b <;> rfl

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PublicControls`, which this module and modules that import it used -/

section

/-! # Save a validated exponent and derive the public limb count -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.X86.Wp VG.Impl.Bignum.X86 VG.Proof.Mont VG.Proof.Mont.X86

theorem saveExponent_ok {s : State} {base : Addr} {bytes e : Nat}
    (hs : Scr s base bytes) (hb : 136 ≤ bytes) (he : e < 2 ^ 33)
    (lo : s.gpr .ebx = BitVec.ofNat 32 (e % 2 ^ 32))
    (hi : s.gpr .edx = BitVec.ofNat 32 (exponentHigh e)) :
    WP isa (.block PublicFn.saveExponent) s fun t =>
      val32 t.mem base 128 2 = e ∧ Outside base 128 8 s.mem t.mem ∧ Keeps [] s t := by
  unfold PublicFn.saveExponent
  refine wp_storeS (hs.ea (by omega_using [hb])) (hs.write (by omega_using [hb])) fun u A => ?_
  have hu := hs.of_keeps (A.keeps []) (by decide)
  refine wp_storeS (hu.ea (by omega_using [hb])) (hu.write (by omega_using [hb])) fun t B => WP.block_nil ?_
  have Oa : Outside base 128 4 s.mem u.mem := by rw [A.mem]; exact writeW32_outside _ _ _ (by decide)
  have Ob : Outside base 132 4 u.mem t.mem := by rw [B.mem]; exact writeW32_outside _ _ _ (by decide)
  refine ⟨?_, (Oa.mono (by omega_using []) (by omega_using [])).trans (Ob.mono (by omega_using []) (by omega_using [])),
    (A.keeps []).trans (B.keeps [])⟩
  have low : w32 t.mem base 128 = e % 2 ^ 32 := by
    rw [Outside.w32 Ob (.inl (by decide)) (by decide), A.mem, w32_write_self, lo, BitVec.toNat_ofNat,
      Nat.mod_mod]
  have high : w32 t.mem base 132 = e / 2 ^ 32 := by
    rw [B.mem, w32_write_self, A.gpr, hi, BitVec.toNat_ofNat]
    unfold exponentHigh
    omega_using [he]
  simp only [val32, Nat.mul_zero, Nat.add_zero]
  change w32 t.mem base 128 + 2 ^ 32 * w32 t.mem base 132 = e
  rw [low, high]
  omega_using []

end VG.Proof.Bignum.X86

end

end

/-! # The room for the calls of public RSA at a run-time width

The room for the multiplications' calls below `esp` (`Room`), which the
contract's 96 bytes of stack give.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PublicRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicContext
open VG.Proof.Dsa.X86 (argumentPointer)

/-- What the calls need beyond `PublicInputs`. -/
structure Room (base : Addr) (bytes : Nat) (args : Nat → BitVec 32) (s : State) : Prop where
  hbase : (args 8).toNat = base.toNat
  hbytes : bytes = (args 9).toNat * 8
  room : CallRoom (s.gpr .esp) base bytes
  top : (s.gpr .esp).toNat + 44 ≤ 2 ^ 32

theorem Room.keep {base : Addr} {bytes : Nat} {args : Nat → BitVec 32} {s t : State} (X : Room base bytes args s)
    {regs : List Reg} (K : Keeps regs s t) (sp : .esp ∉ regs) : Room base bytes args t :=
  ⟨X.hbase, X.hbytes, by rw [K.1 _ sp]; exact X.room, by rw [K.1 _ sp]; exact X.top⟩

end VG.Proof.Bignum.X86.PublicRt
