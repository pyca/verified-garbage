module

public import VerifiedGarbage.Impl.Bignum.X86.ExponentCheck
public import VerifiedGarbage.Impl.Bignum.X86.PublicFn
public import VerifiedGarbage.Proof.Bignum.ExponentCheckMath
public import VerifiedGarbage.Proof.Bignum.ExponentTestMath
public import VerifiedGarbage.Proof.Bignum.ExponentWords
public import VerifiedGarbage.Proof.Bignum.MemoryFrame
public import VerifiedGarbage.Proof.Bignum.Octets
public import VerifiedGarbage.Proof.Bignum.PublicWritten
public import VerifiedGarbage.Proof.Bignum.Words
public import VerifiedGarbage.Proof.Bignum.X86.ExponentScan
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
import VerifiedGarbage.Proof.Bignum.X86.PublicSave
import VerifiedGarbage.Proof.Dsa.X86.ABIResources
import VerifiedGarbage.Proof.Dsa.X86.StackArgument
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Weierstrass.X86.CallOps
import VerifiedGarbage.Spec.Weierstrass


/-! ### `Bignum.X86.ExponentTest`, which this module and modules that import it used -/

section

/-! ### `Bignum.X86.ExponentTests`, which this module and modules that import it used -/

section

/-! # Test the public exponent's upper bound, parity and lower bound -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.X86.Wp VG.Impl.Bignum.X86 VG.Proof.Mont.X86

theorem exponentBoundsTest_ok (s : State) :
    WP isa (.block exponentBoundsTest) s fun t =>
      t.zf = some (exponentBounds (s.gpr .ebx) (s.gpr .edx)) ∧
      t.mem = s.mem ∧ Keeps [.ebp, .eax] s t := by
  unfold exponentBoundsTest
  refine wp_movS rfl fun s1 a _ => ?_
  refine wp_shr (by decide) fun s2 b _ => ?_
  refine wp_movS rfl fun s3 c _ => ?_
  refine wp_logicS (.inl rfl) rfl fun s4 d => ?_
  refine wp_logicS (.inr rfl) rfl fun s5 e => ?_
  refine wp_orS rfl fun s6 f => ?_
  refine wp_cmpS rfl fun t g z => WP.block_nil ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [z, f.gpr, e.other .ebp (by decide), d.other .ebp (by decide),
      c.other .ebp (by decide), b.gpr, a.gpr, e.gpr, d.gpr, c.gpr,
      b.other .ebx (by decide), a.other .ebx (by decide)]
    simp only [exponentBounds, ite_true, show AluOp.xor ≠ AluOp.and by decide,
      ite_false, BitVec.ofNat_eq_ofNat, BitVec.sub_zero]
  · rw [g.mem, f.mem, e.mem, d.mem, c.mem, b.mem, a.mem]
  · exact ((((((a.keeps.mono (by decide)).widen b.keeps).widen c.keeps).widen d.keeps).widen
      e.keeps).widen f.keeps).trans (g.keeps _)

theorem exponentOneTest_ok (s : State) :
    WP isa (.block exponentOneTest) s fun t =>
      t.zf = some (exponentIsOne (s.gpr .ebx) (s.gpr .edx)) ∧
      t.mem = s.mem ∧ Keeps [.ebp, .eax] s t := by
  unfold exponentOneTest
  refine wp_movS rfl fun s1 a _ => ?_
  refine wp_logicS (.inr rfl) rfl fun s2 b => ?_
  refine wp_orS rfl fun s3 c => ?_
  refine wp_cmpS rfl fun t d z => WP.block_nil ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [z, c.gpr, b.gpr, a.gpr, b.other .edx (by decide), a.other .edx (by decide)]
    simp only [exponentIsOne, show AluOp.xor ≠ AluOp.and by decide,
      ite_false, BitVec.ofNat_eq_ofNat, BitVec.sub_zero]
  · rw [d.mem, c.mem, b.mem, a.mem]
  · exact (((a.keeps.mono (by decide)).widen b.keeps).widen c.keeps).trans (d.keeps _)

theorem exponentResult_ok (s : State) (b : Bool) :
    WP isa (exponentResult b) s fun t => t.gpr .eax = BitVec.ofNat 32 b.toNat ∧
      t.mem = s.mem ∧ Keeps [.ebp, .eax] s t := by
  unfold exponentResult
  refine wp_movS rfl fun t h _ => WP.block_nil ?_
  exact ⟨h.gpr, h.mem, h.keeps.mono (by decide)⟩

end VG.Proof.Bignum.X86

end

end

/-! # The public-exponent decision matches the shared RSA limits exactly -/

@[expose] public section

namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont.X86

theorem exponentTest_ok (s : State) :
    WP isa exponentTest s fun t =>
      t.gpr .eax = BitVec.ofNat 32
        (exponentBounds (s.gpr .ebx) (s.gpr .edx) && !exponentIsOne (s.gpr .ebx) (s.gpr .edx)).toNat ∧
      t.mem = s.mem ∧ Keeps [.ebp, .eax] s t := by
  rw [exponentTest, WP.seq_iff]
  refine WP.mono (exponentBoundsTest_ok s) ?_
  rintro u ⟨zero, memU, restU⟩
  refine WP.ite (exponentBounds (s.gpr .ebx) (s.gpr .edx)) zero ?_ ?_
  · intro bounds
    rw [WP.seq_iff]
    refine WP.mono (exponentOneTest_ok u) ?_
    rintro v ⟨one, memV, restV⟩
    rw [restU.1 .ebx (by decide), restU.1 .edx (by decide)] at one
    refine WP.ite (exponentIsOne (s.gpr .ebx) (s.gpr .edx)) one ?_ ?_
    · intro invalid
      refine WP.mono (exponentResult_ok v false) ?_
      rintro t ⟨value, memT, restT⟩
      exact ⟨by simpa [bounds, invalid] using value, memT.trans (memV.trans memU), restU.trans (restV.trans restT)⟩
    · intro valid
      refine WP.mono (exponentResult_ok v true) ?_
      rintro t ⟨value, memT, restT⟩
      exact ⟨by simpa [bounds, valid] using value, memT.trans (memV.trans memU), restU.trans (restV.trans restT)⟩
  · intro invalid
    refine WP.mono (exponentResult_ok u false) ?_
    rintro t ⟨value, memT, restT⟩
    exact ⟨by simpa only [invalid, Bool.false_and] using value, memT.trans memU, restU.trans restT⟩

end VG.Proof.Bignum.X86

end

end

/-! # The i686 validator implements the shared public-exponent predicate -/

@[expose] public section

namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont.X86

theorem exponentCheck_ok (s : State) {ep : BitVec 32} {eb : List Byte}
    (positive : 0 < eb.length) (countFit : eb.length < 2 ^ 32)
    (sourceFit : ep.toNat + eb.length ≤ 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (byteAddr ep) eb.length)
    (bytes : ∀ i (hi : i < eb.length), s.mem (byteAddr ep + BitVec.ofNat 64 i) = eb[i])
    (ptr : s.gpr .esi = ep) (count : s.gpr .ecx = BitVec.ofNat 32 eb.length) :
    WP isa exponentCheck s fun t =>
      t.gpr .eax = BitVec.ofNat 32 (Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb)).toNat ∧
      t.mem = s.mem ∧ Keeps exponentClobbers s t := by
  rw [exponentCheck, WP.seq_iff]
  refine WP.mono (exponentScan_ok s positive countFit sourceFit read bytes ptr count) ?_
  rintro u ⟨lo, hi, memU, restU⟩
  refine WP.mono (exponentTest_ok u) ?_
  rintro t ⟨value, memT, restT⟩
  rw [lo, hi, exponentTest_value] at value
  exact ⟨value, memT.trans memU, restU.trans (restT.mono (by decide))⟩

theorem exponentCheck_words_ok (s : State) {ep : BitVec 32} {eb : List Byte}
    (positive : 0 < eb.length) (countFit : eb.length < 2 ^ 32)
    (sourceFit : ep.toNat + eb.length ≤ 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (byteAddr ep) eb.length)
    (bytes : ∀ i (hi : i < eb.length), s.mem (byteAddr ep + BitVec.ofNat 64 i) = eb[i])
    (ptr : s.gpr .esi = ep) (count : s.gpr .ecx = BitVec.ofNat 32 eb.length) :
    WP isa exponentCheck s fun t =>
      t.gpr .eax = BitVec.ofNat 32 (Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb)).toNat ∧
      t.gpr .ebx = BitVec.ofNat 32 (Spec.Rsa.os2ip eb % 2 ^ 32) ∧
      t.gpr .edx = BitVec.ofNat 32 (exponentHigh (Spec.Rsa.os2ip eb)) ∧
      t.mem = s.mem ∧ Keeps exponentClobbers s t := by
  rw [exponentCheck, WP.seq_iff]
  refine WP.mono (exponentScan_ok s positive countFit sourceFit read bytes ptr count) ?_
  rintro u ⟨lo, hi, memU, restU⟩
  refine WP.mono (exponentTest_ok u) ?_
  rintro t ⟨value, memT, restT⟩
  rw [lo, hi, exponentTest_value] at value
  exact ⟨value, (restT.1 .ebx (by decide)).trans lo,
    (restT.1 .edx (by decide)).trans hi, memT.trans memU, restU.trans (restT.mono (by decide))⟩

end VG.Proof.Bignum.X86

end

/-! # Establishing the arithmetic workspace while preserving the caller ABI -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.X86.Wp VG.X86.Spill VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Bignum.X86

theorem publicEntry_ok {s : State} {base : Addr} {size : Nat} {ptr : BitVec 32}
    (read : readSrc s (.mem (PublicFn.argument 8)) = some ptr)
    (hb : ptr.setWidth 64 = base) (hf : ptr.toNat + size ≤ 2 ^ 32) (hz : 16 ≤ size)
    (hw : (⟨base, size⟩ : Region) ∈ s.wr) (stk : StkOk (s.gpr .esp) base size) :
    WP isa (.block PublicFn.entry) s fun t =>
      Scr t base size ∧ Saved t.mem (off base) s.gpr PublicFn.savedRegisters ∧
      Keeps [.eax, .edi] s t ∧ Outside base 0 size s.mem t.mem := by
  unfold PublicFn.entry
  simp only [List.singleton_append]
  refine wp_movS read fun u U _ => ?_
  refine WP.block_append (WP.mono (entrySave_ok (base := base) (size := size) (by rw [U.gpr]; exact hb)
    (by rw [U.gpr]; exact hf) hz (by rw [U.wr]; exact hw)) fun v ⟨G, Rd, Wr, S, F⟩ => ?_)
  refine wp_movS rfl fun t T _ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [T.gpr, G, U.gpr]; exact hb
    · rw [T.wr, Wr, U.wr]; exact hw
    · rw [← hb, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ptr.isLt (by decide))]
      exact hf
    · rw [T.other _ (by decide), G, U.other _ (by decide)]
      exact stk
  · intro p hp
    rw [T.mem, S p hp]
    have H : p.1 ≠ .eax := by
      simp only [PublicFn.savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    exact U.other _ H
  · refine ⟨?_, ?_, ?_⟩
    · intro reg hr
      rw [T.other reg (by intro H; subst reg; exact hr (by simp)), G]
      exact U.other reg (by intro H; subst reg; exact hr (by simp))
    · rw [T.rd, Rd, U.rd]
    · rw [T.wr, Wr, U.wr]
  · intro a ha
    rw [T.mem]
    have H : ¬ InRegions [⟨base, size⟩] a 1 := by
      simp only [InRegions, List.mem_singleton, exists_eq_left, Region.Contains]
      change ¬ (ofs base a + 1 ≤ size)
      omega_using [ha]
    exact (F a (by intro reg hreg hcontains; exact H ⟨reg, hreg, hcontains⟩)).trans (congrFun U.mem a)

end VG.Proof.Bignum.X86

end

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
