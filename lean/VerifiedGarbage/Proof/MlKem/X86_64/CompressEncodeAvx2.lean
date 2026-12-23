module

public import VerifiedGarbage.Impl.MlKem.X86_64.Compress
public import VerifiedGarbage.Impl.MlKem.X86_64.Decode12Avx2
public import VerifiedGarbage.Proof.MlKem.X86_64.DecodeDecompress
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
meta import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse

/-!
# ML-KEM on x86-64: the number an SSE or AVX2 register holds

The 128 bits of a lane as a number, from its bytes, doublewords and quadwords
(`toNat_eq_dwords`, `toNat_ofBytes`), and the rules for the instructions that
extract and store lanes, which the proofs of ML-KEM's and ML-DSA's packing use.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.CEY

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.Sha3.X86_64 (WP.cons)
open S4 (LUpd wp_vbin wp_vvar wp_vld256 GUpd wp_addi' itT itF ext_app2 toNat_dword_ofBytes)
open D12Y (wp_vsh wp_subi' wp_vzu wp_mov32i yconst4_ok yconst_ok' wp_vbin128)

/-! ## The number a register holds -/

theorem toNat_app {m n : Nat} (a : BitVec m) (b : BitVec n) : (a ++ b).toNat = 2 ^ n * a.toNat + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt b.isLt]

theorem toNat_ofDwords (a b c d : BitVec 32) :
    (ofDwords a b c d).toNat = a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat + 2 ^ 96 * d.toNat := by
  simp only [ofDwords, toNat_app]; omega_arith

theorem toNat_eq_dwords (x : BitVec 128) : x.toNat =
    (dword x 0).toNat + 2 ^ 32 * (dword x 1).toNat + 2 ^ 64 * (dword x 2).toNat + 2 ^ 96 * (dword x 3).toNat := by
  conv => lhs; rw [← ofDwords_dword x]
  rw [toNat_ofDwords]

theorem toNat_dword' (x : BitVec 128) (j : Nat) : (dword x j).toNat = x.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  rw [dword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem toNat_qword (x : BitVec 128) (j : Nat) : (qword x j).toNat = x.toNat / 2 ^ (64 * j) % 2 ^ 64 := by
  rw [qword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem toNat_byte (x : BitVec 128) (j : Nat) : (byte x j).toNat = x.toNat / 2 ^ (8 * j) % 2 ^ 8 := by
  rw [byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem toNat_ofBytes (f : Nat → BitVec 8) : (ofBytes f).toNat =
    (f 0).toNat + 2 ^ 8 * (f 1).toNat + 2 ^ 16 * (f 2).toNat + 2 ^ 24 * (f 3).toNat +
    2 ^ 32 * ((f 4).toNat + 2 ^ 8 * (f 5).toNat + 2 ^ 16 * (f 6).toNat + 2 ^ 24 * (f 7).toNat) +
    2 ^ 64 * ((f 8).toNat + 2 ^ 8 * (f 9).toNat + 2 ^ 16 * (f 10).toNat + 2 ^ 24 * (f 11).toNat) +
    2 ^ 96 * ((f 12).toNat + 2 ^ 8 * (f 13).toNat + 2 ^ 16 * (f 14).toNat + 2 ^ 24 * (f 15).toNat) := by
  rw [toNat_eq_dwords, toNat_dword_ofBytes _ (show 0 < 4 by decide), toNat_dword_ofBytes _ (show 1 < 4 by decide),
    toNat_dword_ofBytes _ (show 2 < 4 by decide), toNat_dword_ofBytes _ (show 3 < 4 by decide)]

/-! ## Packing -/

theorem qword_app0 (h l : BitVec 64) : qword (h ++ l) 0 = l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.mul_zero, Nat.zero_add,
    decide_true, Bool.true_and, hi', ite_true]

theorem qword_app1 (h l : BitVec 64) : qword (h ++ l) 1 = h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.mul_one, hi', decide_true,
    Bool.true_and, show ¬64 + i < 64 by omega_arith, ite_false, Nat.add_sub_cancel_left]

theorem byte_ofBytes (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (ofBytes f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  exact getLsbD_ofBytes f hi hr

theorem ext_byte {a b : BitVec 128} (h : ∀ i < 16, (byte a i).toNat = (byte b i).toNat) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := congrArg (BitVec.getLsbD · (j % 8)) (BitVec.eq_of_toNat_eq (h (j / 8) (by omega_arith)))
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt j (by omega_arith : 8 > 0)),
    Bool.true_and] at this
  rwa [show 8 * (j / 8) + j % 8 = j by omega_arith] at this

theorem toNat_qword0 (x : BitVec 128) : (qword x 0).toNat = (dword x 0).toNat + 2 ^ 32 * (dword x 1).toNat := by
  simp only [toNat_qword, toNat_dword', Nat.reduceMul, Nat.reducePow, Nat.pow_zero, Nat.div_one]; omega_arith

theorem toNat_qword1 (x : BitVec 128) : (qword x 1).toNat = (dword x 2).toNat + 2 ^ 32 * (dword x 3).toNat := by
  have := x.isLt
  simp only [toNat_qword, toNat_dword', Nat.reduceMul, Nat.reducePow] at this ⊢; omega_arith

/-- The value of four values `< 2ᵈ` packed. -/
abbrev W (d : Nat) (a : Nat → Nat) : Nat := a 0 + 2 ^ d * a 1 + 2 ^ (2 * d) * a 2 + 2 ^ (3 * d) * a 3

/-! ## The code of a group -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_vsh128 {op : XShiftOp} {d a : XReg} {n : BitVec 8}
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then op.eval (s.lane a 0) n else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vshift op .l128 d a n) :: is)) s Q :=
  WP.cons rfl (k _ (LUpd.setV128 s d _ (op.eval (s.lane a 1) n)))

theorem wp_vext1 {d a : XReg}
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then s.lane a 1 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vextracti128 d a 1) :: is)) s Q :=
  WP.cons rfl (k _ (LUpd.setV128 s d _ 0))

theorem wp_vst128 {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 16)
    (k : ∀ s', s'.gpr = s.gpr → (∀ x l, s'.lane x l = s.lane x l) → s'.mem = s.mem.writeW a (s.lane r 0) →
      s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquStore .l128 m r :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a (s.lane r 0) }) ?_ (k _ rfl (fun _ _ => rfl) rfl rfl rfl)
  simp [exec, State.store128, ha, hout]; rfl

end

/-! ## A load -/

theorem dword_ld (m : Mem) (a : Addr) {l i : Nat} (hl : l < 2) (hi : i < 4) :
    dword ((m.readW a 256).extractLsb' (128 * l) 128) i = m.readW (a + BitVec.ofNat 64 (16 * l + 4 * i)) 32 := by
  have := dword_load256 m a hl hi
  rcases (by omega_arith : l = 0 ∨ l = 1) with rfl | rfl <;> exact this

/-! ## Single instructions -/

theorem dword_sllv (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (VVarOp.eval .vpsllvd a b) i =
      if (dword b i).toNat < 32 then dword a i <<< (dword b i).toNat else 0 := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;>
    simp only [VVarOp.eval, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_movqR {d : Reg} {r : XReg}
    (k : ∀ s', GUpd s s' d ((s.xmm r).extractLsb' 0 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.movqR d r :: is)) s Q :=
  WP.cons rfl (k _ (GUpd.setReg _ _ _))

end

end VG.Proof.MlKem.X86_64.CEY

