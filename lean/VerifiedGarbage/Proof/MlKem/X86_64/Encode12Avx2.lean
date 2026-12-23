module

public import VerifiedGarbage.Impl.MlKem.X86_64.Decode12Avx2
public import VerifiedGarbage.Proof.MlKem.Bits
public import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
meta import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncodeAvx2
meta import VerifiedGarbage.Proof.MlKem.X86_64.YNtt
meta import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2

/-!
# ML-KEM on x86-64: packing coefficients with AVX2

The numbers the registers hold when code packs a pair of coefficients in each
doubleword: the three low bytes of the doublewords of a lane, which `vpshufb`
packs next to each other (`toNat_shufV`), and `vpermd` across the lanes
(`permDwords_eq`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.E12Y

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open CEY (toNat_eq_dwords toNat_ofBytes toNat_byte toNat_dword')
open VG.Proof.Sha3.X86_64 (WP.cons)
open S4 (LUpd wp_vbin wp_vld256 wp_vpermd wp_vst256 wp_addi' GUpd itT itF)
open D12Y (wp_vsh wp_subi' wp_vzu wp_mov32i yconst4_ok)

/-! ## A lane -/

/-- The pairs of the words of a lane, as the shifts and `vpaddd` make them. -/
abbrev pairV (X : BitVec 128) : BitVec 128 :=
  XBinOp.eval .paddd (XShiftOp.eval .psrld (XShiftOp.eval .pslld X 16) 16)
    (XShiftOp.eval .pslld (XShiftOp.eval .psrld X 16) 12)

/-- The mask of `vpshufb` in each lane. -/
def shufM : BitVec 128 := 0x808080800e0d0c0a0908060504020100#128

/-- The three low bytes of each doubleword, together. -/
abbrev shufV (P : BitVec 128) : BitVec 128 := XBinOp.eval .pshufb P shufM

theorem toNat_byte_dword (x : BitVec 128) (k e : Nat) (he : e < 4) :
    (byte x (4 * k + e)).toNat = (dword x k).toNat / 2 ^ (8 * e) % 256 := by
  rw [toNat_byte, toNat_dword', show 8 * (4 * k + e) = 32 * k + 8 * e by omega_arith, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  generalize x.toNat / 2 ^ (32 * k) = z
  rcases (by omega_arith : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> omega_arith

/-- A number below `2²⁴` from its three bytes. -/
private theorem bytes3 {d : Nat} (hd : d < 2 ^ 24) :
    d / 1 % 256 + 2 ^ 8 * (d / 256 % 256) + 2 ^ 16 * (d / 65536 % 256) = d := by omega_using [hd]

theorem toNat_shufV (P : BitVec 128) (h : ∀ k < 4, (dword P k).toNat < 2 ^ 24) :
    (shufV P).toNat = (dword P 0).toNat + 2 ^ 24 * (dword P 1).toNat + 2 ^ 48 * (dword P 2).toNat +
      2 ^ 72 * (dword P 3).toNat := by
  obtain b : ∀ k e, k < 4 → e < 3 → (byte P (4 * k + e)).toNat = (dword P k).toNat / 2 ^ (8 * e) % 256 :=
    fun k e _ he => toNat_byte_dword P k e (by omega_arith)
  obtain h0 := h 0 (by decide)
  obtain h1 := h 1 (by decide)
  obtain h2 := h 2 (by decide)
  obtain h3 := h 3 (by decide)
  obtain e00 := b 0 0 (by decide) (by decide)
  obtain e01 := b 0 1 (by decide) (by decide)
  obtain e02 := b 0 2 (by decide) (by decide)
  obtain e10 := b 1 0 (by decide) (by decide)
  obtain e11 := b 1 1 (by decide) (by decide)
  obtain e12 := b 1 2 (by decide) (by decide)
  obtain e20 := b 2 0 (by decide) (by decide)
  obtain e21 := b 2 1 (by decide) (by decide)
  obtain e22 := b 2 2 (by decide) (by decide)
  obtain e30 := b 3 0 (by decide) (by decide)
  obtain e31 := b 3 1 (by decide) (by decide)
  obtain e32 := b 3 2 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at e00 e01 e02 e10 e11 e12 e20 e21 e22 e30 e31 e32
  rw [shufV, XBinOp.eval, toNat_ofBytes]
  simp only [show byte shufM 0 = 0 by decide, show byte shufM 1 = 1 by decide, show byte shufM 2 = 2 by decide,
    show byte shufM 3 = 4 by decide, show byte shufM 4 = 5 by decide, show byte shufM 5 = 6 by decide,
    show byte shufM 6 = 8 by decide, show byte shufM 7 = 9 by decide, show byte shufM 8 = 10 by decide,
    show byte shufM 9 = 12 by decide, show byte shufM 10 = 13 by decide, show byte shufM 11 = 14 by decide,
    show byte shufM 12 = 0x80 by decide, show byte shufM 13 = 0x80 by decide, show byte shufM 14 = 0x80 by decide,
    show byte shufM 15 = 0x80 by decide]
  simp only [show (0 : BitVec 8).msb = false by decide, show (1 : BitVec 8).msb = false by decide, show (2 : BitVec 8).msb = false by decide, show (4 : BitVec 8).msb = false by decide, show (5 : BitVec 8).msb = false by decide, show (6 : BitVec 8).msb = false by decide, show (8 : BitVec 8).msb = false by decide, show (9 : BitVec 8).msb = false by decide, show (10 : BitVec 8).msb = false by decide, show (12 : BitVec 8).msb = false by decide, show (13 : BitVec 8).msb = false by decide, show (14 : BitVec 8).msb = false by decide, show (0x80 : BitVec 8).msb = true by decide, Bool.false_eq_true, ite_true, ite_false]
  simp only [show (BitVec.extractLsb' 0 4 (0 : BitVec 8)).toNat = 0 by decide, show (BitVec.extractLsb' 0 4 (1 : BitVec 8)).toNat = 1 by decide, show (BitVec.extractLsb' 0 4 (2 : BitVec 8)).toNat = 2 by decide, show (BitVec.extractLsb' 0 4 (4 : BitVec 8)).toNat = 4 by decide, show (BitVec.extractLsb' 0 4 (5 : BitVec 8)).toNat = 5 by decide, show (BitVec.extractLsb' 0 4 (6 : BitVec 8)).toNat = 6 by decide, show (BitVec.extractLsb' 0 4 (8 : BitVec 8)).toNat = 8 by decide, show (BitVec.extractLsb' 0 4 (9 : BitVec 8)).toNat = 9 by decide, show (BitVec.extractLsb' 0 4 (10 : BitVec 8)).toNat = 10 by decide, show (BitVec.extractLsb' 0 4 (12 : BitVec 8)).toNat = 12 by decide, show (BitVec.extractLsb' 0 4 (13 : BitVec 8)).toNat = 13 by decide, show (BitVec.extractLsb' 0 4 (14 : BitVec 8)).toNat = 14 by decide]
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, e30, e31, e32, show (0 : BitVec 8).toNat = 0 from rfl]
  -- each doubleword from its bytes, the bytes then atoms: `omega`'s problem is linear
  obtain s0 := bytes3 h0
  generalize (dword P 0).toNat / 1 % 256 = a0 at s0 ⊢
  generalize (dword P 0).toNat / 256 % 256 = b0 at s0 ⊢
  generalize (dword P 0).toNat / 65536 % 256 = c0 at s0 ⊢
  obtain s1 := bytes3 h1
  generalize (dword P 1).toNat / 1 % 256 = a1 at s1 ⊢
  generalize (dword P 1).toNat / 256 % 256 = b1 at s1 ⊢
  generalize (dword P 1).toNat / 65536 % 256 = c1 at s1 ⊢
  obtain s2 := bytes3 h2
  generalize (dword P 2).toNat / 1 % 256 = a2 at s2 ⊢
  generalize (dword P 2).toNat / 256 % 256 = b2 at s2 ⊢
  generalize (dword P 2).toNat / 65536 % 256 = c2 at s2 ⊢
  obtain s3 := bytes3 h3
  generalize (dword P 3).toNat / 1 % 256 = a3 at s3 ⊢
  generalize (dword P 3).toNat / 256 % 256 = b3 at s3 ⊢
  generalize (dword P 3).toNat / 65536 % 256 = c3 at s3 ⊢
  omega_using [s0, s1, s2, s3]

/-! ## Across the lanes -/

/-- Doubleword `q` of two lanes. -/
theorem dword256 (h l : BitVec 128) {q : Nat} (hq : q < 8) :
    (h ++ l).extractLsb' (32 * q) 32 = if q < 4 then dword l q else dword h (q - 4) := by
  have hl := l.isLt
  have hh := h.isLt
  rcases (by omega_arith : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, CEY.toNat_app, dword, Nat.shiftRight_eq_div_pow, Nat.reduceMul,
      Nat.reduceLT, Nat.reduceSub, ite_true, ite_false] <;> omega_arith

/-- Doubleword `i` of `vpermd`'s result. -/
abbrev pdw (idx x : BitVec 256) (i : Nat) : BitVec 32 := x.extractLsb' (32 * (idx.extractLsb' (32 * i) 3).toNat) 32

theorem permDwords_eq (idx x : BitVec 256) :
    permDwords idx x = pdw idx x 7 ++ pdw idx x 6 ++ pdw idx x 5 ++ pdw idx x 4 ++ pdw idx x 3 ++ pdw idx x 2 ++
      pdw idx x 1 ++ pdw idx x 0 := rfl

theorem lo8 (a7 a6 a5 a4 a3 a2 a1 a0 : BitVec 32) :
    (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 0 128 = ofDwords a0 a1 a2 a3 := by
  apply BitVec.eq_of_toNat_eq
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
  have := a4.isLt; have := a5.isLt; have := a6.isLt; have := a7.isLt
  simp only [BitVec.extractLsb'_toNat, CEY.toNat_app, CEY.toNat_ofDwords, Nat.shiftRight_zero]
  omega_arith

theorem hi8 (a7 a6 a5 a4 a3 a2 a1 a0 : BitVec 32) :
    (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 128 128 = ofDwords a4 a5 a6 a7 := by
  apply BitVec.eq_of_toNat_eq
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
  have := a4.isLt; have := a5.isLt; have := a6.isLt; have := a7.isLt
  simp only [BitVec.extractLsb'_toNat, CEY.toNat_app, CEY.toNat_ofDwords, Nat.shiftRight_eq_div_pow]
  omega_arith

theorem dword3_zero {A : BitVec 128} (h : A.toNat < 2 ^ 96) : (dword A 3).toNat = 0 := by
  rw [toNat_dword']; omega_arith

/-- The indices of `vpermd` (`ymm9`, `ymm10`). -/
def I9 : BitVec 256 := (0 : BitVec 64) ++ (0x0000000600000005 : BitVec 64) ++ (0x0000000400000002 : BitVec 64) ++
  (0x0000000100000000 : BitVec 64)
/-! ## The specification, 32 coefficients at a time -/

theorem range32 : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl

/-- The number of 32 coefficients, by groups of eight. -/
theorem digits32 (g : Nat → Nat) :
    digits 12 ((List.range 32).map g) =
      (g 0 + 2 ^ 12 * g 1 + 2 ^ 24 * g 2 + 2 ^ 36 * g 3 + 2 ^ 48 * g 4 + 2 ^ 60 * g 5 + 2 ^ 72 * g 6 +
        2 ^ 84 * g 7) +
      2 ^ 96 * (g 8 + 2 ^ 12 * g 9 + 2 ^ 24 * g 10 + 2 ^ 36 * g 11 + 2 ^ 48 * g 12 + 2 ^ 60 * g 13 +
        2 ^ 72 * g 14 + 2 ^ 84 * g 15) +
      2 ^ 192 * ((g 16 + 2 ^ 12 * g 17 + 2 ^ 24 * g 18 + 2 ^ 36 * g 19 + 2 ^ 48 * g 20 + 2 ^ 60 * g 21 +
        2 ^ 72 * g 22 + 2 ^ 84 * g 23) +
      2 ^ 96 * (g 24 + 2 ^ 12 * g 25 + 2 ^ 24 * g 26 + 2 ^ 36 * g 27 + 2 ^ 48 * g 28 + 2 ^ 60 * g 29 +
        2 ^ 72 * g 30 + 2 ^ 84 * g 31)) := by
  rw [range32]
  simp only [List.map_cons, List.map_nil, digits_cons, digits_nil]
  omega_arith

/-! ## Steps -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_vpermqD8 {d r : XReg}
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then XBinOp.eval .punpcklqdq (s.lane r 0) (s.lane r 1)
      else XBinOp.eval .punpckhqdq (s.lane r 0) (s.lane r 1)) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vpermq d r 0xD8) :: is)) s Q :=
  WP.cons (s' := s.setV .l256 d ((permQwords (s.ymm r) 0xD8).extractLsb' 0 128)
      ((permQwords (s.ymm r) 0xD8).extractLsb' 128 128)) rfl (k _ (by
    obtain h := LUpd.setV256 s d ((permQwords (s.ymm r) 0xD8).extractLsb' 0 128)
      ((permQwords (s.ymm r) 0xD8).extractLsb' 128 128)
    rw [State.ymm_eq, permD8_lo, permD8_hi] at h ⊢
    exact h))

theorem wp_vblend {d a b : XReg} {n : BitVec 8}
    (k : ∀ s', LUpd s s' d (fun l => if l = 0 then blendDwords (s.lane a 0) (s.lane b 0) (n.extractLsb' 0 4)
      else blendDwords (s.lane a 1) (s.lane b 1) (n.extractLsb' 4 4)) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vpblendd .l256 d a b n) :: is)) s Q :=
  WP.cons rfl (k _ (LUpd.setV256 s d _ _))

end

end VG.Proof.MlKem.X86_64.E12Y
