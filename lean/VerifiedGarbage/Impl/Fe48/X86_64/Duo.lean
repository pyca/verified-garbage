module

public import VerifiedGarbage.Impl.Weierstrass.X86_64
public import VerifiedGarbage.Impl.Rsa.X86_64.CrtIfma

/-!
# Straight-line code on 512-bit vectors of two field elements

The instructions of the P-521 code that works on two field elements at once (`P521Duo.lean`), whose schedule and
registers a generator chose: `DI`, on `zmm i` for `i < 32`, the 64-byte *rows* of the working space, and 64-byte
constant vectors. A layout (`Lay`) says where the rows and the constants are.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.Duo

open VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- An instruction. `d` is the register written; where `odd` is an argument, only the odd quadwords (or else only the
even ones) are written from the operation. -/
inductive DI
  /-- `vmovdqa64 zmm d, zmm a` -/
  | mov (d a : Nat)
  /-- `vpxord zmm d, zmm d, zmm d` -/
  | zero (d : Nat)
  /-- `vpaddq zmm d, zmm a, zmm b` -/
  | add (d a b : Nat)
  /-- `vpsubq zmm d, zmm a, zmm b` -/
  | sub (d a b : Nat)
  /-- `vpaddq zmm d {k}, zmm a, zmm b` -/
  | addM (odd : Bool) (d a b : Nat)
  /-- `vpsubq zmm d {k}, zmm a, zmm b` -/
  | subM (odd : Bool) (d a b : Nat)
  /-- `vpblendmq zmm d {k}, zmm a, zmm b`: `b`'s quadwords under the mask, `a`'s elsewhere. -/
  | blend (odd : Bool) (d a b : Nat)
  /-- `vpermq zmm d, zmm a, imm` -/
  | perm (d a imm : Nat)
  /-- `vpermi2q zmm d, zmm a, zmm b`: the indices in `d`. -/
  | perm2 (d a b : Nat)
  /-- `valignq zmm d, zmm a, zmm b, n`: quadwords `n` to `n + 7` of `b` and then `a`. -/
  | align (d a b n : Nat)
  /-- `vpternlogq zmm d, zmm a, zmm b, 0xEA`: `d & a | b` -/
  | andor (d a b : Nat)
  /-- `vpmadd52luq zmm d, zmm a, zmm b`, or `vpmadd52huq` if `hi` -/
  | madd (hi : Bool) (d a b : Nat)
  /-- `vpsllq zmm d, zmm a, n` -/
  | shl (d a n : Nat)
  /-- `vpsrlq zmm d, zmm a, n` -/
  | shr (d a n : Nat)
  /-- `vpsllvq zmm d, zmm a, zmm b` -/
  | shlv (d a b : Nat)
  /-- `vpsrlvq zmm d, zmm a, zmm b` -/
  | shrv (d a b : Nat)
  /-- Constant vector `c`. -/
  | ldc (d c : Nat)
  /-- `vpaddq` of constant vector `c`. -/
  | addc (d a c : Nat)
  /-- `vpandq` with constant vector `c`. -/
  | andc (d a c : Nat)
  /-- Row `r` from `zmm a`. -/
  | st (r a : Nat)
  /-- `zmm d` from row `r`. -/
  | ld (d r : Nat)
  /-- `vbroadcasti32x4` of quadwords `2 l` and `2 l + 1` of row `r`. -/
  | bc2 (d r l : Nat)
  /-- `vpbroadcastq` of quadword `q` of row `r`. -/
  | bc1 (d r q : Nat)
  deriving DecidableEq

/-- Where the rows and the constant vectors are. -/
structure Lay where
  row : Nat → MemOp
  cst : Nat → MemOp

/-- `d` bytes further. -/
def more (m : MemOp) (d : Nat) : MemOp := { m with disp := m.disp + d }

/-- The mask of the odd quadwords, or of the even ones. -/
def kOf (odd : Bool) : KReg := if odd then .k7 else .k6

/-- The instruction. -/
def DI.instr (L : Lay) : DI → Instr
  | .mov d a => .e5op (.vmovdqa64 (vreg d) (vreg a))
  | .zero d => .e5op (.bin .vpxord (vreg d) (vreg d) (vreg d))
  | .add d a b => .e5op (.bin .vpaddq (vreg d) (vreg a) (vreg b))
  | .sub d a b => .e5op (.bin .vpsubq (vreg d) (vreg a) (vreg b))
  | .addM o d a b => .ekop (.bin .vpaddq (vreg a) (vreg b)) (vreg d) (kOf o) false
  | .subM o d a b => .ekop (.bin .vpsubq (vreg a) (vreg b)) (vreg d) (kOf o) false
  | .blend o d a b => .ekop (.vpblendmq (vreg a) (vreg b)) (vreg d) (kOf o) false
  | .perm d a n => .e5op (.vpermq (vreg d) (vreg a) (BitVec.ofNat 8 n))
  | .perm2 d a b => .e5op (.vpermi2q (vreg d) (vreg a) (vreg b))
  | .align d a b n => .e5op (.valignq (vreg d) (vreg a) (vreg b) (BitVec.ofNat 8 n))
  | .andor d a b => .e5op (.vpternlogq (vreg d) (vreg a) (vreg b) 0xEA)
  | .madd h d a b => .e5op (.vpmadd52 h (vreg d) (vreg a) (vreg b))
  | .shl d a n => .e5op (.shift .vpsllq (vreg d) (vreg a) (BitVec.ofNat 8 n))
  | .shr d a n => .e5op (.shift .vpsrlq (vreg d) (vreg a) (BitVec.ofNat 8 n))
  | .shlv d a b => .e5op (.vvar .vpsllvq (vreg d) (vreg a) (vreg b))
  | .shrv d a b => .e5op (.vvar .vpsrlvq (vreg d) (vreg a) (vreg b))
  | .ldc d c => .e5Load (vreg d) (L.cst c)
  | .addc d a c => .emem (.bin .vpaddq (vreg a)) (vreg d) (L.cst c)
  | .andc d a c => .emem (.bin .vpandq (vreg a)) (vreg d) (L.cst c)
  | .st r a => .e5Store (L.row r) (vreg a)
  | .ld d r => .e5Load (vreg d) (L.row r)
  | .bc2 d r l => .emem .vbroadcasti32x4 (vreg d) (more (L.row r) (16 * l))
  | .bc1 d r q => .emem .vpbroadcastq (vreg d) (more (L.row r) (8 * q))

/-- The instructions. -/
def code (L : Lay) (is : List DI) : List Instr := is.map (·.instr L)

end VG.Impl.Fe48.X86_64.Duo
