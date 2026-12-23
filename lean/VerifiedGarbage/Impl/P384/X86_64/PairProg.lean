module

public import VerifiedGarbage.Impl.P384.X86_64.Pairs
public import VerifiedGarbage.Impl.Weierstrass.X86_64

/-!
# P-384's XYZZ formulas by products two at a time, on x86-64

The mixed addition and the doubling of the baseline signed comb as steps
(`PStep`): a field operation of `Impl/Weierstrass/X86_64.lean` (a sum or a
difference, inline), or two products in one call of `vg_p384_mul2` or
`vg_p384_sqr2` (`Impl/P384/X86_64/Pairs.lean`), their offsets in the
registers those take. As field operations (`PStep.ops`) the steps are the
formulas of `maddZ` and `dblZ` (`Impl/Weierstrass/Xyzz.lean`), in their
order but grouped in pairs, with the products of `dblZ` by `ZZ` but `ZZ₃`
by a true `ZZ` that one more product (by the integer 1, `one`) unscales
(`dblP`): the comb keeps `ZZ` and `ZZZ` scaled by `R`, so that its table's
entries are plain.
-/

@[expose] public section

namespace VG.Impl.P384.X86_64.Pairs

open VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Mont.X86_64 (low top csub p384MaskR p384AddR)

/-- A step of the formulas: a field operation, or two products in one call. -/
inductive PStep
  | op (o : FOp)
  | mul2 (o1 a1 b1 o2 a2 b2 : Nat)
  | sqr2 (o1 a1 o2 a2 : Nat)

/-- The offsets of `vg_p384_mul2`'s operands into its registers. -/
def mul2Args (o1 a1 b1 o2 a2 b2 : Nat) : List Instr :=
  [.mov32 .rsi (.imm (BitVec.ofNat 32 a1)), .mov32 .r12 (.imm (BitVec.ofNat 32 b1)),
    .mov32 .rbx (.imm (BitVec.ofNat 32 o1)), .mov32 .r14 (.imm (BitVec.ofNat 32 a2)),
    .mov32 .r15 (.imm (BitVec.ofNat 32 b2)), .mov32 .r13 (.imm (BitVec.ofNat 32 o2))]

/-- The offsets of `vg_p384_sqr2`'s operands into its registers. -/
def sqr2Args (o1 a1 o2 a2 : Nat) : List Instr :=
  [.mov32 .rsi (.imm (BitVec.ofNat 32 a1)), .mov32 .r12 (.imm (BitVec.ofNat 32 0)),
    .mov32 .rbx (.imm (BitVec.ofNat 32 o1)),
    .mov32 .r14 (.imm (BitVec.ofNat 32 a2)), .mov32 .r13 (.imm (BitVec.ofNat 32 o2))]

/-- `[rdi + r + d]`: an operand of a sum or difference at the offset in `r`. -/
def ixr (r : Reg) (d : Nat) : MemOp := { base := .rdi, index := some r, disp := d }

/-- `ts = [rdi + r + d]`. -/
def loadsI (r : Reg) : List Reg → Nat → List Instr
  | [], _ => []
  | t :: ts, d => .mov t (.mem (ixr r d)) :: loadsI r ts (d + 8)

/-- `ts op= [rdi + r + d]`, word by word, `op` then `op'`. -/
def chainI (r : Reg) (op op' : AluOp) : List Reg → Nat → List Instr
  | [], _ => []
  | t :: ts, d => .alu op t (.mem (ixr r d)) :: chainI r op' op' ts (d + 8)

/-- `[rdi + r + d] = ts`. -/
def storesI (r : Reg) : List Reg → Nat → List Instr
  | [], _ => []
  | t :: ts, d => .store (ixr r d) t :: storesI r ts (d + 8)

/-- `vg_p384_add`: `[r15] = [rsi] + [rbx] mod p`, the offsets in `rsi`, `rbx` and `r15` (`Mont.X86_64.addR`, its
operands through those registers). -/
def addBody (M : Mod) : Prog isa :=
  .block (loadsI .rsi (low 6) 0 ++ ([.alu32 .xor (top 6) (.reg (top 6))] : List Instr) ++
    chainI .rbx .add .adc (low 6) 0 ++ ([.alu .adc (top 6) (.imm 0)] : List Instr) ++ csub M (low 6) (top 6) ++
    storesI .r15 (low 6) 0)

/-- `vg_p384_sub`: `[r15] = [rsi] - [rbx] mod p`, the offsets in `rsi`, `rbx` and `r15` (`Mont.X86_64.sub384`). -/
def subBody : Prog isa :=
  .block (loadsI .rsi (low 6) 0 ++ chainI .rbx .sub .sbb (low 6) 0 ++ ([.alu .sbb .rax (.reg .rax)] : List Instr) ++
    p384MaskR .r14 ++ p384AddR .r14 (low 6) ++ storesI .r15 (low 6) 0)

/-- The offsets of a sum's or difference's operands into the registers `vg_p384_add` and `vg_p384_sub` take. -/
def opArgs (o a b : Nat) : List Instr :=
  [.mov32 .rsi (.imm (BitVec.ofNat 32 a)), .mov32 .rbx (.imm (BitVec.ofNat 32 b)),
    .mov32 .r15 (.imm (BitVec.ofNat 32 o))]

/-- A step's code: the operation inline, or a call. -/
def PStep.code (M : Mod) : PStep → Prog isa
  | .op (.add o a b) => .seq (.block (opArgs o a b)) (.call "vg_p384_add" (addBody M))
  | .op (.sub o a b) => .seq (.block (opArgs o a b)) (.call "vg_p384_sub" subBody)
  | .op o => .block (opCode M o)
  | .mul2 o1 a1 b1 o2 a2 b2 => .seq (.block (mul2Args o1 a1 b1 o2 a2 b2)) (.call "vg_p384_mul2" mul2Body)
  | .sqr2 o1 a1 o2 a2 => .seq (.block (sqr2Args o1 a1 o2 a2)) (.call "vg_p384_mul2" mul2Body)

/-- A step as field operations. -/
def PStep.ops : PStep → List FOp
  | .op o => [o]
  | .mul2 o1 a1 b1 o2 a2 b2 => [.mul o1 a1 b1, .mul o2 a2 b2]
  | .sqr2 o1 a1 o2 a2 => [.mul o1 a1 a1, .mul o2 a2 a2]

/-- The units of the selection a step runs. -/
def PStep.units : PStep → Nat
  | .op _ => 0
  | .mul2 .. => 3
  | .sqr2 .. => 4

/-- A call's first output apart from what its second product reads and writes. -/
def PStep.ok : PStep → Bool
  | .op (.mul ..) => false
  | .op _ => true
  | .mul2 o1 _ _ o2 a2 b2 => o1 != a2 && o1 != b2 && o1 != o2
  | .sqr2 o1 _ o2 a2 => o1 != a2 && o1 != o2

/-- Steps one after the other. -/
def pprog (M : Mod) (l : List PStep) : Prog isa := progs (l.map (PStep.code M))

/-- The slots of the formulas: the sum's `X`, `Y`, `ZZ`, `ZZZ`, the entry's `x`, `y`, seven temporaries,
and the integers 1 and 0. -/
structure PSl where
  x : Nat
  y : Nat
  zz : Nat
  zzz : Nat
  xs : Nat
  ys : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  t6 : Nat
  one : Nat
  zero : Nat

/-- The mixed addition (`maddZ`) in five pairs: `P = x ZZ`, `R = y ZZZ`; `P -= X`, `R -= Y`;
`PP = P²`, `RR = R²`; `PPP = P PP`, `Q = X PP`; `ZZZ = ZZZ PPP`, `TT = Y PPP`;
`X = RR - PPP - 2Q`, `V = Q - X`; `ZZ = ZZ PP`, `Q = R V`; `Y = Q - TT`. -/
def maddP (S : PSl) : List PStep :=
  [.mul2 S.t0 S.xs S.zz S.t1 S.ys S.zzz, .op (.sub S.t0 S.t0 S.x), .op (.sub S.t1 S.t1 S.y),
    .sqr2 S.t2 S.t0 S.t3 S.t1, .mul2 S.t4 S.t0 S.t2 S.t5 S.x S.t2, .mul2 S.zzz S.zzz S.t4 S.t6 S.y S.t4,
    .op (.sub S.x S.t3 S.t4), .op (.sub S.x S.x S.t5), .op (.sub S.x S.x S.t5), .op (.sub S.t3 S.t5 S.x),
    .mul2 S.zz S.zz S.t2 S.t5 S.t1 S.t3, .op (.sub S.y S.t5 S.t6)]

/-- The doubling for `a = -3` (`dblZ`) in pairs, `ZZ` and `ZZZ` scaled by `R`: `U = 2Y`;
`ZZT = ZZ · 1` (the true `ZZ`), `V = U²`; `M = X - ZZT`, `T = X + ZZT`; `W = U V`, `S = X V`;
`MM = M T`, `ZZ = V ZZ`; `M = 3 MM`; `ZZZ = W ZZZ`, `T = W Y`; `MM = M²` (with `0²` into the dead `U`);
`X = MM - 2S`, `S = S - X`; `MM = M S` (with `0 · 0` into `U`); `Y = MM - T`. -/
def dblP (S : PSl) : List PStep :=
  [.op (.add S.t0 S.y S.y), .mul2 S.t2 S.zz S.one S.t1 S.t0 S.t0, .op (.sub S.t3 S.x S.t2),
    .op (.add S.t4 S.x S.t2), .mul2 S.t5 S.t0 S.t1 S.t6 S.x S.t1, .mul2 S.xs S.t3 S.t4 S.zz S.t1 S.zz,
    .op (.add S.t3 S.xs S.xs), .op (.add S.t3 S.t3 S.xs), .mul2 S.zzz S.t5 S.zzz S.t4 S.t5 S.y,
    .sqr2 S.xs S.t3 S.t0 S.zero, .op (.sub S.x S.xs S.t6), .op (.sub S.x S.x S.t6), .op (.sub S.t6 S.t6 S.x),
    .mul2 S.xs S.t3 S.t6 S.t0 S.zero S.zero, .op (.sub S.y S.xs S.t4)]

end VG.Impl.P384.X86_64.Pairs
