module

public import VerifiedGarbage.Impl.Ecdsa.Arm
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Impl.Weierstrass.CombForm

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on 32-bit ARM

The generator of the signature, the public key and the verification of a
curve whose coordinates fit the point functions (`Impl/Weierstrass/Arm/TCombH.lean`),
from `k` in the slot `src`: `B = k + c₀` (`n + 1` words, `c₀ = (2^N - 1 - n) / 2`
for the comb's `N` bits) into `ACC` (and `PT`'s first word), by a chain of
additions of 32-bit words with `c₀` (at `DX`), and its bits into the
ladder's slots from `DX` (`64 (n + 1)` bytes, apart from `ACC`), which the
comb reads. Where `k` may not leave room below `2^N` (`red`: the curve's
scalars are as long as `N`), `k mod n` (`k < 2n`) is taken first, into `TX`:
`k + 2^(64 n) - n`, whose carry is `k ≥ n`, or `k`, by the carry's mask.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Mont.Arm

namespace Cfg

variable (c : Cfg)

/-- `c₀ = (2^N - 1 - n) / 2`. -/
def hC0 (N : Nat) : Nat := (2 ^ N - 1 - c.C.n) / 2

/-- Word `j` of `d = a + b + r6` (`b`'s word if `j < mb`, else none), its
carry out in `r6`, through `r4` and `r5`: `r6` is `0` or `1`, and the two
carries of a word cannot both be set. -/
def addWord (d a b mb j : Nat) : List Instr :=
  ([.ldr .r4 wb (a + 4 * j), .adds .r4 .r4 (.reg .r6), .mov .r6 (.imm 0), .adc .r6 .r6 (.imm 0)] : List Instr) ++
  (if j < mb then ([.ldr .r5 wb (b + 4 * j), .adds .r4 .r4 (.reg .r5), .adc .r6 .r6 (.imm 0)] : List Instr)
    else []) ++
  ([.str .r4 wb (d + 4 * j)] : List Instr)

/-- The `m` words of `d = a + b`, `b` of `mb` words, its carry in `r6`. -/
def addWords (d a b mb : Nat) : Nat → List Instr
  | 0 => [.mov .r6 (.imm 0)]
  | j + 1 => addWords d a b mb j ++ addWord d a b mb j

/-- `k mod n` into `TX`, from `k < 2n` at `src`: `T = k + (2^(64 n) - n)`
(`2^(64 n) - n` at `DX`), whose carry is `k ≥ n`, then `k` or `T` by the
carry's mask. -/
def hRed (src : Nat) : List Instr :=
  setConst c.n (c.sl DX) (2 ^ (64 * c.n) - c.C.n) ++
  addWords (c.sl TX) (c.sl src) (c.sl DX) (2 * c.n) (2 * c.n) ++
  ([.mov .r10 (.imm 0), .dp .sub .r10 .r10 (.reg .r6)] : List Instr) ++
  sel (2 * c.n) (c.sl TX) (c.sl src) (c.sl TX)

/-- `B = k + c₀` into `ACC` and `PT`'s first word (`2 n + 2` words), from
`k` at `src`. -/
def hSum (N : Nat) (src : Nat) : List Instr :=
  setConst (c.n + 1) (c.sl DX) (c.hC0 N) ++
  addWords (c.sl ACC) (c.sl DX) (c.sl src) (2 * c.n) (2 * c.n + 2)

/-- `hSum` from `k` at `src`, or from `k mod n` (`hRed`, into `TX`) for
`red`, then the bits of `B` to `DX`. -/
def hPrep (N : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (.block (if red then c.hRed src ++ c.hSum N TX else c.hSum N src))
    (bits (c.sl ACC) (c.sl DX) (8 * (c.n + 1)))

/-- The formulas of the comb's additions, by the curve's `a`. -/
def hForm : CombForm := CombForm.ofA c.C.p c.C.a

/-- `R = [k]G` by the comb `K` of `s` rounds and `N = w s J` bits, from `k`
at `src`. -/
def hGen (K : TCombCfg) (s : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * s * K.J) red src) (K.combH (c.sl DX) s c.hForm (c.mont c.C.b))

/-- `R = [k]G` by the comb `K` of `s` rounds and `N = w s J` bits, its
combs in ascending order into one Jacobian accumulator (`TCombCfg.combB`), from
`k` at `src`. -/
def hGenA (K : TCombCfg) (s : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * s * K.J) red src) (K.combB (c.sl DX) s c.hForm (c.mont c.C.b))

/-- One word of `neMask`: `r5 |= [a + 4 j] ^ v_j`, the word `j` of `v`
through `r4`, the word at `a` through `r6`. -/
def xorStep (a v j : Nat) : List Instr :=
  movImm (v >>> (32 * j)) ++ ([.ldr .r6 wb (a + 4 * j), .dp .eor .r6 .r6 (.reg .r4), .dp .orr .r5 .r5 (.reg .r6)] : List Instr)

/-- `r5` all ones iff it is not zero, through `r4` (`nonzero`'s end). -/
def nzTail : List Instr :=
  [.mov .r4 (.imm 0), .dp .sub .r4 .r4 (.reg .r5), .dp .orr .r4 .r4 (.reg .r5), .mov .r4 (.shifted .r4 .lsr 31),
    .mov .r5 (.imm 0), .dp .sub .r5 .r5 (.reg .r4)]

/-- `r5` all ones iff the scalar at `src` is not `v`: the `or` of its words'
`xor`s with `v`'s (`xorStep`), and whether that is nonzero (`nzTail`). -/
def neMask (src v : Nat) : List Instr :=
  ([.mov .r5 (.imm 0)] : List Instr) ++ (List.range (2 * c.n)).flatMap (xorStep (c.sl src) v) ++ nzTail

/-- `r10 = ¬r`, through `r4`. -/
def notMask (r : Reg) : List Instr := [.mov .r4 (.imm 0), .dp .sub .r10 .r4 (.reg r), .dp .sub .r10 .r10 (.imm 1)]

/-- The results the comb of two rounds cannot give, for `[k₁]G = (x, y)`:
`R = (x R : y R : R) mod p` for the scalar at `src` one of `k₁` and `n + k₁`,
`(x R : -y R : R)` for `n - k₁` (the masks of its being neither in `r7`, and
not the last in `r8`), then `Y = R mod p` where `Z = 0`, as for `O`. -/
def hfixS (src k1 x y : Nat) : List Instr :=
  c.neMask src k1 ++ ([.mov .r7 (.reg .r5)] : List Instr) ++
  c.neMask src (c.C.n + k1) ++ ([.dp .and .r7 .r7 (.reg .r5)] : List Instr) ++
  c.neMask src (c.C.n - k1) ++ ([.mov .r8 (.reg .r5)] : List Instr) ++
  setConst c.n (c.sl TY) (c.mont y) ++ setConst c.n (c.sl TZ) (c.mont (c.C.p - y)) ++
  notMask .r8 ++ sel (2 * c.n) (c.sl TY) (c.sl TY) (c.sl TZ) ++
  setConst c.n (c.sl TX) (c.mont x) ++ setConst c.n (c.sl TZ) (c.mont 1) ++
  ([.dp .and .r5 .r7 (.reg .r8)] : List Instr) ++ notMask .r5 ++
  selPt c.n (c.pt RX RY RZ) (c.pt RX RY RZ) (c.pt TX TY TZ) ++
  c.nonzero (c.sl RZ) ++ notMask .r5 ++ sel (2 * c.n) (c.sl RY) (c.sl RY) (c.sl TZ)

/-- `R = [k]G` by the comb `K` of two rounds and `N = 2 w J` bits with one
accumulator and no tail (`TCombCfg.combS`), on the bits of `k mod n + c₀`, for
`k < 2 n` at `src`, then the results the comb cannot give (`hfixS`), for
`[k₁]G = (x, y)`. -/
def hGenS (K : TCombCfg) (src k1 x y : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * 2 * K.J) true src) <|
  .seq (K.combS (c.sl DX) 2 c.hForm (c.mont c.C.b)) (.block (c.hfixS src k1 x y))

end Cfg

/-! ## `vg_<curve>_mul_g`

The comb as a function of its own, which signing, the public key and the
verification call rather than each holding a copy: from the working space at
`r0`, the callee-saved registers kept in its words from `o` (and `r10` in
`lr`, which the comb's own calls keep), as `mulFnOf` keeps them. -/

/-- Where `genFnOf` keeps the callee-saved registers but `r10`, from `o`. -/
def genSaved (o : Nat) : List (Reg × Nat) := (Cfg.saved.filter (·.1 != .r10)).map fun (r, d) => (r, o + d)

/-- `vg_<curve>_mul_g`: `body` from the working space at `r0`, the registers
kept in `genSaved o`. -/
def genFnOf (o : Nat) (body : Prog isa) : Prog isa :=
  .seq (.block (.mov wb (.reg .r0) :: (genSaved o).map fun (r, d) => .str r wb d)) <|
  .seq (.block [.mov .lr (.reg .r10)]) <|
  .seq body <|
  .seq (.block [.mov .r10 (.reg .lr)]) (.block ((genSaved o).map fun (r, d) => .ldr r wb d))

/-- A call of `fn`, named `name`, on the working space at `r12`, `lr` kept in
`r10` across it. -/
def callGen (name : String) (fn : Prog isa) : Prog isa :=
  .seq (.block [.mov .r10 (.reg .lr), .mov .r0 (.reg wb)]) <|
  .seq (.call name fn) (.block [.mov .lr (.reg .r10)])

end VG.Impl.Ecdsa.Arm
