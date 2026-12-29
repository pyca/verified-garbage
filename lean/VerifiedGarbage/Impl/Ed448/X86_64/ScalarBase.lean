module

public import VerifiedGarbage.Impl.Ed448.X86_64.FieldVariant
public import VerifiedGarbage.Impl.Ed448.X86_64.Scalar
public import VerifiedGarbage.Impl.Ed448.Comb
public import VerifiedGarbage.Impl.Outline.X86_64.Words

/-!
# Ed448 base-point multiplication on x86-64

`vg_ed448_scalar_base(out = rdi, scalar = rsi, scratch = rdx)`: the encoding
of `[s]B` for the 456-bit little-endian scalar `s`, without pruning.

Field elements are X448's (seven 64-bit words in the slots of the working
space, `Impl/X448/X86_64.lean`), and so is the field arithmetic: the field
multiplications `F` (the baseline's or BMI2 and ADX's), additions,
subtractions, the constant-time swap, the inversion and the full reduction.
Points are the specification's projective coordinates `(X : Y : Z)`.

The scalar's bits are expanded into bytes at `BITS` (byte `t` is bit `t`),
as X448 expands its scalar. A four-column comb groups bits separated by 114
positions, processing 114 rows from high to low. Each row doubles `R`
(slots 0–2), selects one of 16 precomputed affine points with a full masked
table scan, and adds it to `R`. The table covers all 456 input bits,
including the eight bits that signing's reduced scalars leave clear.
The doubling and the
addition are calls of `vg_ed448_r64_point_double` and
`vg_ed448_r64_point_add_affine` (`Point64.lean`), which keep `rsi` and
`rbx`: the output's address is kept in `rsi` across the loop, and stored
again at `OUT` after it, since a taint analysis forgets the working space's
public words at a call. Finally `R` is encoded
(§5.2.2): `Z` inverted, `x = X/Z` and `y = Y/Z` fully reduced, and the low
bit of `x` stored as the top bit of the 57th byte.

The only branches are on the loop counters, and every address is a pointer
plus a constant or a counter, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Ed448.X86_64

open VG.X86_64
open VG.Impl.X448.X86_64 (at_ sc W w loads stores slot Field add sub cswap freeze invertCall BITS bitAt)

/-! ## Constants -/

/-- The seven 64-bit words of `v`, lowest first. -/
def words7 (v : Nat) : List (BitVec 64) := (List.range 7).map fun i => BitVec.ofNat 64 (v >>> (64 * i))

/-- The field element `v` into slot `i`. -/
def constSlot (i : Nat) (v : Spec.X448.Fe) : List Instr :=
  (W.zip (words7 v.val)).map (fun (r, x) => .movImm64 r x) ++ stores (slot i) W

/-- `R` the neutral point `(0 : 1 : 1)`, `Q` the base point `(X : Y : 1)`, and
`d`. -/
def consts : List Instr :=
  constSlot 0 0 ++ constSlot 1 1 ++ constSlot 2 1 ++ constSlot 8 Spec.Ed448.basePoint.X ++
    constSlot 9 Spec.Ed448.basePoint.Y ++ constSlot 10 1 ++ constSlot 11 Spec.Ed448.d

/-! ## The scalar's bits -/

/-- The body of the loop over the scalar's 57 bytes (the counter `rbx`):
bit `j` of byte `rbx` at `BITS + 8 rbx + j`. -/
def bitsBody : List Instr :=
  [.movzx8 .rax { base := .rsi, index := some .rbx }] ++
    ((List.range 8).flatMap fun j =>
      [.mov .rdx (.reg .rax)] ++ (if j = 0 then [] else [.shift .shr .rdx j]) ++
      [.alu .and .rdx (.imm 1), .store8 (bitAt j) .rdx]) ++
    [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 57)]

def bits : Prog isa := .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) (.loop (.block bitsBody) .ne)

/-! ## Scans of a table's coordinates, in registers -/

namespace Window

/-- Compares the digit `r15` with `i`. -/
def compareDigit (i : Nat) : List Instr := [.alu .cmp .r15 (.imm (BitVec.ofNat 32 i))]

/-- Replace the seven register words exactly when the last comparison matched. -/
def chooseMem (a : Nat) : List Instr :=
  (W.zip (List.range 7)).map fun (r, i) => .cmov .e r (.mem (sc (a + 8 * i)))

/-- The seven register words replaced by `v`'s exactly when the last comparison matched. -/
def chooseConst (v : Spec.X448.Fe) : List Instr :=
  (W.zip (words7 v.val)).flatMap fun (r, x) => [.movImm64 .rax x, .cmov .e r (.reg .rax)]

/-- Every comparison and operand access has a public, fixed position. -/
def scanEntries (pick : Nat → List Instr) (xs : List Nat) : List Instr :=
  xs.flatMap fun i => compareDigit i ++ pick i

/-- Keep the selected coordinate in `W` for the entire scan of `n` entries, then store it once. -/
def scanCoord (n : Nat) (pick : Nat → List Instr) (o : Nat) : List Instr :=
  scanEntries pick (List.range n) ++ stores o W

end Window

/-! ## Four-column fixed-base comb -/

/-- The table index, the bits `rbx + {0,114,228,342}` of the scalar, in `r15`.
All four addresses depend only on the public loop counter. -/
def combDigit : List Instr :=
  [.movzx8 .r15 { base := .rdi, index := some .rbx, disp := ((BITS + 342 : Nat) : Int) },
   .movzx8 .rdx { base := .rdi, index := some .rbx, disp := ((BITS + 228 : Nat) : Int) },
   .alu .add .r15 (.reg .r15), .alu .add .r15 (.reg .rdx),
   .movzx8 .rdx { base := .rdi, index := some .rbx, disp := ((BITS + 114 : Nat) : Int) },
   .alu .add .r15 (.reg .r15), .alu .add .r15 (.reg .rdx),
   .movzx8 .rdx { base := .rdi, index := some .rbx, disp := BITS },
   .alu .add .r15 (.reg .r15), .alu .add .r15 (.reg .rdx)]

/-- A coordinate of the table's entry `r15` into slot `8 + c`, by scanning
every entry, the identity among them. -/
def combCoord (c : Nat) : List Instr :=
  Window.scanCoord 16 (fun i => Window.chooseConst (if c = 0 then (Comb.entry i).1 else (Comb.entry i).2))
    (slot (8 + c))

/-- The affine comb point the scalar's bits select, in slots 8–9. -/
def combSelect : List Instr := combDigit ++ (combCoord 0 ++ combCoord 1)

/-- Replace the accumulator by the sum in slots 3–5. -/
def combAccept : List Instr :=
  Impl.X448.X86_64.copyOut (slot 0) (slot 3) ++
  Impl.X448.X86_64.copyOut (slot 1) (slot 4) ++
  Impl.X448.X86_64.copyOut (slot 2) (slot 5) ++ [.alu .test .rbx (.reg .rbx)]

def combStep (P : Point64.Ops) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <| .seq P.dbl <|
  .seq (.block combSelect) <| .seq P.add (.block combAccept)

/-- 114 iterations, processing all 456 bits with four columns. -/
def combLoop (P : Point64.Ops) : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm 114)]) (.loop (combStep P) .ne)

/-! ## Entry and exit -/

/-- The callee-saved registers saved at the working space `rdx`, the output's
address into `r15`, the working space into `rdi`, and the constants. -/
def entry : List Instr :=
  saveAt .rdx ++ ([.mov .r15 (.reg .rdi), .mov .rdi (.reg .rdx)] ++ consts)

/-- The output's address at `OUT`, once the scalar's bits are stored (a store
of a secret at an address with a counter, as the bits are, would leave the
taint analysis unable to tell that `OUT` holds a public value), and in `rsi`,
which the loop keeps. -/
def stashOut : List Instr := [.store (at_ .rdi OUT) .r15, .mov .rsi (.reg .r15)]

/-- The output's address at `OUT` again, from `rsi`, after the loop's calls. -/
def restashOut : List Instr := [.store (at_ .rdi OUT) .rsi]

/-- `rsi = 128 · (r8 mod 2)`: the top bit of the encoding's last byte, from
the low bit of `x`. -/
def signBit : List Instr := [.mov .rsi (.reg .r8), .alu .and .rsi (.imm 1), .shift .ror .rsi 57]

/-- `x = X/Z` into slot 3 and `y = Y/Z` into slot 4, with `1/Z` in slot 21
(the inversion's result); `x` fully reduced and its low bit kept in `rsi`;
`y` fully reduced to the output's first 56 bytes, and the low bit of `x` as
the top bit of its 57th; then the callee-saved registers restored. The
output's address is read from `OUT` once, before any store to the output
(after which the taint analysis no longer knows `OUT` to be public). -/
def encodeItems : List Item :=
  [.ops [.mul 3 0 21, .mul 4 1 21], .code (freeze (slot 3) ++
    (signBit ++ (freeze (slot 4) ++ ([.mov .rax (.mem (sc OUT))] ++
    ((List.range 7).map (fun i => .store (at_ .rax (8 * i)) (w i)) ++
    ([.store8 (at_ .rax 56) .rsi] ++ Impl.X448.X86_64.restore))))))]

/-- `vg_ed448_scalar_base` with the field multiplications `F` (as `em` emits them), the point
operations `P` and the inversion `inv` (`invertCall`). -/
def scalarBaseWith (F : Field) (P : Point64.Ops) (inv : Prog isa) (em : List Item → Prog isa := inPlace F) : Prog isa :=
  .seq (.block entry) <| .seq bits <| .seq (.block stashOut) <| .seq (combLoop P) <|
    .seq (.block restashOut) <| .seq inv (em encodeItems)

/-- The point operations call `vg_ed448_r64_point_double` and `vg_ed448_r64_point_add_affine`,
and the inversion `vg_gf448_r64_sqn_mul`, keeping the output's address at `OUT`. -/
def scalarBaseCalls (v : FieldVariant) : Prog isa :=
  scalarBaseWith v.mulField v.calls (invertCall v.field v.powName [OUT]) (inCalls v.partField)

/-- The code without field multiplications that `vg_ed448_scalar_base` and `vg_ed448_verify_equation` have with every
field arithmetic, or in common: the constants, the body of the loop over the scalar's bytes and the comb's selection. -/
def baseShared : List X86_64.Shared := [
  Impl.Outline.X86_64.fixed "vg_ed448_r64_constants" consts,
  Impl.Outline.X86_64.fixed "vg_ed448_r64_scalar_bits" bitsBody,
  Impl.Outline.X86_64.fixed "vg_ed448_r64_comb_select" (combCoord 0 ++ combCoord 1)]

/-- `scalarBaseCalls`, calling that code. -/
def scalarBaseFor (v : FieldVariant) : Prog isa :=
  (scalarBaseCalls v).outline (fun _ => []) (fun _ => false) baseShared

def scalarBase : Prog isa := scalarBaseFor .scalar
def scalarBaseAdx : Prog isa := scalarBaseFor .adx

end VG.Impl.Ed448.X86_64
