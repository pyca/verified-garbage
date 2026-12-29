module

public import VerifiedGarbage.Impl.Ed25519.X86_64.CombTable
public import VerifiedGarbage.Impl.Ed25519.X86_64.Point64
public import VerifiedGarbage.Impl.Ed25519.X86_64.FieldMemory

/-!
# Ed25519: base-point multiplication with a comb

The signed comb of `Impl/Ed25519/HCombTable.lean`: 13 combs of 5 teeth, 4 bits
apart, which read the scalar's bits `b_p` (`p < 260`, those from 256 on zero; at
byte 768 of the scratch, one per byte) as the signs `2 b_p - 1`. The accumulated
point starts at `combStart`; each round `j`, from 3 down to 0, doubles it and adds
for each comb `k < 13` the entry that the bits `20 k + j + 4 i`, `i < 5`, choose
(their chunk). That is 52 additions of affine cached points and four doublings,
which are calls of `vg_ed25519_r64_add_affine_ext` and `vg_ed25519_r64_double_ext`
(`Point64.calls`).

The chunk is secret: the tables are in the static `combSym` (`combWords`),
and the entry of table `k` that the chunk's magnitude counts (one more than its
index) is selected in constant time, every entry of the table loaded, 16 bytes
at a time, at an address that depends only on `k`, and kept (`pand`, `por`)
under a mask that is all ones exactly for the magnitude (in both quadwords of
`xmm15`). The entry is negated for a chunk whose top bit is clear,
with the mask of that sign (at byte 1152), by exchanging `Y - X`
and `Y + X` and choosing between `2dT` and its negation. The entries are
affine (`Z = 1`), so an addition multiplies by `2Z = 2` with an addition
(`pointAddAffineOps`). The loop's counter `rbx`, the bit index `rcx` and the
table index `r9` are public.
-/

@[expose] public section

namespace VG.Impl.Ed25519.X86_64

open VG.X86_64
open VG.Impl.X25519.X86_64 (sc zero4 store4)

/-- Byte of the scratch holding the mask of the digit's sign. -/
def combSignMask : Nat := 1152

/-- A bit of the expanded scalar, at bit index `rcx + i`. -/
def combBit (dst : Reg) (i : Nat) : Instr :=
  .movzx8 dst { base := .rdi, index := some .rcx, disp := 768 + i }

/-- `rax`, the chunk's top bit, becomes the chunk `b₀ + 2b₁ + 4b₂ + 8b₃ + 16b₄` of the bits
at indices `rcx + 4 i`, by Horner's rule. -/
def combDigit : List Instr :=
  [.alu .add .rax (.reg .rax), combBit .rdx 12, .alu .add .rax (.reg .rdx),
    .alu .add .rax (.reg .rax), combBit .rdx 8, .alu .add .rax (.reg .rdx),
    .alu .add .rax (.reg .rax), combBit .rdx 4, .alu .add .rax (.reg .rdx),
    .alu .add .rax (.reg .rax), combBit .rdx 0, .alu .add .rax (.reg .rdx)]

/-- From the chunk `n` in `rax`: the mask of its sign (all ones if `n < 16`, from the borrow of
`n - 16`) to byte `combSignMask`, and one more than its entry's index, `16 - n` if `n < 16`
and `n - 15` if not, into `rax`. -/
def combSign : List Instr :=
  [.alu .sub .rax (.imm 16), .alu .sbb .rdx (.reg .rdx), .store (sc combSignMask) .rdx,
    .alu .xor .rax (.reg .rdx), .alu .add .rax (.imm 1)]

/-! ## The selection, from the tables in the static `combSym` -/

/-- The accumulators of the selection: `xmm0`–`xmm5`, sixteen bytes of the entry each. -/
def combAcc (c : Nat) : XReg := [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5].getD c .xmm0

/-- `[rdx + d]`: byte `d` of the table at `rdx`. -/
def combTblAt (d : Nat) : MemOp := { base := .rdx, disp := d }

/-- `rcx` all ones if `r8 = v`, else zero (`v < 2^31`). -/
def combEqMask (v : Nat) : List Instr :=
  [.mov32 .rcx (.imm (BitVec.ofNat 32 v)), .alu .xor .rcx (.reg .r8), .alu .cmp .rcx (.imm 1),
    .alu .sbb .rcx (.reg .rcx)]

/-- Entry `m` (from 1) of the table at `rdx`, its six 16-byte pieces kept in the
accumulators under the mask of `r8 = m`. -/
def combSelEntry (m : Nat) : List Instr :=
  combEqMask m ++ [.xop (.movq .xmm15 .rcx), .xop (.bin .punpcklqdq .xmm15 .xmm15)] ++
  (List.range 6).flatMap fun c =>
    [.movdquLoad .xmm14 (combTblAt (combEntryBytes * (m - 1) + 16 * c)),
      .xop (.bin .pand .xmm14 .xmm15), .xop (.bin .por (combAcc c) .xmm14)]

/-- `rdx` = the address of table `rdx = j`, the static's plus `j` tables, through `rax` and
`rcx`. -/
def combSelSetup : List Instr :=
  [.mov .rax (.reg .rdx), .mov32 .rcx (.imm (BitVec.ofNat 32 combTblBytes)), .mul .rcx,
    .leaSym .rdx combSym, .alu .add .rdx (.reg .rax)]

/-- The entry of the table at `rdx` for the magnitude `r8` to slots 4–6: the accumulators
cleared, every entry kept under its mask, and stored. -/
def combSelPass : List Instr :=
  (List.range 6).map (fun c => .xop (.bin .pxor (combAcc c) (combAcc c))) ++
  (List.range 16).flatMap (fun m => combSelEntry (m + 1)) ++
  (List.range 6).map fun c => .movdquStore (sc (offset 4 + 16 * c)) (combAcc c)

/-- Entry `r8` of table `rdx` (`combCached`, without its `2Z`) to slots 4–6. -/
def combSelect : List Instr := combSelSetup ++ combSelPass

/-- Sixteen bytes at `d` and at `e` exchanged if the mask in both quadwords of
`xmm15` is all ones: the `x ⊕ ((x ⊕ y) ∧ m)` of `cswap`, in `xmm0`–`xmm2`, so
that two loads and two stores exchange what eight and five instructions per
word did. Only SSE2, which every target of this code has. -/
def swapPieceX (d e : Nat) : List Instr :=
  [.movdquLoad .xmm0 (sc d), .movdquLoad .xmm1 (sc e), .xop (.bin .movdqa .xmm2 .xmm0),
    .xop (.bin .pxor .xmm2 .xmm1), .xop (.bin .pand .xmm2 .xmm15),
    .xop (.bin .pxor .xmm0 .xmm2), .xop (.bin .pxor .xmm1 .xmm2),
    .movdquStore (sc d) .xmm0, .movdquStore (sc e) .xmm1]

/-- The slots at `o` and `o + 32` exchanged if the mask `rcx` is all ones. -/
def swapFieldX (o : Nat) : List Instr :=
  [.xop (.movq .xmm15 .rcx), .xop (.bin .punpcklqdq .xmm15 .xmm15)] ++
    swapPieceX o (o + 32) ++ swapPieceX (o + 16) (o + 48)

/-- `2p - [x]` into `r8`–`r11` (`≡ -[x]`, for any four words): a borrow of
`2²⁵⁶ - 38 - [x]` is `2²⁵⁶ ≡ 38` too many, subtracted once, which cannot
borrow again, since the difference is then above `2²⁵⁶ - 76`. (`0 - [x]`, as
`sub` computes it, has to correct a second time: the borrow leaves a
difference below 38.) -/
def negWords (x : Nat) : List Instr :=
  [.movImm64 .r8 (BitVec.ofNat 64 (2 ^ 64 - 38)), .alu .sub .r8 (.mem (sc x)),
    .movImm64 .r9 (BitVec.allOnes 64), .alu .sbb .r9 (.mem (sc (x + 8))),
    .movImm64 .r10 (BitVec.allOnes 64), .alu .sbb .r10 (.mem (sc (x + 16))),
    .movImm64 .r11 (BitVec.allOnes 64), .alu .sbb .r11 (.mem (sc (x + 24))),
    .alu .sbb .rax (.reg .rax), .alu .and .rax (.imm 38)] ++
    [.alu .sub .r8 (.reg .rax), .alu .sbb .r9 (.imm 0), .alu .sbb .r10 (.imm 0),
      .alu .sbb .r11 (.imm 0), .alu .sbb .rax (.reg .rax), .alu .and .rax (.imm 38)]

/-- `[x]` negated if the mask `rcx` is all ones: `2p - [x]`, or `[x]` itself,
which `cmove` keeps (`test` sets `ZF` exactly for a zero mask). -/
def negField (x : Nat) : List Instr :=
  negWords x ++ [.alu .test .rcx (.reg .rcx), .cmov .e .r8 (.mem (sc x)),
    .cmov .e .r9 (.mem (sc (x + 8))), .cmov .e .r10 (.mem (sc (x + 16))),
    .cmov .e .r11 (.mem (sc (x + 24)))] ++ store4 x

/-- The cached point in slots 4–6 negated if the sign's mask is all ones:
`[Y - X, Y + X, 2dT]` becomes `[Y + X, Y - X, -2dT]`, by exchanging slots 4
and 5 and negating slot 6 under the mask in `rcx`. -/
def combNeg : List Instr :=
  [.mov .rcx (.mem (sc combSignMask))] ++ swapFieldX (offset 4) ++ negField (offset 6)

/-- For the chunk of comb `k` whose first bit has the index `rbx = 20 k + j`, `j < 4`: `rcx = rbx`
and `r9 = k`, as `13 rbx / 256`. The index is ready at once, since a step waits for its chunk. -/
def combIndex : List Instr :=
  [.mov .rcx (.reg .rbx), .mov .r9 (.reg .rbx), .alu .add .r9 (.reg .r9), .alu .add .r9 (.reg .rbx),
    .shift .shl .r9 2, .alu .add .r9 (.reg .rbx), .shift .shr .r9 8]

/-- The chunk of comb `r9` at `rcx` into `rax`. The top comb's top bit is above the scalar's: zero. -/
def combChunk : Prog isa :=
  .seq (.block [.alu .cmp .r9 (.imm 12)]) <|
  .seq (.ite .e (.block [.alu32 .xor .rax (.reg .rax)]) (.block [combBit .rax 16])) (.block combDigit)

/-- The chunk at `rbx`: the entry of table `r9` (selected by `sel`, `combSelect` or
`combSelectY`), negated for a chunk whose top bit is clear, added by `pt`. -/
def combAdd (sel : List Instr) (pt : Point64.Ops) : Prog isa :=
  .seq (.block combIndex) <|
  .seq combChunk <|
  .seq (.block (combSign ++ [.mov .r8 (.reg .rax), .mov .rdx (.reg .r9)] ++ sel ++ combNeg)) pt.aff

/-- A step: the addition of the chunk at `rbx` (`combAdd`), and `rbx` to the round's next comb. Past
the last comb, at `rbx = 260 + j`, first the doubling, and `rbx` to the next round's first comb, at
`j - 1`. The doublings and additions are `pt`'s. -/
def combStep (sel : List Instr) (pt : Point64.Ops) : Prog isa :=
  .seq (.block [.alu .cmp .rbx (.imm 260)]) <|
  .seq (.ite .ae (.seq (.block [.alu .sub .rbx (.imm 261)]) (pt.dbl true)) (.block [])) <|
  .seq (combAdd sel pt) <|
  .block [.alu .add .rbx (.imm 20), .alu .cmp .rbx (.imm 260)]

/-- `[s]B` into slots 0–3, for the scalar bits expanded into bytes 768 onward, the entries
selected by `sel`, the doublings and additions `pt`'s: calls of `vg_ed25519_r64_double_ext` and
`_add_affine_ext` (or `_adx`, with `fld`'s field multiplications), or their bodies, which the
proofs read. -/
def combMultiply (fld : Arith) (sel : List Instr := combSelect) (pt : Point64.Ops := Point64.calls fld) :
    Prog isa :=
  .seq (.block (constPoint fld combStart ++ [.mov32 .rbx (.imm 264)]))
    (.loop (combStep sel pt) .ne)

end VG.Impl.Ed25519.X86_64
