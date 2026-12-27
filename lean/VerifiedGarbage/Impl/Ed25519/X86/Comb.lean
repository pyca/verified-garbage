module

public import VerifiedGarbage.Impl.Ed25519.X86.Point32
public import VerifiedGarbage.Impl.Ed25519.CombTable
public import VerifiedGarbage.Impl.Ed25519.X86.PointSelect
public import VerifiedGarbage.Impl.Ed25519.X86.FieldMemory

/-!
# Ed25519: base-point multiplication with a comb

The scalar's 64 nibbles `n_i` (from its bits, expanded one per byte at byte
7168 of the workspace) give `[s]B = Σ d_i [16^i]B + [17 G]B` for the digits
`d_i = n_i - 8`, from `-8` to `7`, and `G = 8 Σ_{j < 32} 256^j`. Table `j`
holds `[k]([256^j]B)` for `k ≤ 8` (`combCached`), affine and cached. The
accumulator, in slots 0–3, starts at `[G]B`; a pass of the shared main loop,
`vg_ed25519_comb_main`, adds to it, for each table `j`, the entry of one digit
that uses it, or its negation: `d_{2j+1}` in the first pass, `d_{2j}` in the
second. Four doublings between the passes, and an addition of `[G]B` after
them, give `[s]B = 16 ([G]B + Σ_j [d_{2j+1} 256^j]B) + Σ_j [d_{2j} 256^j]B +
[G]B`. That is 64 additions of affine cached points (seven multiplications
each), four doublings and one addition, as ref10's `ge_scalarmult_base` (and
so OpenSSL's) does with its signed radix-16 table. The addition of an entry is
inline in the main loop, which makes no calls; the doublings call
`vg_ed25519_r32_double`, and the last addition `vg_ed25519_r32_point_add`.

The digits are secret: their entries are selected in constant time. The
masks of the nine magnitudes `k = 0 … 8` of the digit (all ones exactly for
`|d|`) are stored in the workspace (`combMasks`). The 32 tables (of the
entries `k = 1 … 8`, 768 bytes each) are the static `combSym` (`combWords`),
whose address the function stores at byte `combTbl` of the workspace
(`combAddr`). Each word of a candidate is loaded from the table, ANDed with
the digit's mask and ORed into `ebx`: every entry of the table is read, at
addresses from the static's and the loop's counter. The entry is negated, or
not, with the mask of its digit's sign (`combSignAt`: all ones if the nibble
is below 8), by exchanging `Y - X` and `Y + X` and choosing between `2dT` and
its negation. The loop's counter, which is also the table index, lives in the
word at `combCnt` of the workspace: each step loads it into `esi`, and its
addition sums its products in `esi` (not `ebp`). The counter is public, and so
are the addresses of the bits (`edi + 8 esi` plus the pass's offset, which the
word at `combNibAt` holds).
-/

@[expose] public section

namespace VG.Impl.Ed25519.X86

open VG.X86
open VG.Impl.X25519.X86 (sc at_)

/-- Byte of the workspace holding the digit's nine masks, a word each. -/
def combMasks : Nat := 1024

/-- Byte of the workspace holding the mask of the digit's sign. -/
def combSignAt : Nat := 1152

/-- Byte of the workspace holding the pass's offset of the bits: 7172 for the odd digits, 7168
for the even ones. -/
def combNibAt : Nat := 1164

/-- Byte of the workspace holding the main loop's counter, the table index. -/
def combCnt : Nat := 1168

/-- Four doublings, calls of `vg_ed25519_r32_double`, with the counter `esi`. -/
def double4 : Prog isa :=
  .seq (.block [.mov .esi (.imm 4)]) (.loop (.seq Point32.doubleCall (.block [.alu .sub .esi (.imm 1)])) .ne)

/-- `edx = edi + 8 esi` plus the pass's offset (the word at `combNibAt`): the bits of the
digit of table `esi` are at `edx`. -/
def combBits : List Instr :=
  [.mov .edx (.reg .esi), .alu .add .edx (.reg .edx), .alu .add .edx (.reg .edx),
    .alu .add .edx (.reg .edx), .alu .add .edx (.reg .edi), .mov .eax (.mem (sc combNibAt)),
    .alu .add .edx (.reg .eax)]

/-- `eax` = the nibble `b₀ + 2b₁ + 4b₂ + 8b₃` of the bits at `edx + o`, by Horner's rule. -/
def combNibble (o : Nat) : List Instr :=
  [.movzx8 .eax (at_ .edx (o + 3)), .alu .add .eax (.reg .eax), .movzx8 .ecx (at_ .edx (o + 2)),
    .alu .add .eax (.reg .ecx), .alu .add .eax (.reg .eax), .movzx8 .ecx (at_ .edx (o + 1)),
    .alu .add .eax (.reg .ecx), .alu .add .eax (.reg .eax), .movzx8 .ecx (at_ .edx o),
    .alu .add .eax (.reg .ecx)]

/-- From the nibble `n` in `eax`: the sign's mask (all ones if `n < 8`, from the borrow of
`n - 8`) to byte `sign`, and `|n - 8|` into `eax`. -/
def combSign (sign : Nat) : List Instr :=
  [.alu .sub .eax (.imm 8), .alu .sbb .ecx (.reg .ecx), .store (sc sign) .ecx,
    .alu .xor .eax (.reg .ecx), .alu .sub .eax (.reg .ecx)]

/-- The mask of candidate `k` to byte `masks + 4k`: all ones if `eax = k`, else zero
(`eax ⊕ k - 1` borrows exactly when `eax = k`). -/
def combMask (masks k : Nat) : List Instr :=
  [.mov .ecx (.reg .eax), .alu .xor .ecx (.imm (BitVec.ofNat 32 k)), .alu .sub .ecx (.imm 1),
    .alu .sbb .ecx (.reg .ecx), .store (sc (masks + 4 * k)) .ecx]

/-- The masks of the nine candidates. -/
def combMaskAll (masks : Nat) : List Instr := (List.range 9).flatMap (combMask masks)

/-- The digit of table `esi` (bits at `edx`): its sign's and magnitudes' masks. -/
def combDigits : List Instr :=
  combBits ++ combNibble 0 ++ combSign combSignAt ++ combMaskAll combMasks

/-- Word `w` of a field element. -/
def feWord (v : Spec.X25519.Fe) (w : Nat) : BitVec 32 := BitVec.ofNat 32 (v.val / (2 ^ 32) ^ w)

/-! ## The tables -/

/-- The static holding the comb's tables. -/
def combSym : String := "VG_ED25519_COMB"

/-- Byte of the workspace holding the static's address. -/
def combTbl : Nat := 1160

/-- Word `i` (of 64 bits) of the tables: table `j = i / 96` takes 768 bytes, the `Y - X`
(`c = 0`), the `Y + X` (`c = 1`) and the `2dT` (`c = 2`) of its entries `m + 1 = 1 … 8`, four
words each. -/
def combWord (i : Nat) : BitVec 64 :=
  let e := combCached (i / 96) (i % 32 / 4 + 1)
  BitVec.ofNat 64 ((if i % 96 < 32 then e.X else if i % 96 < 64 then e.Y else e.Z).val /
    2 ^ (64 * (i % 4)))

/-- The words of the 32 tables, as the static `combSym` holds them. -/
def combWords : List (BitVec 64) := (List.range (32 * 96)).map combWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-- The static's address, obtained in a balanced four-byte CALL frame (`symPush`; the saved
`eip` is popped into `ecx`), stored at byte `combTbl` of the workspace, whose address is
argument `i`. -/
def combAddr (i : Nat) : Prog isa :=
  .seq (.frame (.symPush .eax combSym) (.block []) (.pop .ecx 1))
    (.block [.mov .edx (.mem (at_ .esp (4 + 4 * i))), .store (at_ .edx combTbl) .eax])

/-- `ecx` = the address of table `esi`: the static's, plus 768 bytes a table (`eax = 256 esi`,
added three times). -/
def tblAddr : List Instr :=
  [.mov .eax (.reg .esi)] ++ List.replicate 8 (.alu .add .eax (.reg .eax)) ++
    [.mov .ecx (.mem (sc combTbl))] ++ List.replicate 3 (.alu .add .ecx (.reg .eax))

/-- Word `w` of candidate `k`, at `ecx + d`: loaded, masked with the digit's mask and ORed into
`ebx`. -/
def selectCand (d k : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ecx d)), .alu .and .eax (.mem (sc (combMasks + 4 * k))), .alu .or .ebx (.reg .eax)]

/-- The start of word `w`'s selection: `1` for `|d| = 0` in word 0 of the identity's `Y - X`
and `Y + X` (`one`), else `0`. -/
def selectStart (one : Bool) (w : Nat) : List Instr :=
  if one && w == 0 then [.mov .ebx (.mem (sc combMasks)), .alu .and .ebx (.imm 1)]
  else [.mov .ebx (.imm 0)]

/-- Word `w` of entry `|d|`'s coordinate `c` (at `ecx + 256 c`), to byte `o + 4w`; entry 0's
(the identity's) is `1` (if `one`) or `0`. -/
def selectWord (one : Bool) (c o w : Nat) : List Instr :=
  selectStart one w ++
    (List.range 8).flatMap (fun m => selectCand (256 * c + 32 * m + 4 * w) (m + 1)) ++
    [.store (sc (o + 4 * w)) .ebx]

/-- Coordinate `c` of entry `|d|`, to byte `o`. -/
def selectField (one : Bool) (c o : Nat) : List Instr :=
  (List.range 8).flatMap fun w => selectWord one c o w

/-- The digit's entry from table `esi`, to slots 4–6. -/
def combSelect : List Instr :=
  tblAddr ++ selectField true 0 (offset 4) ++ selectField true 1 (offset 5) ++ selectField false 2 (offset 6)

/-- The cached point in slots `a`, `b`, `c` negated if its digit is negative, that is if the
mask of its sign at byte `sign` is all ones: `[Y - X, Y + X, 2dT]` becomes
`[Y + X, Y - X, -2dT]`, by exchanging slots `a` and `b`, and slots `c` and 8 (`0 - 2dT`, with
zero in slot 21). -/
def combNeg (a b c : Slot) (sign : Nat) : List Instr :=
  fieldCode [.sub 8 21 c] ++ [.mov .ecx (.mem (sc sign))] ++ swapFields [(a, b), (c, 8)]

/-- The counter, to `esi`. -/
def combLoad : List Instr := [.mov .esi (.mem (sc combCnt))]

/-- The counter, one more, and compared with 32. -/
def combNext : List Instr :=
  [.mov .eax (.mem (sc combCnt)), .alu .add .eax (.imm 1), .store (sc combCnt) .eax,
    .alu .cmp .eax (.imm 32)]

/-- Step `j` (the word at `combCnt`): the digit's entry of table `j`, negated for a negative
digit, added to the accumulator. ZF is clear while another step follows. -/
def combStep : Prog isa :=
  .seq (.block combLoad) <|
  .seq (.block combDigits) <|
  .seq (.block combSelect) <|
  .seq (.block (combNeg 4 5 6 combSignAt)) <|
  .seq (.block (fieldCodeS pointAddAffineOps)) <|
  .block combNext

/-- A pass: the 32 tables' digits, for scalar bits expanded from byte 7168 at the offset the
word at `combNibAt` holds, added to the accumulator in slots 0–3, with zero in slot 21 and the
tables' address at `combTbl`. This loop makes no calls. -/
def combMain : Prog isa :=
  .seq (.block [.mov .eax (.imm 0), .store (sc combCnt) .eax]) (.loop combStep .ne)

/-- A call of the main loop. -/
def combMainCall : Prog isa := .call "vg_ed25519_comb_main" combMain

/-- The offset of the pass's bits to the word at `combNibAt`. -/
def combNib (o : Nat) : List Instr := [.mov .eax (.imm (BitVec.ofNat 32 o)), .store (sc combNibAt) .eax]

/-- The accumulator at `[G]B`, zero in slot 21, and the first pass's offset. -/
def combInit : List Instr :=
  fieldCode ([.const 21 0] ++ constPointOps combG) ++ combNib 7172

/-- `[G]B` into slots 4–7, the second point of `vg_ed25519_r32_point_add`. -/
def combLast : List Instr := fieldCode [.const 4 combG.X, .const 5 combG.Y, .const 6 combG.Z, .const 7 combG.T]

/-- `[s]B` into slots 0–3 (with `d` in slot 16): the odd digits' pass, four doublings, the even
digits' pass, and the addition of `[G]B`. -/
def combMultiply : Prog isa :=
  .seq (.block combInit) <| .seq combMainCall <| .seq double4 <| .seq (.block (combNib 7168)) <|
  .seq combMainCall <| .seq (.block combLast) Point32.addCall

end VG.Impl.Ed25519.X86
