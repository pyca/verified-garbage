module

public import VerifiedGarbage.Impl.Ed448.X86_64.Wnaf.Joint
public import VerifiedGarbage.Impl.Outline.X86_64.Field

/-!
# Ed448 verification's equation on x86-64

`vg_ed448_verify_equation(pk = rdi, signature = rsi, challenge = rdx,
scratch = rcx) -> eax`: 1 if the public key and `R` (the signature's first 57
bytes) decode, `S` (its last 57) is below `L`, and `[4][S]B = [4]R + [4][k]A`
for the 456-bit challenge `k`; 0 otherwise.

Everything is computed whatever the inputs, and the checks are accumulated
in the word `BAD` of the working space, which stays 0 exactly when every one
passes: each check ORs into it a word that is 0 if and only if it passes.

* `S < L`: its byte 56 is 0 and its low 448 bits plus `2^448 - L` do not carry.
* Decoding a point (RFC 8032 §5.2.3) at `rsi` into the slots `xo` and `yo`:
  the seven words of `y`, which must be below `p` (they are equal to their
  full reduction) with bits 448–454 of the encoding 0; `u = y² - 1`,
  `v = d y² - 1`, the candidate root `x = u³v (u⁵v³)^((p-3)/4)` (by
  `rootCallFor`, X448's inversion but for its end), the check `v x² = u`, the check that `x = 0` comes with the sign bit 0, and `x`
  negated (swapped with `-x` by a mask) if its low bit is not the sign bit.
* `R` and then `A` are decoded into slots 6–7 by one loop (`vdecode`), `R`
  kept at `RX` and `RY` (`Z = 1` in slot 10). `A` is negated, and
  `Q = [S]B + [k](-A)` uses width-five non-adjacent form digits, with
  461 shared doublings and additions only for nonzero public digits.
  The signed byte streams occupy scratch 3072–3532 and 3536–3996.
  Fixed-base selection scans seventeen affine entries; public-key selection
  directly indexes seventeen projective entries. The public-key table is
  built with sixteen affine additions, without inversions, at scratch
  offsets 4096–7359. Doublings and affine additions call the existing
  point functions; projective addition uses the same field operations.
* `Q` is doubled twice and copied into slots 3–5, `R` into slots 0–2 (with
  `Z = 1`) and doubled twice, and they are compared: `X_Q Z_R = X_R Z_Q` and
  `Y_Q Z_R = Y_R Z_Q`, fully reduced.

The result is 1 if `BAD` is 0. Addresses and branches depend only on public verification inputs.
-/

@[expose] public section

namespace VG.Impl.Ed448.X86_64

open VG.X86_64
open VG.Impl.X448.X86_64 (at_ sc W w loads stores slot Field add sub cswap freeze BITS chain copyOut)

/-! ## The working space -/

/-- The pointers to the public key and the signature. -/
def PPK : Nat := 1664
def PSIG : Nat := 1672
/-- The accumulated checks: 0 if they all pass. -/
def BAD : Nat := 1688
/-- The sign bit of the point being decoded. -/
def SIGN : Nat := 1696
/-- The mask of `x`'s negation. -/
def NEG : Nat := 1704
/-- A fully reduced field element, to compare another with. -/
def CAN : Nat := 1712
/-- The bits of `k` (those of `S` are at X448's `BITS`). -/
def KBITS : Nat := 2560
/-- `R`, decoded first, kept while `A` is decoded and `Q` computed: its `X` and `Y`, above
`BAD`'s area, where no field operation writes. -/
def RX : Nat := 1768
def RY : Nat := 1824
/-- The pointer to the point the decoding loop decodes next, and the decodings left. -/
def PCUR : Nat := 1880
def CNT : Nat := 1888

/-! ## Checks -/

/-- `BAD |= rdx`. -/
def orBad : List Instr :=
  [.mov .rax (.mem (sc BAD)), .alu .or .rax (.reg .rdx), .store (sc BAD) .rax]

/-- `rdx = (rdx == 0)`. -/
def isZero : List Instr :=
  [.alu .cmp .rdx (.imm 1), .mov32 .rdx (.imm 0), .alu .adc .rdx (.imm 0)]

/-- `rdx = ⋁ (r8–r14 ⊕ [o + 8i])`: 0 exactly when `r8–r14` are the seven
words at `o`. -/
def diffWords (o : Nat) : List Instr :=
  [.alu32 .xor .rdx (.reg .rdx)] ++ (List.range 7).flatMap fun i =>
    [.mov .rax (.mem (sc (o + 8 * i))), .alu .xor .rax (.reg (w i)), .alu .or .rdx (.reg .rax)]

/-- `BAD |= 0` exactly when slots `a` and `b` hold the same field element. -/
def eqSlots (a b : Nat) : List Instr :=
  freeze (slot a) ++ (stores CAN W ++ (freeze (slot b) ++ (diffWords CAN ++ orBad)))

/-- `BAD |= 0` exactly when the 57 bytes at `rsi` are below `L`: byte 56 is
0, and the seven words below it plus `2^448 - L` (stored at `KC`, in slot 1,
which is not yet in use) do not carry. -/
def sCheck : List Instr :=
  storeK ++ (((List.range 7).map fun i => .mov (w i) (.mem (at_ .rsi (8 * i)))) ++
  (chain .add .adc W ((List.range 7).map fun i => .mem (sc (KC + 8 * i))) ++
  ([.mov32 .rdx (.imm 0), .alu .adc .rdx (.imm 0), .movzx8 .rax (at_ .rsi 56),
    .alu .or .rdx (.reg .rax)] ++ orBad)))

/-! ## Decoding a point -/

/-- `[T7] = [slot 12]^((p-3)/4)` (`rootChain`), with the field arithmetic `v`, by calls of
`vg_gf448_r64_sqn_mul`, keeping the decoding loop's public words, `PPK` and `CNT`. -/
def rootCallFor (v : FieldVariant) : Prog isa :=
  Impl.X448.X86_64.powCall v.field v.powName 12 (Impl.X448.X86_64.rootChain 12) [PPK, CNT]

/-- The 57 bytes at `rsi`: `y`'s seven words into slot `yo`, the sign bit
into `SIGN`, and `BAD |= 0` exactly when bits 448–454 are 0 and `y < p`. -/
def decodeY (yo : Nat) : List Instr :=
  ((List.range 7).map fun i => .mov (w i) (.mem (at_ .rsi (8 * i)))) ++ (stores (slot yo) W ++
  ([.movzx8 .rdx (at_ .rsi 56), .mov .rax (.reg .rdx), .shift .shr .rax 7, .store (sc SIGN) .rax,
    .alu .and .rdx (.imm 0x7f)] ++ (orBad ++
  (freeze (slot yo) ++ (diffWords (slot yo) ++ orBad)))))

/-- The sign: `x` fully reduced; `BAD |= 0` exactly when `x ≠ 0` or the
sign bit is 0; `NEG` the mask of `x`'s low bit differing from the sign bit;
then `x` swapped with `-x` (from slot 12) by that mask. -/
def decodeSign (F : Field) (xo : Nat) : List Instr :=
  freeze (slot xo) ++ ([.mov .rcx (.reg .r8), .alu .and .rcx (.imm 1), .mov .rax (.mem (sc SIGN)),
    .alu .xor .rcx (.reg .rax), .alu32 .xor .rdx (.reg .rdx), .alu .sub .rdx (.reg .rcx), .store (sc NEG) .rdx,
    .mov .rdx (.reg .r8)] ++ ((List.range 6).map (fun i => .alu .or .rdx (.reg (w (i + 1)))) ++
  (isZero ++ ([.alu .and .rdx (.reg .rax)] ++ (orBad ++
  (fieldCode F [.sub 12 xo xo, .sub 12 12 xo] ++ ([.mov .rcx (.mem (sc NEG))] ++
    cswap (slot xo) (slot 12))))))))

/-- Decode the 57 bytes at `rsi` into slots `xo` and `yo`, with the square root's power
`rt` (`rootCallFor`): `x` from `u³v` there and the root in slot 21, the check `v x² = u`,
and the sign. -/
def decode (F : Field) (xo yo : Nat) (rt : Prog isa) (em : List Item → Prog isa := inPlace F) : Prog isa :=
  .seq (em [.code (decodeY yo), .ops (decodeUV yo xo)]) <| .seq rt <|
    em [.ops [.mul xo xo 21, .sqr 12 xo, .mul 12 3 12], .code (eqSlots 12 13 ++ decodeSign F xo)]

/-! ## `[S]B + [k](-A)` -/

/-- `rcx = -[rdi + o + rbx]`: the mask of bit `rbx` of the bits at `o`. -/
def maskAt (o : Nat) : List Instr :=
  [.movzx8 .rdx { base := .rdi, index := some .rbx, disp := (o : Int) }, .alu32 .xor .rcx (.reg .rcx),
    .alu .sub .rcx (.reg .rdx)]

/-- `T` swapped into `R` by the mask `rcx`. -/
def swapT : List Instr := cswap (slot 0) (slot 3) ++ cswap (slot 1) (slot 4) ++ cswap (slot 2) (slot 5)

/-- `-A` (slots 6–7) into slots 8–9, where the affine addition reads its second point. -/
def stageA : List Instr := copyOut (slot 8) (slot 6) ++ copyOut (slot 9) (slot 7)

/-- `B` back into slots 8–9. -/
def restoreB : List Instr :=
  constSlot 8 Spec.Ed448.basePoint.X ++ constSlot 9 Spec.Ed448.basePoint.Y

/-- One bit `t = rbx - 1`, from the top, with the point operations `P`: `Q` doubled, `B` (in
slots 8–9) added and swapped in by bit `t` of `S`, `-A` (copied into slots 8–9) added and
swapped in by bit `t` of `k`, and `B` restored. -/
def vstep (P : Point64.Ops) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <| .seq P.dbl <| .seq P.add <|
  .seq (.block (maskAt BITS ++ (swapT ++ stageA))) <| .seq P.add <|
    .block (maskAt KBITS ++ (swapT ++ (restoreB ++ [.alu .test .rbx (.reg .rbx)])))

/-- The 456 bits, from 455 down to 0. -/
def vloop (P : Point64.Ops) : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm 456)]) (.loop (vstep P) .ne)

/-! ## The function -/

/-- The bits of the 57 bytes at `rsi` at `o`: byte `t` is bit `t`. -/
def bitsBodyAt (o : Nat) : List Instr :=
  [.movzx8 .rax { base := .rsi, index := some .rbx }] ++
    ((List.range 8).flatMap fun j =>
      [.mov .rdx (.reg .rax)] ++ (if j = 0 then [] else [.shift .shr .rdx j]) ++
      [.alu .and .rdx (.imm 1),
        .store8 { base := .rdi, index := some .rbx, scale := 8, disp := ((o + j : Nat) : Int) } .rdx]) ++
    [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 57)]

def bitsAt (o : Nat) : Prog isa := .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) (.loop (.block (bitsBodyAt o)) .ne)

/-- Five high zero bits for full-width signed scalar recoding. -/
def bitPadding (o : Nat) : List Instr :=
  [.alu32 .xor .rdx (.reg .rdx)] ++
    ([o - 1, o + 456, o + 457, o + 458, o + 459].map fun d => .store8 (sc d) .rdx)

def bitsAtPadded (o : Nat) : Prog isa := .seq (bitsAt o) (.block (bitPadding o))

/-- The callee-saved registers saved at the working space `rcx`, the
pointers to `A` and the signature kept in `r8` and `r9`, the working space
into `rdi`, and the challenge's into `rsi`. -/
def ventry : List Instr :=
  saveAt .rcx ++ [.mov .r8 (.reg .rdi), .mov .r9 (.reg .rsi), .mov .rdi (.reg .rcx), .mov .rsi (.reg .rdx)]

/-- The bits of `k` and `S`, before anything is stored that is read back as
an address: their stores are at a counter's offset. -/
def vbits : Prog isa :=
  .seq (bitsAtPadded KBITS) <| .seq (.block [.mov .rsi (.reg .r9), .alu .add .rsi (.imm 57)]) (bitsAtPadded BITS)

/-- The pointers to `A` and the signature saved, `BAD = 0`, and the check of
`S` (at `rsi`). -/
def vstart : List Instr :=
  [.store (sc PPK) .r8, .store (sc PSIG) .r9, .alu32 .xor .rax (.reg .rax), .store (sc BAD) .rax] ++ sCheck

/-- One decoding: slots 6–7 kept at `RX` and `RY`, the constants, and the point at `PCUR`
decoded into slots 6–7; then `PCUR` at `A`, and `CNT` moved down (ZF set at 0). -/
def vdecodeBody (F : Field) (rt : Prog isa) (em : List Item → Prog isa := inPlace F) : Prog isa :=
  .seq (.block (copyOut RX (slot 6) ++ copyOut RY (slot 7) ++ consts ++ [.mov .rsi (.mem (sc PCUR))])) <|
  .seq (decode F 6 7 rt em) <|
    .block [.mov .rsi (.mem (sc PPK)), .store (sc PCUR) .rsi, .mov .rbx (.mem (sc CNT)),
      .alu .sub .rbx (.imm 1), .store (sc CNT) .rbx]

/-- `R` (the signature's first half) decoded, then `A`: a loop of two iterations, counted by
`CNT`. `A` ends in slots 6–7 and `R` at `RX` and `RY`. -/
def vdecode (F : Field) (rt : Prog isa) (em : List Item → Prog isa := inPlace F) : Prog isa :=
  .seq (.block [.mov .rsi (.mem (sc PSIG)), .store (sc PCUR) .rsi, .mov32 .rbx (.imm 2),
    .store (sc CNT) .rbx]) (.loop (vdecodeBody F rt em) .ne)

/-- `A` negated, with the constants. -/
def vnegA (F : Field) : List Instr := consts ++ fieldCode F [.sub 6 0 6]

/-- `[4]Q` into slots 3–5, and `R` (`Z = 1`) into slots 0–2. -/
def vR : List Instr :=
  copyOut (slot 3) (slot 0) ++ (copyOut (slot 4) (slot 1) ++ (copyOut (slot 5) (slot 2) ++
    (copyOut (slot 0) RX ++ (copyOut (slot 1) RY ++ constSlot 2 1))))

/-- The point in slots 0–2 doubled twice: a loop of two iterations, counted by `rsi`. -/
def vdouble (P : Point64.Ops) : Prog isa :=
  .seq (.block [.mov32 .rsi (.imm 2)]) (.loop (.seq P.dbl (.block [.alu .sub .rsi (.imm 1)])) .ne)

/-- `[4]Q` and `[4]R` compared (`BAD |= 0` exactly when they are the same
point), the result `eax = (BAD == 0)`, and the callee-saved registers
restored. -/
def vfinish (F : Field) (P : Point64.Ops) (em : List Item → Prog isa := inPlace F) : Prog isa :=
  .seq (vdouble P) <| .seq (.block vR) <| .seq (vdouble P) <|
  em [.ops [.mul 12 3 2, .mul 13 0 5], .code (eqSlots 12 13), .ops [.mul 12 4 2, .mul 13 1 5],
    .code (eqSlots 12 13 ++ ([.mov .rdx (.mem (sc BAD))] ++ (isZero ++ ([.mov .rax (.reg .rdx)] ++
      Impl.X448.X86_64.restore))))]

/-- `vg_ed448_verify_equation` with the field multiplications `F` (as `em` emits them), the
point operations `P`, the square root's power `rt` and the tables' code as `cp` emits it. -/
def verifyEquationWith (F : Field) (P : Point64.Ops) (rt : Prog isa) (em : List Item → Prog isa := inPlace F)
    (cp : List Part → Prog isa := blockParts) : Prog isa :=
  .seq (.block ventry) <| .seq vbits <| .seq (.block vstart) <| .seq (vdecode F rt em) <|
    .seq (.block (vnegA F)) <| .seq (Wnaf.joint F P KBITS em cp) (vfinish F P em)

def verifyEquationCalls (v : FieldVariant) : Prog isa :=
  verifyEquationWith v.mulField v.calls (rootCallFor v) (inCalls v.partField) callParts

/-! ## The code both field arithmetics have, as functions -/

section
open VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-- A difference, whose arguments are in the registers it does not use. -/
def subPiece : Piece :=
  { pre := (sub mO mA mB).take ((sub mO mA mB).length - 7), post := (sub mO mA mB).drop ((sub mO mA mB).length - 7),
    marks := [mA, mB, mO], args := [.one .rcx mB, .swap .rdx mA mO], ps := [(mB, .reg .rcx), (mA, .low .rdx)],
    out := some (.rdx, mO) }

/-- A copy of a field element. -/
def copyPiece : Piece :=
  { pre := loads mA W, post := stores mO W, marks := [mA, mO], args := [.swap .rdx mA mO], ps := [(mA, .low .rdx)],
    out := some (.rdx, mO) }

/-- `decodeSign` up to the mask, which has no field operation. -/
def signMask : List Instr :=
  (decodeSign Impl.X448.X86_64.baseline 6).take ((decodeSign Impl.X448.X86_64.baseline 6).length -
    (fieldCode Impl.X448.X86_64.baseline [.sub 12 6 6, .sub 12 12 6] ++ cswap (slot 6) (slot 12)).length - 1)

/-- What `vg_ed448_verify_equation` calls: `baseShared` too, and the code with offsets last, as the rest has some of
it. -/
def equationShared : List X86_64.Shared := baseShared ++ [
  fixed "vg_ed448_r64_challenge_bits" (bitsBodyAt KBITS),
  fixed "vg_ed448_r64_verify_start" vstart,
  fixed "vg_ed448_r64_decode_y" (decodeY 7),
  fixed "vg_ed448_r64_decode_sign" signMask,
  fixed "vg_ed448_r64_check_equal" (eqSlots 12 13),
  fixed "vg_ed448_r64_key_select" (Wnaf.magnitude ++ Window.keyAddress ++ Window.directKeyCoord 0 ++
    Window.directKeyCoord 1 ++ Window.directKeyCoord 2),
  fixed "vg_ed448_r64_zero" (constSlot 3 0),
  indexed "vg_gf448_r64_sub_at" subPiece,
  indexed "vg_gf448_r64_copy_at" copyPiece]

end

/-- `verifyEquationCalls`, calling that code. -/
def verifyEquationFor (v : FieldVariant) : Prog isa :=
  (verifyEquationCalls v).outline (fun _ => []) (fun _ => false) equationShared

def verifyEquation : Prog isa := verifyEquationFor .scalar
def verifyEquationAdx : Prog isa := verifyEquationFor .adx

end VG.Impl.Ed448.X86_64
