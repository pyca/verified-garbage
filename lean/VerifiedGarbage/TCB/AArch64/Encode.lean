module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Machine code of the AArch64 model's instructions

**Trusted.** The 32-bit encoding of each straight-line instruction of the
model (`Instr`), and of the return: what the printer (`Print.lean`) emits,
as `.inst <word>`, in place of the instruction's text, so that what runs is
these words, not the assembler's reading of a mnemonic. Branches (`cbz`,
`cbnz`, `tbz`, `tbnz`, `b.cond`, `b`), calls (`bl`), the address of a static (`adrp` and `add` of its
page offset, whose bytes the linker writes) and alignment (`.p2align`) are
still printed as text for the assembler and linker to lay out.

Each encoding is the one the Arm Architecture Reference Manual for A-profile
(DDI 0487) gives for the instruction the model's semantics describes, in
section C6.2 ("Alphabetical list of A64 base instructions") for the general
purpose ones and C7.2 ("Alphabetical list of A64 Advanced SIMD and
floating-point instructions") for the vector ones, by the name in each
definition's docs, with the SVE2 `XAR` of the SVE chapter (C8.2). Where an
alias is printed (`mov`, `cmp`, `tst`, `neg`, `ror`, `lsl`, `lsr`, `asr`, `ubfx`, `bfxil`, `mul`, `umull`, `not`)
the encoding is the instruction it stands for, as its section says ("This
instruction is an alias of …"). Every encoding is the one the assembler
gives the printed text: `ldr`, `str`, `ldrb`, `strb`, `ldrh`, `strh` with an offset are
the unsigned-offset forms (`LDR (immediate)`, … "Unsigned offset"), which the
model's semantics require, never `LDUR`, whose forms are printed as `ldur`,
`ldurb` and `ldurh` (and `stur`, `sturb` and `sturh`); an `add`/`sub` immediate below
4096 is unshifted.

`encode` is `none` for an instruction whose operand does not fit its field,
which the printer reports as unencodable (`Printer.unencodable`) and the
emitter refuses (`Rust.checkEncodable`), rather than truncating it; and for
the instructions printed as text (`adrSym`, `align`).

A field is placed by a product, `v * 2 ^ k` (the value `v` from bit `k` up),
not by a shift, `v <<< k`: the two are equal, and the compiled shift of
natural numbers goes through Lean's big numbers even when they are small
(a quarter of the time of encoding x86-64's instructions, measured).
-/

@[expose] public section

namespace VG.AArch64

/-- The number `n` of `x<n>`/`w<n>`. -/
def Reg.index : Reg → Nat
  | .x0 => 0 | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7
  | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 => 14
  | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x19 => 19 | .x20 => 20 | .x21 => 21
  | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28
  | .x29 => 29 | .x30 => 30

namespace Enc

/-- Register 31, the stack pointer or the zero register by context. -/
def r31 : Nat := 31

/-- `sf`: bit 31, 1 for the 64-bit form. -/
def sf : Size → Nat
  | .w => 0
  | .x => 1 * 2 ^ 31

/-- `N` (bit 22) of the bitfield and extract instructions: `sf`. -/
def nBit : Size → Nat
  | .w => 0
  | .x => 1 * 2 ^ 22

/-- `Rd`/`Rt` (4–0), `Rn` (9–5), `Rm` (20–16). -/
def rdnm (d n m : Nat) : Nat := m * 2 ^ 16 ||| n * 2 ^ 5 ||| d

/-- An instruction `base` on `Rd`/`Rt` (4–0) and `Rn` (9–5). -/
def rdn (base d n : Nat) : Option (List Nat) := some [base ||| n * 2 ^ 5 ||| d]

/-- The condition codes (C1.2.4, "Condition code"). -/
def cond : CondCode → Nat
  | .eq => 0 | .ne => 1 | .hs => 2 | .lo => 3 | .mi => 4 | .pl => 5 | .vs => 6 | .vc => 7
  | .hi => 8 | .ls => 9 | .ge => 10 | .lt => 11 | .gt => 12 | .le => 13

/-- `ADD`/`SUB` (immediate), `imm < 4096` (`sh = 0`): `sf op S 100010 sh
imm12 Rn Rd`. -/
def addSubImm (base : Nat) (sz : Size) (d n imm : Nat) : Option Nat :=
  if imm < 4096 then some (base ||| sf sz ||| imm * 2 ^ 10 ||| n * 2 ^ 5 ||| d) else none

/-- The `shift` field (23–22) of an instruction whose second operand is
shifted: LSL is `00` and LSR `01`. -/
def shiftType : RegShift → Nat
  | .lsl => 0
  | .lsr => 1 * 2 ^ 22

/-- An instruction `base` on `d`, `n` and `m` shifted by `sh` (`imm6`, bits
15–10), `sh < size`. -/
def shifted (base : Nat) (st : RegShift) (sz : Size) (d n m sh : Nat) : Option (List Nat) :=
  if sh < sz.bits then some [base ||| sf sz ||| shiftType st ||| sh * 2 ^ 10 ||| rdnm d n m] else none

/-- The `size` field (31–30) of a load or store of a general-purpose register. -/
def msize (ms : MemSize) : Nat := ms.log * 2 ^ 30

/-- The `size` field (23–22) of a vector instruction on the lanes of an
arrangement. -/
def vsize : VArr → Nat
  | .b16 => 0 | .h8 => 1 | .s4 => 2 | .d2 => 3

/-- `log2` of the lane size in bytes. -/
def vlog : VArr → Nat
  | .b16 => 0 | .h8 => 1 | .s4 => 2 | .d2 => 3

/-- The `imm5` of an element of the arrangement at index `i` (DUP, INS,
UMOV: `imm5 = i : 1 : 0…0`, the 1 at bit `log2 esize - 3`); `none` if `i` is
not a lane. -/
def imm5 (a : VArr) (i : Nat) : Option Nat :=
  if i < 16 >>> vlog a then some ((i <<< (vlog a + 1)) ||| (1 <<< vlog a)) else none

/-- A vector instruction `base` on `d`, `n`, `m`. -/
def v3 (base : Nat) (d n m : VReg) : Nat := base ||| rdnm d.index n.index m.index

/-- A vector instruction `base` on `d`, `n`. -/
def v2 (base : Nat) (d n : VReg) : Nat := base ||| n.index * 2 ^ 5 ||| d.index

end Enc

open Enc in
/-- `ldr xzr, [sp]`, the probe after each step of `alloc` ("Probes" in
`Print.lean`): "LDR (immediate)", unsigned offset, of `xzr` (`Rt = 31`) at
`[sp]` (`Rn = 31`, `imm12 = 0`). -/
def probeWord : Nat := 0xF9400000 ||| r31 * 2 ^ 5 ||| r31

open Enc in
/-- `add sp, sp, #imm` (`base = 0x11000000`) or `sub sp, sp, #imm` (`base =
0x51000000`), 64-bit: unshifted (`sh = 0`) if `imm < 4096`, else shifted
(`sh = 1`, bit 22: `imm = imm12 << 12`) if `imm` is a multiple of 4096 below
2²⁴. -/
def spImm (base imm : Nat) : Option Nat :=
  if imm < 4096 then addSubImm base .x r31 r31 imm
  else if imm % 4096 = 0 ∧ imm / 4096 < 4096 then
    some (base ||| sf .x ||| 2 ^ 22 ||| imm / 4096 * 2 ^ 10 ||| r31 * 2 ^ 5 ||| r31)
  else none

/-- The immediates of the `add`s that release a frame of `bytes` bytes: its
whole pages, shifted, then the rest. -/
def freeParts (bytes : Nat) : List Nat :=
  (if bytes < 4096 then [] else [bytes / 4096 * 4096]) ++
    (if bytes % 4096 = 0 then [] else [bytes % 4096])

open Enc in
/-- The word of an AdvSIMD or cryptographic instruction (C7.2), its 128-bit
(`Q = 1`) form but where the arrangement is 64-bit (`umull`, `umlal`,
`pmull` of the low halves); `none` if an operand does not fit its field. -/
def VOp.encode : VOp → Option Nat
  -- "MOV (vector)": alias of ORR (vector) with `Rm = Rn`.
  | .mov d n => some (v3 0x4EA01C00 d n n)
  -- "MOVI", 64-bit variant `op = 1, cmode = 1110`, `Q = 1`, all bits 0.
  | .movi0 d => some (0x6F00E400 ||| d.index)
  -- "MOVI", 8-bit: `0 Q op 0111100000 abc cmode 01 defgh Rd`, `op = 0`, `cmode = 1110`.
  | .moviB d imm =>
    if imm < 256 then some (0x4F00E400 ||| imm / 32 * 2 ^ 16 ||| imm % 32 * 2 ^ 5 ||| d.index) else none
  -- "DUP (general)": `0 Q 0 01110000 imm5 0 0001 1 Rn Rd`.
  | .dup a d n => (imm5 a 0).map fun i => 0x4E000C00 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index
  -- "INS (general)" (alias MOV (from general)): `0 1 0 01110000 imm5 0 0011 1 Rn Rd`.
  | .ins a d i n => (imm5 a i).map fun i => 0x4E001C00 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index
  -- "DUP (element)", scalar (alias MOV (scalar)): `01 0 11110000 imm5 0 0000 1 Rn Rd`.
  | .dupS d n i => (imm5 .s4 i).map fun i => 0x5E000400 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index
  -- "DUP (element)", vector: `0 Q 0 01110000 imm5 0 0000 1 Rn Rd`.
  | .dupE a d n i => (imm5 a i).map fun i => 0x4E000400 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index
  -- "INS (element)" (alias MOV (element)): `0 1 1 01110000 imm5 0 imm4 1 Rn Rd`,
  -- `imm4 = j << log2 esize`.
  | .insE a d i n j => do
    let i5 ← imm5 a i
    if j < 16 >>> vlog a then
      some (0x6E000400 ||| i5 * 2 ^ 16 ||| (j <<< vlog a) * 2 ^ 11 ||| n.index * 2 ^ 5 ||| d.index)
    else none
  -- "CMEQ (register)".
  | .cmeq a d n m => some (v3 (0x6E208C00 ||| vsize a * 2 ^ 22) d n m)
  -- "CMHI (register)", "CMHS (register)".
  | .cmp .hi a d n m => some (v3 (0x6E203400 ||| vsize a * 2 ^ 22) d n m)
  | .cmp .hs a d n m => some (v3 (0x6E203C00 ||| vsize a * 2 ^ 22) d n m)
  -- "BSL", "BIT", "BIF".
  | .bsel .bsl d n m => some (v3 0x6E601C00 d n m)
  | .bsel .bit d n m => some (v3 0x6EA01C00 d n m)
  | .bsel .bif d n m => some (v3 0x6EE01C00 d n m)
  -- "AND (vector)", "ORR (vector, register)", "EOR (vector)", "BIC (vector,
  -- register)", "ORN (vector)".
  | .logic .and d n m => some (v3 0x4E201C00 d n m)
  | .logic .orr d n m => some (v3 0x4EA01C00 d n m)
  | .logic .eor d n m => some (v3 0x6E201C00 d n m)
  | .logic .bic d n m => some (v3 0x4E601C00 d n m)
  | .logic .orn d n m => some (v3 0x4EE01C00 d n m)
  -- "NOT" (alias MVN).
  | .not d n => some (v2 0x6E205800 d n)
  -- "ADD (vector)", "SUB (vector)".
  | .add a d n m => some (v3 (0x4E208400 ||| vsize a * 2 ^ 22) d n m)
  | .sub a d n m => some (v3 (0x6E208400 ||| vsize a * 2 ^ 22) d n m)
  -- "ADDV", "UADDLV": no `.2d` form.
  | .addv a d n => if a == .d2 then none else some (v2 (0x4E31B800 ||| vsize a * 2 ^ 22) d n)
  | .uaddlv a d n => if a == .d2 then none else some (v2 (0x6E303800 ||| vsize a * 2 ^ 22) d n)
  -- Their 64-bit forms (`Q = 0`), `size = 00`; "CNT", `.8b`: `0 Q 0 01110 size 10000
  -- 00101 10 Rn Rd`, `size = 00`, `Q = 0`.
  | .addv8 d n => some (v2 0x0E31B800 d n)
  | .uaddlv8 d n => some (v2 0x2E303800 d n)
  | .cnt8 d n => some (v2 0x0E205800 d n)
  -- "ADDP (vector)", "CMTST", `.16b`: `0 Q 0 01110 size 1 Rm opcode 1 Rn Rd`, `opcode`
  -- 10111, 10001; "USHL": `0 Q 1 01110 size 1 Rm 01000 1 Rn Rd`.
  | .addpB d n m => some (v3 0x4E20BC00 d n m)
  | .cmtstB d n m => some (v3 0x4E208C00 d n m)
  | .ushl a d n m => some (v3 (0x6E204400 ||| vsize a * 2 ^ 22) d n m)
  -- "SHL", "SLI": `immh:immb = esize + shift`, `shift < esize`; "USHR",
  -- "SRI", "SSHR", "USRA", "SSRA": `immh:immb = 2 * esize - shift`, `1 ≤ shift ≤ esize`.
  | .shift op a d n sh =>
    let e := a.esize
    let left := fun (base : Nat) => if sh < e then some (v2 (base ||| (e + sh) * 2 ^ 16) d n) else none
    let right := fun (base : Nat) =>
      if 1 ≤ sh ∧ sh ≤ e then some (v2 (base ||| (2 * e - sh) * 2 ^ 16) d n) else none
    match op with
    | .shl => left 0x4F005400
    | .sli => left 0x6F005400
    | .ushr => right 0x6F000400
    | .sri => right 0x6F004400
    | .sshr => right 0x4F000400
    | .usra => right 0x6F001400
    | .ssra => right 0x4F001400
  -- "EXT": `0 Q 101110 00 0 Rm 0 imm4 0 Rn Rd`, `imm < 16`.
  | .ext d n m imm => if imm < 16 then some (v3 (0x6E000000 ||| imm * 2 ^ 11) d n m) else none
  -- "REV32", "REV64".
  | .rev .rev32b d n => some (v2 0x6E200800 d n)
  | .rev .rev32h d n => some (v2 0x6E600800 d n)
  | .rev .rev64b d n => some (v2 0x4E200800 d n)
  | .rev .rev64s d n => some (v2 0x4EA00800 d n)
  -- "ZIP1", "ZIP2", "TRN1", "TRN2", "UZP1", "UZP2".
  | .perm op a d n m =>
    let base := match op with
      | .zip1 => 0x4E003800 | .zip2 => 0x4E007800 | .trn1 => 0x4E002800
      | .trn2 => 0x4E006800 | .uzp1 => 0x4E001800 | .uzp2 => 0x4E005800
    some (v3 (base ||| vsize a * 2 ^ 22) d n m)
  -- "TBL", "TBX": `0 Q 001110 000 Rm 0 len op 00 Rn Rd`, `1 ≤ len ≤ 4`.
  | .tbl d n m => some (v3 0x4E000000 d n m)
  | .tbl8 d n m => some (v3 0x0E000000 d n m)
  | .tblN x len d n m =>
    if 1 ≤ len ∧ len ≤ 4 then
      some (v3 (0x4E000000 ||| (len - 1) * 2 ^ 13 ||| (if x then 1 * 2 ^ 12 else 0)) d n m)
    else none
  -- "UMULL, UMULL2", "UMLAL, UMLAL2" (`size = 10`, or `01` for the `H` forms).
  | .umull hi d n m => some (v3 (if hi then 0x6EA0C000 else 0x2EA0C000) d n m)
  | .umlal hi d n m => some (v3 (if hi then 0x6EA08000 else 0x2EA08000) d n m)
  | .umullH hi d n m => some (v3 (if hi then 0x6E60C000 else 0x2E60C000) d n m)
  | .umlalH hi d n m => some (v3 (if hi then 0x6E608000 else 0x2E608000) d n m)
  -- "SMULL, SMULL2 (vector)": `0 Q 0 01110 size 1 Rm 1100 00 Rn Rd`, and "SMLAL,
  -- SMLAL2 (vector)": `0 Q 0 01110 size 1 Rm 1000 00 Rn Rd`; `size = 10`, and
  -- `size = 01` for `smlalH`.
  | .smull hi d n m => some (v3 (if hi then 0x4EA0C000 else 0x0EA0C000) d n m)
  | .smlal hi d n m => some (v3 (if hi then 0x4EA08000 else 0x0EA08000) d n m)
  | .smlalH hi d n m => some (v3 (if hi then 0x4E608000 else 0x0E608000) d n m)
  -- "SMULL, SMULL2 (by element)": `0 Q 0 01111 size L M Rm 1010 H 0 Rn Rd`, and "SMLAL,
  -- SMLAL2 (by element)": `… 0010 H 0 Rn Rd`; `size = 10`: the register `M:Rm` (bits
  -- 20–16), the index `H:L` (bits 11, 21).
  | .smullE d n m i =>
    if i < 4 then some (v3 (0x0F80A000 ||| (i >>> 1) * 2 ^ 11 ||| (i % 2) * 2 ^ 21) d n m) else none
  | .smlalE d n m i =>
    if i < 4 then some (v3 (0x0F802000 ||| (i >>> 1) * 2 ^ 11 ||| (i % 2) * 2 ^ 21) d n m) else none
  -- "UADDW, UADDW2": `0 Q 1 01110 size 1 Rm 0001 00 Rn Rd`, `size = 00`.
  | .uaddw hi d n m => some (v3 (if hi then 0x6E201000 else 0x2E201000) d n m)
  -- "MUL (vector)", "MLA (vector)", "MLS (vector)", "SQDMULH (vector)",
  -- "UMIN", `.4s`.
  | .mul d n m => some (v3 0x4EA09C00 d n m)
  | .mla d n m => some (v3 0x4EA09400 d n m)
  | .mls d n m => some (v3 0x6EA09400 d n m)
  | .sqdmulh d n m => some (v3 0x4EA0B400 d n m)
  | .umin d n m => some (v3 0x6EA06C00 d n m)
  -- "UMIN", "UMAX", `.16b`.
  | .uminB d n m => some (v3 0x6E206C00 d n m)
  | .umaxB d n m => some (v3 0x6E206400 d n m)
  -- The same and "SQRDMULH (vector)", `.8h`.
  | .mulH op d n m =>
    let base := match op with
      | .mul => 0x4E609C00 | .mla => 0x4E609400 | .mls => 0x6E609400
      | .sqdmulh => 0x4E60B400 | .sqrdmulh => 0x6E60B400
    some (v3 base d n m)
  -- "MUL (by element)", "MLA (by element)", "MLS (by element)", "SQDMULH (by
  -- element)", "SQRDMULH (by element)", `.8h` (`size = 01`): `Rm` is `v0`–`v15`
  -- (bits 19–16), the index `H:L:M` (bits 11, 21, 20).
  | .mulHE op d n m i =>
    if m.index < 16 ∧ i < 8 then
      let base := match op with
        | .mul => 0x4F408000 | .mla => 0x6F400000 | .mls => 0x6F404000
        | .sqdmulh => 0x4F40C000 | .sqrdmulh => 0x4F40D000
      some (base ||| (i >>> 2) * 2 ^ 11 ||| ((i >>> 1) % 2) * 2 ^ 21 ||| (i % 2) * 2 ^ 20 |||
        m.index * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index)
    else none
  -- "PMULL, PMULL2", `size = 11` (`.1q` from `.1d`/`.2d`).
  | .pmull hi d n m => some (v3 (if hi then 0x4EE0E000 else 0x0EE0E000) d n m)
  -- "PMULL, PMULL2", `size = 00` (`.8h` from `.8b`/`.16b`): `0 Q 0 01110 size
  -- 1 Rm 1110 00 Rn Rd`.
  | .pmull8 hi d n m => some (v3 (if hi then 0x4E20E000 else 0x0E20E000) d n m)
  -- "AESE", "AESD", "AESMC", "AESIMC".
  | .aese d n => some (v2 0x4E284800 d n)
  | .aesd d n => some (v2 0x4E285800 d n)
  | .aesmc d n => some (v2 0x4E286800 d n)
  | .aesimc d n => some (v2 0x4E287800 d n)
  -- "SHA1C", "SHA1P", "SHA1M", "SHA1H", "SHA1SU0", "SHA1SU1".
  | .sha1 .c d n m => some (v3 0x5E000000 d n m)
  | .sha1 .p d n m => some (v3 0x5E001000 d n m)
  | .sha1 .m d n m => some (v3 0x5E002000 d n m)
  | .sha1h d n => some (v2 0x5E280800 d n)
  | .sha1su0 d n m => some (v3 0x5E003000 d n m)
  | .sha1su1 d n => some (v2 0x5E281800 d n)
  -- "SHA256H", "SHA256H2", "SHA256SU0", "SHA256SU1".
  | .sha256h d n m => some (v3 0x5E004000 d n m)
  | .sha256h2 d n m => some (v3 0x5E005000 d n m)
  | .sha256su0 d n => some (v2 0x5E282800 d n)
  | .sha256su1 d n m => some (v3 0x5E006000 d n m)
  -- "SHA512H", "SHA512H2", "SHA512SU0", "SHA512SU1".
  | .sha512h d n m => some (v3 0xCE608000 d n m)
  | .sha512h2 d n m => some (v3 0xCE608400 d n m)
  | .sha512su0 d n => some (v2 0xCEC08000 d n)
  | .sha512su1 d n m => some (v3 0xCE608800 d n m)
  -- "SM4E": `11001110 11000000 100001 Rn Rd`; "SM4EKEY": `11001110 011 Rm
  -- 110010 Rn Rd`.
  | .sm4e d n => some (v2 0xCEC08400 d n)
  | .sm4ekey d n m => some (v3 0xCE60C800 d n m)
  -- "SM3SS1": `11001110 010 Rm 0 Ra Rn Rd`; "SM3TT1A", "SM3TT1B", "SM3TT2A",
  -- "SM3TT2B": `11001110 010 Rm 10 imm2 opcode Rn Rd`, `opcode` 00, 01, 10,
  -- 11; "SM3PARTW1", "SM3PARTW2": `11001110 011 Rm 1100 opcode Rn Rd`,
  -- `opcode` 00, 01.
  | .sm3ss1 d n m a => some (v3 (0xCE400000 ||| a.index * 2 ^ 10) d n m)
  | .sm3tt op d n m i =>
    if i < 4 then
      let opcode := match op with | .tt1a => 0 | .tt1b => 1 | .tt2a => 2 | .tt2b => 3
      some (v3 (0xCE408000 ||| i * 2 ^ 12 ||| opcode * 2 ^ 10) d n m)
    else none
  | .sm3partw1 d n m => some (v3 0xCE60C000 d n m)
  | .sm3partw2 d n m => some (v3 0xCE60C400 d n m)
  -- "EOR3", "BCAX": `Ra` at bits 14–10; "RAX1"; "XAR": `imm6` at 15–10.
  | .eor3 d n m a => some (v3 (0xCE000000 ||| a.index * 2 ^ 10) d n m)
  | .bcax d n m a => some (v3 (0xCE200000 ||| a.index * 2 ^ 10) d n m)
  | .rax1 d n m => some (v3 0xCE608C00 d n m)
  | .xar d n m imm => if imm < 64 then some (v3 (0xCE800000 ||| imm * 2 ^ 10) d n m) else none
  -- SVE2 "XAR", `.s` (C8.2): `00000100 tszh 1 tszl imm3 001101 Zm Zdn`, with
  -- `tszh:tszl:imm3 = 2 * esize - rot`, `1 ≤ rot ≤ 32`.
  | .xarS d m rot =>
    if 1 ≤ rot ∧ rot ≤ 32 then
      let v := 64 - rot
      some (0x04203400 ||| (v >>> 5) * 2 ^ 22 ||| ((v >>> 3) % 4) * 2 ^ 19 ||| (v % 8) * 2 ^ 16 |||
        m.index * 2 ^ 5 ||| d.index)
    else none

open Enc in
/-- The words of an instruction, in order: one for each instruction
`Instr.asm` (`Print.lean`) names, but the branches and labels of
`allocDyn`'s loop, which are text (`Instr.textOnly`); `none` if an operand
does not fit its field, or for the instructions printed as text (`adrSym`,
`align`). -/
def Instr.encode : Instr → Option (List Nat)
  -- "ADD (shifted register)", "SUB (shifted register)", "ADDS (shifted
  -- register)", "SUBS (shifted register)", no shift: `sf op S 01011 00 0 Rm
  -- 000000 Rn Rd`.
  | .add sz d n m => some [0x0B000000 ||| sf sz ||| rdnm d.index n.index m.index]
  | .sub sz d n m => some [0x4B000000 ||| sf sz ||| rdnm d.index n.index m.index]
  | .adds sz d n m => some [0x2B000000 ||| sf sz ||| rdnm d.index n.index m.index]
  | .subs sz d n m => some [0x6B000000 ||| sf sz ||| rdnm d.index n.index m.index]
  -- "ADC", "ADCS", "SBC", "SBCS": `sf op S 11010000 Rm 000000 Rn Rd`.
  | .adc sz d n m => some [0x1A000000 ||| sf sz ||| rdnm d.index n.index m.index]
  | .adcs sz d n m => some [0x3A000000 ||| sf sz ||| rdnm d.index n.index m.index]
  | .sbc sz d n m => some [0x5A000000 ||| sf sz ||| rdnm d.index n.index m.index]
  | .sbcs sz d n m => some [0x7A000000 ||| sf sz ||| rdnm d.index n.index m.index]
  -- "CSEL": `sf 0 0 11010100 Rm cond 00 Rn Rd`; "CSINC": `… 01 Rn Rd`; "CSNEG": `sf 1 0 11010100 Rm
  -- cond 01 Rn Rd`; "CSINV": `… 00 Rn Rd`.
  | .csel sz d n m => some [0x1A800000 ||| sf sz ||| cond .hs * 2 ^ 12 ||| rdnm d.index n.index m.index]
  | .cselc sz d n m c => some [0x1A800000 ||| sf sz ||| cond c * 2 ^ 12 ||| rdnm d.index n.index m.index]
  | .cselz d n c => some [0x1A800000 ||| sf .x ||| cond c * 2 ^ 12 ||| rdnm d.index n.index r31]
  | .cselZr d m c => some [0x1A800000 ||| sf .x ||| cond c * 2 ^ 12 ||| rdnm d.index r31 m.index]
  | .csinc sz d n m c => some [0x1A800400 ||| sf sz ||| cond c * 2 ^ 12 ||| rdnm d.index n.index m.index]
  | .csneg sz d n m c => some [0x5A800400 ||| sf sz ||| cond c * 2 ^ 12 ||| rdnm d.index n.index m.index]
  | .csinv sz d n m c => some [0x5A800000 ||| sf sz ||| cond c * 2 ^ 12 ||| rdnm d.index n.index m.index]
  -- "CSET": CSINC (`sf 0 0 11010100 Rm cond 0 1 Rn Rd`) with `Rn = Rm = 31`
  -- and the inverse condition, which differs in the lowest bit.
  | .cset d c => some [0x1A800400 ||| sf .x ||| (cond c ^^^ 1) * 2 ^ 12 ||| rdnm d.index r31 r31]
  -- "TST (shifted register)": alias of ANDS (shifted register) with `Rd = 31`.
  | .tst sz n m => some [0x6A000000 ||| sf sz ||| rdnm r31 n.index m.index]
  -- "TST (immediate)", 64-bit: ANDS (immediate), `1 11 100100 N immr imms Rn
  -- Rd`, with `Rd = 31`.
  | .tstImm n bitN immr imms => bitmask 0xF2000000 r31 n.index bitN immr imms
  -- "CMP (shifted register)", 64-bit: SUBS (shifted register) with `Rd = 31`.
  | .cmp n m => some [0x6B000000 ||| sf .x ||| rdnm r31 n.index m.index]
  -- "SUBS (immediate)", 64-bit; "CMP (immediate)" is it with `Rd = 31`.
  | .cmpImm n imm => (addSubImm 0x71000000 .x r31 n.index imm).map ([·])
  -- "CMN (immediate)", 64-bit: "ADDS (immediate)" with `Rd = 31`.
  | .cmnImm n imm => (addSubImm 0x31000000 .x r31 n.index imm).map ([·])
  | .subsImm d n imm => (addSubImm 0x71000000 .x d.index n.index imm).map ([·])
  -- "CCMP (immediate)": `sf 1 1 11010010 imm5 cond 1 0 Rn 0 nzcv`.
  | .ccmp sz n imm nzcv c =>
    if imm < 32 ∧ nzcv < 16 then
      some [0x7A400800 ||| sf sz ||| imm * 2 ^ 16 ||| cond c * 2 ^ 12 ||| n.index * 2 ^ 5 ||| nzcv]
    else none
  -- "CCMP (register)": `sf 1 1 11010010 Rm cond 0 0 Rn 0 nzcv`.
  | .ccmpR sz n m nzcv c =>
    if nzcv < 16 then
      some [0x7A400000 ||| sf sz ||| m.index * 2 ^ 16 ||| cond c * 2 ^ 12 ||| n.index * 2 ^ 5 ||| nzcv]
    else none
  -- The 32-bit forms of the same CMP and SUBS.
  | .cmp32 n m => some [0x6B000000 ||| sf .w ||| rdnm r31 n.index m.index]
  | .cmpImm32 n imm => (addSubImm 0x71000000 .w r31 n.index imm).map ([·])
  | .subsImm32 d n imm => (addSubImm 0x71000000 .w d.index n.index imm).map ([·])
  -- "SUBS (immediate)" (and "CMP (immediate)"), "ADD (immediate)" and "SUB
  -- (immediate)" with `sh = 1` (bit 22).
  | .cmpImm12 sz n imm => (addSubImm 0x71400000 sz r31 n.index imm).map ([·])
  | .subsImm12 sz d n imm => (addSubImm 0x71400000 sz d.index n.index imm).map ([·])
  | .addImm12 sz d n imm => (addSubImm 0x11400000 sz d.index n.index imm).map ([·])
  | .subImm12 sz d n imm => (addSubImm 0x51400000 sz d.index n.index imm).map ([·])
  -- "ADD", "SUB", "ADDS" and "SUBS" (as "CMP") "(shifted register)": `sf op S 01011
  -- shift 0 Rm imm6 Rn Rd`.
  | .addShift st sz d n m sh => shifted 0x0B000000 st sz d.index n.index m.index sh
  | .subShift st sz d n m sh => shifted 0x4B000000 st sz d.index n.index m.index sh
  -- "NEG (shifted register)", 64- and 32-bit, no shift: SUB with `Rn = 31`.
  | .neg d m => some [0x4B000000 ||| sf .x ||| rdnm d.index r31 m.index]
  | .neg32 d m => some [0x4B000000 ||| sf .w ||| rdnm d.index r31 m.index]
  | .addsShift st sz d n m sh => shifted 0x2B000000 st sz d.index n.index m.index sh
  | .cmpShift st sz n m sh => shifted 0x6B000000 st sz r31 n.index m.index sh
  | .subsShift st sz d n m sh => shifted 0x6B000000 st sz d.index n.index m.index sh
  -- "ADD", "SUB (shifted register)", 64-bit, no shift, with `Rm = 31`.
  | .addZr d n => some [0x0B000000 ||| sf .x ||| rdnm d.index n.index r31]
  | .subZr d n => some [0x4B000000 ||| sf .x ||| rdnm d.index n.index r31]
  -- "ADD (immediate)", "SUB (immediate)".
  | .addImm sz d n imm => (addSubImm 0x11000000 sz d.index n.index imm).map ([·])
  | .subImm sz d n imm => (addSubImm 0x51000000 sz d.index n.index imm).map ([·])
  | .addSp d imm => (addSubImm 0x11000000 .x d.index r31 imm).map ([·])
  | .subSp d imm => (addSubImm 0x51000000 .x d.index r31 imm).map ([·])
  -- "SUB (immediate)" of `sp`, then the probe ("Probes" in `Print.lean`),
  -- `probeWord`, for each step of the frame; "ADD (immediate)" of `sp`.
  | .alloc bytes => List.flatten <$> (frameSteps probeStep bytes).mapM fun b => do
    return [← spImm 0x51000000 b, probeWord]
  | .free bytes => (freeParts bytes).mapM (spImm 0x11000000)
  -- `allocDyn`'s "ADD (immediate)" (`mov tmp, sp`), "SUB (shifted
  -- register)" (`sf 1 0 01011 shift 0 Rm imm6 Rn Rd`, no shift) and "ADD
  -- (immediate)" of `tmp`; the loop's "SUB (immediate)" of `sp`, shifted
  -- (`sh = 1`, `imm12 = 1`: 4096), and probe; "CMP (extended register)",
  -- SUBS of `xzr` (`sf 1 1 01011 00 1 Rm option imm3 Rn Rd`, `option =
  -- 011`, UXTX, `imm3 = 0`); "SUB (immediate)" of `tmp` into `sp`, shifted
  -- likewise; "ADD (extended register)" of `sp` and `r` and "ADD
  -- (immediate)" of `tmp`; "STR (immediate)" of `tmp` at `[sp]`. Its branches (`b 5f`, `b.hi 4b`) and
  -- labels have no word: they are text, which the assembler lays out
  -- ("Probes" in `Print.lean`). Then "LDR (immediate)" of `tmp` at `[sp]`
  -- and "ADD (immediate)" (`mov sp, tmp`).
  | .allocDyn r tmp _ => do
    let page := 2 ^ 22 ||| 1 * 2 ^ 10
    let st ← ldst 0xF9000000 8 tmp.index r31 0
    let uxtx := 3 * 2 ^ 13
    return [← addSubImm 0x11000000 .x tmp.index r31 0, 0xCB000000 ||| rdnm tmp.index tmp.index r.index,
      ← addSubImm 0x11000000 .x tmp.index tmp.index (probeStep - 16),
      ← spImm 0x51000000 probeStep, probeWord, 0xEB200000 ||| uxtx ||| rdnm r31 r31 tmp.index,
      0x51000000 ||| sf .x ||| page ||| rdnm r31 tmp.index 0,
      0x8B200000 ||| uxtx ||| rdnm tmp.index r31 r.index,
      ← addSubImm 0x11000000 .x tmp.index tmp.index 16] ++ st
  | .freeDyn tmp => do
    let ld ← ldst 0xF9400000 8 tmp.index r31 0
    return ld ++ [← addSubImm 0x11000000 .x r31 tmp.index 0]
  -- "AND (shifted register)", "ORR (shifted register)", "EOR (shifted
  -- register)": `sf opc 01010 shift N Rm imm6 Rn Rd`; ROR is `shift = 11`;
  -- "BIC (shifted register)" is AND's with `N = 1`.
  | .logic op sz d n m =>
    let base := match op with | .and => 0x0A000000 | .orr => 0x2A000000 | .eor => 0x4A000000
    some [base ||| sf sz ||| rdnm d.index n.index m.index]
  | .logicRor op sz d n m sh =>
    let base := match op with | .and => 0x0A000000 | .orr => 0x2A000000 | .eor => 0x4A000000
    if sh < sz.bits then some [base ||| sf sz ||| 3 * 2 ^ 22 ||| sh * 2 ^ 10 ||| rdnm d.index n.index m.index]
    else none
  | .bicRor sz d n m sh =>
    if sh < sz.bits then
      some [0x0A200000 ||| sf sz ||| 3 * 2 ^ 22 ||| sh * 2 ^ 10 ||| rdnm d.index n.index m.index]
    else none
  -- The same with LSL and LSR; "BIC (shifted register)", no shift.
  | .logicShift op st sz d n m sh =>
    let base := match op with | .and => 0x0A000000 | .orr => 0x2A000000 | .eor => 0x4A000000
    shifted base st sz d.index n.index m.index sh
  | .bic sz d n m => some [0x0A200000 ||| sf sz ||| rdnm d.index n.index m.index]
  -- "AND (immediate)", 64-bit: `1 00 100100 N immr imms Rn Rd`.
  | .andImm d n bitN immr imms => bitmask 0x92000000 d.index n.index bitN immr imms
  -- Its 32-bit form (`0 00 100100 0 immr imms Rn Rd`), "ANDS (immediate)" and
  -- "ORR (immediate)", 64-bit (`opc = 11`, `01`).
  | .andImm32 d n immr imms => bitmask 0x12000000 d.index n.index 0 immr imms
  | .andsImm d n bitN immr imms => bitmask 0xF2000000 d.index n.index bitN immr imms
  | .orrImm d n bitN immr imms => bitmask 0xB2000000 d.index n.index bitN immr imms
  | .eorImm d n bitN immr imms => bitmask 0xD2000000 d.index n.index bitN immr imms
  -- "ORR (immediate)" and "EOR (immediate)" (`opc = 10`), 32-bit.
  | .orrImm32 d n immr imms => bitmask 0x32000000 d.index n.index 0 immr imms
  | .eorImm32 d n immr imms => bitmask 0x52000000 d.index n.index 0 immr imms
  -- "MOV (register)", 64-bit: ORR (shifted register), no shift, `Rn = 31`.
  | .mov d n => some [0x2A000000 ||| sf .x ||| rdnm d.index r31 n.index]
  | .mov32 d n => some [0x2A000000 ||| sf .w ||| rdnm d.index r31 n.index]
  | .movZr d => some [0x2A000000 ||| sf .x ||| rdnm d.index r31 r31]
  -- "MOV (bitmask immediate)", 64-bit: ORR (immediate), `1 01 100100 N immr
  -- imms Rn Rd`, with `Rn = 31`.
  | .movBitmask d bitN immr imms => bitmask 0xB2000000 d.index r31 bitN immr imms
  -- "EXTR": `sf 00 100111 N 0 Rm imms Rn Rd`; "ROR (immediate)" is EXTR with
  -- `Rm = Rn`.
  | .extr sz d n m lsb =>
    if lsb < sz.bits then
      some [0x13800000 ||| sf sz ||| nBit sz ||| lsb * 2 ^ 10 ||| rdnm d.index n.index m.index]
    else none
  | .ror sz d n sh =>
    if sh < sz.bits then
      some [0x13800000 ||| sf sz ||| nBit sz ||| sh * 2 ^ 10 ||| rdnm d.index n.index n.index]
    else none
  -- "UBFM": `sf 10 100110 N immr imms Rn Rd`; "LSR (immediate)": `immr = sh`,
  -- `imms = size - 1`; "LSL (immediate)": `immr = -sh MOD size`, `imms =
  -- size - 1 - sh`.
  | .lsr sz d n sh =>
    if sh < sz.bits then
      some [0x53000000 ||| sf sz ||| nBit sz ||| sh * 2 ^ 16 ||| (sz.bits - 1) * 2 ^ 10 |||
        n.index * 2 ^ 5 ||| d.index]
    else none
  | .lsl sz d n sh =>
    if sh < sz.bits then
      some [0x53000000 ||| sf sz ||| nBit sz ||| ((sz.bits - sh) % sz.bits) * 2 ^ 16 |||
        (sz.bits - 1 - sh) * 2 ^ 10 ||| n.index * 2 ^ 5 ||| d.index]
    else none
  -- "ASR (immediate)": SBFM, `sf 00 100110 N immr imms Rn Rd`, with `immr =
  -- sh`, `imms = size - 1`.
  | .asr sz d n sh =>
    if sh < sz.bits then
      some [0x13000000 ||| sf sz ||| nBit sz ||| sh * 2 ^ 16 ||| (sz.bits - 1) * 2 ^ 10 |||
        n.index * 2 ^ 5 ||| d.index]
    else none
  -- "LSLV", "LSRV": `sf 0 0 11010110 Rm 0010 op2 Rn Rd`, `op2` 00, 01.
  | .shiftv st sz d n m =>
    let base := match st with | .lsl => 0x1AC02000 | .lsr => 0x1AC02400
    some [base ||| sf sz ||| rdnm d.index n.index m.index]
  -- "UBFX", 64-bit: UBFM, and "BFXIL", 64-bit: BFM (`1 01 100110 1 immr imms Rn
  -- Rd`), each with `immr = lsb`, `imms = lsb + width - 1`.
  | .ubfx d n lsb width =>
    if 1 ≤ width ∧ lsb + width ≤ 64 then
      some [0x53000000 ||| sf .x ||| nBit .x ||| lsb * 2 ^ 16 ||| (lsb + width - 1) * 2 ^ 10 |||
        n.index * 2 ^ 5 ||| d.index]
    else none
  | .bfxil d n lsb width =>
    if 1 ≤ width ∧ lsb + width ≤ 64 then
      some [0x33000000 ||| sf .x ||| nBit .x ||| lsb * 2 ^ 16 ||| (lsb + width - 1) * 2 ^ 10 |||
        n.index * 2 ^ 5 ||| d.index]
    else none
  -- "MADD": `sf 00 11011 000 Rm 0 Ra Rn Rd`; "MUL" is MADD with `Ra = 31`.
  | .madd sz d n m a => some [0x1B000000 ||| sf sz ||| a.index * 2 ^ 10 ||| rdnm d.index n.index m.index]
  | .mul sz d n m => some [0x1B000000 ||| sf sz ||| r31 * 2 ^ 10 ||| rdnm d.index n.index m.index]
  -- "UMULH": `1 00 11011 110 Rm 0 11111 Rn Rd`.
  | .umulh d n m => some [0x9BC07C00 ||| rdnm d.index n.index m.index]
  -- "SMULH": `1 00 11011 010 Rm 0 11111 Rn Rd`.
  | .smulh d n m => some [0x9B407C00 ||| rdnm d.index n.index m.index]
  -- "UMADDL": `1 00 11011 101 Rm 0 Ra Rn Rd`; "UMULL" is UMADDL with `Ra = 31`.
  | .umaddl d n m a => some [0x9BA00000 ||| a.index * 2 ^ 10 ||| rdnm d.index n.index m.index]
  | .umull d n m => some [0x9BA00000 ||| r31 * 2 ^ 10 ||| rdnm d.index n.index m.index]
  -- "CLZ", "RBIT", "REV" (32-bit: `opc = 10`; 64-bit: `opc = 11`).
  | .clz sz d n => some [0x5AC01000 ||| sf sz ||| n.index * 2 ^ 5 ||| d.index]
  | .rbit sz d n => some [0x5AC00000 ||| sf sz ||| n.index * 2 ^ 5 ||| d.index]
  | .rev32 d n => some [0x5AC00800 ||| n.index * 2 ^ 5 ||| d.index]
  | .rev d n => some [0xDAC00C00 ||| n.index * 2 ^ 5 ||| d.index]
  -- "MOVZ", "MOVN", "MOVK": `sf opc 100101 hw imm16 Rd`, `16 * hw < size`.
  | .movz sz d imm hw =>
    if 16 * hw < sz.bits then some [0x52800000 ||| sf sz ||| hw * 2 ^ 21 ||| imm.toNat * 2 ^ 5 ||| d.index]
    else none
  | .movn sz d imm hw =>
    if 16 * hw < sz.bits then some [0x12800000 ||| sf sz ||| hw * 2 ^ 21 ||| imm.toNat * 2 ^ 5 ||| d.index]
    else none
  | .movk sz d imm hw =>
    if 16 * hw < sz.bits then some [0x72800000 ||| sf sz ||| hw * 2 ^ 21 ||| imm.toNat * 2 ^ 5 ||| d.index]
    else none
  -- "LDR (immediate)", "STR (immediate)", unsigned offset: `1x 111 0 01 opc
  -- imm12 Rn Rt`, `imm12 = off / size`, `off` a multiple of the size below
  -- `4096 * size`.
  | .ldr sz t n off => ldst (if sz == .x then 0xF9400000 else 0xB9400000) sz.bytes t.index n.index off
  | .str sz t n off => ldst (if sz == .x then 0xF9000000 else 0xB9000000) sz.bytes t.index n.index off
  | .ldrSp t off => ldst 0xF9400000 8 t.index r31 off
  | .ldrSp32 t off => ldst 0xB9400000 4 t.index r31 off
  | .ldrbSp t off => ldst 0x39400000 1 t.index r31 off
  | .strSp t off => ldst 0xF9000000 8 t.index r31 off
  | .strSp32 t off => ldst 0xB9000000 4 t.index r31 off
  | .strbSp t off => ldst 0x39000000 1 t.index r31 off
  -- `str xzr`: `Rt = 31`.
  | .strz n off => ldst 0xF9000000 8 r31 n.index off
  -- "LDRB (immediate)", "STRB (immediate)", unsigned offset.
  | .ldrb t n off => ldst 0x39400000 1 t.index n.index off
  | .strb t n off => ldst 0x39000000 1 t.index n.index off
  -- "LDRH (immediate)", "STRH (immediate)", unsigned offset.
  | .ldrh t n off => ldst 0x79400000 2 t.index n.index off
  | .strh t n off => ldst 0x79000000 2 t.index n.index off
  -- "LDRSH (immediate)", 64-bit, unsigned offset: `01 111 0 01 10 imm12 Rn Rt`;
  -- "LDRSH (register)", 64-bit: `01 111 0 00 10 1 Rm option S 10 Rn Rt`, `option
  -- = 011` (LSL), `S = 1`.
  | .ldrsh t n off => ldst 0x79800000 2 t.index n.index off
  | .ldrshR t n m => some [0x78A07800 ||| rdnm t.index n.index m.index]
  -- "LDURH": `01 111 0 00 01 0 imm9 00 Rn Rt`; "LDUR (SIMD&FP)", 128-bit: `00
  -- 111 1 00 11 0 imm9 00 Rn Rt`.
  | .ldurh t n imm9 => some [0x78400000 ||| imm9.toNat * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index]
  | .ldurq t n imm9 => some [0x3CC00000 ||| imm9.toNat * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index]
  -- "LDURB", "LDURH", "LDUR": `size 111 0 00 01 0 imm9 00 Rn Rt`; "STURB",
  -- "STURH", "STUR": `opc = 00`; "STUR (SIMD&FP)", 128-bit: `00 111 1 00 10 0
  -- imm9 00 Rn Rt`.
  | .ldur ms t n imm9 =>
    some [0x38400000 ||| msize ms ||| imm9.toNat * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index]
  | .stur ms t n imm9 =>
    some [0x38000000 ||| msize ms ||| imm9.toNat * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index]
  | .sturq t n imm9 => some [0x3C800000 ||| imm9.toNat * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index]
  -- "LDRB", "LDRH", "LDR (register)": `size 111 0 00 01 1 Rm option S 10 Rn
  -- Rt`, `option = 011` (LSL), `S` whether the offset is shifted; "STRB",
  -- "STRH", "STR (register)": `opc = 00`.
  | .ldrR ms t n m scaled =>
    some [0x38600800 ||| msize ms ||| 3 * 2 ^ 13 ||| scaled.toNat * 2 ^ 12 ||| rdnm t.index n.index m.index]
  | .strR ms t n m scaled =>
    some [0x38200800 ||| msize ms ||| 3 * 2 ^ 13 ||| scaled.toNat * 2 ^ 12 ||| rdnm t.index n.index m.index]
  -- "LDRB", "LDRH", "LDR (immediate)", post-index: `size 111 0 00 01 0 imm9 01
  -- Rn Rt`.
  | .ldrPost ms t n off =>
    if t ≠ n ∧ off < 256 then
      some [0x38400400 ||| msize ms ||| off * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index]
    else none
  -- "STRB", "STRH", "STR (immediate)", post-index: `size 111 0 00 00 0 imm9 01 Rn Rt`.
  | .strPost ms t n off =>
    if t ≠ n ∧ off < 256 then
      some [0x38000400 ||| msize ms ||| off * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index]
    else none
  -- "LDP", "STP", 64-bit, signed offset: `10 101 0 010 L imm7 Rt2 Rn Rt`,
  -- `imm7 = off / 8`, `off` a multiple of 8 at most 504.
  | .ldp t1 t2 n off =>
    if off % 8 = 0 ∧ off ≤ 504 then
      some [0xA9400000 ||| (off / 8) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  | .stp t1 t2 n off =>
    if off % 8 = 0 ∧ off ≤ 504 then
      some [0xA9000000 ||| (off / 8) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  -- The same two, 32-bit: `00 101 0 010 L imm7 Rt2 Rn Rt`, `imm7 = off / 4`,
  -- `off` a multiple of 4 at most 252.
  | .ldp32 t1 t2 n off =>
    if off % 4 = 0 ∧ off ≤ 252 then
      some [0x29400000 ||| (off / 4) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  | .stp32 t1 t2 n off =>
    if off % 4 = 0 ∧ off ≤ 252 then
      some [0x29000000 ||| (off / 4) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  -- "LDP", 64-bit, post-index: `10 101 0 001 1 imm7 Rt2 Rn Rt`; and, signed
  -- offset, from SP: `Rn = 31`.
  | .ldpPost t1 t2 n off =>
    if off % 8 = 0 ∧ off ≤ 504 then
      some [0xA8C00000 ||| (off / 8) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  | .ldpSp t1 t2 off =>
    if off % 8 = 0 ∧ off ≤ 504 then
      some [0xA9400000 ||| (off / 8) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| r31 * 2 ^ 5 ||| t1.index]
    else none
  -- `stp xzr, xzr`: `Rt = Rt2 = 31`.
  | .stpz n off =>
    if off % 8 = 0 ∧ off ≤ 504 then
      some [0xA9000000 ||| (off / 8) * 2 ^ 15 ||| r31 * 2 ^ 10 ||| n.index * 2 ^ 5 ||| r31]
    else none
  -- "STR (immediate)", 64-bit, pre-index, `#-16`: `11 111 0 00 00 0 imm9 11
  -- Rn Rt`; "LDR (immediate)", 64-bit, post-index, `#16`: `… 01 0 imm9 01 Rn
  -- Rt`.
  -- C6.2 "BLR": `1101011 0 0 01 11111 0000 0 0 Rn 00000`.
  | .blr n => some [0xD63F0000 ||| n.index * 2 ^ 5]
  | .push r => some [0xF8000C00 ||| (512 - 16) * 2 ^ 12 ||| r31 * 2 ^ 5 ||| r.index]
  | .pop r => some [0xF8400400 ||| 16 * 2 ^ 12 ||| r31 * 2 ^ 5 ||| r.index]
  -- The same two, of `x30`, by `bytes`.
  | .strLrPre bytes =>
    if 16 ≤ bytes ∧ bytes ≤ 240 ∧ bytes % 16 = 0 then
      some [0xF8000C00 ||| (512 - bytes) * 2 ^ 12 ||| r31 * 2 ^ 5 ||| Reg.x30.index]
    else none
  | .ldrLrPost bytes =>
    if 16 ≤ bytes ∧ bytes ≤ 240 ∧ bytes % 16 = 0 then
      some [0xF8400400 ||| bytes * 2 ^ 12 ||| r31 * 2 ^ 5 ||| Reg.x30.index]
    else none
  -- "STUR", 64-bit: `11 111 0 00 00 0 imm9 00 Rn Rt`; "LDUR": `… 01 0 imm9 00
  -- Rn Rt`; `imm9 = -8`.
  | .sturFp => some [0xF8000000 ||| (512 - 8) * 2 ^ 12 ||| r31 * 2 ^ 5 ||| Reg.x29.index]
  | .ldurFp => some [0xF8400000 ||| (512 - 8) * 2 ^ 12 ||| r31 * 2 ^ 5 ||| Reg.x29.index]
  -- "STP", 64-bit, pre-index: `10 101 0 011 0 imm7 Rt2 Rn Rt`; "LDP", 64-bit,
  -- post-index: `10 101 0 001 1 imm7 Rt2 Rn Rt`; `imm7 = offset / 8`, in two's
  -- complement for the push's negative offset.
  | .pushPair t1 t2 bytes =>
    if 16 ≤ bytes ∧ bytes ≤ 496 ∧ bytes % 16 = 0 then
      some [0xA9800000 ||| (128 - bytes / 8) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| r31 * 2 ^ 5 ||| t1.index]
    else none
  | .popPair t1 t2 bytes =>
    if 16 ≤ bytes ∧ bytes ≤ 496 ∧ bytes % 16 = 0 then
      some [0xA8C00000 ||| (bytes / 8) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| r31 * 2 ^ 5 ||| t1.index]
    else none
  | .vop op => op.encode.map ([·])
  -- "LDR (immediate, SIMD&FP)", "STR (immediate, SIMD&FP)", 128-bit,
  -- unsigned offset: `00 111 1 01 opc imm12 Rn Rt`, `imm12 = off / 16`.
  | .ldrq t n off => ldst 0x3DC00000 16 t.index n.index off
  | .ldrqTbl t n off .. => ldst 0x3DC00000 16 t.index n.index off
  -- As `ldr`: "LDR (immediate)", unsigned offset.
  | .ldrTbl sz t n off .. => ldst (if sz == .x then 0xF9400000 else 0xB9400000) sz.bytes t.index n.index off
  | .strq t n off => ldst 0x3D800000 16 t.index n.index off
  -- "LDR (immediate, SIMD&FP)", 64-bit, unsigned offset: `11 111 1 01 01 imm12
  -- Rn Rt`.
  | .ldrd t n off => ldst 0xFD400000 8 t.index n.index off
  -- The same, post-index: `11 111 1 00 01 0 imm9 01 Rn Rt`; "LDR (register,
  -- SIMD&FP)", 64-bit: `11 111 1 00 01 1 Rm option S 10 Rn Rt`, `option = 011`
  -- (LSL), `S` whether the offset is shifted; "STR (register, SIMD&FP)": `opc = 00`,
  -- and with `Rm = 31`.
  | .ldrdPost t n off =>
    if off < 256 then some [0xFC400400 ||| off * 2 ^ 12 ||| n.index * 2 ^ 5 ||| t.index] else none
  | .ldrdR t n m scaled =>
    some [0xFC600800 ||| 3 * 2 ^ 13 ||| scaled.toNat * 2 ^ 12 ||| rdnm t.index n.index m.index]
  | .strdR t n m scaled =>
    some [0xFC200800 ||| 3 * 2 ^ 13 ||| scaled.toNat * 2 ^ 12 ||| rdnm t.index n.index m.index]
  | .strdZr t n => some [0xFC200800 ||| 3 * 2 ^ 13 ||| rdnm t.index n.index r31]
  -- "LDP (SIMD&FP)", "STP (SIMD&FP)", 128-bit, signed offset: `10 101 1 010 L
  -- imm7 Rt2 Rn Rt`, `imm7 = off / 16`, `off` a multiple of 16 at most 1008.
  | .ldpq t1 t2 n off =>
    if off % 16 = 0 ∧ off ≤ 1008 then
      some [0xAD400000 ||| (off / 16) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  | .stpq t1 t2 n off =>
    if off % 16 = 0 ∧ off ≤ 1008 then
      some [0xAD000000 ||| (off / 16) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  -- The same two, post-index: `10 101 1 001 L imm7 Rt2 Rn Rt`.
  | .ldpqPost t1 t2 n off =>
    if off % 16 = 0 ∧ off ≤ 1008 then
      some [0xACC00000 ||| (off / 16) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  | .stpqPost t1 t2 n off =>
    if off % 16 = 0 ∧ off ≤ 1008 then
      some [0xAC800000 ||| (off / 16) * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index]
    else none
  -- "LD1 (multiple structures)", post-index: `0 Q 0011001 L 0 Rm opcode size Rn
  -- Rt`, `Q = 1`, `Rm = 31` (the immediate offset), `opcode = 0111`, `size = 00`.
  | .ld1Post t n => some [0x4CDF7000 ||| n.index * 2 ^ 5 ||| t.index]
  -- With a register offset, its `Rm`; with four registers, `opcode = 0010`; with no
  -- offset, `0 Q 0011000 L 000000 opcode size Rn Rt`; "ST1 (multiple structures)":
  -- `L = 0`.
  | .ld1PostR t n m => some [0x4CC07000 ||| rdnm t.index n.index m.index]
  | .ld1x4Post t n => rdn 0x4CDF2000 t.index n.index
  | .ld1 t n => rdn 0x4C407000 t.index n.index
  | .ld1x4 t n => rdn 0x4C402000 t.index n.index
  | .st1Post t n => rdn 0x4C9F7000 t.index n.index
  | .st1PostR t n m => some [0x4C807000 ||| rdnm t.index n.index m.index]
  | .st1x4Post t n => rdn 0x4C9F2000 t.index n.index
  | .st1 t n => rdn 0x4C007000 t.index n.index
  | .st1x4 t n => rdn 0x4C002000 t.index n.index
  -- "LD1R", post-index: `0 Q 0011011 L R Rm opcode S size Rn Rt`, `Q = L = 1`, `R =
  -- S = 0`, `Rm = 31` (the immediate offset), `opcode = 110`, `size = 01`.
  | .ld1rPost t n => rdn 0x4DDFC400 t.index n.index
  -- "UMOV": `0 Q 0 01110000 imm5 0 0111 1 Rn Rd`, `.s`, `.h`, `.b` (`Q = 0`) or
  -- `.d` (`Q = 1`).
  | .umov .w d n i => (imm5 .s4 i).map fun i => [0x0E003C00 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index]
  | .umov .x d n i => (imm5 .d2 i).map fun i => [0x4E003C00 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index]
  | .umovH d n i => (imm5 .h8 i).map fun i => [0x0E003C00 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index]
  | .umovB d n i => (imm5 .b16 i).map fun i => [0x0E003C00 ||| i * 2 ^ 16 ||| n.index * 2 ^ 5 ||| d.index]
  -- "FMOV (general)": `sf 0 0 11110 ftype 1 rmode opcode 000000 Rn Rd`, with
  -- `sf = 1`, `ftype = 01`, `rmode = 00` and `opcode = 111` (from a
  -- general-purpose register) or `110` (to one); the 32-bit forms have `sf = 0`,
  -- `ftype = 00`.
  | .fmovDX d n => some [0x9E670000 ||| n.index * 2 ^ 5 ||| d.index]
  | .fmovXD d n => some [0x9E660000 ||| n.index * 2 ^ 5 ||| d.index]
  | .fmovSW d n => rdn 0x1E270000 d.index n.index
  | .fmovWS d n => rdn 0x1E260000 d.index n.index
  -- "MRS": `1101010100 1 1 o0 op1 CRn CRm op2 Rt`, where `op0 = 0b1:o0`,
  -- with the encoding of the system register DIT (DDI 0601 2026-03, "DIT,
  -- Data Independent Timing", "Accessing DIT"): `op0 = 0b11`, `op1 =
  -- 0b011`, `CRn = 0b0100`, `CRm = 0b0010`, `op2 = 0b101`.
  | .mrsDit t => some [0xD5300000 ||| sysDit ||| t.index]
  -- "MSR (immediate)": `1101010100 0 00 op1 0100 CRm op2 11111`, with the
  -- PSTATE field DIT, `op1 = 0b011`, `op2 = 0b010`, and `CRm` the immediate.
  | .msrDitImm on => some [0xD500401F ||| 3 * 2 ^ 16 ||| on.toNat * 2 ^ 8 ||| 2 * 2 ^ 5]
  -- The barriers, `11010101000000110011 CRm 1 opc 11111` (DDI 0602 2026-03):
  -- "DSB" with `CRm = '1111'` (SY) and `opc = '00'`, "ISB" with `CRm =
  -- '1111'` (SY) and `opc = '10'`, "SB" with `CRm = '0000'` and `opc = '11'`.
  | .barrier .dsbSy => some [0xD5033F9F]
  | .barrier .isb => some [0xD5033FDF]
  | .barrier .sb => some [0xD50330FF]
  | .adrSym .. | .align _ => none
where
  /-- The fields `o0 op1 CRn CRm op2` (19–5) of the system register DIT. -/
  sysDit : Nat := 1 * 2 ^ 19 ||| 3 * 2 ^ 16 ||| 4 * 2 ^ 12 ||| 2 * 2 ^ 8 ||| 5 * 2 ^ 5
  /-- A 64-bit logical instruction with a bitmask immediate: `base ||| N << 22
  ||| immr << 16 ||| imms << 10 ||| Rn << 5 ||| Rd`. -/
  bitmask (base d n bitN immr imms : Nat) : Option (List Nat) :=
    if decodeBitMaskValid bitN immr imms then
      some [base ||| bitN * 2 ^ 22 ||| immr * 2 ^ 16 ||| imms * 2 ^ 10 ||| n * 2 ^ 5 ||| d]
    else none
  /-- A load or store, unsigned offset, of `bytes` bytes: `base ||| imm12 <<
  10 ||| Rn ||| Rt`. -/
  ldst (base bytes t n off : Nat) : Option (List Nat) :=
    if off % bytes = 0 ∧ off / bytes < 4096 then
      some [base ||| (off / bytes) * 2 ^ 10 ||| n * 2 ^ 5 ||| t]
    else none

/-- `ret` ("RET", `Rn = x30`). -/
def retWord : Nat := 0xD65F03C0

/-- `w` as 8 hexadecimal digits, after `0x`. -/
def hex32 (w : Nat) : String :=
  let ds := Nat.toDigits 16 (w % 2 ^ 32)
  "0x" ++ String.ofList (List.replicate (8 - ds.length) '0' ++ ds)

/-- The assembler directive emitting the instruction `w` (`.inst`, which
emits a 32-bit instruction, marked as code for the tools that read mapping
symbols). -/
def instLine (w : Nat) : String := s!".inst {hex32 w}"

end VG.AArch64
