module

public import VerifiedGarbage.Impl.MillerRabin.X86_64.Round
public import VerifiedGarbage.Impl.Rsa.X86_64.PubIfma

/-!
# The shared Miller–Rabin round with AVX512_IFMA on x86-64

`code mul`: for a candidate of 16, 24, 32, 48 or 64 words (`PubIfma`'s
layouts `pay1024`, `pay1536`, `pay2048`, `pay3072`, `pay4096`), the round of `Round.lean` in radix `2⁵²`
with `CrtIfma`'s one-lane multiplication (`ammMul`), whose Montgomery radix
is `R' = 2^(52 S)`; otherwise `round mul`.

The exponent is the prepared `E = (c − 1) / 2^σ` (array `aE`), whose lowest
set bit ends a window of 4 bits and so one of 2 bits: windows of 2 bits
(`Proof/MillerRabin/WindowK.lean`) need a table of four entries, which
with every other number of the radix fits in the round's table arrays
(`aT0` to `aT0 + 15`); the round writes nothing else but its frame. The
area, from array `aT0` rounded up to a cache line (`rbx`, so that no 32-byte
access of the vector code is split): the modulus and `k₀`, `Y`, the
selected entry `S`, the table `T_j = b^j R' mod c` (`j < 4`, so `T_0 = R'
mod c`), `T_0 + c`, `c − T_0` and `c − T_0 + c`, the word of `E` being
scanned, the MXCSR slots and the flag. Every number has limbs below `2⁵²` and is below
`2 c`, so that `y ≡ ±1` is one of two limb-wise equalities with the
constants.

Before the vector code, in limbs, by loops over them (`chain`, `rows`):
`T_1 = b R'` by doublings of `b R mod c` (`aXm`) and `T_0` of `R mod c`
(`aR1`), `c − T_0` and the sums. The flag is a mask at `oF`, the words of `E` left
in `r15`, the windows left of a word in `r14` and the multiplications left
of a window in `r13`. After the last word, one more pass of three
squarings, each or'ing the flag with `y = −1` under the mask of `σ > j`
(`Round.mrLast`). No branch or address depends on anything but `rdi`, `rsp`
and these counters.
-/

@[expose] public section

namespace VG.Impl.MillerRabin.X86_64.Ifma

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64
  VG.Impl.Rsa.X86_64.CrtIfma VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Impl.Rsa.X86_64.PubIfma (arr base setOps ammCall to52Call)

variable (l : Lay)

/-! ## The area -/

def oY : Nat := l.NB + 32
def oS : Nat := oY l + l.NB
/-- Entry `j` of the table. -/
def oT (j : Nat) : Nat := oS l + l.NB + j * l.NB
/-- `T_0 + c`, `c − T_0` and `c − T_0 + c`. -/
def oP1c : Nat := oT l 4
def oM1 : Nat := oP1c l + l.NB
def oM1c : Nat := oM1 l + l.NB
/-- The word of `E` being scanned. -/
def oV : Nat := oM1c l + l.NB
/-- 8 bytes that once held the caller's MXCSR and `0x1FBF`, now unused
(`withVzu`). -/
def oMx : Nat := oV l + 8
/-- The flag, a mask. -/
def oF : Nat := oMx l + 8

/-- The doublings that multiply by `R'/R`, making `T_0 = R' mod c` of `R mod c`. -/
def shifts : Nat := 52 * l.S - 64 * l.W

/-! ## Numbers in limbs, before the vector code (`r12` holds `2⁵² − 1`) -/

/-- `f` at each limb in turn: `r8` is the limb's place in the number at `rbx`,
which steps a row of 32 bytes, and after `R` limbs (`r10`) to the next
quadword of the first row, four times (`r9`). -/
def chain (f : List Instr) : Prog isa :=
  .seq (.block [.mov .r8 (.reg .rbx), .mov32 .r9 (.imm 4)])
    (.loop (.seq (.block [.mov32 .r10 (.imm (BitVec.ofNat 32 l.R))])
      (.seq (.loop (.block (f ++ ([.alu .add .r8 (.imm 32), .alu .sub .r10 (.imm 1)] : List Instr))) .ne)
        (.block [.alu .sub .r8 (.imm (BitVec.ofNat 32 (l.NB - 8))), .alu .sub .r9 (.imm 1)]))) .ne)

/-- `f` at each row of 32 bytes in turn, four limbs: `r8` is the row's place
in the number at `rbx` (`r9` counting). -/
def rows (f : List Instr) : Prog isa :=
  .seq (.block [.mov .r8 (.reg .rbx), .mov32 .r9 (.imm (BitVec.ofNat 32 l.R))])
    (.loop (.block (f ++ ([.alu .add .r8 (.imm 32), .alu .sub .r9 (.imm 1)] : List Instr))) .ne)

/-- A limb of `addN`. -/
def addL (o a b : Nat) : List Instr :=
  [.alu .add .rdx (.mem (at_ .r8 a)), .alu .add .rdx (.mem (at_ .r8 b)),
    .mov .rax (.reg .rdx), .alu .and .rax (.reg .r12), .store (at_ .r8 o) .rax, .shift .shr .rdx 52]

/-- `[o] := [a] + [b]`, the carries propagated, through `rdx` and `rax`. -/
def addN (o a b : Nat) : Prog isa := .seq (.block [.alu32 .xor .rdx (.reg .rdx)]) (chain l (addL o a b))

/-- A limb of `subN`. -/
def subL (o a b : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .r8 a)), .alu .add .rax (.reg .r12), .alu .add .rax (.reg .rdx),
    .alu .sub .rax (.mem (at_ .r8 b)), .mov .rdx (.reg .rax), .shift .shr .rdx 52,
    .alu .and .rax (.reg .r12), .store (at_ .r8 o) .rax]

/-- `[o] := [a] − [b] mod 2^(52 L)`, a limb `a_j + (2⁵² − 1) + n − b_j` at a
time (`n` the carry, 1 for no borrow); `rdx` ends 1 if `[a] ≥ [b]`, else 0. -/
def subN (o a b : Nat) : Prog isa := .seq (.block [.mov32 .rdx (.imm 1)]) (chain l (subL o a b))

/-- Limb `i` of a row of `selN`. -/
def selL (o t i : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .r8 (o + 8 * i))), .mov .rcx (.mem (at_ .r8 (t + 8 * i))),
    .alu .xor .rcx (.reg .rax), .alu .and .rcx (.reg .rdx), .alu .xor .rax (.reg .rcx),
    .store (at_ .r8 (o + 8 * i)) .rax]

/-- `[o] := [t]` under the mask `rdx`, limb by limb. -/
def selN (o t : Nat) : Prog isa := rows l ((List.range 4).flatMap (selL o t))

/-- `[x] := 2 [x] mod c` (the modulus at 0), through `[tmp] := 2 [x]`. -/
def dbl1 (x tmp : Nat) : Prog isa :=
  .seq (addN l tmp x x) (.seq (subN l x tmp 0)
    (.seq (.block [.alu .cmp .rdx (.imm 1), .alu .sbb .rdx (.reg .rdx)]) (selN l x tmp)))

/-- `[x] := 2^n [x] mod c`, `n ≥ 1` (`r13` counting). -/
def dbls (x tmp n : Nat) : Prog isa :=
  .seq (.block [.mov32 .r13 (.imm (BitVec.ofNat 32 n))])
    (.loop (.seq (dbl1 l x tmp) (.block [.alu .sub .r13 (.imm 1)])) .ne)

/-- The area's base, array `aT0` rounded up to a multiple of 64 bytes, and
`2⁵² − 1` in `r12`. -/
def area : List Instr :=
  base l .rbx aT0 ++ ([.alu .add .rbx (.imm 63), .alu .and .rbx (.imm (BitVec.ofInt 32 (-64))),
    .movImm64 .r12 mask52] : List Instr)

/-- `ld52`'s pointers: array `j` in `rsi`, the number at `o` in `r11`. -/
def ldPtrs (j o : Nat) : List Instr :=
  base l .rsi j ++ ([.mov .r11 (.reg .rbx), .alu .add .r11 (.imm (BitVec.ofNat 32 o))] : List Instr)

/-- The numbers of the area before the vector code: the modulus and `k₀`,
`T_1`, `T_0`, `c − T_0` and the sums; `cv`
the conversion into limbs (`to52`, or the call of it). -/
def setup (cv : Prog isa := .block (to52 l)) : List (Prog isa) :=
  [.block (area l ++ ldPtrs l aN 0), cv,
    .block (([.mov .rax (.mem (hdr sMinv)), .alu .and .rax (.reg .r12)] : List Instr) ++
      (List.range 4).map (fun i => .store (at_ .rbx (l.NB + 8 * i)) .rax) ++ ldPtrs l aXm (oT l 1)), cv,
    .block (ldPtrs l aR1 (oT l 0)), cv,
    dbls l (oT l 1) (oY l) (shifts l), dbls l (oT l 0) (oY l) (shifts l),
    subN l (oM1 l) 0 (oT l 0), addN l (oP1c l) (oT l 0) 0, addN l (oM1c l) (oM1 l) 0]

/-! ## The vector code (`rbx` the area) -/

/-- The table, by one multiplication in a loop (`r13` counting from 2):
`T_2 := T_1 T_1`, `T_3 := T_2 T_1`. -/
def table (mul : Prog isa := ammMul l) : Prog isa :=
  .seq (.block [.mov32 .r13 (.imm 2)])
    (.loop (.seq (.seq (.block [.alu .cmp .r13 (.imm 2)]) (.ite .e (.block (setOps (oT l 2) (oT l 1) (oT l 1)))
          (.block (setOps (oT l 3) (oT l 2) (oT l 1)))))
      (.seq mul (.block [.alu .sub .r13 (.imm 1)]))) .ne)

/-- `[o] := [a]`, a number, through `vreg 0`. -/
def copyN (o a : Nat) : List Instr :=
  (List.range l.R).flatMap fun k =>
    [.evLoad (vreg 0) (at_ .rbx (a + 32 * k)), .evStore (at_ .rbx (o + 32 * k)) (vreg 0)]

/-- A row of `eq2`: what differs from `Y` in the row of each number. -/
def eqRow (a b : Nat) : List Instr :=
  [.evLoad (vreg 2) (at_ .r8 (oY l)), .evLoad (vreg 3) (at_ .r8 a), .eop (.vpternlogq (vreg 0) (vreg 2) (vreg 3) 0xF6),
    .evLoad (vreg 3) (at_ .r8 b), .eop (.vpternlogq (vreg 1) (vreg 2) (vreg 3) 0xF6)]

/-- `d := −1` if `Y = [a]` or `Y = [b]` limb by limb, else 0 (through `rax`). -/
def eq2 (d : Reg) (a b : Nat) : Prog isa :=
  .seq (.block [.eop (.bin .vpxorq (vreg 0) (vreg 0) (vreg 0)), .eop (.bin .vpxorq (vreg 1) (vreg 1) (vreg 1)),
      .eop (.bin .vpxorq (vreg 4) (vreg 4) (vreg 4))])
    (.seq (rows l (eqRow l a b))
      (.block [.evCmpUq true d (vreg 0) (vreg 4), .evCmpUq true .rax (vreg 1) (vreg 4),
        .alu .cmp d (.imm 1), .alu .sbb d (.reg d), .alu .cmp .rax (.imm 1), .alu .sbb .rax (.reg .rax),
        .alu .or d (.reg .rax)]))

/-- `rdx := −1` if `y ≡ −1` (`Y` is `c − T_0` or `c − T_0 + c`), else 0. -/
def isM1 : Prog isa := eq2 l .rdx (oM1 l) (oM1c l)

/-- After `isM1`: `rdx := −1` if `y ≡ ±1`, else 0. -/
def orIs1 : Prog isa := .seq (eq2 l .rcx (oT l 0) (oP1c l)) (.block [.alu .or .rdx (.reg .rcx)])

/-- `[S] := T_d`, `d` the window's digit (the top two bits of the word at
`oV`): for each entry `j`, OR'ed in under the mask of `j = d` (one
`vpternlogq` per register), in registers `0`–`R − 1`, with the mask in `R`
and a temporary in `R + 1`. -/
def select : List Instr :=
  ([.mov .rdx (.mem (at_ .rbx (oV l))), .shift .shr .rdx 62] : List Instr) ++
  (List.range l.R).map (fun k => .eop (.bin .vpxorq (vreg k) (vreg k) (vreg k))) ++
  (List.range 4).flatMap (fun j =>
    ([.mov .rax (.reg .rdx), .alu .xor .rax (.imm (BitVec.ofNat 32 j)), .alu .cmp .rax (.imm 1),
      .alu .sbb .rax (.reg .rax), .eop (.vmovq (vreg l.R) .rax), .eop (.vpbroadcastq (vreg l.R) (vreg l.R))] :
        List Instr) ++
    (List.range l.R).flatMap fun k => [.evLoad (vreg (l.R + 1)) (at_ .rbx (oT l j + 32 * k)),
      .eop (.vpternlogq (vreg k) (vreg (l.R + 1)) (vreg l.R) 0xF8)]) ++
  (List.range l.R).map (fun k => .evStore (at_ .rbx (oS l + 32 * k)) (vreg k))

/-- After a window's multiplication by `T_d` and `isM1`: the flag
`F := d ≠ 0 ? y ≡ ±1 : F`. -/
def afterMul : Prog isa :=
  .seq (orIs1 l) (.block [.mov .rcx (.mem (at_ .rbx (oF l))), .mov .rax (.mem (at_ .rbx (oV l))), .shift .shr .rax 62,
    .alu .cmp .rax (.imm 1), .alu .sbb .rax (.reg .rax), .alu .and .rcx (.reg .rax),
    .alu .xor .rax (.imm (BitVec.ofInt 32 (-1))), .alu .and .rdx (.reg .rax), .alu .or .rcx (.reg .rdx),
    .store (at_ .rbx (oF l)) .rcx])

/-- After a squaring of a window and `isM1`: `F |= y ≡ −1`. -/
def afterSq : List Instr :=
  [.mov .rcx (.mem (at_ .rbx (oF l))), .alu .or .rcx (.reg .rdx), .store (at_ .rbx (oF l)) .rcx]

/-- After squaring `j` of the last three and `isM1`: `F |= y ≡ −1` under the mask of
`σ > j` (from the word after `E`'s, as `Round.mrLast`). -/
def afterLast (j : Nat) : List Instr :=
  [.movImm64 .rax (sigK j), .alu .and .rax (.mem { base := .rdi, disp := ((arr l aE + 8 * l.W : Nat) : Int) }),
    .alu .cmp .rax (.imm 1), .alu .sbb .rax (.reg .rax), .alu .xor .rax (.imm (BitVec.ofInt 32 (-1))),
    .alu .and .rdx (.reg .rax), .mov .rcx (.mem (at_ .rbx (oF l))), .alu .or .rcx (.reg .rdx),
    .store (at_ .rbx (oF l)) .rcx]

/-- ZF iff the pass is the last one, three squarings after the windows (no
words of `E` left). -/
def isLast : List Instr := [.alu .test .r15 (.reg .r15)]

/-- A multiplication of a window (`r13` of them left): `S := T_d` and
`Y := Y S` for the last of a window's three, `Y := Y Y` otherwise; then
`isM1` and the flag. -/
def mult (mul : Prog isa := ammMul l) : Prog isa :=
  .seq (.seq (.block isLast) (.ite .e (.block (setOps (oY l) (oY l) (oY l)))
      (.seq (.block [.alu .cmp .r13 (.imm 1)]) (.ite .e (.block (select l ++ setOps (oY l) (oY l) (oS l)))
        (.block (setOps (oY l) (oY l) (oY l)))))))
    (.seq mul
      (.seq (.seq (isM1 l) (.seq (.block isLast) (.ite .e
          (.seq (.block [.alu .cmp .r13 (.imm 3)]) (.ite .e (.block (afterLast l 1))
            (.seq (.block [.alu .cmp .r13 (.imm 2)]) (.ite .e (.block (afterLast l 2)) (.block (afterLast l 3))))))
          (.seq (.block [.alu .cmp .r13 (.imm 1)]) (.ite .e (afterMul l) (.block (afterSq l)))))))
        (.block [.alu .sub .r13 (.imm 1)])))

/-- A window: three multiplications; then the next digit. -/
def window (mul : Prog isa := ammMul l) : Prog isa :=
  .seq (.block [.mov32 .r13 (.imm 3)])
    (.seq (.loop (mult l mul) .ne)
      (.block [.mov .rax (.mem (at_ .rbx (oV l))), .shift .shl .rax 2, .store (at_ .rbx (oV l)) .rax,
        .alu .sub .r14 (.imm 1)]))

/-- A pass over a word of `E`: with `r15` words left, word `r15 − 1` into
`oV` and its 32 windows; with none left, one pass of three squarings. -/
def word (mul : Prog isa := ammMul l) : Prog isa :=
  .seq (.seq (.block isLast) (.ite .e (.block [.mov32 .r14 (.imm 1)])
      (.block [.mov .rax (.reg .r15), .alu .sub .rax (.imm 1),
        .mov .rcx (.mem { base := .rdi, index := some .rax, scale := 8, disp := ((arr l aE : Nat) : Int) }),
        .store (at_ .rbx (oV l)) .rcx, .mov32 .r14 (.imm 32)])))
    (.loop (window l mul) .ne)

/-- The windows: `y := T_0`, the flag clear, `r15 := w`; a pass of `word` for
each word and one more, each taking one off `r15`, to `−1`. -/
def windows (mul : Prog isa := ammMul l) : List (Prog isa) :=
  [.block (copyN l (oY l) (oT l 0) ++ ([.alu32 .xor .rax (.reg .rax), .store (at_ .rbx (oF l)) .rax,
      .mov32 .r15 (.imm (BitVec.ofNat 32 l.W))] : List Instr)),
    .loop (.seq (word l mul) (.block [.alu .sub .r15 (.imm 1), .alu .cmp .r15 (.imm (BitVec.ofInt 32 (-1)))])) .ne]

/-- `c`, then `vzeroupper`. The vector code sets no MXCSR of its own: the
dispatcher of every function that runs it runs `vg_mcdt_enter` first, which
leaves MXCSR `0x1FBF` for the whole call, as MCDT asks of its multiplies
(see "MCDT" in `TCB/X86_64/Isa.lean`). -/
def withVzu (c : Prog isa) : Prog isa := .seq c (.block [.vop .vzeroupper])

/-- The vector code: the table, then the windows, with the multiplication
`mul` (`ammMul`, or the call of it). -/
def vec (mul : Prog isa := ammMul l) : Prog isa := withVzu (seqs (table l mul :: windows l mul))

/-- The passing flag into `rax`, and the callee-saved registers back from
the frame (`rbx` pushed first). -/
def finish : List Instr :=
  [.mov .rax (.mem (at_ .rbx (oF l))), .alu .and .rax (.imm 1),
    .mov .r15 (.mem { base := .rsp, disp := 0 }), .mov .r14 (.mem { base := .rsp, disp := 8 }),
    .mov .r13 (.mem { base := .rsp, disp := 16 }), .mov .r12 (.mem { base := .rsp, disp := 24 }),
    .mov .rbp (.mem { base := .rsp, disp := 32 }), .mov .rbx (.mem { base := .rsp, disp := 40 })]

/-- The frame's body: its multiplications and conversions into limbs are
calls of `ammCall`'s and `to52Call`'s functions. -/
def bodyC : Prog isa := seqs (setup l (to52Call l) ++ [vec l (ammCall l), .block (finish l)])

/-- The round of a layout, in a frame of the six callee-saved registers. -/
def ifma : Prog isa :=
  .frame (.push [.rbx, .rbp, .r12, .r13, .r14, .r15]) (bodyC l) (.pop .r11 6)

end VG.Impl.MillerRabin.X86_64.Ifma

namespace VG.Impl.MillerRabin.X86_64.Ifma

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Rsa.X86_64.PubIfma

/-- ZF: whether the candidate has `n` words (`rax` its words). -/
def isW (n : Nat) : List Instr := [.mov .rax (.mem (hdr sW)), .alu .cmp .rax (.imm (BitVec.ofNat 32 n))]

/-- The round of the layout of the candidate's size, `round mul` otherwise. -/
def code (mul : Nat → Nat → Nat → Prog isa) : Prog isa :=
  .seq (.block (isW 16)) (.ite .e (ifma pay1024)
    (.seq (.block (isW 24)) (.ite .e (ifma pay1536)
      (.seq (.block (isW 32)) (.ite .e (ifma pay2048)
        (.seq (.block (isW 48)) (.ite .e (ifma pay3072)
          (.seq (.block (isW 64)) (.ite .e (ifma pay4096) (round mul))))))))))

end VG.Impl.MillerRabin.X86_64.Ifma
