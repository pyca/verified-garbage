module

public import VerifiedGarbage.Impl.Rsa.X86.KeyRt
public import VerifiedGarbage.Impl.Bignum.X86.R2Words

/-! # A remainder by word steps at a width read at run time (i686)

`[r] = [x] mod [m]` for the dividend `x`, an array of `w` words (`B` bytes,
`KeyRt`'s width), and the modulus `m` of `W' = ⌈m_len / 4⌉` words, `m_len`
an argument, with the top bit of its word `W' - 1` set (`orTop` sets it).
As `R2Words`' steps (Knuth, TAOCP vol. 2, §4.3.1, Algorithm D, with Möller
and Granlund's reciprocal and a 3-by-2 estimate), each with a word of the
dividend brought down: `r` starts as `x`'s top `W' - 1` words, below `m`,
then `r := (r 2^32 + xᵢ) mod m` for `x`'s words from `w - W'` down to 0.
The modulus is already normalized, so there is no shift: `m` may be secret.

The header words 60 to 92 (`R2Words`' scalars from base 56, and the digit) hold the step's scalars: `d` and `d₁`, the top
two words of `m` (60, 88), the reciprocal `v` (64), the mask of `u₂ = d`
(68), the steps left (72), `q̂` (76), `u₀` and `u₂` (80, 84) and the digit
(92). Every branch and address depends only on `n_len` and `m_len`; the
steps' count is read back from the header.

The callers take this path only under a public guard (`balanced`): a
balanced key whose modulus fills its words and has its top bit set, where
the factors (and so `p - 1` and `q - 1` with their low bit cleared) have
their top bit set whenever `p q = n`.
-/

@[expose] public section
namespace VG.Impl.Rsa.X86.WordModRt
open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Rsa.X86.KeyRt
open VG.Impl.Bignum.X86

def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [c] => c
  | c :: cs => .seq c (seqs cs)

/-- The base of the step's scalars in the header, for `R2Words`' `quot` and `refine3`. -/
def h0 : Nat := 56

abbrev oD : Nat := R2Words.oD h0
abbrev oV : Nat := R2Words.oV h0
abbrev oSteps : Nat := R2Words.oSteps h0
abbrev oQ : Nat := R2Words.oQ h0
abbrev oU0 : Nat := R2Words.oU0 h0
abbrev oU2 : Nat := R2Words.oU2 h0
abbrev oD1 : Nat := R2Words.oD1 h0
def oDig : Nat := 92

variable (L : Lay)

/-- `r = 4 W' = 4 ⌈m_len / 4⌉`, for `m_len` argument `ml`. -/
def width4 (ml : Nat) (r : Reg) : List Instr := R2Words.width4 r (argOp ml)

/-- `r` at word `W' - i` of array `j`, through `t`. -/
def topPtr (ml : Nat) (r : Reg) (j i : Nat) (t : Reg) : List Instr :=
  arrPtr L r j t ++ width4 ml t ++ [.alu .add r (.reg t), .alu .sub r (.imm (BitVec.ofNat 32 (4 * i)))]

/-! ## `d`, `d₁` and `v` -/

/-- The top bit of `m`'s word `W' - 1` set, and `d`, `d₁`, its top two words, into the header. -/
def orTop (ml m : Nat) : List Instr :=
  topPtr L ml .ebx m 2 .ecx ++
    [.mov .eax (.mem (at_ .ebx 4)), .alu .or .eax (.imm (BitVec.ofNat 32 0x80000000)), .store (at_ .ebx 4) .eax,
      .store (sc oD) .eax, .mov .eax (.mem (at_ .ebx 0)), .store (sc oD1) .eax]

def recip : Prog isa := seqs [
  .block [.mov .esi (.mem (sc oD)), .mov .edx (.reg .esi), .alu .xor .edx (.imm (-1)), .mov .ecx (.imm 0),
    .mov .edi (.imm 32)],
  .loop (.block R2Words.divBit) .ne,
  .block (restoreEdi L ++ [.store (sc oV) .ecx])]

/-! ## A step: `r := (r 2^32 + digit) mod m` -/

/-- `u₀`, `u₁` and `u₂` into the header (`u₁` at `R2Words`' mask word, where its `quot` reads it),
`eax` = `u₂`: `r`'s words `W' - 3` to `W' - 1`, from `ebx` at word `W' - 3`. -/
def topWords : List Instr :=
  [.mov .eax (.mem (at_ .ebx 0)), .store (sc oU0) .eax, .mov .eax (.mem (at_ .ebx 4)),
    .store (sc (R2Words.oMask h0)) .eax, .mov .eax (.mem (at_ .ebx 8)), .store (sc oU2) .eax]

/-- `t = r 2^32 + digit - q̂ m` over `W' + 1` words: `ebx` at `m`, `esi` at `r`, `ecx` at `t`. -/
def subPtrs (r m t : Nat) : List Instr :=
  arrPtr L .ebx m .edx ++ arrPtr L .esi r .edx ++ arrPtr L .ecx t .edx

/-- Word 0 of `t`, with `q̂` read from the header and kept in `xmm7` for the loop. -/
def subHead (ml : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ebx 0)), .mov .edx (.mem (sc oQ)), .xop (.movd .xmm7 .edx), .mul .edx,
    .store (at_ .ecx 4) .edx, .mov .edx (.mem (sc oDig)), .alu .sub .edx (.reg .eax), .store (at_ .ecx 0) .edx,
    .alu .sbb .eax (.reg .eax), .mov .edx (.mem (at_ .ecx 4)), .alu .sub .edx (.reg .eax),
    .store (at_ .ecx 4) .edx] ++ width4 ml .edi ++
  [.alu .sub .edi (.imm 4), .alu .add .ebx (.imm 4), .alu .add .ecx (.imm 4)]

/-- Word `i` of `t`: `x[i - 1] - lo(q̂ Mᵢ + c)` for the carry `c` in it, and the carry
`hi(q̂ Mᵢ + c) + borrow` into the next; `q̂` from `xmm7`. -/
def subBody : List Instr :=
  [.movdX .edx .xmm7, .mov .eax (.mem (at_ .ebx 0)), .mul .edx, .alu .add .eax (.mem (at_ .ecx 0)),
    .alu .adc .edx (.imm 0), .store (at_ .ecx 4) .edx, .mov .edx (.mem (at_ .esi 0)), .alu .sub .edx (.reg .eax),
    .store (at_ .ecx 0) .edx, .alu .sbb .eax (.reg .eax), .mov .edx (.mem (at_ .ecx 4)), .alu .sub .edx (.reg .eax),
    .store (at_ .ecx 4) .edx, .alu .add .ebx (.imm 4), .alu .add .esi (.imm 4), .alu .add .ecx (.imm 4),
    .alu .sub .edi (.imm 4)]

def subTop : List Instr :=
  [.mov .edx (.mem (at_ .esi 0)), .alu .sub .edx (.mem (at_ .ecx 0)), .store (at_ .ecx 0) .edx] ++ restoreEdi L

def mulSub (ml r m t : Nat) : Prog isa :=
  seqs [.block (subPtrs L r m t ++ subHead ml), .loop (.block subBody) .ne,
    .block (subTop L)]

def addHead (ml m t : Nat) : List Instr :=
  arrPtr L .ebx m .edx ++ arrPtr L .edx t .eax ++ width4 ml .edi ++
  [.mov .eax (.reg .edx), .alu .add .eax (.reg .edi), .mov .eax (.mem (at_ .eax 0)), .alu .add .eax (.reg .eax),
    .alu .sbb .ecx (.reg .ecx), .mov .esi (.imm 0)]

def addTop : List Instr :=
  [.mov .eax (.mem (at_ .edx 0)), .alu .sub .eax (.reg .esi), .store (at_ .edx 0) .eax] ++ restoreEdi L

def addBack (ml m t : Nat) : Prog isa := seqs [.block (addHead L ml m t), .loop (.block R2Words.addBody) .ne, .block (addTop L)]

def copyBack (ml r t : Nat) : Prog isa := seqs [
  .block (arrPtr L .esi t .edx ++ arrPtr L .ecx r .edx ++ width4 ml .edi),
  .loop (.block [.mov .eax (.mem (at_ .esi 0)), .store (at_ .ecx 0) .eax, .alu .add .esi (.imm 4),
    .alu .add .ecx (.imm 4), .alu .sub .edi (.imm 4)]) .ne,
  .block (restoreEdi L)]

def step (ml r m t : Nat) : Prog isa :=
  seqs [.block (topPtr L ml .ebx r 3 .ecx ++ topWords ++ R2Words.quot h0 ++ R2Words.refine3 h0), mulSub L ml r m t, addBack L ml m t,
    copyBack L ml r t]

/-! ## The remainder -/

/-- `r`, the dividend's bytes: `B`, its array's (`top = none`), or `4 (W' + k)`, the divisor's words
and `k` more (`top = some k`, for `m_len` argument `ml`). -/
def xBytes (ml : Nat) (top : Option Nat) (r : Reg) : List Instr :=
  match top with
  | none => bytesB L r
  | some k => width4 ml r ++ [.alu .add r (.imm (BitVec.ofNat 32 (4 * k)))]

/-- `r` set to `x`'s top `W' - 1` words, its word `W' - 1` zero, and the steps' count
`X - W' + 1` into the header, for `X` the dividend's words. -/
def seed (ml x r : Nat) (top : Option Nat) : Prog isa := seqs [
  zeroWide L r,
  .block (arrPtr L .esi x .edx ++ xBytes L ml top .ecx ++ [.alu .add .esi (.reg .ecx)] ++ width4 ml .ecx ++
    [.alu .sub .ecx (.imm 4), .alu .sub .esi (.reg .ecx)] ++ arrPtr L .ecx r .edx ++
    width4 ml .edi ++ [.alu .sub .edi (.imm 4)]),
  .ite .e (.block []) (.loop (.block [.mov .eax (.mem (at_ .esi 0)), .store (at_ .ecx 0) .eax, .alu .add .esi (.imm 4),
    .alu .add .ecx (.imm 4), .alu .sub .edi (.imm 4)]) .ne),
  .block (restoreEdi L ++ xBytes L ml top .eax ++ [.shift .shr .eax 2] ++ width4 ml .ecx ++
    [.shift .shr .ecx 2, .alu .sub .eax (.reg .ecx), .alu .add .eax (.imm 1), .store (sc oSteps) .eax])]

/-- The digit `x[steps - 1]` into the header, then the step, then the count down. -/
def digitStep (ml x r m t : Nat) : Prog isa := seqs [
  .block (arrPtr L .ebx x .edx ++ [.mov .eax (.mem (sc oSteps)), .alu .sub .eax (.imm 1), .alu .add .eax (.reg .eax),
    .alu .add .eax (.reg .eax), .alu .add .ebx (.reg .eax), .mov .eax (.mem (at_ .ebx 0)), .store (sc oDig) .eax]),
  step L ml r m t,
  .block [.mov .eax (.mem (sc oSteps)), .alu .sub .eax (.imm 1), .store (sc oSteps) .eax]]

/-- `[r] = [x] mod [m]` (`W'` words of `r`; `t` its temporary of `W' + 1`), for the dividend's words
`xBytes`' (`top`). -/
def wordMod (ml x r m t : Nat) (top : Option Nat := none) : Prog isa := seqs [.block (orTop L ml m), recip L,
  seed L ml x r top,
  .loop (digitStep L ml x r m t) .ne]

/-! ## The guard -/

/-- The header word `sl` zero exactly where `n_len` (argument `nl`) is a multiple of 8 and at
least 128, `p_len` and `q_len` (arguments `pl`, `ql`) are `n_len / 2`, and `n`'s top bit, the
top bit of array `n`'s word `w - 1`, is set. All of these are public. -/
def balanced (nl pl ql n sl : Nat) : List Instr :=
  [.mov .eax (.mem (argOp nl)), .mov .ecx (.reg .eax), .alu .and .ecx (.imm 7),
    .mov .edx (.mem (argOp pl)), .alu .add .edx (.reg .edx), .alu .sub .edx (.reg .eax), .alu .or .ecx (.reg .edx),
    .mov .edx (.mem (argOp ql)), .alu .add .edx (.reg .edx), .alu .sub .edx (.reg .eax), .alu .or .ecx (.reg .edx),
    .alu .cmp .eax (.imm 128), .alu .sbb .edx (.reg .edx), .alu .or .ecx (.reg .edx)] ++
  arrPtr L .ebx n .edx ++ bytesB L .eax ++
  [.alu .add .ebx (.reg .eax), .alu .sub .ebx (.imm 4), .mov .eax (.mem (at_ .ebx 0)), .alu .xor .eax (.imm (-1)),
    .shift .shr .eax 31, .alu .or .ecx (.reg .eax), .store (sc sl) .ecx]

/-- `word` where the guard in header word `sl` held, else `other`: a branch on public values. -/
def ifBalanced (sl : Nat) (word other : Prog isa) : Prog isa :=
  .seq (.block [.mov .eax (.mem (sc sl)), .alu .cmp .eax (.imm 0)]) (.ite .e word other)

/-! ## The product of two numbers -/

/-- The header word counting the product's rows. -/
def oJ : Nat := 96

/-- Row `j` (header word 96): `[o] += [a] b_j 2^(32 j)` over `w + 1` words, `b_j` word `j` of `[b]`;
over the low `w / 2` words of `[a]` where `half`, `w / 2` rows unless `rows` says. The multiplier
`b_j` waits in `xmm7`, read back into `edx` for each word. -/
def mulRow (o a b : Nat) (rows : Option Nat := none) (half : Bool := false) : Prog isa := seqs [
  .block (arrPtr L .ebx b .edx ++ [.mov .eax (.mem (sc oJ)), .alu .add .eax (.reg .eax), .alu .add .eax (.reg .eax),
    .alu .add .ebx (.reg .eax)] ++ arrPtr L .ecx o .edx ++
    [.alu .add .ecx (.reg .eax)] ++ arrPtr L .esi a .edx ++ bytesB L .edi ++
    (if half then [.shift .shr .edi 1] else []) ++
    [.mov .edx (.mem (at_ .ebx 0)), .xop (.movd .xmm7 .edx), .mov .ebx (.imm 0)]),
  .loop (.block [.movdX .edx .xmm7, .mov .eax (.mem (at_ .esi 0)), .mul .edx, .alu .add .eax (.reg .ebx),
    .alu .adc .edx (.imm 0), .alu .add .eax (.mem (at_ .ecx 0)), .alu .adc .edx (.imm 0), .store (at_ .ecx 0) .eax,
    .mov .ebx (.reg .edx), .alu .add .esi (.imm 4), .alu .add .ecx (.imm 4), .alu .sub .edi (.imm 4)]) .ne,
  .block ([.store (at_ .ecx 0) .ebx] ++ restoreEdi L ++
    [.mov .eax (.mem (sc oJ)), .alu .add .eax (.imm 1), .store (sc oJ) .eax] ++
    (match rows with
     | none => bytesB L .ecx ++ [.shift .shr .ecx 2] ++ (if half then [.shift .shr .ecx 1] else []) ++
         [.alu .cmp .eax (.reg .ecx)]
     | some k => [.alu .cmp .eax (.imm (BitVec.ofNat 32 k))]))]

/-- `[o] = [a] [b]`, `2 w` words across arrays `o` and `o + 1`. -/
def mulWide (o a b : Nat) : Prog isa := seqs [zeroWide L o, zeroWide L (o + 1),
  .block [.mov .eax (.imm 0), .store (sc oJ) .eax], .loop (mulRow L o a b) .ne]

/-- Array `o`'s last word, past `zeroWide`'s, zero. -/
def topZero (o : Nat) : List Instr :=
  arrPtr L .eax o .edx ++ bytesB L .ecx ++ [.alu .add .eax (.reg .ecx), .mov .ecx (.imm 0), .store (at_ .eax 4) .ecx]

/-- `[o] = [a] [b]` for `[a]`, `[b]` of `w / 2` words, `2 w` words across arrays `o` and `o + 1`: the
rows of `mulWide` over the low halves, from `2 w` words zero. -/
def mulHalf (o a b : Nat) : Prog isa := seqs [zeroWide L o, zeroWide L (o + 1), .block (topZero L o),
  .block [.mov .eax (.imm 0), .store (sc oJ) .eax], .loop (mulRow L o a b none true) .ne]

/-- `[o] = [a] (b mod 2^64)`, the low two words of `[b]` (`e`, of at most five bytes), across
arrays `o` and `o + 1`. -/
def mulShort (o a b : Nat) : Prog isa := seqs [zeroWide L o, zeroWide L (o + 1),
  .block [.mov .eax (.imm 0), .store (sc oJ) .eax], .loop (mulRow L o a b (some 2)) .ne]

/-- The header word `sl` one if the `2 w` words at `o` are `[n]`, else zero. -/
def eqWide (sl o n : Nat) : Prog isa := seqs [
  .block (arrPtr L .ebx n .edx ++ arrPtr L .edi o .edx ++ bytesB L .edx ++ [.mov .ecx (.imm 0)]),
  eqLoopD,
  .block (bytesB L .edx),
  .loop (.block [.alu .or .ecx (.mem (at_ .edi 0)), .alu .add .edi (.imm 4), .alu .sub .edx (.imm 4)]) .ne,
  .block (restoreEdi L ++ [.mov .eax (.imm 0), .alu .sub .eax (.reg .ecx), .alu .or .eax (.reg .ecx), .shift .shr .eax 31,
    .alu .xor .eax (.imm 1), .store (sc sl) .eax])]

end VG.Impl.Rsa.X86.WordModRt
