module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacOddP

/-!
# Short Weierstrass curves on x86-64: the signed fixed-base comb for any `a`

A fixed-base comb from tables in memory (`TCombCfg`, its selection by a
loop, `selectL`), whose additions are the complete formulas for any `a`
(`rcb`, Renes, Costello and Batina's Algorithm 1): for a curve such as
brainpoolP256r1, whose `a` is not `-3`. The comb is Hamburg's signed comb
(`combH`): every tooth is a signed bit, so that no entry is the point at
infinity and a table holds half of its comb's values, the other half their
negatives; the scalar is offset by a constant (the caller's) so that its
bits are the teeth. With `s` rounds, each after a doubling, the tables
cover a `1 / s` of the scalar's bits each: `s` times fewer than a comb of
`w`-bit digits and no doublings, for `s - 1` doublings.

The entry, selected and negated, is added to `A` by the comb's addition
(`D = A + E`), and `A` doubled by its doubling, the same kind of code of `A`
and a copy of it (`dblH`), both the caller's. For any `a`, the addition is
`genAdd`, with `a R mod p` in `S.a` and `3 b R mod p` in the slot of `-y`
(`neg`), which the negation has finished with, set at each addition (`b3`, a
constant): a call of `fn`, whose code the window method of the curve's
verification calls too (`WinCfg.stepA`), or inline, and the doubling the
same addition. For `a = -3`, an entry's `Z` being one, it may be the mixed
addition (`Impl/Ecdsa/X86_64.lean`'s `Cfg.gMulM3`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- The complete addition's slots: `K.S`, with `3 b R mod p` in `neg`. -/
def generalS : RcbSlots := { K.S with b3 := K.neg }

/-- The magnitude in `r8` broadcast to `xmm13`, one to `xmm12` and the counter
`xmm11`, the accumulators cleared, and `rcx` the entries to go through. -/
def selInitL : List Instr :=
  [.xop (.movq .xmm13 .r8), .xop (.pshufd .xmm13 .xmm13 0), .mov32 .rcx (.imm 1),
    .xop (.movq .xmm12 .rcx), .xop (.pshufd .xmm12 .xmm12 0), .xop (.bin .movdqa .xmm11 .xmm12)] ++
  ((List.range K.M.n).map (fun c => .xop (.bin .pxor (selAcc c) (selAcc c)))) ++
  [.mov32 .rcx (.imm (BitVec.ofNat 32 K.H))]

/-- The entry at `rdx` kept in the accumulators under its mask (`selEntryX`),
and `rdx` at the next. -/
def selBodyL : List Instr :=
  selEntryX (16 * K.M.n) K.M.n 1 ++
    [.alu .add .rdx (.imm (BitVec.ofNat 32 (16 * K.M.n))), .alu .sub .rcx (.imm 1)]

/-- `select` with a loop over the table's entries. -/
def selectL : Prog isa :=
  .seq (.block (K.selSetup ++ K.selInitL)) <| .seq (.loop (.block K.selBodyL) .ne) <|
  .block ((List.range K.M.n).map (fun c => .movdquStore (sc (K.E.x + 16 * c)) (selAcc c)) ++ K.selOne)

/-- The selection of the top comb's entries, and of the first full comb's of each round
in the pipelined comb (`TCombHJ.lean`): written out with AVX2 (`select`) in the pipelined comb (`pipe`),
else a loop (`selectL`). -/
def selH : Prog isa := if K.pipe then .block K.select else K.selectL

/-- `D = A + E` by the complete addition, a call `fn` of `rcb` (inline if
none), with `3 b R mod p` (`b3`) put in `neg` first. -/
def genAdd (b3 : Nat) (fn : Option String) : Prog isa :=
  .seq (.block (setConst K.M.n K.neg b3)) <|
  match fn with
  | some f => .call f (fprogB K.M (rcb K.generalS K.A K.E K.D))
  | none => fprogB K.M (rcb K.generalS K.A K.E K.D)

/-! ## The signed comb -/

/-- `rax = Σ_{j<k} b_j 2^j` for the bytes `b_j` (0 or 1) at `rdi + rcx + d + j s`,
by Horner's rule from the top, through `rdx`. -/
def hornerStride (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.alu32 .xor .rax (.reg .rax)]
  | d, k + 1 => hornerStride s (d + s) k ++ [.alu .add .rax (.reg .rax), .movzx8 .rdx (winByte d),
      .alu .add .rax (.reg .rdx)]

/-- The entry, from 1, of comb `rbx` in round `i`, into `rax` and `r8`: its
teeth are the bits `w s rbx + i + j s` (`j < w`) of the table at `bits`, the
low `w - 1` of them `l` (`rcx = w s rbx`, `hornerStride`), and the entry is
`l + 1` if the top tooth is set, else `H - l` (`l` complemented in `w - 1`
bits, by the mask of the top tooth's complement), through `rcx` and `rdx`. -/
def hdigit (s i : Nat) : List Instr :=
  winIndex (K.w * s) ++ hornerStride s (K.bits + i) (K.w - 1) ++
  [.movzx8 .rdx (winByte (K.bits + i + (K.w - 1) * s)), .alu .sub .rdx (.imm 1),
    .alu .and .rdx (.imm (BitVec.ofNat 32 (K.H - 1))), .alu .xor .rax (.reg .rdx),
    .alu .add .rax (.imm 1), .mov .r8 (.reg .rax)]

/-- `rcx` all ones if the top tooth of comb `rbx` in round `i` is clear (the
entry is negated), through `rax`. -/
def hsignMask (s i : Nat) : List Instr :=
  winIndex (K.w * s) ++ [.movzx8 .rax (winByte (K.bits + i + (K.w - 1) * s)), .alu .sub .rax (.imm 1),
    .mov .rcx (.reg .rax)]

/-- `[y] = -[y]` (through `[neg]`, with zero at `zero`) if the top tooth of
comb `rbx` in round `i` is clear. -/
def hnegY (s i : Nat) : List Instr :=
  Mont.X86_64.sub K.M K.neg K.zero K.E.y ++ K.hsignMask s i ++ sel K.M.n K.E.y K.E.y K.neg

/-- Comb `rbx - 1` of round `i` (with `rbx` counting down): its entry,
negated if its top tooth is clear, added to `A` by `add` (`D = A + E`, `E` an
entry, whose `Z` is one, so that `add` may be a mixed addition), then `A = D`. -/
def stepH (s i : Nat) (add : Prog isa) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit s i)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s i)) <|
  .seq add <|
  .block (copyPt K.M.n K.A K.D ++ [.alu .test .rbx (.reg .rbx)])

/-- `A = 2 A`, by `dbl` (`D = A + E`) of `A` to itself (copied to `E`), then `A = D`. -/
def dblH (dbl : Prog isa) : Prog isa :=
  .seq (.block (copyPt K.M.n K.E K.A)) <| .seq dbl <| .block (copyPt K.M.n K.A K.D)

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J / s` combs
of the round from the last down (`stepH`). -/
def roundsH (s : Nat) (add dbl : Prog isa) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.dblH dbl) <| .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepH s i add) .ne) (roundsH s add dbl i)

/-- The signed comb (Hamburg's): `[k]G` into `A`, from the bits of
`B = k + c₀` at `bits` (`c₀ = (2^N - 1 - n) / 2` for `N = w J` bits, the
caller's), by `J / s` combs of `w` teeth `s` bits apart in `s` rounds: in
round `i`, comb `c`'s teeth are bits `w s c + i + j s`, each a signed bit
`±1`, the top tooth the sign, and the table of comb `c` holds the `H`
points of the top tooth set. `A` is the entry of the last comb of round
`s - 1`, then the others are added by `add`, from the last down (`stepH`),
and each later round adds its combs' entries to `A` doubled by `dbl`
(`roundsH`). -/
def combH (s : Nat) (add dbl : Prog isa) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s - 1)))] ++ K.hdigit s (s - 1))) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E)) <|
  .seq (.loop (K.stepH s (s - 1) add) .ne) (K.roundsH s add dbl (s - 1))

end VG.Impl.Weierstrass.X86_64.TCombCfg
