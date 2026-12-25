module

public import VerifiedGarbage.Impl.Weierstrass.X86.InvMemory
public import VerifiedGarbage.Impl.Weierstrass.X86.Inv

/-! # Batched inversion for 256- and 384-bit moduli on 32-bit x86

Batches of thirty divsteps update `w + 1`-word signed `f,g` and `w`-word
reduced coefficients `a,b`, for a modulus of `w = 2 n` words (`n = M.n`
64-bit words: 4, 6 or 9; `invBatches`): 20 batches, 600 divsteps, for 256
bits (at least 590 are needed), 30 (900) for 384 bits (885), and 41 (1230)
for moduli of nine words up to `2^521` (1201). Each coefficient reduction
divides by `2^32`, so the final Montgomery factor includes `2^(2 B)` for `B`
batches.

The divsteps and the choice of the final constant are one function for every
curve and modulus of a width (`core` of `shared`): `vg_inv256` for four
words, `vg_inv384` for six, `vg_inv521` for nine (`coreName`). It names no
constant of the modulus, but reads `-m⁻¹ mod 2³²` and the constants `C` and
`Cn` where its caller stored them, past its table (`args`), and the modulus
and the input where `load` copied them (`sm`, and its table's first
`4 w` bytes). Each inversion (`inv`)
stores the constants, calls a function of its modulus's and input's places
that copies them and calls the shared one, and multiplies by the constant with
its curve's multiplication (`finalMul`; for nine words, whose table is past the
field arithmetic's own working space, from copies of its operands below it).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86
open VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Inv

def setWord (dst : Nat) (x : BitVec 32) : List Instr :=
  [.mov .eax (.imm x), .store (sc dst) .eax]

/-- `w` words of `src`, then a zero word, to `dst`. -/
def copyPad (w dst src : Nat) : List Instr := copy w dst src ++ zeros (dst + 4 * w) 1

/-- `w` words holding one at `dst`. -/
def oneW (w dst : Nat) : List Instr := zeros dst w ++ setWord dst 1

/-- The batches of thirty divsteps for moduli of `n` 64-bit words: 20 for four
words, 30 for six, 41 for nine (moduli up to `2^521`). -/
def invBatches (n : Nat) : Nat := if n = 9 then 41 else 5 * n

structure InvCfg where
  M : Mod
  F : Impl.Weierstrass.Mont.Modulus
  out : Nat
  base : Nat
  tbl : Nat
  C : Nat
  Cn : Nat
  /-- Where the function every inversion shares reads the modulus (`shared`). -/
  sm : Nat

namespace InvCfg
variable (P : InvCfg)

/-- The modulus's 32-bit words, `w = 2 n`. -/
def w : Nat := 2 * P.M.n
/-- The batches of thirty divsteps (`invBatches`). -/
def batches : Nat := invBatches P.M.n

/-! The table: `f`, `g` (`w + 1` words), `a`, `b` (`w`), `f'`, `g'` (`w + 1`),
the accumulator (`w + 3`), the temporary (`w + 1`), the batch's seven words,
the counter, then `-m⁻¹ mod 2³²`, `C` and `Cn` (`w` each). -/
def sF : Nat := P.tbl
def sG : Nat := P.tbl + 8 * P.M.n + 4
def sA : Nat := P.tbl + 16 * P.M.n + 8
def sB : Nat := P.tbl + 24 * P.M.n + 8
def sNF : Nat := P.tbl + 32 * P.M.n + 8
def sNG : Nat := P.tbl + 40 * P.M.n + 12
def sT : Nat := P.tbl + 48 * P.M.n + 16
def sU : Nat := P.tbl + 56 * P.M.n + 28
def sW : Nat := P.tbl + 64 * P.M.n + 32
def sCount : Nat := P.tbl + 64 * P.M.n + 60
/-- Where a call of `core` finds `-m⁻¹ mod 2³²`, `C` and `Cn`. -/
def sMinv : Nat := P.tbl + 64 * P.M.n + 64
def sArgC : Nat := P.tbl + 64 * P.M.n + 68
def sArgCn : Nat := P.tbl + 72 * P.M.n + 68

/-- The name of the shared function of the width. -/
def coreName : String := if P.M.n = 6 then "vg_inv384" else if P.M.n = 9 then "vg_inv521" else "vg_inv256"

def init : List Instr :=
  copyPad P.w P.sF P.M.mo ++ copyPad P.w P.sG P.base ++ zeros P.sA P.w ++ oneW P.w P.sB ++
    setWord P.sW 1 ++ setWord P.sCount (BitVec.ofNat 32 P.batches)

def batchStart : List Instr :=
  copy 1 (P.sW + 4) P.sF ++ copy 1 (P.sW + 8) P.sG ++
    setConst 2 (P.sW + 12) (1 + 2 ^ 96)

def fgUpdate : List Instr :=
  linear (P.sW + 12) (P.sW + 16) P.sT P.sF P.sG P.sU (P.w + 1) (P.w - 1) ++ shr30 P.sNF P.sT (P.w + 1) ++
    linear (P.sW + 20) (P.sW + 24) P.sT P.sF P.sG P.sU (P.w + 1) (P.w - 1) ++ shr30 P.sNG P.sT (P.w + 1) ++
    copy (P.w + 1) P.sF P.sNF ++ copy (P.w + 1) P.sG P.sNG

def abUpdate : List Instr :=
  linear (P.sW + 12) (P.sW + 16) P.sT P.sA P.sB P.sU P.w (P.w - 1) ++ reduce P.M P.sMinv P.sT P.sU P.sNF ++
    linear (P.sW + 20) (P.sW + 24) P.sT P.sA P.sB P.sU P.w (P.w - 1) ++ reduce P.M P.sMinv P.sT P.sU P.sB ++
    copy P.w P.sA P.sNF

def batchEnd : List Instr :=
  [.mov .esi (.mem (sc P.sCount)), decCounter, .store (sc P.sCount) .esi, testCounter]

def batch : Prog isa :=
  .seq (.seq (.block P.batchStart) (wordSteps P.sW 30)) (.block (P.fgUpdate ++ P.abUpdate ++ P.batchEnd))

/-- `C` and `Cn` from the arguments to `f'` and `g'`, and `C` or `Cn` by the
sign of `f`, to `f'`. -/
def finishPrep : List Instr :=
  copy P.w P.sNF P.sArgC ++ copy P.w P.sNG P.sArgCn ++ maskOf P.sF ++ sel P.w P.sNF P.sNF P.sNG

/-- The function that inversions share: the divsteps, and the final
constant to `f'`. -/
def core : Prog isa := .seq (.block P.init) (.seq (.loop P.batch .ne) (.block P.finishPrep))

/-- What an inversion stores for `core`: `-m⁻¹ mod 2³²`, `C` and `Cn`. -/
def args : List Instr := setWord P.sMinv (minv32 P.M) ++ setConst P.M.n P.sArgC P.C ++ setConst P.M.n P.sArgCn P.Cn

/-- The configuration of the function every inversion of the width shares:
the modulus at `sm` and the input at the table's first `4 w` bytes (where
`load` copies them), and its own table past them, so that its code names
neither. -/
def shared : InvCfg :=
  { P with M := { P.M with mo := P.sm }, base := P.tbl, tbl := P.tbl + 8 * P.M.n }

/-- The modulus and the input, to where `shared` has them. -/
def load : List Instr := copy P.w P.sm P.M.mo ++ copy P.w P.tbl P.base

/-- `[out] = a C R⁻¹`, from `a` and the constant at `f'` of `shared`: for nine
words, whose table is past the field arithmetic's own working space, `a`
copied to `out` and the constant to the temporary first, which the
multiplication's operands must be below. -/
def finalMul : Prog isa :=
  if P.M.n = 9 then
    .seq (.block (copy P.w P.out P.shared.sA ++ copy P.w P.M.tmp P.shared.sNF)) (Mont.mulCall P.F P.out P.out P.M.tmp)
  else Mont.mulCall P.F P.out P.shared.sA P.shared.sNF

/-- `[out] = [base]^(p-2)` in Montgomery's form: the arguments, a call of
the function `name`, which copies the modulus and the input (`load`) and
calls the shared function (`coreName`), the `core` of `shared`, and `a` times the constant. -/
def inv (name : String) : Prog isa :=
  .seq (.block P.shared.args) (.seq (.call name (.seq (.block P.load) (.call P.coreName P.shared.core)))
    P.finalMul)

def ofMod (M : Mod) (F : Impl.Weierstrass.Mont.Modulus) (out base tbl sm modulus : Nat) : InvCfg :=
  let C := 2 ^ (2 * invBatches M.n) * (2 ^ (64 * M.n)) ^ 3 % modulus
  { M, F, out, base, tbl, C, Cn := modulus - C, sm }

end InvCfg
end VG.Impl.Weierstrass.X86
