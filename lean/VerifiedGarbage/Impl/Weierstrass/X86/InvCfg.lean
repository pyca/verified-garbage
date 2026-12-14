module

public import VerifiedGarbage.Impl.Weierstrass.X86.InvMemory
public import VerifiedGarbage.Impl.Weierstrass.X86.Inv

/-! # Batched inversion for 256-bit moduli on 32-bit x86

Twenty batches of thirty divsteps update nine-word signed `f,g` and
eight-word reduced coefficients `a,b`. Each coefficient reduction divides
by `2^32`, so the final Montgomery factor includes `2^(2*20)`.

The divsteps and the choice of the final constant are one function,
`vg_inv256`, for every curve and modulus (`core` of `shared`): it names no
constant of the modulus, but reads `-m⁻¹ mod 2³²` and the constants `C` and
`Cn` where its caller stored them, past its table (`args`), and the modulus
and the modulus and the input where `load` copied them (`sm`, and its table's
first 32 bytes). Each inversion (`inv`)
stores the constants, calls a function of its modulus's and input's places
that copies them and calls `vg_inv256`, and multiplies by the constant with
its curve's multiplication.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86
open VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Inv

def setWord (dst : Nat) (x : BitVec 32) : List Instr :=
  [.mov .eax (.imm x), .store (sc dst) .eax]

def copyPad (dst src : Nat) : List Instr := copy 8 dst src ++ zeros (dst + 32) 1

def one8 (dst : Nat) : List Instr := zeros dst 8 ++ setWord dst 1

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

def sF : Nat := P.tbl
def sG : Nat := P.tbl + 36
def sA : Nat := P.tbl + 72
def sB : Nat := P.tbl + 104
def sNF : Nat := P.tbl + 136
def sNG : Nat := P.tbl + 172
def sT : Nat := P.tbl + 208
def sU : Nat := P.tbl + 252
def sW : Nat := P.tbl + 288
def sCount : Nat := P.tbl + 316
/-- Where a call of `core` finds `-m⁻¹ mod 2³²`, `C` and `Cn`. -/
def sMinv : Nat := P.tbl + 320
def sArgC : Nat := P.tbl + 324
def sArgCn : Nat := P.tbl + 356

def init : List Instr :=
  copyPad P.sF P.M.mo ++ copyPad P.sG P.base ++ zeros P.sA 8 ++ one8 P.sB ++
    setWord P.sW 1 ++ setWord P.sCount 20

def batchStart : List Instr :=
  copy 1 (P.sW + 4) P.sF ++ copy 1 (P.sW + 8) P.sG ++
    setConst 2 (P.sW + 12) (1 + 2 ^ 96)

def fgUpdate : List Instr :=
  linear (P.sW + 12) (P.sW + 16) P.sT P.sF P.sG P.sU 9 7 ++ shr30 P.sNF P.sT 9 ++
    linear (P.sW + 20) (P.sW + 24) P.sT P.sF P.sG P.sU 9 7 ++ shr30 P.sNG P.sT 9 ++
    copy 9 P.sF P.sNF ++ copy 9 P.sG P.sNG

def abUpdate : List Instr :=
  linear (P.sW + 12) (P.sW + 16) P.sT P.sA P.sB P.sU 8 7 ++ reduce P.M P.sMinv P.sT P.sU P.sNF ++
    linear (P.sW + 20) (P.sW + 24) P.sT P.sA P.sB P.sU 8 7 ++ reduce P.M P.sMinv P.sT P.sU P.sB ++
    copy 8 P.sA P.sNF

def batchEnd : List Instr :=
  [.mov .esi (.mem (sc P.sCount)), decCounter, .store (sc P.sCount) .esi, testCounter]

def batch : Prog isa :=
  .seq (.seq (.block P.batchStart) (wordSteps P.sW 30)) (.block (P.fgUpdate ++ P.abUpdate ++ P.batchEnd))

/-- `C` and `Cn` from the arguments to `f'` and `g'`, and `C` or `Cn` by the
sign of `f`, to `f'`. -/
def finishPrep : List Instr :=
  copy 8 P.sNF P.sArgC ++ copy 8 P.sNG P.sArgCn ++ maskOf P.sF ++ sel 8 P.sNF P.sNF P.sNG

/-- The function that inversions share: the divsteps, and the final
constant to `f'`. -/
def core : Prog isa := .seq (.block P.init) (.seq (.loop P.batch .ne) (.block P.finishPrep))

/-- What an inversion stores for `core`: `-m⁻¹ mod 2³²`, `C` and `Cn`. -/
def args : List Instr := setWord P.sMinv (minv32 P.M) ++ setConst 4 P.sArgC P.C ++ setConst 4 P.sArgCn P.Cn

/-- The configuration of the function every inversion shares: the modulus
at `sm` and the input at the table's first 32 bytes (where `load` copies
them), and its own table past them, so that its code names neither. -/
def shared : InvCfg :=
  { P with M := { P.M with mo := P.sm }, base := P.tbl, tbl := P.tbl + 32 }

/-- The modulus and the input, to where `shared` has them. -/
def load : List Instr := copy 8 P.sm P.M.mo ++ copy 8 P.tbl P.base

/-- `[out] = [base]^(p-2)` in Montgomery's form: the arguments, a call of
the function `name`, which copies the modulus and the input (`load`) and
calls `vg_inv256`, the `core` of `shared`, and `a` times the constant. -/
def inv (name : String) : Prog isa :=
  .seq (.block P.shared.args) (.seq (.call name (.seq (.block P.load) (.call "vg_inv256" P.shared.core)))
    (Mont.mulCall P.F P.out P.shared.sA P.shared.sNF))

def ofMod (M : Mod) (F : Impl.Weierstrass.Mont.Modulus) (out base tbl sm modulus : Nat) : InvCfg :=
  let C := 2 ^ 40 * (2 ^ 256) ^ 3 % modulus
  { M, F, out, base, tbl, C, Cn := modulus - C, sm }

end InvCfg
end VG.Impl.Weierstrass.X86
