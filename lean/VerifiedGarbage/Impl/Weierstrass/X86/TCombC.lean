module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombB

/-!
# Hamburg's signed comb with the top combs undoubled, on x86 (32-bit)

`combB`, but the top combs' accumulator `D` is never doubled: round `i`'s top
entry is read, already `2^i` times comb `nc - 1`'s, from the table's row
`nc - 1 + i` (the top comb's scaled rows after the combs' rows), and added to
`D` in place, so that `D` is `Σ 2^i` of the top digits, which is what the
doublings of `combB` make of it. Only `A` is doubled between the rounds.

The entry's code is in the program once for all combs: the selection reads
its row from `eax` (`hrowC`): `c` for comb `c`, `nc - 1 + i` for the top comb
of round `i`, and `esi` keeps the comb's counter through it. -/

@[expose] public section

namespace VG.Impl.Weierstrass.X86

open VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass

/-- The row of comb `c` of round `i` (`esi = c + 2²² i`) to `eax`: `nc - 1 + i`
for the top comb, else `c`, through `ecx`. -/
def hrowC (nc : Nat) : Prog isa :=
  .seq (.block (hcIs (nc - 1))) <| .ite .e
    (.block [.mov .eax (.reg .esi), .shift .shr .eax 22, .mov .ecx (.reg .esi), .alu .and .ecx (.imm 255),
      .alu .add .eax (.reg .ecx)])
    (.block [.mov .eax (.reg .esi), .alu .and .eax (.imm 255)])

namespace TCombCfg

variable (K : TCombCfg)

/-- `selSetup`, from the row in `eax`. -/
def selSetupE : List Instr :=
  [.mov .ecx (.imm (BitVec.ofNat 32 K.tblBytes)), .mul .ecx, .mov .edx (.mem (sc K.ptr)), .alu .add .edx (.reg .eax)]

/-- `select`, from the row in `eax`. -/
def selectE : List Instr := K.selSetupE ++ K.selPass ++ K.selOne

/-- Comb `esi`'s signed entry into `E`, from its row (`hrowC`). -/
def hentryC (s nc : Nat) : Prog isa :=
  .seq (.block (K.hdigit s)) <| .seq (hrowC nc) <| .seq (.block K.selectE) <|
  .seq (Mont.subCall K.F K.neg K.zero K.E.y) <|
  .seq (.block (K.hsignMask s)) (.block (sel (2 * K.M.n) K.E.y K.E.y K.neg))

/-- `stepB`, from the entry of `hentryC`. -/
def stepC (s nc : Nat) : Prog isa :=
  .seq (K.hentryC s nc) <| .seq (.block (hcIs (nc - 1))) <|
  .seq (.ite .e
    (.seq (.block (hIs (nc - 1) (s - 1))) (.ite .e (.block (copyPt K.M.n K.D K.E))
      (fprog K.F (jmaddIP K.S K.D K.E))))
    (.seq (.block (hIs 0 (s - 1))) (.ite .e (.block (copyPt K.M.n K.A K.E))
      (fprog K.F (jmaddIP K.S K.A K.E))))) <|
  .block ([.alu .add .esi (.imm 1)] ++ hcIs nc)

/-- The start of round `i`: `esi = 2²² i`, and `A` doubled but before round
`s - 1`. -/
def headC (s : Nat) : Prog isa :=
  .seq (.block (.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)) :: hIs 0 (s - 1)))
    (.ite .e (.block []) (fprog K.F (dblJMulT K.S K.A)))

/-- Round `i`: its start, its combs (`stepC`), and its end. -/
def roundC (s nc : Nat) : Prog isa := .seq (K.headC s) (.seq (.loop (K.stepC s nc) .ne) (tailB nc))

/-- Hamburg's signed comb with the top combs undoubled (`a = -3`): the rounds
`s - 1` down to `0` from `esi = 2²² s`, then `A = A + D`. -/
def combC (s nc : Nat) (f : CombForm) : Prog isa :=
  .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * s)))]) <|
  .seq (.loop (K.roundC s nc) .ne) (K.sumB f)

end TCombCfg

end VG.Impl.Weierstrass.X86
