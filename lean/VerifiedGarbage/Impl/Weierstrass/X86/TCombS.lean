module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombH
public import VerifiedGarbage.Impl.Weierstrass.X86.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# The signed comb with one XYZZ accumulator and a narrower top comb, on x86 (32-bit)

`R = [k]G` by two rounds of the comb of `Proof/Weierstrass/HambShort.lean`:
in round `i`, `J` combs of `w` teeth 2 bits apart, comb `c`'s the bits
`2 w c + i + 2 j` of `B` (`TCombCfg.hentry`, from `esi = c + 2²² i`, its
table row `c`), then a top comb of `w'` teeth from bit `2 w J + i`, whose
row of `2^(w' - 1)` entries follows the `J` rows. The top comb is read by
`TCombCfg.hentry` too, from `esi = 0`, through its own configuration
(`topK`): its teeth, its table pointer (kept at `ptrT`, `J` rows past the
table) and its bits from bit `2 w J + i`.

One XYZZ accumulator `(X, Y, ZZ, ZZZ)`, in `A` and `D.x`: round `1`'s top
comb's entry is loaded (`ZZ = ZZZ = 1`), its combs `J - 1` down to `0` added
by the incomplete mixed addition (`maddZIP`), the accumulator doubled
(`dblZAIP`), round `0`'s combs added, its top comb first; then `A` goes to
homogeneous coordinates (`ztohIP`), with `Y = 1` where `Z = 0`
(`TCombCfg.outFix`, for `O`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86

open VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass

namespace TCombCfg

variable (K : TCombCfg)

/-- The top comb's configuration in round `i`: `w'` teeth, its `2 w'` bits
from bit `2 w J + i`, its row's address at `ptrT`. -/
def topK (J w' i ptrT : Nat) : TCombCfg :=
  { K with w := w', bits := K.bits + 2 * K.w * J + i, ptr := ptrT, kbytes := 2 * w', rowR := false }

/-- `[ptrT]` = the top comb's row: the table's address plus its `J` rows,
through `eax`. -/
def topPtr (J ptrT : Nat) : List Instr :=
  [.mov .eax (.mem (sc K.ptr)), .alu .add .eax (.imm (BitVec.ofNat 32 (J * K.tblBytes))),
    .store (sc ptrT) .eax]

/-- `(A, ZZZ) += E` by the incomplete XYZZ mixed addition. -/
def maddS : Prog isa := fprog K.F (maddZIP K.S K.A K.E K.D.x)

/-- Comb `esi - 1`: `esi -= 1`, its signed entry added, and `ZF` for the
round's last comb. -/
def stepS : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry 2) <| .seq K.maddS (.block hlast)

/-- Round `i`'s top comb: its entry (`esi = 0`, by `topK`), loaded into the
accumulator in the first round (`A = E`, whose `Z` is one, and `ZZZ = 1`),
else added. -/
def topS (J w' i ptrT : Nat) (fst : Bool) : Prog isa :=
  .seq (.block [.mov .esi (.imm 0)]) <| .seq ((K.topK J w' i ptrT).hentry 2) <|
  if fst then .block (copyPt K.M.n K.A K.E ++ setConst K.M.n K.D.x K.one) else K.maddS

/-- Round `i`: its top comb, then its combs from `J - 1` down
(`esi = J + 2²² i`). -/
def roundS (J w' i ptrT : Nat) (fst : Bool) : Prog isa :=
  .seq (K.topS J w' i ptrT fst) <|
  .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 (hctr J i)))]) (.loop K.stepS .ne)

/-- The comb: the top comb's row to `ptrT`, round `1`, the doubling, round
`0`, then `A` in homogeneous coordinates, `Y = 1` for `O`. -/
def combS (J w' ptrT : Nat) : Prog isa :=
  .seq (.block (K.topPtr J ptrT)) <| .seq (K.roundS J w' 1 ptrT true) <|
  .seq (fprog K.F (dblZAIP K.S K.A K.D.x)) <| .seq (K.roundS J w' 0 ptrT false) <|
  .seq (fprog K.F (ztohIP K.A K.D.x)) (.block K.outFix)

end TCombCfg

end VG.Impl.Weierstrass.X86
