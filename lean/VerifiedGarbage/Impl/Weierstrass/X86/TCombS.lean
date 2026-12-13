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

/-! ### Each full addition woven with the next comb's selection, the rounds one loop

`combSW`: the comb of `combS`, but each full comb's addition (`maddZIP`, a
field call per operation) runs the selection pass of the next comb's entry
between its calls (`wMadd`): the pass's entries split into as many pieces as
the addition has calls (`selChunks`), each piece after a call, from the
table's row whose address the step keeps at `tslot` (the calls change
`edx`), the accumulators stored to `E` after the last call. And the two
rounds are one loop over `i` (`esi = c + 2²² i`), as `combH`'s are: each
round's top comb is read from `esi = 2²² i` (its row from `esi`'s low byte,
`rowR`), loaded in round `1` and added in round `0` (`lTop`); after round
`1`, the doubling. -/

/-- `n` nearly equal consecutive pieces of `l`. -/
def pieces {α : Type} (l : List α) (k : Nat) : List (List α) :=
  (List.range k).map fun i => (l.drop (i * l.length / k)).take ((i + 1) * l.length / k - i * l.length / k)

/-- The selection pass of `selPassAt 0 n` (for the magnitude in `ebx`, from the row whose address
is at `tslot`), but its stores, in `k` pieces: the first clears the accumulators; each sets `edx`. -/
def selChunks (tslot k : Nat) : List (List Instr) :=
  let ents := (List.range K.H).map fun m => K.selEntryAt 0 K.M.n (m + 1)
  (pieces ents k).zipIdx.map fun (p, i) =>
    (if i = 0 then (List.range K.M.n).map (fun c => .xop (.bin .pxor (selAcc c) (selAcc c))) else []) ++
    .mov .edx (.mem (sc tslot)) :: p.flatten

/-- The accumulators stored to `E`'s `x` and `y`. -/
def selStores : List Instr := (List.range K.M.n).map fun c => .movdquStore (sc (K.E.x + 16 * c)) (selAcc c)

/-- Each program followed by a block. -/
def interleave : List (Prog isa) → List (List Instr) → List (Prog isa)
  | p :: ps, c :: cs => p :: .block c :: interleave ps cs
  | ps, [] => ps
  | [], cs => cs.map .block

/-- `(A, ZZZ) += E`, woven with the selection pass of the next entry. -/
def wMadd (tslot : Nat) : Prog isa :=
  progs (interleave ((maddZIP K.S K.A K.E K.D.x).map fun op => fprog K.F [op])
    (K.selChunks tslot (maddZIP K.S K.A K.E K.D.x).length) ++ [.block K.selStores])

/-- Comb `esi - 1`'s entry, in `E`, added, woven with comb `esi - 2`'s selection (`esi -= 1`,
its digit, its row's address to `tslot`), then that entry's `Z`, and `y = -y` for a clear top
tooth. -/
def wStep (tslot : Nat) : Prog isa :=
  .seq (.block ([decCounter] ++ K.hdigit 2 ++ K.selSetupR ++ [.store (sc tslot) .edx])) <|
  .seq (K.wMadd tslot) <|
  .seq (.block K.selOne) <|
  .seq (Mont.subCall K.F K.neg K.zero K.E.y) <|
  .seq (.block (K.hsignMask 2)) <|
  .seq (.block (sel (2 * K.M.n) K.E.y K.E.y K.neg)) (.block hlast)

/-- Round `esi >>> 22`'s top comb, from `esi = 2²² i` (its row from `esi`'s low byte): loaded
in round `1` (`A = E`, `ZZZ = 1`), else added. -/
def lTop (J w' ptrT : Nat) : Prog isa :=
  .seq (.block [.alu .and .esi (.imm (BitVec.ofInt 32 (-256)))]) <|
  .seq ({ K.topK J w' 0 ptrT with rowR := true }.hentry 2) <|
  .seq (.block [.alu .cmp .esi (.imm (BitVec.ofNat 32 4194304))]) <|
  .ite .e (.block (copyPt K.M.n K.A K.E ++ setConst K.M.n K.D.x K.one)) K.maddS

/-- A round, from `esi = hctr J i`: its top comb, comb `J - 1`'s entry, the woven steps down to
comb `0`'s entry, its addition; then, after round `1`, the doubling and `esi = hctr J 0` (`ZF`
clear), and after round `0`, `ZF` set. -/
def lRound (J w' ptrT tslot : Nat) : Prog isa :=
  .seq (K.lTop J w' ptrT) <|
  .seq (.block [.alu .add .esi (.imm (BitVec.ofNat 32 J)), decCounter]) <|
  .seq (K.hentry 2) <| .seq (.loop (K.wStep tslot) .ne) <| .seq K.maddS <|
  .seq (.block [testCounter]) <|
  .ite .e (.block []) <| .seq (fprog K.F (dblZAIP K.S K.A K.D.x)) <|
  .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 J)), testCounter]

/-- The comb: the top comb's row to `ptrT`, `esi = hctr J 1`, the rounds, then `A` in
homogeneous coordinates, `Y = 1` for `O`. -/
def combSW (J w' ptrT tslot : Nat) : Prog isa :=
  .seq (.block (K.topPtr J ptrT ++ [.mov .esi (.imm (BitVec.ofNat 32 (hctr J 1)))])) <|
  .seq (.loop (K.lRound J w' ptrT tslot) .ne) <|
  .seq (fprog K.F (ztohIP K.A K.D.x)) (.block K.outFix)

/-! ### The rounds one loop, without weaving

`combSL`: the comb of `combS`, its rounds one loop over `i` as `combSW`'s are (`lTop`, each
round's top comb read from `esi = 2²² i`, loaded in round `1` and added in round `0`), but each
full comb is `stepS`, its entry selected and then added: one copy of each comb's code. -/

/-- A round, from `esi = hctr J i`: its top comb, its combs from `J - 1` down to `0`; then,
after round `1`, the doubling and `esi = hctr J 0` (`ZF` clear), and after round `0`, `ZF` set. -/
def lRoundL (J w' ptrT : Nat) : Prog isa :=
  .seq (K.lTop J w' ptrT) <|
  .seq (.block [.alu .add .esi (.imm (BitVec.ofNat 32 J))]) <| .seq (.loop K.stepS .ne) <|
  .seq (.block [testCounter]) <|
  .ite .e (.block []) <| .seq (fprog K.F (dblZAIP K.S K.A K.D.x)) <|
  .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 J)), testCounter]

/-- The comb: the top comb's row to `ptrT`, `esi = hctr J 1`, the rounds, then `A` in
homogeneous coordinates, `Y = 1` for `O`. -/
def combSL (J w' ptrT : Nat) : Prog isa :=
  .seq (.block (K.topPtr J ptrT ++ [.mov .esi (.imm (BitVec.ofNat 32 (hctr J 1)))])) <|
  .seq (.loop (K.lRoundL J w' ptrT) .ne) <|
  .seq (fprog K.F (ztohIP K.A K.D.x)) (.block K.outFix)

/-! ### Every comb of `w` teeth, the rounds one loop

`combSF`: for a top comb as wide as the others (`w' = w`), the top comb of round `i` is comb `J`
of the round, from row `J` of the table: the comb is `nc = J + 1` combs of `w` teeth in each round,
as `combH`'s, with one XYZZ accumulator: comb `esi - 1` (`esi = c + 2²² i`) loaded into it if it is
the first (`hfirst`), else added (`maddS`), and after round `1` the accumulator doubled. One copy
of the comb's code. -/

/-- Comb `esi - 1`: `esi -= 1`, its signed entry loaded into the accumulator if it is the first
(`A = E`, `ZZZ = 1`), else added, and `ZF` for the round's last comb. -/
def stepF (nc : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry 2) <| .seq (.block (hfirst 2 nc)) <|
  .seq (.ite .e (.block (copyPt K.M.n K.A K.E ++ setConst K.M.n K.D.x K.one)) K.maddS) (.block hlast)

/-- A round: its combs from the last down; then, after round `1`, the doubling and
`esi = hctr nc 0` (`ZF` clear), and after round `0`, `ZF` set. -/
def roundF (nc : Nat) : Prog isa :=
  .seq (.loop (K.stepF nc) .ne) <| .seq (.block [testCounter]) <|
  .ite .e (.block []) <| .seq (fprog K.F (dblZAIP K.S K.A K.D.x)) <|
  .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 nc)), testCounter]

/-- The comb: `esi = hctr nc 1`, the rounds, then `A` in homogeneous coordinates, `Y = 1` for
`O`. -/
def combSF (nc : Nat) : Prog isa :=
  .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 (hctr nc 1)))]) <| .seq (.loop (K.roundF nc) .ne) <|
  .seq (fprog K.F (ztohIP K.A K.D.x)) (.block K.outFix)

end TCombCfg

end VG.Impl.Weierstrass.X86
