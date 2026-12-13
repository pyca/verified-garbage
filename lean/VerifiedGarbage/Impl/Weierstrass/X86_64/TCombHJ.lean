module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.Xyzz

/-!
# Hamburg's signed comb with XYZZ mixed additions and doublings

The signed comb of `Impl/Weierstrass/X86_64/TCombGeneral.lean` (`combH`:
`J / s` combs of `w` teeth `s` bits apart in `s` rounds, its digits and
their entries selected and negated by `hdigit`, `selectL` and `hnegY`), but
for a curve with `a = -3`, with cheaper formulas in XYZZ coordinates
(`(X, Y, ZZ, ZZZ)` for `(X / ZZ, Y / ZZZ)`, `ZZ³ = ZZZ²`): `A` holds
`(X, Y, ZZ)` and `S.t5` holds `ZZZ`; each entry (affine) is added by the
mixed addition (`maddZ`, `Impl/Weierstrass/Xyzz.lean`: 8 products and 2 squares), and each round but the
first starts by doubling `A` (`dblZ`: 7 products and 2 squares). In
`combHJ`, both write `A` and `S.t5` in place (`stepHJI`, `dblHJI`): each
formula reads a coordinate before it writes it. `combHJ` is one loop over all its combs,
`rbx = c + nc r + 1` counting down from `s nc`: each comb's digit from the planes of the bits
(`bitsPl`, so that every round reads them with one stride from `w (rbx - 1)`), its table
`c = (rbx - 1) mod nc` (`selSetupG`, `modNc`), and `A` doubled after comb `0` of every round but
round `0` (`rbx mod nc = 0`, `rbx ≠ 0`, after the decrement). In the comb with a top comb
(`combHJT`), and for the doubling for any `a`, which does not, they write `D`
and their `ZZZ` to `neg`, the negation's temporary, which are copied to `A`
and `S.t5`. The mixed addition fails for `A = O` and for equal points:
with two rounds, the sums never are but at the last addition, for two
scalars (`Proof/Weierstrass/HambSafeTwo.lean`), whose result the caller
sets. At the end, `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in projective coordinates,
with `Y = 1` where `Z = 0` (`outOpsZ`, `outFix`).
-/
@[expose] public section

namespace VG.Impl.Weierstrass

/-- `o = 2p` in XYZZ coordinates for any `a` (dbl-2008-s-1 with `a` read from
`S.a`: 6 products and 4 squares), `p = (X, Y, ZZ)` and its `ZZZ` in `q.z`, the
double's `(X, Y, ZZ)` in `o` and its `ZZZ` in `S.t5`: `U = 2Y`, `V = U²`,
`W = UV`, `S = XV`, `M = 3X² + a ZZ²`, `X₃ = M² - 2S`, `Y₃ = M(S - X₃) - WY`,
`ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZA (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t2 S.t0 S.t1, .mul S.t3 p.x S.t1,
    .mul S.t4 p.x p.x, .add o.x S.t4 S.t4, .add S.t4 o.x S.t4, .mul o.y p.z p.z, .mul o.y S.a o.y,
    .add S.t4 S.t4 o.y, .mul o.z S.t1 p.z, .mul S.t5 S.t2 q.z, .mul o.x S.t4 S.t4,
    .sub o.x o.x S.t3, .sub o.x o.x S.t3, .sub S.t3 S.t3 o.x, .mul S.t3 S.t4 S.t3,
    .mul S.t2 S.t2 p.y, .sub o.y S.t3 S.t2]

end VG.Impl.Weierstrass

namespace VG.Impl.Weierstrass.X86_64

open VG.X86_64

/-- `[rdi + (8 / s) rbx + dst + (N / s) (j mod s) + j / s]`: where bit `j` of byte `rbx` of a
number goes in its `s` planes of bits at `dst` (`N / s` bytes each). -/
def bitPl (s N dst j : Nat) : MemOp :=
  { base := .rdi, index := some .rbx, scale := 8 / s, disp := ((dst + N / s * (j % s) + j / s : Nat) : Int) }

/-- The `s` planes at `dst` of the bits of the number at `src` (`N / 8` bytes, `s` dividing 8 and
`N / s`): byte `m` of plane `r` (at `dst + (N / s) r + m`) is bit `s m + r`. -/
def bitsPl (s N src dst : Nat) : Prog isa :=
  .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) (.loop (.block (
    [.movzx8 .rax (tbl src)] ++
    ((List.range 8).flatMap fun j =>
      [.mov .rdx (.reg .rax)] ++ (if j = 0 then [] else [.shift .shr .rdx j]) ++
      [.alu .and .rdx (.imm 1), .store8 (bitPl s N dst j) .rdx]) ++
    [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 (N / 8)))])) .ne)

end VG.Impl.Weierstrass.X86_64

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- The slots of the XYZZ formulas: the comb's, but `neg` for the temporary
`t5`, where they write the result's `ZZZ`. -/
def SZ : RcbSlots := { K.S with t5 := K.neg }

/-- The entry, with `A`'s `ZZZ` (in `S.t5`) for its `z`. -/
def EZ : Pt := ⟨K.E.x, K.E.y, K.S.t5⟩

/-- `A`'s `ZZZ` (in `S.t5`) as the second point's `z` of the doubling. -/
def AZ : Pt := ⟨K.A.x, K.A.y, K.S.t5⟩

/-- `p`, the XYZZ formulas `op` (`madd` or `dbl`): a call of `vg_<curve>_comb_<op>` for
`xyzzFn`'s curve where its products are written out (so that the function calls none),
else inline. -/
def xcall (op : String) (p : Prog isa) : Prog isa :=
  match K.xyzzFn with
  | some f => if K.M.fn.isNone && (Mont.callOf K.M).isNone then .call s!"vg_{f}_comb_{op}{K.xyzzSfx}" p else p
  | none => p

/-- `A = D` and `ZZZ = neg`. -/
def copyZ : List Instr := copyPt K.M.n K.A K.D ++ copy K.M.n K.S.t5 K.neg

/-- Comb `rbx - 1` of round `i` (with `rbx` counting down): its entry,
negated if its top tooth is clear, added to `A` by the mixed addition into
`D` (and `neg`), then `A = D` (and `ZZZ = neg`) and `ZF` for `rbx = 0`. -/
def stepHJ (s i : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit s i)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s i)) <|
  .seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) <|
  .block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])

/-- The doubling's formulas: those for any `a` (`dblZA`) if `K.dblA`, else
those for `a = -3` (`dblZ`). -/
def dblZK (S : RcbSlots) (p q o : Pt) : List FOp := if K.dblA then dblZA S p q o else dblZ S p q o

/-- `A = 2 A`: the doubling into `D` (and `neg`), then `A = D` (and `ZZZ = neg`). -/
def dblHJ : Prog isa := .seq (K.xcall "dbl" (fprogB K.M (K.dblZK K.SZ K.A K.AZ K.D))) (.block K.copyZ)

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J / s` combs
of the round from the last down (`stepHJ`). -/
def roundsHJ (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJ <| .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepHJ s i) .ne) (roundsHJ s i)

/-- One step of `modNc`: `rax = rax - nc` unless that borrows, through `rcx`. -/
def modStepI (nc : Nat) : List Instr :=
  [.mov .rcx (.reg .rax), .alu .sub .rax (.imm (BitVec.ofNat 32 nc)), .cmov .b .rax (.reg .rcx)]

/-- `rax = rbx mod nc` for `rbx < s nc`: `rax = rbx`, then `s - 1` steps of `rax = rax - nc` unless
that borrows, the first restoring `rbx` and the others `rcx` (`modStepI`). -/
def modNc (s nc : Nat) : List Instr :=
  .mov .rax (.reg .rbx) :: (if s ≤ 1 then [] else
    [.alu .sub .rax (.imm (BitVec.ofNat 32 nc)), .cmov .b .rax (.reg .rbx)] ++
      (List.replicate (s - 2) (modStepI nc)).flatten)

/-- `rdx` = table `rbx mod nc`'s address, for `rbx < s nc` (`modNc`), from the static `tsym`'s,
through `rax` and `rcx`. -/
def selSetupG (s nc : Nat) : List Instr :=
  modNc s nc ++ [.mov32 .rcx (.imm (BitVec.ofNat 32 K.tblBytes)), .mul .rcx, .leaSym .rdx K.tsym,
    .alu .add .rdx (.reg .rax)]

/-- `selectL` from table `rbx mod nc` (`selSetupG`). -/
def selectLG (s nc : Nat) : Prog isa :=
  .seq (.block (K.selSetupG s nc ++ K.selInitL)) <| .seq (.loop (.block K.selBodyL) .ne) <|
  .block ((List.range K.M.n).map (fun c => .movdquStore (sc (K.E.x + 16 * c)) (selAcc c)) ++ K.selOne)

/-- `selectLG` but `selOne`: the entry's `x` and `y`, for a magnitude from one, `E.z` holding
one from the comb's first entry (whose selection is `selectLG`). -/
def selectLNG (s nc : Nat) : Prog isa :=
  .seq (.block (K.selSetupG s nc ++ K.selInitL)) <| .seq (.loop (.block K.selBodyL) .ne) <|
  .block ((List.range K.M.n).map (fun c => .movdquStore (sc (K.E.x + 16 * c)) (selAcc c)))

/-- The steps' selection: `selectLNG` where the doubling is in place (`K.dblA` false), which
keeps `E.z`; else `selectLG`. -/
def selHJ (s nc : Nat) : Prog isa := if K.dblA then K.selectLG s nc else K.selectLNG s nc

/-- `A = 2 A`: in place by the formulas for `a = -3`, which read each coordinate of
`A` before they write it; those for any `a` do not, and write `D` (`dblHJ`). -/
def dblHJI : Prog isa := if K.dblA then K.dblHJ else fprogB K.M (dblZ K.S K.A K.AZ K.A)

/-- Comb `rbx - 1 = c + nc r` (comb `c` of round `r < s`, with `rbx` counting down), in place: its
entry (from the planes of bits, `hdigit 1 0`, and table `c`, `selHJ`), negated if its top tooth is
clear, added to `A` (and `ZZZ` in `S.t5`) by the mixed addition, which reads each coordinate of
`A` before it writes it; then `A` doubled where that was comb `0` of a round but round `0`
(`rbx mod nc = 0`, `rbx ≠ 0`), and `ZF` for `rbx = 0`. -/
def stepHJI (s nc : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit 1 0)) <|
  .seq (K.selHJ s nc) <|
  .seq (.block (K.hnegY 1 0)) <|
  .seq (fprogB K.M (maddZ K.S K.A K.EZ K.A)) <|
  .seq (.block (modNc s nc ++ [.alu .test .rax (.reg .rax)])) <|
  .ite .ne (.block [.alu .test .rbx (.reg .rbx)])
    (.seq (.block [.alu .test .rbx (.reg .rbx)])
      (.ite .e (.block []) (.seq K.dblHJI (.block [.alu .test .rbx (.reg .rbx)]))))

/-- `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)`, through `t0`. -/
def outOpsZ : List FOp := [.mul K.A.x K.A.x K.S.t5, .mul K.A.y K.A.y K.A.z, .mul K.A.z K.A.z K.S.t5]

/-- The signed comb from the planes of bits (`bitsPl`), all its combs in one loop: `A` the entry
of comb `nc - 1` of round `s - 1` (affine, so `ZZ = ZZZ = 1`), the others added from the last
down (`stepHJI`, `rbx = c + nc r` from `s nc - 1`, every round's sum but round `0`'s doubled after
its comb `0`); then `A` in projective coordinates (`outOpsZ`), with `Y = 1` where `Z = 0`
(`outFix`). -/
def combHJ (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))] ++ K.hdigit 1 0)) <|
  .seq (K.selectLG s (K.J / s)) <|
  .seq (.block (K.hnegY 1 0 ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z)) <|
  .seq (.loop (K.stepHJI s (K.J / s)) .ne) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)

/-! ## A narrower top comb

The combs of `K` are the `J / s` full ones, of `K.w` teeth; above them, a top
comb of `t` teeth (#7307's `HambShort`), its table of `2^(t - 1)` entries at
the static `tsym`. Its configuration (`topCfg`) is `K`'s with `t` teeth, its
bits from the top comb's first, and its table at `tsym`: with `rbx = 0`, its
digit, selection and negation (`hdigit`, `selectL`, `hnegY`) are the top
comb's. -/

/-- The top comb's configuration: `t` teeth, one comb a round (`J = s`, its `t s`
bits), its bits from the top comb's (`J / s` full combs of `w s` bits below
it), its table at `tsym`. -/
def topCfg (s t : Nat) (tsym : String) : TCombCfg :=
  { K with w := t, J := s, kbytes := t * s, bits := K.bits + K.J / s * (K.w * s), tsym := tsym }

/-- The top comb of round `i` (`Kt`, `rbx = 0`): its entry, negated if its top tooth
is clear, added to `A` by the mixed addition, then `A = D` (and `ZZZ = neg`). -/
def stepTop (Kt : TCombCfg) (s i : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s i)) <|
  .seq Kt.selH <|
  .seq (.block (Kt.hnegY s i)) <|
  .seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) <|
  .block K.copyZ

/-- `roundsHJ` with a top comb (`Kt`): each round, after its doubling, adds the
top comb's entry, then the `J / s` full combs' from the last down. -/
def roundsHJT (Kt : TCombCfg) (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJ <| .seq (K.stepTop Kt s i) <|
      .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepHJ s i) .ne) (roundsHJT Kt s i)

/-- The signed comb with a top comb (`Kt`): `A` the top comb's entry of round
`s - 1`, then the full combs' from the last down, each later round adding the
top comb's entry and then the full combs' to `A` doubled; then `A` in
projective coordinates (`outOpsZ`, `outFix`). -/
def combHJT (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s (s - 1))) <|
  .seq Kt.selH <|
  .seq (.block (Kt.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z ++
    [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))])) <|
  .seq (.loop (K.stepHJ s (s - 1)) .ne) <|
  .seq (K.roundsHJT Kt s (s - 1)) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)

/-! ## The pipelined signed comb

As the comb with Booth's digits does (`combJP`), the full combs of a round select each
comb's entry while the previous one's addition runs: with `rbx = j`, the entry of comb
`j - 1` is selected by 256-bit loads spread among the operations of comb `j`'s mixed
addition (`selChunkZ`, `fprogBI`), kept in the vector accumulators, which the operations,
of scalar code, do not touch, and stored to `E` after it. The last full comb's entry is
selected before the loop, and comb `0`'s addition selects none. The magnitude of the next
digit is computed before the addition (`prepNextZ`) and again after it (`finNextZ`),
where `selOne` and the negation need it. -/

/-- The mixed addition's field operations. -/
def nOpsZ : Nat := (maddZ K.SZ K.A K.EZ K.D).length

/-- The entries selected before field operation `i` of the addition is done:
`H i / nOpsZ`, all `H` after the last. -/
def chunkLoZ (i : Nat) : Nat := K.H * i / K.nOpsZ

/-- `rdx` = table `rbx - 1`'s address, from the static `tsym`'s, through `rax` and `rcx`. -/
def selSetupPrev : List Instr :=
  [.mov .rax (.reg .rbx), .alu .sub .rax (.imm 1), .mov32 .rcx (.imm (BitVec.ofNat 32 K.tblBytes)), .mul .rcx,
    .leaSym .rdx K.tsym, .alu .add .rdx (.reg .rax)]

/-- After field operation `i`: the address of table `rbx - 1` in `rdx`, and entries
`chunkLoZ i + 1 … chunkLoZ (i + 1)` of the table kept in the accumulators under the
mask of the next digit's magnitude (`selEntryY`). -/
def selChunkZ (i : Nat) : List Instr :=
  if K.chunkLoZ (i + 1) = K.chunkLoZ i then [] else
  K.selSetupPrev ++ (List.range (K.chunkLoZ (i + 1) - K.chunkLoZ i)).flatMap fun e =>
    selEntryY (16 * K.M.n) ((K.M.n + 1) / 2) (qY K.M.n) (K.chunkLoZ i + e + 1)

/-- Before comb `j = rbx`'s addition in round `i`: the magnitude of comb `j - 1`'s digit
(`hdigit`, `rbx` decremented around it) broadcast to `ymm13`, one to `ymm12` and the
counter `ymm14`, and the accumulators cleared, through `rax`, `rcx` and `rdx`. -/
def prepNextZ (s i : Nat) : List Instr :=
  [.alu .sub .rbx (.imm 1)] ++ K.hdigit s i ++ [.alu .add .rbx (.imm 1)] ++
  [.vop (.vmovq .xmm13 .r8), .vop (.vpbroadcastd .l256 .xmm13 .xmm13), .mov32 .rcx (.imm 1),
    .vop (.vmovq .xmm12 .rcx), .vop (.vpbroadcastd .l256 .xmm12 .xmm12), .vop (.vmovdqa .l256 .xmm14 .xmm12)] ++
  ((List.range ((K.M.n + 1) / 2)).map (fun c => .vop (.vbin .vpxor .l256 (selAcc c) (selAcc c) (selAcc c))) :
    List Instr)

/-- After comb `j`'s addition and the selection of comb `j - 1`'s entry: `A = D` (and
`ZZZ = neg`), the entry stored to `E` from the accumulators, `rbx = j - 1`, its magnitude
again, `selOne`, the negation if its top tooth is clear, and `ZF` for `j - 1 = 0`. -/
def finNextZ (s i : Nat) : List Instr :=
  K.copyZ ++
  ((List.range ((K.M.n + 1) / 2)).map (fun c => .vmovdquStore .l256 (sc (K.E.x + 16 * qY K.M.n c)) (selAcc c)) :
    List Instr) ++
  [.vop .vzeroupper] ++ [.alu .sub .rbx (.imm 1)] ++ K.hdigit s i ++ K.selOne ++ K.hnegY s i ++
  [.alu .test .rbx (.reg .rbx)]

/-- Comb `j = rbx` (`1 ≤ j`) of round `i`, its entry in `E`: added to `A` while comb
`j - 1`'s entry is selected (the addition a call of `vg_<curve>_comb_maddp`, `xcall`),
then that entry in `E` (negated), `rbx = j - 1` and `ZF` for `j - 1 = 0`. -/
def stepHJP (s i : Nat) : Prog isa :=
  .seq (.block (K.prepNextZ s i)) <|
  .seq (K.xcall "maddp" (fprogBI K.M (maddZ K.SZ K.A K.EZ K.D) K.selChunkZ 0)) <|
  .block (K.finNextZ s i)

/-- The full combs of round `i`, from the last (`rbx = J / s - 1`): its entry selected,
then the pipelined steps down to comb `1`, then comb `0`'s addition. -/
def fullsHJP (s i : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s - 1)))] ++ K.hdigit s i)) <|
  .seq K.selH <|
  .seq (.block (K.hnegY s i)) <|
  .seq (.loop (K.stepHJP s i) .ne) <|
  .seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))) <|
  .block K.copyZ

/-- `roundsHJT`, its full combs pipelined (`fullsHJP`). -/
def roundsHJTP (Kt : TCombCfg) (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJ <| .seq (K.stepTop Kt s i) <| .seq (K.fullsHJP s i) (roundsHJTP Kt s i)

/-- `combHJT`, its full combs pipelined (`fullsHJP`). -/
def combHJTP (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s (s - 1))) <|
  .seq Kt.selH <|
  .seq (.block (Kt.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z)) <|
  .seq (K.fullsHJP s (s - 1)) <|
  .seq (K.roundsHJTP Kt s (s - 1)) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)

/-- Whether the pipelined comb applies: asked for (`pipe`), with AVX2 and at least two
words (`selPassY`'s 32-byte pieces), at least two full combs a round, and an addition of
scalar code only. -/
def pipeOkZ (s : Nat) : Bool :=
  K.pipe && K.avx2 && decide (2 ≤ K.M.n) && decide (2 ≤ K.J / s) &&
    (maddZ K.SZ K.A K.EZ K.D).all fun op => scalCode (opProg K.M op)

/-- The signed comb with a top comb: pipelined where it applies (`pipeOkZ`). -/
def combHJTV (Kt : TCombCfg) (s : Nat) : Prog isa :=
  if K.pipeOkZ s then K.combHJTP Kt s else K.combHJT Kt s

end VG.Impl.Weierstrass.X86_64.TCombCfg
