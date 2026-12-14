module

public import VerifiedGarbage.Impl.Rc2.RISCV64.Lookup
public import VerifiedGarbage.Impl.Rc2.Table
public import VerifiedGarbage.Impl.Words.RISCV64.Word64

/-! # RC2 key expansion on RISC-V

`vg_rc2_expand_key(key = a0, key_len = a1, effective_bits = a2,
schedule = a3, scratch = a4)`, the algorithm of the PPC64LE implementation
(`Impl/Rc2/PPC64LE/ExpandKey.lean`). The expanded key's bytes `L` are built
in place in the schedule, a byte at a time. PITABLE is first written from
immediates into the first 256 bytes of the working space, which the
contracts align to 8 bytes (`Impl.Rc2.piQuads`), and each lookup scans it
whole (`piScan`, `Lookup.lean`).

The three phases that look bytes up, the fill, the reduction and the
descending loop, are calls of one function, `vg_rc2_pi_loop` (`piLoop`),
which holds the one copy of the scan in a loop: the fill and the descending
loop are one call each, so key expansion makes at most three calls. Its
arguments are a pointer `q` (`a5`) to the byte the previous step wrote, a
step `s` (`a1`), an offset `d` (`a6`) and the last byte's address `e`
(`a3`): each step moves `q` by `s` and writes there
`PITABLE[prev op L[q + d]]`, where `prev` is the byte at the previous `q`
(the previous step's result, kept in `t1`) and `op` is `XOR` if `d < s`
(unsigned), else the sum modulo 256. The fill passes `s = 1` and `d = -T`,
the descending loop `s = -1` and `d = T8`, and the reduction, after it has
masked `L[128 - T8]` with `TM` in place, `s = 0` and the `d` of PITABLE's
zero byte (at offset 209), so that it adds 0. Only public values (the
lengths and the addresses) control the loops and the branches.

A call leaves unknown values in `ra` and `t0`–`t6`, so nothing the caller
needs after a call is held in them: the return address is kept in `a0`,
which only the copy of the key reads, from the end of that copy, and `a3`,
which holds the schedule's address but during a call, is restored after
each. Only temporaries and argument registers are used, and no stack.
-/

@[expose] public section

namespace VG.Impl.Rc2.RISCV64

open VG.RISCV64
open VG.Impl.Words.RISCV64 (li64)

/-- PITABLE's 32 doublewords into the working space, through `t0` and `t1`. -/
def piInit : List Instr :=
  (List.range 32).flatMap fun k => li64 .t0 .t1 (Impl.Rc2.piQuad k) ++ [.store .d .t0 .a4 (8 * k)]

/-- `t1 := PITABLE[q]`, the byte at offset `q` (in `t0`) of the table in
the working space. -/
def piScan : Prog isa := scan .a4 32 7 8

/-- The next `q` (`q + s`), and `L[q + d]` into `t2`. -/
def piStep : List Instr := [.add .a5 .a5 .a1, .add .t2 .a5 .a6, .load .b .t2 .t2 0]

/-- `t0 := prev op L[q + d]`: `XOR` if `d < s` (unsigned), else the sum
modulo 256, chosen by a branch on the public `d` and `s`. -/
def piOp : Prog isa :=
  .ite (.ltu .a6 .a1) (.block [.logic .xor .t0 .t1 .t2]) (.block [.add .t0 .t1 .t2, .logicImm .and .t0 .t0 255])

/-- One step: `L[q + s] := PITABLE[prev op L[q + s + d]]`, the result kept
in `t1` as the next step's `prev`. -/
def piBody : Prog isa := .seq (.block piStep) (.seq piOp (.seq piScan (.block [.store .b .t1 .a5 0])))

/-- `vg_rc2_pi_loop`: `prev := L[q]`, then steps until `q = e`. It writes
only `a5`, `a7` and `t0`–`t3`, and keeps `ra`, so it needs no stack. -/
def piLoop : Prog isa := .seq (.block [.load .b .t1 .a5 0]) (.loop piBody (.ne .a5 .a3))

/-- The call of the loop, by the fill, the reduction and the descending
loop, so that key expansion holds one copy of the scan. -/
def piCall : Prog isa := .call "vg_rc2_pi_loop" piLoop

/-- `L[i] := key[i]`, the next `i`; `a7` is zero at the key's length. -/
def copyKey : List Instr :=
  [.add .a6 .a0 .a5, .load .b .t2 .a6 0, .add .a6 .a3 .a5, .store .b .t2 .a6 0, .addi .a5 .a5 1,
   .sub .a7 .a5 .a1]

/-- The fill's arguments, for `L[i] := PITABLE[L[i - 1] + L[i - T]]`,
`i = T, …, 127` (`T` in `a1` and `a5`): `q = S + T - 1`, `d = -T`, `s = 1`
and `e = S + 127`. -/
def fillArgs : List Instr :=
  [.add .a5 .a3 .a5, .sub .a6 .a3 .a5, .addi .a5 .a5 (-1), .li .a1 1, .addi .a3 .a3 127]

/-- `S` back into `a3`. -/
def fillTail : List Instr := [.addi .a3 .a3 (-127)]

def fillCall : Prog isa := .seq (.block fillArgs) (.seq piCall (.block fillTail))

/-- `TM` into `t2`: 255, or `2 ^ c - 1` for `c = effective_bits mod 8`
when it is not 0, chosen by branches on the public `c` (in `a6`). -/
def maskCode : Prog isa :=
  .seq (.block [.shift .sll .d .a6 .a2 61, .shift .srl .d .a6 .a6 61, .li .t2 255])
    ((List.range 7).foldr (fun c rest =>
      .seq (.block [.addi .t0 .a6 (-((c + 1 : Nat) : Int))])
        (.seq (.ite (.zero .t0) (.block [.li .t2 ((2 ^ (c + 1) - 1 : Nat) : Int)]) (.block [])) rest))
      (.block []))

/-- `T8` into `a2` (`effective_bits` is no longer needed once the mask is
chosen), and `p := S + 128 - T8`, the reduced byte's address, into `a5`. -/
def reduceSetup : List Instr :=
  [.addi .a2 .a2 7, .shift .srl .d .a2 .a2 3, .addi .a5 .a3 128, .sub .a5 .a5 .a2]

/-- `L[p] := L[p] AND TM`. -/
def reduceMask : List Instr := [.load .b .t0 .a5 0, .logic .and .t0 .t0 .t2, .store .b .t0 .a5 0]

/-- The reduction's arguments: one step that writes `L[p]` from itself and
PITABLE's zero byte, `q = e = p`, `s = 0` and `d = W + 209 - p`. -/
def reduceArgs : List Instr := [.addi .a3 .a5 0, .li .a1 0, .addi .a6 .a4 209, .sub .a6 .a6 .a5]

/-- `S = p + T8 - 128` back into `a3`. -/
def reduceTail : List Instr := [.add .a3 .a5 .a2, .addi .a3 .a3 (-128)]

/-- The descending loop's arguments, for `L[i] := PITABLE[L[i + 1] XOR
L[i + T8]]`, `i = 127 - T8, …, 0`: `q = p` (left by the reduction), `d = T8`,
`s = -1` and `e = S`. -/
def descendArgs : List Instr := [.addi .a6 .a2 0, .li .a1 (-1)]

def expandCopyFill : Prog isa :=
  .seq (.loop (.block copyKey) (.nonzero .a7))
    (.seq (.block [.addi .a0 .ra 0, .li .a7 128, .sub .a7 .a5 .a7])
      (.ite (.zero .a7) (.block []) fillCall))

def expandReduce : Prog isa :=
  .seq maskCode (.seq (.block reduceSetup) (.seq (.block reduceMask) (.seq (.block reduceArgs)
    (.seq piCall (.seq (.block reduceTail)
      (.ite (.eq .a5 .a3) (.block []) (.seq (.block descendArgs) piCall)))))))

/-- The return address, kept in `a0` across the calls, back into `ra`. -/
def expandKey : Prog isa :=
  .seq (.block (piInit ++ [.li .a5 0])) (.seq expandCopyFill (.seq expandReduce (.block [.addi .ra .a0 0])))

end VG.Impl.Rc2.RISCV64
