module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # `vg_<curve>_mul` by windows of calls of the verification's complete addition

For the curves whose field has a shared product: `[k]P` by unsigned 4-bit
windows, every addition and doubling a call of the verification's complete
addition `GeneralSum.sum` (`R = R + T`), and the table `[0 … 15]P` (entry `0`
the point at infinity) and its moves by five functions shared by every curve
(`vg_ecw_*`), which take the curve's number of words `n` in `x3`:

* `vg_ecw_init`: entries `0 = O` and `1 = P`, and `T = R = P`;
* `vg_ecw_store`: entry `16 - x19` = `R`;
* `vg_ecw_dbl`: `T = R`;
* `vg_ecw_set_o`: `R = O`;
* `vg_ecw_select`: `T` = entry `d_j` for the nibble `j = x2` of `k`, by a loop
  over the entries, in constant time.

A point is copied by `(3 n + 1) / 2` pieces of 16 bytes (`3 n` words and, for
odd `n`, the word after the point, which is scratch). The table is at
`align16 (bitsAt n 0)`, past the slots, an entry every `16 ((3 n + 1) / 2)`
bytes; the registers the function keeps are past the table. -/

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64.GeneralMul
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-! ## The shared functions: `x3 = n`, leaves, `x19` read only. -/

/-- `d = x0 + 64 + 8 n i` (slot `i`), through `x9`. -/
def slotA (d : Reg) (i : Nat) : List Instr :=
  [.movz .x .x9 (BitVec.ofNat 16 (8 * i)) 0, .mul .x .x9 .x3 .x9, .add .x d .x0 .x9, .addImm .x d d 64]

/-- `x10 = (3 n + 1) / 2`, the pieces of a point, and `x12 = 16 x10`, the table's stride. -/
def nqS : List Instr :=
  [.movz .x .x10 3 0, .mul .x .x10 .x3 .x10, .addImm .x .x10 .x10 1, .lsr .x .x10 .x10 1, .lsl .x .x12 .x10 4]

/-- `x13 = x0 + align16 (64 + 360 n)`: the table, past the slots. -/
def tbA : List Instr :=
  [.movz .x .x13 360 0, .mul .x .x13 .x3 .x13, .addImm .x .x13 .x13 79, .lsr .x .x13 .x13 4,
   .lsl .x .x13 .x13 4, .add .x .x13 .x0 .x13]

/-- `[x1 …] = [x2 …]`, `x4 ≥ 1` pieces. -/
def qcopy : Prog isa :=
  .loop (.block [.ldrq .v0 .x2 0, .strq .v0 .x1 0, .addImm .x .x1 .x1 16, .addImm .x .x2 .x2 16,
    .subImm .x .x4 .x4 1]) (.nonzero .x .x4)

/-- `cnt` pieces from `src` to `dst` (registers). -/
def cp (dst src cnt : Reg) : Prog isa :=
  .seq (.block [.addImm .x .x1 dst 0, .addImm .x .x2 src 0, .addImm .x .x4 cnt 0]) qcopy

/-- Entry 0 = O = `(0 : 1 : 0)`, entry 1 = P = `(RX : RY : 1)`, `T = R = P`. -/
def initB : Prog isa :=
  .seq (.block (nqS ++ tbA ++ [.addImm .x .x11 .x3 1, .lsr .x .x11 .x11 1, .lsl .x .x14 .x3 3] ++
    slotA .x5 ZERO ++ slotA .x6 ONEP ++ slotA .x7 RX ++ slotA .x8 RY ++
    [.add .x .x15 .x13 .x14, .add .x .x16 .x15 .x14])) <|
  .seq (cp .x13 .x5 .x11) <| .seq (cp .x15 .x6 .x11) <| .seq (cp .x16 .x5 .x11) <|
  .seq (.block [.add .x .x13 .x13 .x12, .add .x .x15 .x15 .x12, .add .x .x16 .x16 .x12]) <|
  .seq (cp .x13 .x7 .x11) <| .seq (cp .x15 .x8 .x11) <| .seq (cp .x16 .x6 .x11) <|
  .seq (.block (slotA .x5 TX ++ slotA .x6 RX)) <|
  .seq (cp .x5 .x13 .x10) (cp .x6 .x13 .x10)

/-- Entry `16 - x19` = R. -/
def storeB : Prog isa :=
  .seq (.block (nqS ++ tbA ++ slotA .x6 RX ++
    [.movz .x .x5 16 0, .sub .x .x5 .x5 .x19, .mul .x .x5 .x5 .x12, .add .x .x13 .x13 .x5])) (cp .x13 .x6 .x10)

/-- T = R. -/
def dblB : Prog isa := .seq (.block (nqS ++ slotA .x5 TX ++ slotA .x6 RX)) (cp .x5 .x6 .x10)

/-- R = O (entry 0). -/
def setOB : Prog isa := .seq (.block (nqS ++ tbA ++ slotA .x6 RX)) (cp .x6 .x13 .x10)

/-- The nibble `x2` of `k` (`K`'s slot) broadcast to `v19`, one to `v28`, `x14` at `T`. -/
def selHead : List Instr :=
  slotA .x5 K ++
    [.lsr .x .x6 .x2 1, .add .x .x5 .x5 .x6, .ldrb .x7 .x5 0,
     .movz .x .x9 15 0, .logic .and .x .x6 .x7 .x9, .lsr .x .x7 .x7 4,
     .lsl .x .x8 .x2 63, .lsr .x .x8 .x8 63, .movz .x .x9 0 0, .sub .x .x8 .x9 .x8,
     .logic .eor .x .x7 .x7 .x6, .logic .and .x .x7 .x7 .x8, .logic .eor .x .x6 .x6 .x7,
     .vop (.dup .d2 .v19 .x6), .movz .x .x9 1 0, .vop (.dup .d2 .v28 .x9)] ++
    nqS ++ tbA ++ slotA .x14 TX

/-- The piece at `x13` of the entry whose index is in `v19`, by a loop over the 16 entries. -/
def selPiece : Prog isa :=
  .seq (.block [.vop (.movi0 .v16), .vop (.movi0 .v0), .addImm .x .x8 .x13 0, .movz .x .x17 16 0])
    (.seq (.loop (.block [.vop (.cmeq .d2 .v17 .v16 .v19), .ldrq .v1 .x8 0, .vop (.bsel .bit .v0 .v1 .v17),
        .add .x .x8 .x8 .x12, .vop (.add .d2 .v16 .v16 .v28), .subImm .x .x17 .x17 1]) (.nonzero .x .x17))
      (.block [.strq .v0 .x14 0, .addImm .x .x14 .x14 16, .addImm .x .x13 .x13 16, .subImm .x .x10 .x10 1]))

/-- T = entry `d_j` for the nibble `j = x2` of `k`, in constant time over the 16 entries. -/
def selectB : Prog isa := .seq (.block selHead) (.loop selPiece (.nonzero .x .x10))

def hInit : Prog isa := .call "vg_ecw_init" initB
def hStore : Prog isa := .call "vg_ecw_store" storeB
def hDbl : Prog isa := .call "vg_ecw_dbl" dblB
def hSetO : Prog isa := .call "vg_ecw_set_o" setOB
def hSelect : Prog isa := .call "vg_ecw_select" selectB

/-! ## The curve's function -/

variable (c : Ecdsa.AArch64.Cfg)

def setN : Instr := .movz .x .x3 (BitVec.ofNat 16 c.n) 0

/-- The table's first byte. -/
def tbl : Nat := (bitsAt c.n 0 + 15) / 16 * 16

/-- Where the function keeps its registers: past the table. -/
def wSave : Nat := tbl c + 256 * ((3 * c.n + 1) / 2)

/-- The table `[0 … 15]P`: entries 0 and 1 (`init`), then `R = R + P` stored
as entry `16 - x19` for `x19 = 14 … 1`. -/
def buildW : Prog isa :=
  .seq (.block [setN c]) <| .seq hInit <|
  .seq (.block [.movz .x .x19 14 0]) <|
  .loop (.seq (GeneralSum.sum c) (.seq (.block [setN c]) (.seq hStore (.block [decCounter])))) (.nonzero .x .x19)

/-- `R = 16 R`: four doublings counted in the high half of `x19`. -/
def quadW : Prog isa :=
  .seq (.block [.movz .x .x2 4 2, .add .x .x19 .x19 .x2]) <|
  .loop (.seq (.block [setN c]) (.seq hDbl (.seq (GeneralSum.sum c)
      (.block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32])))) (.nonzero .x .x2)

/-- Nibble `j = x19 - 1`: `R = 16 R + [d_j]P`. -/
def stepW : Prog isa :=
  .seq (.block [decCounter]) <| .seq (quadW c) <|
  .seq (.block [setN c, .addImm .x .x2 .x19 0]) (.seq hSelect (GeneralSum.sum c))

/-- The function's body: the table, `R = O`, then the `16 n` nibbles of `k`
from the top. -/
def mulBody : Prog isa :=
  .seq (buildW c) <| .seq (.block [setN c]) <| .seq hSetO <|
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 (16 * c.n)) 0]) (.loop (stepW c) (.nonzero .x .x19))

/-- The registers the function keeps: `Cfg.invKept`, and the link, which its
calls change. -/
def kept : List Reg := .x30 :: c.invKept

def mulFn : Prog isa :=
  .seq (.block (stAll (kept c) (wSave c))) (.seq (mulBody c) (.block (ldAll (kept c) (wSave c))))

/-- `R = [k]P` for the `k` in `K`'s slot and the point at `px`, `py` (affine,
Montgomery's form), by a call of the function `name`, with `3 b R mod p` at
`EXPP`'s slot. -/
def mulAt (name : String) (px py : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl RX) (c.sl px) ++ copy c.n (c.sl RY) (c.sl py) ++
    setConst c.n (c.sl EXPP) (c.mont (3 * c.C.b))))
    (Cfg.invCall name (mulFn c))

end VG.Impl.Ecdsa.Verify.AArch64.GeneralMul
