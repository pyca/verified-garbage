module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Wots
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Tree

/-!
# SLH-DSA on RISC-V: an XMSS tree

`xmssTree(scratch = a0, idx = a1, sig = a2)`, as on AArch64
(`Impl/SlhDsa/AArch64/Xmss.lean`): it computes the XMSS tree of height `h′`
whose layer and tree addresses, and `PK.seed`, the caller has put in the
lanes `A` and `B`: its root (`xmss_node(SK.seed, 0, h′, PK.seed, ADRS)`,
Algorithm 9) to the `n` bytes at `oMsg`, and the XMSS signature
(`xmss_sign`, Algorithm 10) by the key pair `idx` of the `n` bytes that were
there, its WOTS⁺ signature and its authentication path, to the
`(len + h′)·n` bytes at `sig` (at any address). For `idx ≥ 2^h′` (key
generation) the signature's bytes are unspecified.

It computes the `len` base-16 digits of `msg` and of its checksum
(`wotsDigits`, lines 1–7 of Algorithm 7) at `oDigits`; the `2^h′` leaves,
four at a time (`wotsLeaves4`), to the nodes at `oN`, which also writes the
WOTS⁺ signature; then the heights of the tree and its authentication path
(`levels`, with the type `TREE` and the key pair address 0), the root the
first node.

Registers: `s2` = `scratch`, `s3` = `idx`, `s4` = `sig`, `s5` = the key
pair of the next group of leaves; saved in frame 1 with `ra`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Xmss

open VG.RISCV64
open VG.Impl.SlhDsa.RISCV64.Thash4 (mov)

variable (L : Layout) (hp : Nat) (t4name wotsName levelsName : String) (t4 : Prog isa)

/-- The registers saved in frame 1. -/
def saved : List Reg := [.s2, .s3, .s4, .s5, .ra]

def pro : List Instr := saveRegs 1 .a0 saved ++ [mov .s2 .a0, mov .s3 .a1, mov .s4 .a2]

/-- The digits of the next byte of `msg` (at `t1`), its high and its low
half, to the next two digits (at `t6`); their sum added to `t4` (`t3` = 15);
then the next byte and digits. -/
def digitByte : List Instr :=
  [.load .b .t0 .t1 Layout.oMsg, .shift .srl .d .t2 .t0 4, .logic .and .t0 .t0 .t3,
    .store .b .t2 .t6 Layout.oDigits, .store .b .t0 .t6 (Layout.oDigits + 1),
    .add .t4 .t4 .t2, .add .t4 .t4 .t0, .addi .t1 .t1 1, .addi .t6 .t6 2]

/-- The digits: those of `msg`, a byte at a time in a loop (`t1` and `t6`
from `scratch`, until `t1 = scratch + n` in `t5`), then the three of the
checksum `csum = Σ (15 - digit)`: `toByte(csum ≪ 4, 2)` in base 16, its
first three digits, `csum ≫ 8`, `(csum ≫ 4) ∧ 15` and `csum ∧ 15`. -/
def digits : Prog isa :=
  .seq (.block [.li .t4 0, .li .t3 15, mov .t1 .s2, mov .t6 .s2, .addi .t5 .s2 L.n])
    (.seq (.loop (.block digitByte) (.ne .t1 .t5))
      (.block [.li .t5 (15 * 2 * L.n), .sub .t5 .t5 .t4,
        .shift .srl .d .t2 .t5 8, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * L.n),
        .shift .srl .d .t2 .t5 4, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * L.n + 1),
        .logic .and .t2 .t5 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * L.n + 2)]))

/-- A group of four leaves: `wotsLeaves4` on the key pairs from `s5`; then
the next, with `t0 = 0` after the last. -/
def leafBody : Prog isa :=
  .seq (.block [mov .a0 .s2, mov .a1 .s5, mov .a2 .s3, mov .a3 .s4])
    (.seq (.call wotsName (Wots.wotsLeaves4 L t4name t4))
      (.block [.addi .s5 .s5 4, .addi .t0 .s5 (-((2 ^ hp : Nat) : Int))]))

/-- Before the heights: the authentication path at `sig + len·n` (`t2`)
zeroed (a byte at a time in a loop, through `a5` and `t0`), then `levels`'s
parameters and arguments. -/
def heightsPre : Prog isa :=
  .seq (.block (lea .t2 .s4 (L.len * L.n)))
    (.seq (zeroBytesL .t2 .a5 .t0 (hp * L.n))
      (.block (Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) ++
        [mov .a0 .s2] ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ hp) ++
        [.li .a3 0, mov .a4 .t2, mov .a5 .s3])))

/-- The heights: `levels` from the `2^h′` leaves, the authentication path at
`sig + len·n`, zeroed first. -/
def heights : Prog isa :=
  .seq (heightsPre L hp) (.call levelsName (Tree.levels L t4name t4))

/-- `xmssTree` for trees of height `h′`. -/
def xmssTree : Prog isa :=
  .seq (.seq (.block pro) (.seq (digits L) (.block [.li .s5 0])))
    (.seq (.loop (leafBody L hp t4name wotsName t4) (.nonzero .t0))
      (.seq (heights L hp t4name levelsName t4)
        (.block (lea .t2 .s2 Layout.oN ++ copyWords .s2 Layout.oMsg .t2 0 (L.n / 8) ++ restoreRegs 1 saved))))

end VG.Impl.SlhDsa.RISCV64.Xmss
