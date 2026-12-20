module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Wots
public import VerifiedGarbage.Impl.SlhDsa.Arm.Tree
public import VerifiedGarbage.Impl.Words.Arm

/-!
# SLH-DSA on ARMv7: an XMSS tree

`xmssTree(scratch = r0, idx = r1, sig = r2)`, as on AArch64
(`Impl/SlhDsa/AArch64/Xmss.lean`): it computes the XMSS tree of height `h′`
whose layer and tree addresses, and `PK.seed`, the caller has put in the
lanes `A` and `B`: its root (`xmss_node(SK.seed, 0, h′, PK.seed, ADRS)`,
Algorithm 9) to the `n` bytes at `oMsg`, and the XMSS signature
(`xmss_sign`, Algorithm 10) by the key pair `idx` of the `n` bytes that were
there, its WOTS⁺ signature and its authentication path, to the
`(len + h′)·n` bytes at `sig`. For `idx ≥ 2^h′` (key generation, which
passes `2³¹ - 1`) the signature's bytes are unspecified; `idx < 2³¹`.

It computes the `len` base-16 digits of `msg` and of its checksum
(`wotsDigits`, lines 1–7 of Algorithm 7) at `oDigits`, a byte of `msg` a
step (`r3` at the byte, `r12` at its digits); the `2^h′` leaves,
four at a time (`wotsLeaves4`), to the nodes at `oN`, which also writes the
WOTS⁺ signature; then the heights of the tree and its authentication path
(`levels`, with the type `TREE` and the key pair address 0), the root the
first node.

Registers: `r4` = `scratch`, `r5` = `idx`, `r6` = `sig`, `r7` = the key
pair of the next group of leaves; saved in frame 1 with `lr`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Xmss

open VG.Arm

variable (L : Layout) (hp : Nat) (t4name wotsName levelsName : String) (t4 : Prog isa)

/-- The registers saved in frame 1. -/
def saved : List Reg := [.r4, .r5, .r6, .r7, .lr]

def pro : List Instr := saveRegs 1 .r0 saved ++ [mov .r4 .r0, mov .r5 .r1, mov .r6 .r2]

/-- The sum `r2` zeroed, `r3` at `msg` and `r12` at the digits. -/
def digitsPre : List Instr := [.mov .r2 (.imm 0)] ++ lea .r3 .r4 Layout.oMsg ++ lea .r12 .r4 Layout.oDigits

/-- The digits of the byte of `msg` at `r3`, its high and its low half, to
the two digits at `r12`; their sum added to `r2`; then `r3` and `r12` to the
next byte and its digits, with Z set once `r3` is past `msg`'s `n` bytes:
`r3 - r12` is `oMsg - oDigits - b` after `b` bytes. -/
def digitStep : List Instr :=
  [.ldrb .r0 .r3 0, .mov .r1 (.shifted .r0 .lsr 4), .dp .and .r0 .r0 (.imm 15),
    .strb .r1 .r12 0, .strb .r0 .r12 1, .dp .add .r2 .r2 (.reg .r1), .dp .add .r2 .r2 (.reg .r0),
    .dp .add .r3 .r3 (.imm 1), .dp .add .r12 .r12 (.imm 2), .dp .sub .r1 .r3 (.reg .r12),
    .cmp .r1 (.imm (BitVec.ofNat 32 (Layout.oMsg - Layout.oDigits - L.n)))]

/-- The three digits of the checksum `csum = Σ (15 - digit)`:
`toByte(csum ≪ 4, 2)` in base 16, its first three digits, `csum ≫ 8`,
`(csum ≫ 4) ∧ 15` and `csum ∧ 15`. -/
def digitsTail : List Instr :=
  movI .r3 (15 * 2 * L.n) ++ [.dp .sub .r3 .r3 (.reg .r2),
    .mov .r1 (.shifted .r3 .lsr 8), .dp .and .r1 .r1 (.imm 15), .strb .r1 .r4 (Layout.oDigits + 2 * L.n),
    .mov .r1 (.shifted .r3 .lsr 4), .dp .and .r1 .r1 (.imm 15), .strb .r1 .r4 (Layout.oDigits + 2 * L.n + 1),
    .dp .and .r1 .r3 (.imm 15), .strb .r1 .r4 (Layout.oDigits + 2 * L.n + 2)]

/-- The digits: those of `msg`, a byte a step, then the checksum's. -/
def digits : Prog isa :=
  .seq (.block digitsPre) (.seq (.loop (.block (digitStep L)) .ne) (.block (digitsTail L)))

/-- A group of four leaves: `wotsLeaves4` on the key pairs from `r7`; then
the next, with Z set after the last. -/
def leafBody : Prog isa :=
  .seq (.block [mov .r0 .r4, mov .r1 .r7, mov .r2 .r5, mov .r3 .r6])
    (.seq (.call wotsName (Wots.wotsLeaves4 L t4name t4))
      (.block ([.dp .add .r7 .r7 (.imm 4)] ++ subsI .r0 .r7 (2 ^ hp) .r1)))

/-- The heights: `levels` from the `2^h′` leaves, the authentication path at
`sig + len·n` (in `r3`), zeroed first, a node a step (`r0`, `r1`, `r12`). -/
def heights : Prog isa :=
  .seq (.seq (.block ([mov .r3 .r6] ++ addI .r3 (L.len * L.n) .r12 ++ [mov .r0 .r3]))
      (.seq (Impl.Words.Arm.zeroLoop .r12 .r0 .r1 (L.n / 4) hp)
        (.block (Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) (.reg .r5) ++
          [mov .r0 .r4] ++ movI .r1 (2 ^ hp) ++ [.mov .r2 (.imm 0)]))))
    (.call levelsName (Tree.levels L t4name t4))

/-- `xmssTree` for trees of height `h′`. -/
def xmssTree : Prog isa :=
  .seq (.seq (.block pro) (.seq (digits L) (.block [.mov .r7 (.imm 0)])))
    (.seq (.loop (leafBody L hp t4name wotsName t4) .ne)
      (.seq (heights L hp t4name levelsName t4)
        (.block (lea .r0 .r4 Layout.oN ++ copyWords .r4 Layout.oMsg .r0 0 (L.n / 4) ++ restoreRegs 1 saved))))

end VG.Impl.SlhDsa.Arm.Xmss
