module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Wots
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Tree

/-!
# SLH-DSA (SHAKE) on PPC64LE: an XMSS tree

`xmssTree(scratch = r3, idx = r4, sig = r5)`, as on AArch64
(`Impl/SlhDsa/AArch64/Xmss.lean`): it computes the XMSS tree of height `h′`
whose layer and tree addresses, and `PK.seed`, the caller has put in the
lanes `A` and `B`: its root (`xmss_node(SK.seed, 0, h′, PK.seed, ADRS)`,
Algorithm 9) to the `n` bytes at `oMsg`, and the XMSS signature
(`xmss_sign`, Algorithm 10) by the key pair `idx` of the `n` bytes that were
there, its WOTS⁺ signature and its authentication path, to the
`(len + h′)·n` bytes at `sig`. For `idx ≥ 2^h′` (key generation) the
signature's bytes are unspecified.

It computes the `len` base-16 digits of `msg` and of its checksum
(`wotsDigits`, lines 1–7 of Algorithm 7) at `oDigits`; the `2^h′` leaves,
four at a time (`wotsLeaves4`), to the nodes at `oN`, which also writes the
WOTS⁺ signature; then the heights of the tree and its authentication path
(`levels`, with the type `TREE` and the key pair address 0), the root the
first node.

Registers: `r19` = `scratch`, `r20` = `idx`, `r21` = `sig`, `r22` = the key
pair of the next group of leaves; saved in frame 1 with the return address.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Xmss

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)

variable (L : Layout) (hp : Nat) (t4name wotsName levelsName : String) (t4 : Prog isa)

/-- The registers saved in frame 1. -/
def saved : List Reg := [.r19, .r20, .r21, .r22]

def pro : List Instr := saveRegs 1 .r3 saved ++ [mov .r19 .r3, mov .r20 .r4, mov .r21 .r5]

/-- The digits of byte `b` (`r8`) of `msg`, its high and its low half, to
digits `2b` and `2b + 1`, through `r7`; their sum added to `r12` (`r11` =
15); then `b + 1`, with `r10 = 0` after the last byte. -/
def digitStep : List Instr :=
  [.add .r7 .r19 .r8, .lbz .r9 .r7 Layout.oMsg, .add .r7 .r7 .r8, .lsr .d .r10 .r9 4,
    .logic .and .r9 .r9 .r11, .stb .r10 .r7 Layout.oDigits, .stb .r9 .r7 (Layout.oDigits + 1),
    .add .r12 .r12 .r10, .add .r12 .r12 .r9, .addi .r8 .r8 1, .subi .r10 .r8 L.n]

/-- The three digits of the checksum `csum = Σ (15 - digit)`:
`toByte(csum ≪ 4, 2)` in base 16, its first three digits, `csum ≫ 8`,
`(csum ≫ 4) ∧ 15` and `csum ∧ 15`. -/
def digitsTail : List Instr :=
  [.li .r8 (15 * 2 * L.n), .sub .r8 .r8 .r12,
    .lsr .d .r10 .r8 8, .logic .and .r10 .r10 .r11, .stb .r10 .r19 (Layout.oDigits + 2 * L.n),
    .lsr .d .r10 .r8 4, .logic .and .r10 .r10 .r11, .stb .r10 .r19 (Layout.oDigits + 2 * L.n + 1),
    .logic .and .r10 .r8 .r11, .stb .r10 .r19 (Layout.oDigits + 2 * L.n + 2)]

/-- The digits: those of `msg`, a byte at a time (`digitStep`), then the
checksum's (`digitsTail`). -/
def digits : Prog isa :=
  .seq (.block [.li .r12 0, .li .r11 15, .li .r8 0])
    (.seq (.loop (.block (digitStep L)) (.nonzero .d .r10)) (.block (digitsTail L)))

/-- A group of four leaves: `wotsLeaves4` on the key pairs from `r22`; then
the next, with `r9 = 0` after the last. -/
def leafBody : Prog isa :=
  .seq (.block [mov .r3 .r19, mov .r4 .r22, mov .r5 .r20, mov .r6 .r21])
    (.seq (.call wotsName (Wots.wotsLeaves4 L t4name t4))
      (.block [.addi .r22 .r22 4, .subi .r9 .r22 (2 ^ hp)]))

/-- The heights: `levels` from the `2^h′` leaves, the authentication path at
`sig + len·n`, zeroed first. -/
def heights : Prog isa :=
  .seq (.seq (.block [.addi .r10 .r21 (L.len * L.n)]) (.seq (zeroLoop .r10 (hp * L.n / 8)) (.block (
      Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) ++
      [mov .r3 .r19] ++ lea .r4 .r19 Layout.oN ++ movV .r5 (2 ^ hp) ++
      [.li .r6 0, mov .r7 .r10, mov .r8 .r20]))))
    (.call levelsName (Tree.levels L t4name t4))

/-- `xmssTree` for trees of height `h′`. -/
def xmssTree : Prog isa :=
  .seq (.seq (.block pro) (.seq (digits L) (.block [.li .r22 0])))
    (.seq (.loop (leafBody L hp t4name wotsName t4) (.nonzero .d .r9))
      (.seq (heights L hp t4name levelsName t4)
        (.block (copyWords .r19 Layout.oMsg .r19 Layout.oN (L.n / 8) ++ restoreRegs 1 saved))))

end VG.Impl.SlhDsa.PPC64LE.Xmss
