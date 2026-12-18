module

public import VerifiedGarbage.Impl.SlhDsa.X86.Wots
public import VerifiedGarbage.Impl.SlhDsa.X86.Tree

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): an XMSS tree

`xmssTree(sig, idx)`, cdecl, with `scratch` in `ebx`, computes the XMSS tree
of height `h′` whose layer and tree addresses, and `PK.seed`, the caller has
put in the lanes `A` and `B`: its root (`xmss_node(SK.seed, 0, h′, PK.seed,
ADRS)`, Algorithm 9) to the `n` bytes at `oMsg`, and the XMSS signature
(`xmss_sign`, Algorithm 10) by the key pair `idx` of the `n` bytes that were
there, its WOTS⁺ signature and its authentication path, to the
`(len + h′)·n` bytes at `sig`, as x86-64's (`Impl/SlhDsa/X86_64/Xmss.lean`).
For `idx = 2^30` (key generation) the signature's bytes are unspecified.

It computes the `len` base-16 digits of `msg` and of its checksum
(`wotsDigits`, lines 1–7 of Algorithm 7) at `oDigits`; the `2^h′` leaves,
four at a time (`wotsLeaves4`), to the nodes at `oN`, which also writes the
WOTS⁺ signature; then the heights of the tree and its authentication path
(`levels`, with the type `TREE` and the key pair address 0), the root the
first node.

Registers: `ebx` = `scratch`, `esi` = the key pair of the next group of
leaves; `sig` and `idx` are read from the stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Xmss

open VG.X86

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

variable (L : Layout) (hp : Nat) (t4name wotsName levelsName : String) (t4 : Prog isa)

/-- The arguments, in the leaf's body. -/
def aSig : MemOp := argAt 0
def aIdx : MemOp := argAt 1

/-- The digits of byte `b` of `msg`, its high and its low half, to digits
`2b` and `2b + 1`; their sum added to `edx`. -/
def digitByte (b : Nat) : List Instr :=
  [.movzx8 .eax (at_ .ebx (Layout.oMsg + b)), .mov .ecx (.reg .eax), .shift .shr .eax 4,
    .store8 (at_ .ebx (Layout.oDigits + 2 * b)) .al, .alu .and .ecx (.imm 15),
    .store8 (at_ .ebx (Layout.oDigits + 2 * b + 1)) .cl, .alu .add .edx (.reg .eax), .alu .add .edx (.reg .ecx)]

/-- The digits: those of `msg`, then the three of the checksum
`csum = Σ (15 - digit)`: `csum ≫ 8`, `(csum ≫ 4) ∧ 15` and `csum ∧ 15`. -/
def digits : List Instr :=
  .mov .edx (.imm 0) :: (List.range L.n).flatMap digitByte +++
  [.mov .ecx (.imm (BitVec.ofNat 32 (15 * 2 * L.n))), .alu .sub .ecx (.reg .edx),
    .mov .eax (.reg .ecx), .shift .shr .eax 8, .alu .and .eax (.imm 15),
      .store8 (at_ .ebx (Layout.oDigits + 2 * L.n)) .al,
    .mov .eax (.reg .ecx), .shift .shr .eax 4, .alu .and .eax (.imm 15),
      .store8 (at_ .ebx (Layout.oDigits + 2 * L.n + 1)) .al,
    .mov .eax (.reg .ecx), .alu .and .eax (.imm 15), .store8 (at_ .ebx (Layout.oDigits + 2 * L.n + 2)) .al,
    .mov .esi (.imm 0)]

/-- A group of four leaves: `wotsLeaves4(kp, sig, idx)` on the key pairs
from `esi`; then the next, setting ZF after the last. -/
def leafBody : Prog isa :=
  .seq (.block [.mov .eax (.reg .esi), .mov .ecx (.mem aSig), .mov .edx (.mem aIdx)])
    (.seq (callWith [.edx, .ecx, .eax] wotsName (Wots.wotsLeaves4 L t4name t4))
      (.block [.alu .add .esi (.imm 4), .alu .cmp .esi (.imm (BitVec.ofNat 32 (2 ^ hp)))]))

/-- The heights: `levels` from the `2^h′` leaves, the authentication path at
`sig + len·n`, zeroed first. -/
def heights : Prog isa :=
  .seq (.block ([.mov .esi (.mem aSig), .alu .add .esi (.imm (BitVec.ofNat 32 (L.len * L.n))), .mov .eax (.imm 0)] +++
      (List.range (hp * L.n / 4)).map (fun w => .store (at_ .esi (4 * w)) .eax) +++
      Tree.setParams (.mem aIdx) (.imm 0) (.imm 0) (.imm 2) (.imm 0) +++
      scr .eax Layout.oN +++ [.mov .ecx (.imm (BitVec.ofNat 32 (2 ^ hp))), .mov .edx (.imm 0)]))
    (callWith [.esi, .edx, .ecx, .eax] levelsName (Tree.levels L t4name t4))

/-- `xmssTree` for trees of height `h′`. -/
def xmssTree : Prog isa :=
  leaf (.seq (.block (digits L))
    (.seq (.loop (leafBody L hp t4name wotsName t4) .ne)
      (.seq (heights L hp t4name levelsName t4) (.block (copyWords .ebx Layout.oMsg .ebx Layout.oN (L.n / 4))))))

end VG.Impl.SlhDsa.X86.Xmss
