module

public import VerifiedGarbage.Impl.SlhDsa.X86.Layout

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): four WOTS⁺ public keys at once

`wotsLeaves4(kp, sig, idx)`, cdecl, with `scratch` in `ebx`, computes the
WOTS⁺ public keys (`wots_pkGen`, Algorithm 6) of the key pairs `kp` to
`kp + 3` of an XMSS tree, to the nodes `kp` to `kp + 3` at `oN`, one lane of
`thash4` each, as x86-64's (`Impl/SlhDsa/X86_64/Wots.lean`). The caller has
put `PK.seed` and the tree's layer and tree addresses in the lanes `A` and
`B`, and `SK.seed` at `oSkSeed`. For the key pair `idx`, if it is one of
them, it also writes its WOTS⁺ signature (`wots_sign`, Algorithm 7) of the
message whose `len` base-16 digits are the bytes at `oDigits` to the `len·n`
bytes at `sig`, selecting each value with masks, never a branch or an
address that depends on `idx` or the digits. `idx` is below `2^30`, and a
key pair that signs nothing passes `2^30`.

For each chain `i`, each lane's address gets the type `WOTS_PRF` and the
chain address `i`, and its message `SK.seed`: `thash4` computes the private
key values; then the type `WOTS_HASH` and the hash addresses `0` to `14` in
turn, each step one `F`. Before each step `j`, and after the last, each
lane's value is XORed into chain `i` of the signature under the mask of
whether its key pair is `idx` and `j` is the digit (`capture`). The value at
the end of the chain goes to the lane's `B` message at `i·n`; after the last
chain, `T_len` of those are the public keys.

Registers: `ebx` = `scratch`, `esi` = `i`, `edi` = `j`, which `thash4`
keeps; `kp`, `sig` and `idx` are read from the stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Wots

open VG.X86

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- The arguments, in the leaf's body. -/
def aKp : MemOp := argAt 0
def aSig : MemOp := argAt 1
def aIdx : MemOp := argAt 2

/-- `ecx ← kp + k`. -/
def kpK (k : Nat) : List Instr := [.mov .ecx (.mem aKp), .alu .add .ecx (.imm (BitVec.ofNat 32 k))]

/-- The key pair addresses `kp + k` in lanes `A` and `B`, and lane `B`'s
type `WOTS_PK` and zero chain and hash addresses; `i ← 0`. -/
def setup : List Instr :=
  (List.range 4).flatMap (fun k =>
    kpK k +++ setFieldR .ebx (Layout.laneA k + L.adrsOff + 20) .ecx +++
      setFieldR .ebx (Layout.laneB k + L.adrsOff + 20) .ecx +++
      setField .ebx (Layout.laneB k + L.adrsOff + 16) 1 +++ setField .ebx (Layout.laneB k + L.adrsOff + 24) 0 +++
      setField .ebx (Layout.laneB k + L.adrsOff + 28) 0) +++
  [.mov .esi (.imm 0)]

/-- Lane `k`'s address for `PRF`: the type `WOTS_PRF`, chain address `i`,
hash address 0; and its message `SK.seed`. -/
def prfLane (k : Nat) : List Instr :=
  setField .ebx (Layout.laneA k + L.adrsOff + 16) 5 +++ setFieldR .ebx (Layout.laneA k + L.adrsOff + 24) .esi +++
    setField .ebx (Layout.laneA k + L.adrsOff + 28) 0 +++
    copyWords .ebx (Layout.laneA k + L.msgOff) .ebx Layout.oSkSeed (L.n / 4)

def prfLanes : List Instr := (List.range 4).flatMap (prfLane L)

/-- Each lane's address gets the type `WOTS_HASH`; `j ← 0`. -/
def hashType : List Instr :=
  (List.range 4).flatMap (fun k => setField .ebx (Layout.laneA k + L.adrsOff + 16) 0) +++ [.mov .edi (.imm 0)]

/-- `edx ← j ⊕ digits[i]`, through `eax` and `ecx`. -/
def capDigit : List Instr :=
  [.mov .ecx (.reg .ebx), .alu .add .ecx (.reg .esi), .movzx8 .eax (at_ .ecx Layout.oDigits),
    .mov .edx (.reg .edi), .alu .xor .edx (.reg .eax)]

/-- `edx ← sig + i·n`, chain `i` of the signature. -/
def capPtr : List Instr := [.mov .edx (.reg .esi)] +++ mulN L.n .edx +++ [.alu .add .edx (.mem aSig)]

/-- Lane `k`'s value XORed into chain `i` of the signature under the mask,
all ones if `kp + k = idx` and `j` is digit `i`, and zero otherwise: with
`edx = j ⊕ digits[i]` (`capDigit`), `x = ((kp + k) ⊕ idx) ∨ edx` is zero
exactly then, and below `2³¹`, so `-((x - 1) ≫ 31)` is the mask (in `ecx`);
then the chain's address to `edx` (`capPtr`). -/
def captureLane (k : Nat) : List Instr :=
  capDigit +++
  [.mov .eax (.mem aKp), .alu .add .eax (.imm (BitVec.ofNat 32 k)), .alu .xor .eax (.mem aIdx),
    .alu .or .eax (.reg .edx), .alu .sub .eax (.imm 1), .shift .shr .eax 31, .mov .ecx (.imm 0),
    .alu .sub .ecx (.reg .eax)] +++ capPtr L +++
  (List.range (L.n / 4)).flatMap fun w =>
    [.mov .eax (.mem (at_ .ebx (Layout.laneA k + L.msgOff + 4 * w))), .alu .xor .eax (.mem (at_ .edx (4 * w))),
      .alu .and .eax (.reg .ecx), .alu .xor .eax (.mem (at_ .edx (4 * w))), .store (at_ .edx (4 * w)) .eax]

/-- The capture at step `j` of chain `i`: the four lanes. -/
def capture : List Instr := (List.range 4).flatMap (captureLane L)

/-- Each lane's hash address `j`. -/
def hashAdrs : List Instr := (List.range 4).flatMap fun k => setFieldR .ebx (Layout.laneA k + L.adrsOff + 28) .edi

/-- A step of the chains: the capture, the hash address `j`, one `F`, and
`j + 1`, setting ZF after the 15th. -/
def stepBody : Prog isa :=
  .seq (.block (capture L +++ hashAdrs L))
    (.seq (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.block [.alu .add .edi (.imm 1), .alu .cmp .edi (.imm 15)]))

/-- The end of chain `i` of each lane to its `B` message at `i·n`. -/
def toB : List Instr :=
  [.mov .edx (.reg .esi)] +++ mulN L.n .edx +++ [.alu .add .edx (.reg .ebx)] +++
    (List.range 4).flatMap fun k => copyWords .edx (Layout.laneB k + L.msgOff) .ebx (Layout.laneA k + L.msgOff) (L.n / 4)

/-- Chain `i` of the four lanes: the private key values, then the 15 steps
and the last capture, and `i + 1`, setting ZF after the last chain. -/
def chainBody : Prog isa :=
  .seq (.block (prfLanes L))
    (.seq (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.block (hashType L))
        (.seq (.loop (stepBody L t4name t4) .ne)
          (.block (capture L +++ toB L +++
            [.alu .add .esi (.imm 1), .alu .cmp .esi (.imm (BitVec.ofNat 32 L.len))])))))

/-- `edx ← scratch + oN + kp·n`, the node of key pair `kp`. -/
def leafPtr : List Instr :=
  [.mov .edx (.mem aKp)] +++ mulN L.n .edx +++
    [.alu .add .edx (.reg .ebx), .alu .add .edx (.imm (BitVec.ofNat 32 Layout.oN))]

/-- The public keys, `T_len` of the lanes `B`, to the nodes. -/
def leaves : Prog isa :=
  .seq (thashCall t4name t4 Layout.oB Layout.strideB (L.n + 32 + L.len * L.n))
    (.block (leafPtr L +++ (List.range 4).flatMap fun k => copyWords .edx (L.n * k) .ebx (Layout.laneB k + L.msgOff) (L.n / 4)))

/-- `wotsLeaves4`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def wotsLeaves4 : Prog isa :=
  leaf (.seq (.block (setup L)) (.seq (.loop (chainBody L t4name t4) .ne) (leaves L t4name t4)))

end VG.Impl.SlhDsa.X86.Wots
