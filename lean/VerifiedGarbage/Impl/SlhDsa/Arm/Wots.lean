module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout

/-!
# SLH-DSA on ARMv7: four WOTS⁺ public keys at once

`wotsLeaves4(scratch = r0, kp = r1, idx = r2, sig = r3)`, as on AArch64
(`Impl/SlhDsa/AArch64/Wots.lean`): it computes the WOTS⁺ public keys
(`wots_pkGen`, Algorithm 6) of the key pairs `kp` to `kp + 3` of an XMSS
tree, to the nodes `kp` to `kp + 3` at `oN`, one lane of `thash4` each. The
caller has put `PK.seed` and the tree's layer and tree addresses in the
lanes `A` and `B`, and `SK.seed` at `oSkSeed`. For the key pair `idx`, if it
is one of them, it also writes its WOTS⁺ signature (`wots_sign`, Algorithm
7) of the message whose `len` base-16 digits are the bytes at `oDigits` to
the `len·n` bytes at `sig`: chain `i` after `digits[i]` steps,
`chain(sk, 0, digits[i])`, is a value the computation of the public key
passes through (`chain_add`). It selects it with masks, never a branch or an
address that depends on `idx` or the digits, so that neither can affect
timing. `idx` is below `2³¹` (key generation, which signs nothing, passes
`2³¹ - 1`).

For each chain `i`, each lane's address gets the type `WOTS_PRF` and the
chain address `i`, and its message `SK.seed`: `thash4` computes the private
key values `PRF(PK.seed, SK.seed, skADRS)`, over the messages; then the type
`WOTS_HASH` and the hash addresses `0` to `14` in turn, each step one `F`.
At each step `j` from 0 to 15, each lane's value is XORed into chain `i` of
the signature under the mask of whether its key pair is `idx` and `j` is the
digit (`capture`); steps 0 to 14 then hash it. The value at the end of the chain
goes to the lane's `B` message at `i·n`; after the last chain, `T_len` of
those (the type `WOTS_PK`) are the public keys.

Registers: `r4` = `scratch`, `r5` = `kp`, `r6` = `i`, `r7` = `j`, `r8` =
`idx`, `r9` = `sig`: callee-saved registers, which `thash4` keeps; the
caller's values of them and its return address `lr` are saved in frame 0.
A loop's condition is Z, set at the end of its body.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Wots

open VG.Arm

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- The registers saved in frame 0. -/
def saved : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .lr]

/-- Save the registers and keep the arguments. -/
def pro : List Instr :=
  saveRegs 0 .r0 saved ++ [mov .r4 .r0, mov .r5 .r1, mov .r8 .r2, mov .r9 .r3]

/-- The key pair address `kp + k` (`r0`) in lanes `k` of `A` (at `r2`) and
`B` (at `r1`), and lane `B`'s type `WOTS_PK` and zero chain and hash
addresses; then the next lane, and the count `r3` less one, with Z set after
the last. -/
def setupStep : List Instr :=
  setFieldR .r2 (L.adrsOff + 20) .r0 ++ setFieldR .r1 (L.adrsOff + 20) .r0 ++
    setField .r1 (L.adrsOff + 16) 1 ++ setField .r1 (L.adrsOff + 24) 0 ++ setField .r1 (L.adrsOff + 28) 0 ++
    [.dp .add .r0 .r0 (.imm 1), .dp .add .r1 .r1 (.imm (BitVec.ofNat 32 Layout.strideB)),
      .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 Layout.strideA)), .subs .r3 .r3 (.imm 1)]

/-- Save the registers, keep the arguments, and the lanes' addresses, a lane
a step (`setupStep`); `i ← 0`. -/
def start : Prog isa :=
  .seq (.block (pro ++ [mov .r0 .r5] ++ lea .r1 .r4 (Layout.laneB 0) ++ lea .r2 .r4 (Layout.laneA 0) ++
      [.mov .r3 (.imm 4)]))
    (.seq (.loop (.block (setupStep L)) .ne) (.block [.mov .r6 (.imm 0)]))

/-- Lane `k`'s address for `PRF` (the lane at `r0`): the type `WOTS_PRF`,
chain address `i`, hash address 0; and its message `SK.seed`; then `r0` to
the next lane and the count `r1` less one, with Z set after the last. -/
def prfStep : List Instr :=
  setField .r0 (L.adrsOff + 16) 5 ++ setFieldR .r0 (L.adrsOff + 24) .r6 ++ setField .r0 (L.adrsOff + 28) 0 ++
    copyWords .r0 L.msgOff .r4 Layout.oSkSeed (L.n / 4) ++
    [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 Layout.strideA)), .subs .r1 .r1 (.imm 1)]

/-- Every lane's address for `PRF` and its message, a lane a step. -/
def prfLanes : Prog isa :=
  .seq (.block (lea .r0 .r4 (Layout.laneA 0) ++ [.mov .r1 (.imm 4)])) (.loop (.block (prfStep L)) .ne)

/-- Each lane's address gets the type `WOTS_HASH`; `j ← 0`. -/
def hashType : List Instr :=
  (List.range 4).flatMap (fun k => setField .r4 (Layout.laneA k + L.adrsOff + 16) 0) ++ [.mov .r7 (.imm 0)]

/-- The number of lane 0's value, `(laneA 0 + msgOff) / 128`: that of lane
`k` at `scratch + laneA k + msgOff` is `c + k`, the lanes `strideA` (128)
bytes apart, below the next multiple of 128. -/
def capC : Nat := (Layout.laneA 0 + L.msgOff) / 128

/-- A step of the capture, lane `k`'s value at `lr`, with `r2 = capC + k`:
the value XORed into chain `i` of the signature (at `r1`) under the mask,
all ones if `kp + k = idx` and `j` is digit `i` (`r0` holds
`j ⊕ digits[i]`), and zero otherwise: `x = ((kp + k) ⊕ idx) ∨ r0` is zero
exactly then, and below `2³¹`, so `-((x - 1) ≫ 31)` is the mask (in `r2`).
Then `lr` to the next lane and `r2 = (lr - scratch) ≫ 7` its number, with Z
set after the fourth. -/
def capStep : List Instr :=
  [.dp .add .r2 .r2 (.reg .r5), .dp .sub .r2 .r2 (.imm (BitVec.ofNat 32 (capC L))),
    .dp .eor .r2 .r2 (.reg .r8), .dp .orr .r2 .r2 (.reg .r0)] ++
  maskZero .r2 ++
  (List.range (L.n / 4)).flatMap (fun w =>
    [.ldr .r3 .r1 (4 * w), .ldr .r12 .lr (4 * w),
      .dp .eor .r12 .r12 (.reg .r3), .dp .and .r12 .r12 (.reg .r2), .dp .eor .r3 .r3 (.reg .r12),
      .str .r3 .r1 (4 * w)]) ++
  [.dp .add .lr .lr (.imm (BitVec.ofNat 32 Layout.strideA)), .dp .sub .r2 .lr (.reg .r4),
    .mov .r2 (.shifted .r2 .lsr 7), .cmp .r2 (.imm (BitVec.ofNat 32 (capC L + 4)))]

/-- Before the capture's steps: `r0 ← j ⊕ digits[i]`, `r1 ← sig + i·n`,
`lr` at lane 0's value, `r2` its number. -/
def capPre : List Instr :=
  [.dp .add .r12 .r4 (.reg .r6), .ldrb .r12 .r12 Layout.oDigits, .dp .eor .r0 .r7 (.reg .r12), mov .r1 .r6] ++
    mulN L.n .r1 ++ [.dp .add .r1 .r1 (.reg .r9)] ++ lea .lr .r4 (Layout.laneA 0 + L.msgOff) ++
    [.mov .r2 (.imm (BitVec.ofNat 32 (capC L)))]

/-- The capture at step `j` of chain `i`, a lane a step; then the test of
`j = 15`. -/
def capture : Prog isa :=
  .seq (.seq (.block (capPre L)) (.loop (.block (capStep L)) .ne)) (.block [.cmp .r7 (.imm 15)])

/-- Each lane's hash address `j`. -/
def hashAdrs : List Instr := (List.range 4).flatMap fun k => setFieldR .r4 (Layout.laneA k + L.adrsOff + 28) .r7

/-- A step of the chains: the capture at step `j`; then, unless `j = 15`
(the end of the chain, captured last), the hash address `j` and one `F`; and
`j + 1`, with Z set after the 16th. -/
def stepBody : Prog isa :=
  .seq (capture L)
    (.seq (.ite .ne (.seq (.block (hashAdrs L)) (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32)))
        (.block []))
      (.block [.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm 16)]))

/-- The end of chain `i` of the lane at `r2` to its `B` message at `r1`;
then both to the next lane, and the count `r3` less one, with Z set after
the last. -/
def toBStep : List Instr :=
  copyWords .r1 0 .r2 0 (L.n / 4) ++
    [.dp .add .r1 .r1 (.imm (BitVec.ofNat 32 Layout.strideB)), .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 Layout.strideA)),
      .subs .r3 .r3 (.imm 1)]

/-- The end of chain `i` of each lane to its `B` message at `i·n`, a lane a
step. -/
def toB : Prog isa :=
  .seq (.block ([mov .r0 .r6] ++ mulN L.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++
      lea .r1 .r0 (Layout.laneB 0 + L.msgOff) ++ lea .r2 .r4 (Layout.laneA 0 + L.msgOff) ++ [.mov .r3 (.imm 4)]))
    (.loop (.block (toBStep L)) .ne)

/-- Chain `i` of the four lanes: the private key values, then the 16 steps,
and `i + 1`, with Z set after the last chain. -/
def chainBody : Prog isa :=
  .seq (prfLanes L)
    (.seq (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.block (hashType L))
        (.seq (.loop (stepBody L t4name t4) .ne)
          (.seq (toB L) (.block [.dp .add .r6 .r6 (.imm 1), .cmp .r6 (.imm (BitVec.ofNat 32 L.len))])))))

/-- `r0 ← scratch + oN + kp·n`, the node of key pair `kp`. -/
def leafPtr : List Instr := [mov .r0 .r5] ++ mulN L.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++ addI .r0 Layout.oN .r1

/-- The public key of the lane at `r1` to the node at `r0`; then both to the
next lane, and the count `r2` less one, with Z set after the last. -/
def leafStep : List Instr :=
  copyWords .r0 0 .r1 0 (L.n / 4) ++
    [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r1 .r1 (.imm (BitVec.ofNat 32 Layout.strideB)),
      .subs .r2 .r2 (.imm 1)]

/-- The public keys, `T_len` of the lanes `B`, to the nodes, a lane a step. -/
def leaves : Prog isa :=
  .seq (thashCall t4name t4 Layout.oB Layout.strideB (L.n + 32 + L.len * L.n))
    (.seq (.block (leafPtr L ++ lea .r1 .r4 (Layout.laneB 0 + L.msgOff) ++ [.mov .r2 (.imm 4)]))
      (.loop (.block (leafStep L)) .ne))

/-- `wotsLeaves4`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def wotsLeaves4 : Prog isa :=
  .seq (start L)
    (.seq (.loop (chainBody L t4name t4) .ne)
      (.seq (leaves L t4name t4) (.block (restoreRegs 0 saved))))

end VG.Impl.SlhDsa.Arm.Wots
