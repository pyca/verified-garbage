module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Layout

/-!
# SLH-DSA on RISC-V: four WOTS⁺ public keys at once

`wotsLeaves4(scratch = a0, kp = a1, idx = a2, sig = a3)`, as on AArch64
(`Impl/SlhDsa/AArch64/Wots.lean`): it computes the WOTS⁺ public keys
(`wots_pkGen`, Algorithm 6) of the key pairs `kp` to `kp + 3` of an XMSS
tree, to the nodes `kp` to `kp + 3` at `oN`, one lane of `thash4` each. The
caller has put `PK.seed` and the tree's layer and tree addresses in the
lanes `A` and `B`, and `SK.seed` at `oSkSeed`. For the key pair `idx`, if it
is one of them, it also writes its WOTS⁺ signature (`wots_sign`, Algorithm
7) of the message whose `len` base-16 digits are the bytes at `oDigits` to
the `len·n` bytes at `sig`, which may be at any address: chain `i` after
`digits[i]` steps, `chain(sk, 0, digits[i])`, is a value the computation of
the public key passes through (`chain_add`). It selects it with masks, never
a branch or an address that depends on `idx` or the digits, so that neither
can affect timing.

For each chain `i`, each lane's address gets the type `WOTS_PRF` and the
chain address `i`, and its message `SK.seed`: `thash4` computes the private
key values `PRF(PK.seed, SK.seed, skADRS)`, over the messages; then the type
`WOTS_HASH` and the hash addresses `0` to `14` in turn, each step one `F`.
Before each step `j`, and after the last (`j = 15`), each lane's value is
XORed into chain `i` of the signature under the mask of whether its key pair
is `idx` and `j` is the digit (`capture`). The value at the end of the chain
goes to the lane's `B` message at `i·n`; after the last chain, `T_len` of
those (the type `WOTS_PK`) are the public keys.

Registers: `s2` = `scratch`, `s3` = `kp`, `s4` = `i`, `s5` = `j`,
`s6` = `idx`, `s7` = `sig`: callee-saved registers, which `thash4` keeps;
the caller's values of them and its return address `ra` are saved in
frame 0. A loop's condition is `t0`, set at the end of its body.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Wots

open VG.RISCV64
open VG.Impl.SlhDsa.RISCV64.Thash4 (mov)

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- The registers saved in frame 0. -/
def saved : List Reg := [.s2, .s3, .s4, .s5, .s6, .s7, .ra]

/-- Save the registers and keep the arguments. -/
def pro : List Instr :=
  saveRegs 0 .a0 saved ++ [mov .s2 .a0, mov .s3 .a1, mov .s6 .a2, mov .s7 .a3]

/-- The key pair addresses `kp + k` in lanes `A` and `B` (through `t1`, with
lane `B`'s address in `t2`), and lane `B`'s type `WOTS_PK` and zero chain
and hash addresses; `i ← 0`. -/
def setup : List Instr :=
  (List.range 4).flatMap (fun k =>
    [.addi .t1 .s3 k] ++ setFieldR .s2 (Layout.laneA k + L.adrsOff + 20) .t1 ++
      lea .t2 .s2 (Layout.laneB k + L.adrsOff) ++ setFieldR .t2 20 .t1 ++
      setField .t2 16 1 ++ setField .t2 24 0 ++ setField .t2 28 0) ++
  [.li .s4 0]

/-- Lane `k`'s address for `PRF`: the type `WOTS_PRF`, chain address `i`,
hash address 0; and its message `SK.seed`. -/
def prfLane (k : Nat) : List Instr :=
  setField .s2 (Layout.laneA k + L.adrsOff + 16) 5 ++ setFieldR .s2 (Layout.laneA k + L.adrsOff + 24) .s4 ++
    setField .s2 (Layout.laneA k + L.adrsOff + 28) 0 ++
    copyWords .s2 (Layout.laneA k + L.msgOff) .s2 Layout.oSkSeed (L.n / 8)

def prfLanes : List Instr := (List.range 4).flatMap (prfLane L)

/-- Each lane's address gets the type `WOTS_HASH`; `j ← 0`. -/
def hashType : List Instr :=
  (List.range 4).flatMap (fun k => setField .s2 (Layout.laneA k + L.adrsOff + 16) 0) ++ [.li .s5 0]

/-- A lane's value put in chain `i` of the signature (at `t3`) under the
mask, all ones if its key pair, in `t1`, is `idx` and `j` is digit `i` (`t2`
holds `j ⊕ digits[i]`), and zero otherwise: `x = (t1 ⊕ idx) ∨ t2` is zero
exactly then, and below `2⁶³`, so `-((x - 1) ≫ 63)` is the mask (in `t4`).
The lane is at `t0`, its value at `t0 + msgOff`; then the next lane's key
pair and address, with `t5 = 0` after the fourth lane's (`t1 = kp + 4`). -/
def captureLane : List Instr :=
  [.logic .xor .t4 .t1 .s6, .logic .or .t4 .t4 .t2] ++ maskZero .t4 .t5 ++
  (List.range (L.n / 8)).flatMap (fun w =>
    (.load .d .t6 .t0 (L.msgOff + 8 * w) : Instr) :: selMaskedU .t3 (8 * w) .t6 .t4) ++
  [.addi .t1 .t1 1, .addi .t0 .t0 Layout.strideA, .sub .t5 .t1 .s3, .addi .t5 .t5 (-4)]

/-- The capture at step `j` of chain `i`: `t2 ← j ⊕ digits[i]`,
`t3 ← sig + i·n`, lane 0's key pair `kp` to `t1` and its address to `t0`,
and the four lanes in a loop. -/
def capture : Prog isa :=
  .seq (.block ([.add .t0 .s2 .s4, .load .b .t0 .t0 Layout.oDigits, .logic .xor .t2 .s5 .t0, mov .t3 .s4] ++
      mulN L.n .t3 .t4 ++ [.add .t3 .t3 .s7, mov .t1 .s3] ++ lea .t0 .s2 (Layout.laneA 0)))
    (.loop (.block (captureLane L)) (.nonzero .t5))

/-- Each lane's hash address `j`. -/
def hashAdrs : List Instr := (List.range 4).flatMap fun k => setFieldR .s2 (Layout.laneA k + L.adrsOff + 28) .s5

/-- A step of the chains: the capture, the hash address `j`, one `F`, and
`j + 1`, with `t0 = 0` after the 15th. -/
def stepBody : Prog isa :=
  .seq (.seq (capture L) (.block (hashAdrs L)))
    (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.block [.addi .s5 .s5 1, .addi .t0 .s5 (-15)]))

/-- The end of chain `i` of each lane to its `B` message at `i·n` (from
`t2 = scratch + i·n`, through `t3`). -/
def toB : List Instr :=
  [mov .t2 .s4] ++ mulN L.n .t2 .t3 ++ [.add .t2 .t2 .s2] ++
    (List.range 4).flatMap fun k =>
      lea .t3 .t2 (Layout.laneB k + L.msgOff) ++ copyWords .t3 0 .s2 (Layout.laneA k + L.msgOff) (L.n / 8)

/-- Chain `i` of the four lanes: the private key values, then the 15 steps
and the last capture, and `i + 1`, with `t0 = 0` after the last chain. -/
def chainBody : Prog isa :=
  .seq (.block (prfLanes L))
    (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.block (hashType L))
        (.seq (.loop (stepBody L t4name t4) (.nonzero .t0))
          (.seq (capture L) (.block (toB L ++ [.addi .s4 .s4 1, .addi .t0 .s4 (-(L.len : Int))]))))))

/-- `t3 ← scratch + oN + kp·n`, the node of key pair `kp`. -/
def leafPtr : List Instr := [mov .t2 .s3] ++ mulN L.n .t2 .t3 ++ [.add .t2 .t2 .s2] ++ lea .t3 .t2 Layout.oN

/-- The public keys, `T_len` of the lanes `B`, to the nodes. -/
def leaves : Prog isa :=
  .seq (thashCall L t4name t4 Layout.oB Layout.strideB (L.n + 32 + L.len * L.n))
    (.block (leafPtr L ++ (List.range 4).flatMap fun k =>
      lea .t4 .s2 (Layout.laneB k + L.msgOff) ++ copyWords .t3 (L.n * k) .t4 0 (L.n / 8)))

/-- `wotsLeaves4`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def wotsLeaves4 : Prog isa :=
  .seq (.block (pro ++ setup L))
    (.seq (.loop (chainBody L t4name t4) (.nonzero .t0))
      (.seq (leaves L t4name t4) (.block (restoreRegs 0 saved))))

end VG.Impl.SlhDsa.RISCV64.Wots
