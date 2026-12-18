module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Layout

/-!
# SLH-DSA (SHAKE) on PPC64LE: four WOTS⁺ public keys at once

`wotsLeaves4(scratch = r3, kp = r4, idx = r5, sig = r6)`, as on AArch64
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
timing.

For each chain `i`, each lane's address gets the type `WOTS_PRF` and the
chain address `i`, and its message `SK.seed`: `thash4` computes the private
key values `PRF(PK.seed, SK.seed, skADRS)`, over the messages; then the type
`WOTS_HASH` and the hash addresses `0` to `14` in turn, each step one `F`.
Before each step `j`, and after the last (`j = 15`), each lane's value is
XORed into chain `i` of the signature under the mask of whether its key pair
is `idx` and `j` is the digit (`capture`). The value at the end of the chain
goes to the lane's `B` message at `i·n`; after the last chain, `T_len` of
those (the type `WOTS_PK`) are the public keys.

Registers: `r19` = `scratch`, `r20` = `kp`, `r21` = `i`, `r22` = `j`,
`r23` = `idx`, `r24` = `sig`: callee-saved registers, which `thash4` keeps;
the caller's values of them and the return address are saved in frame 0. A
loop's condition is `r9`, set at the end of its body.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Wots

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- The registers saved in frame 0. -/
def saved : List Reg := [.r19, .r20, .r21, .r22, .r23, .r24]

/-- Save the registers and keep the arguments. -/
def pro : List Instr :=
  saveRegs 0 .r3 saved ++ [mov .r19 .r3, mov .r20 .r4, mov .r23 .r5, mov .r24 .r6]

/-- The key pair addresses `kp + k` in lanes `A` and `B`, and lane `B`'s
type `WOTS_PK` and zero chain and hash addresses; `i ← 0`. -/
def setup : List Instr :=
  (List.range 4).flatMap (fun k =>
    [.addi .r10 .r20 k] ++
      setFieldR .r19 (Layout.laneA k + L.adrsOff + 20) .r10 ++ setFieldR .r19 (Layout.laneB k + L.adrsOff + 20) .r10 ++
      setField .r19 (Layout.laneB k + L.adrsOff + 16) 1 ++ setField .r19 (Layout.laneB k + L.adrsOff + 24) 0 ++
      setField .r19 (Layout.laneB k + L.adrsOff + 28) 0) ++
  [.li .r21 0]

/-- Lane `k`'s address for `PRF`: the type `WOTS_PRF`, chain address `i`,
hash address 0; and its message `SK.seed`. -/
def prfLane (k : Nat) : List Instr :=
  setField .r19 (Layout.laneA k + L.adrsOff + 16) 5 ++ setFieldR .r19 (Layout.laneA k + L.adrsOff + 24) .r21 ++
    setField .r19 (Layout.laneA k + L.adrsOff + 28) 0 ++
    copyWords .r19 (Layout.laneA k + L.msgOff) .r19 Layout.oSkSeed (L.n / 8)

def prfLanes : List Instr := (List.range 4).flatMap (prfLane L)

/-- Each lane's address gets the type `WOTS_HASH`; `j ← 0`. -/
def hashType : List Instr :=
  (List.range 4).flatMap (fun k => setField .r19 (Layout.laneA k + L.adrsOff + 16) 0) ++ [.li .r22 0]

/-- Lane `k`'s value XORed into chain `i` of the signature (at `r11`) under
the mask, all ones if `kp + k = idx` and `j` is digit `i` (`r10` holds
`j ⊕ digits[i]`), and zero otherwise: `x = ((kp + k) ⊕ idx) ∨ r10` is zero
exactly then, and below `2⁶³`, so `-((x - 1) ≫ 63)` is the mask (in `r12`). -/
def captureLane (k : Nat) : List Instr :=
  [.addi .r12 .r20 k, .logic .xor .r12 .r12 .r23, .logic .or .r12 .r12 .r10] ++ maskZero .r12 .r8 ++
  (List.range (L.n / 8)).flatMap (selWord .r11 .r19 (Layout.laneA k + L.msgOff))

/-- The capture at step `j` of chain `i`: `r10 ← j ⊕ digits[i]`,
`r11 ← sig + i·n`, and the four lanes. -/
def capture : List Instr :=
  [.add .r9 .r19 .r21, .lbz .r9 .r9 Layout.oDigits, .logic .xor .r10 .r22 .r9, mov .r11 .r21] ++
    mulN L.n .r11 .r12 ++ [.add .r11 .r11 .r24] ++ (List.range 4).flatMap (captureLane L)

/-- Each lane's hash address `j`. -/
def hashAdrs : List Instr := (List.range 4).flatMap fun k => setFieldR .r19 (Layout.laneA k + L.adrsOff + 28) .r22

/-- A step of the chains: the capture, the hash address `j`, one `F`, and
`j + 1`, with `r9 = 0` after the 15th. -/
def stepBody : Prog isa :=
  .seq (.block (capture L ++ hashAdrs L))
    (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.block [.addi .r22 .r22 1, .subi .r9 .r22 15]))

/-- The end of chain `i` of each lane to its `B` message at `i·n`. -/
def toB : List Instr :=
  [mov .r10 .r21] ++ mulN L.n .r10 .r11 ++ [.add .r10 .r10 .r19] ++
    (List.range 4).flatMap fun k => copyWords .r10 (Layout.laneB k + L.msgOff) .r19 (Layout.laneA k + L.msgOff) (L.n / 8)

/-- Chain `i` of the four lanes: the private key values, then the 15 steps
and the last capture, and `i + 1`, with `r9 = 0` after the last chain. -/
def chainBody : Prog isa :=
  .seq (.block (prfLanes L))
    (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.block (hashType L))
        (.seq (.loop (stepBody L t4name t4) (.nonzero .d .r9))
          (.block (capture L ++ toB L ++ [.addi .r21 .r21 1, .subi .r9 .r21 L.len])))))

/-- `r10 ← scratch + kp·n`, the node of key pair `kp` less `oN`. -/
def leafPtr : List Instr := [mov .r10 .r20] ++ mulN L.n .r10 .r11 ++ [.add .r10 .r10 .r19]

/-- The public keys, `T_len` of the lanes `B`, to the nodes. -/
def leaves : Prog isa :=
  .seq (thashCall L t4name t4 Layout.oB Layout.strideB (L.n + 32 + L.len * L.n))
    (.block (leafPtr L ++ (List.range 4).flatMap fun k =>
      copyWords .r10 (Layout.oN + L.n * k) .r19 (Layout.laneB k + L.msgOff) (L.n / 8)))

/-- `wotsLeaves4`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def wotsLeaves4 : Prog isa :=
  .seq (.block (pro ++ setup L))
    (.seq (.loop (chainBody L t4name t4) (.nonzero .d .r9))
      (.seq (leaves L t4name t4) (.block (restoreRegs 0 saved))))

end VG.Impl.SlhDsa.PPC64LE.Wots
