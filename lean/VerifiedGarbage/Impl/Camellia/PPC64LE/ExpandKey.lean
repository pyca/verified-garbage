module

public import VerifiedGarbage.Impl.Camellia.PPC64LE.Layers

/-!
# The Camellia key schedule on PPC64LE

`expandKey(key = r3, key_len = r4, schedule = r5)`: `vg_camellia_expand_key`.

* `KA` and `KB` (RFC 3713 §2.2) take three pairs of the cipher's rounds
  (`fV`) with the constants `Sigma1 … Sigma6` as subkeys, on one value in the
  first doublewords of `vs0` and `vs1`. The value starts as `KL ⊕ KR`, and
  after the pairs `KL`, `KR` and nothing that matters are XORed in: `vs2` to
  `vs5` hold what is to come (`next`). The values before that are kept in
  `vs11` and `vs12`, and the one before in `vs6` and `vs7`, where `KA` ends
  as `KB` does in the former.
* The subkeys are halves of rotations of `KL`, `KR`, `KA` and `KB` as 128-bit
  numbers, stored most significant byte first, in the order of
  `Spec.Camellia.scheduleWords`.

Only `r3` (the key, then the constants' offset), `r4` (the key's length),
`r5`, `r11` and `r12` (the counts), the tables' address in `r10` and the
branches' tests are public while they are addressed or tested; no address
and no branch depends on anything else.
-/

@[expose] public section

namespace VG.Impl.Camellia.PPC64LE

open VG.PPC64LE VG.Impl.Aes.PPC64LE VG.Impl.VBlocks.PPC64LE VG.Impl.Camellia

/-- The 128-bit values' registers: high and low words, as numbers. -/
def hiReg (v : Nat) : Reg := [Reg.r6, .r8, .r10, .r3].getD v .r6
def loReg (v : Nat) : Reg := [Reg.r7, .r9, .r11, .r12].getD v .r7

/-- The doubleword at `r3 + d`, most significant byte first, to `r`. -/
def loadWord (r : Reg) (d : Nat) : List Instr := [.li .r11 d, .loadRev .d r .r3 .r11]

/-- Load the key: `KL`, and `KR` by the key's length. -/
def loadKey : Prog isa :=
  .seq (.block (loadWord .r6 0 ++ loadWord .r7 8 ++ [.subi .r12 .r4 16]))
    (.ite (.zero .d .r12) (.block [.li .r8 0, .li .r9 0])
      (.seq (.block (loadWord .r8 16 ++ [.subi .r12 .r4 24]))
        (.ite (.zero .d .r12) (.block [.li .r9 0, .subi .r9 .r9 1, .logic .xor .r9 .r9 .r8])
          (.block (loadWord .r9 24)))))

/-- `r` to the first doubleword of `x`. -/
def toV (x : VSR) (r : Reg) : List Instr := [.mtvsrd .v0 r, vmov x (.v .v0)]

/-- The first doubleword of `x` to `r`. -/
def fromV (r : Reg) (x : VSR) : List Instr := [vmov (.v .v0) x, .mfvsrd r .v0]

/-- The values to vector registers, with `KL ⊕ KR` in `vs0` and `vs1`; the
tables, the constants' offset and the pairs. -/
def kaHead : List Instr :=
  toV (.f .vs2) .r6 ++ toV (.f .vs3) .r7 ++ toV (.f .vs4) .r8 ++ toV (.f .vs5) .r9 ++
  [vxor (.f .vs0) (.f .vs2) (.f .vs4), vxor (.f .vs1) (.f .vs3) (.f .vs5)] ++
  tableAddr ++ loadConsts ++ [.li .r3 288, .li .r12 3]

/-- A round with the next constant. -/
def kaRound : List Instr :=
  [.lxvd2xTbl .v0 .r10 .r3 tableSym tableWords, vmov (.f .vs8) (.v .v0), .addi .r3 .r3 16] ++
  fV (.f .vs0) (.f .vs1) ++ [.subi .r11 .r11 1]

/-- The value to `vs11` and `vs12`, theirs to `vs6` and `vs7`; the next XOR. -/
def kaNext : List Instr :=
  [vmov (.f .vs6) (.f .vs11), vmov (.f .vs7) (.f .vs12), vmov (.f .vs11) (.f .vs0), vmov (.f .vs12) (.f .vs1),
   vxor (.f .vs0) (.f .vs0) (.f .vs2), vxor (.f .vs1) (.f .vs1) (.f .vs3),
   vmov (.f .vs2) (.f .vs4), vmov (.f .vs3) (.f .vs5), .subi .r12 .r12 1]

/-- `KA` and `KB`: three pairs of rounds. -/
def kaKb : Prog isa :=
  .loop (.seq (.block [.li .r11 2]) (.seq (.loop (.block kaRound) (.nonzero .d .r11)) (.block kaNext))) (.nonzero .d .r12)

/-- Store word `i` of the schedule: the high (`hi`) or low half of value `v`
rotated left by `r` bits, through `r4` and `r0`. -/
def subkey (i v r : Nat) (hi : Bool) : List Instr :=
  let (a, b) := if (r < 64) = hi then (hiReg v, loReg v) else (loReg v, hiReg v)
  let r' := r % 64
  (if r' = 0 then [movR .r4 a] else [.lsl .r4 a r', .lsr .d .r0 b (64 - r'), .logic .or .r4 .r4 .r0]) ++
  [.li .r0 (8 * i), .storeRev .d .r4 .r5 .r0]

def storeSubkeys (ks : List (Nat × Nat × Bool)) : List Instr :=
  ks.zipIdx.flatMap fun ((v, r, hi), i) => subkey i v r hi

/-- `KA` and `KB` to their registers, and whether the key has 16 bytes. -/
def kaTail : List Instr :=
  fromV .r10 (.f .vs6) ++ fromV .r11 (.f .vs7) ++ fromV .r3 (.f .vs11) ++ fromV .r12 (.f .vs12) ++ [.subi .r4 .r4 16]

def expandKey : Prog isa :=
  .seq loadKey (.seq (.block kaHead) (.seq kaKb
    (.seq (.block kaTail)
      (.ite (.zero .d .r4) (.block (storeSubkeys subkeys128)) (.block (storeSubkeys subkeys256))))))

end VG.Impl.Camellia.PPC64LE
