module

public import VerifiedGarbage.Impl.Sha256.AArch64.Sha2

/-!
# Two short SLH-DSA hashes in parallel on AArch64

For the 16-byte PRF and F inputs the block after the seed is
`ADRSᶜ ‖ M ‖ 80 ‖ 0…0 ‖ toByte(816, 8)`. H takes 32 bytes of data
and ends with `toByte(944, 8)`. Both fit in one block after the seed.
Keep the seed midstate in v28 and v29 across pairs.

Each trip around the inner loop consumes four groups of four rounds,
one turn of the four message registers. The final sixteen rounds consume
the remaining schedule words. Only the first four words of each final
state contribute to the truncated digest. The two independent states let
the SHA instructions for one message run while the other is pending.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Sha2Pair

open VG.AArch64
open VG.Impl.Sha256.AArch64.Sha2 (kName kTable)

def maskName : String := "VG_SLHDSA_SHA2_F"

/-- Indices in ADRS of the first 16 compressed bytes, the delimiter,
and the two possible endings before byte swapping. -/
def masks : List (BitVec 64) :=
  [0x0e0d0c0b0a090803, 0x191817161514130f, 128, 0, 0, 0x3003, 128, 0xb003]

def init : List Instr :=
  [.adrSym .x9 kName, .adrSym .x13 maskName, .ldrq .v28 .x4 3072, .ldrq .v29 .x4 3088]

def pack (p : Reg) (a b c d u v : VReg) : List Instr :=
  [.ldrq a p 16, .ldrq b p 32, .ldrq c p 48, .vop (.tblN false 2 a a .v24),
   .vop (.ext b b c 10), .vop (.ext c c d 10), .vop (.ext d d .v26 10), .vop (.rev .rev32b d d),
   .vop (.mov u .v28), .vop (.mov v .v29),
   .vop (.rev .rev32b a a), .vop (.rev .rev32b b b), .vop (.rev .rev32b c c)]

/-- The next 16 bytes of each message, or the delimiter for F and PRF,
and the padding bytes that follow them. -/
def endings : Prog isa :=
  .ite (.nonzero .x .x14)
    (.block [.ldrq .v7 .x0 64, .ldrq .v23 .x12 64, .ldrqTbl .v26 .x13 48 maskName masks])
    (.block [.ldrqTbl .v7 .x13 16 maskName masks, .vop (.mov .v23 .v7), .ldrqTbl .v26 .x13 32 maskName masks])

def prepare : Prog isa :=
  .seq (.block [.add .x .x12 .x0 .x1, .ldrqTbl .v24 .x13 0 maskName masks, .subImm .x .x14 .x2 64])
    (.seq endings (.block (pack .x0 .v4 .v5 .v6 .v7 .v0 .v1 ++
      pack .x12 .v20 .v21 .v22 .v23 .v16 .v17 ++ [.movz .x .x10 3 0])))

def loadK (i : Nat) : Prog isa :=
  .block [.ldrqTbl .v24 .x9 (64 * i) kName kTable, .ldrqTbl .v25 .x9 (64 * i + 16) kName kTable,
    .ldrqTbl .v26 .x9 (64 * i + 32) kName kTable, .ldrqTbl .v27 .x9 (64 * i + 48) kName kTable]

/-- Each group of constants has a fixed offset from the SHA-256 table. -/
def chooseK (i : Nat) (next : Prog isa) : Prog isa :=
  .seq (.block [.subImm .x .x14 .x10 (3 - i)]) (.ite (.nonzero .x .x14) next (loadK i))

def constants : Prog isa := chooseK 0 (chooseK 1 (loadK 2))

def hash (k a e : VReg) : List Instr :=
  [.vop (.add .s4 .v3 k a), .vop (.mov .v2 .v0),
    .vop (.add .s4 .v19 k e), .vop (.mov .v18 .v16),
    .vop (.sha256h .v0 .v1 .v3), .vop (.sha256h2 .v1 .v2 .v3),
    .vop (.sha256h .v16 .v17 .v19), .vop (.sha256h2 .v17 .v18 .v19)]

def step (k a b c d e f g h : VReg) : Prog isa :=
  .block (hash k a e ++ [.vop (.sha256su0 a b), .vop (.sha256su0 e f),
    .vop (.sha256su1 a c d), .vop (.sha256su1 e g h)])

def lastGroups : Prog isa :=
  .block (hash .v24 .v4 .v20 ++ hash .v25 .v5 .v21 ++ hash .v26 .v6 .v22 ++
    [.vop (.add .s4 .v3 .v27 .v7), .vop (.add .s4 .v19 .v27 .v23),
     .vop (.sha256h .v0 .v1 .v3), .vop (.sha256h .v16 .v17 .v19)])

def groups : Prog isa :=
  .seq (step .v24 .v4 .v5 .v6 .v7 .v20 .v21 .v22 .v23)
    (.seq (step .v25 .v5 .v6 .v7 .v4 .v21 .v22 .v23 .v20)
      (.seq (step .v26 .v6 .v7 .v4 .v5 .v22 .v23 .v20 .v21)
        (step .v27 .v7 .v4 .v5 .v6 .v23 .v20 .v21 .v22)))

def rounds : Prog isa :=
  .seq (.loop (.seq constants (.seq groups (.block [.subImm .x .x10 .x10 1]))) (.nonzero .x .x10))
    (.seq (loadK 3) lastGroups)

def finish : List Instr :=
  [.vop (.add .s4 .v0 .v0 .v28), .vop (.rev .rev32b .v0 .v0), .strq .v0 .x0 48,
    .vop (.add .s4 .v16 .v16 .v28), .vop (.rev .rev32b .v16 .v16), .strq .v16 .x12 48,
    .add .x .x0 .x12 .x1, .subImm .x .x11 .x11 1]

def pairs : Prog isa :=
  .seq (.block init) (.loop (.seq prepare (.seq rounds (.block finish))) (.nonzero .x .x11))

/-- Share the pair loop between four-lane calls and the last active
pair of a verification group. The leaf keeps x15 intact. -/
def runPairs (n : Nat) : Prog isa :=
  .seq (.block [.addImm .x .x15 .x30 0, .movz .x .x11 (BitVec.ofNat 16 n) 0])
    (.seq (.call "vg_slhdsa_sha2_pairs_n16_sha2" pairs) (.block [.addImm .x .x30 .x15 0]))

/-- Input lengths 64 and 80 select the paired path. -/
def dispatch (slow : Prog isa) : Prog isa :=
  .seq (.block [.subImm .x .x14 .x2 64]) (.seq
    (.ite (.nonzero .x .x14) (.block [.subImm .x .x14 .x2 80]) (.block []))
    (.ite (.nonzero .x .x14) slow (runPairs 2)))

/-- WOTS verification can use the first pair. For the path and T_len,
only one output is needed. -/
def narrow (slow : Prog isa) : Prog isa :=
  .seq (.block [.subImm .x .x14 .x2 64]) (.ite (.nonzero .x .x14) slow (runPairs 1))

end VG.Impl.SlhDsa.AArch64.Sha2Pair
