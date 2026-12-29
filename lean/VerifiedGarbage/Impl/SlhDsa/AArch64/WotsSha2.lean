module

public import VerifiedGarbage.Impl.AArch64Schedule
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2Pair
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Wots

/-!
# SLH-DSA (SHA2) on AArch64: the steps of two WOTS⁺ chains in vector registers

`steps`, for `n = 16`, does what `Wots.genSteps` does: from the private key
values in the lanes `A`, chain `i`'s 15 steps of `F` in each lane, and the
signature element. It keeps the values of two lanes' chains in `v0` and
`v16`, as big-endian words, from the first step to the last, and does the
lanes in two pairs.

The block that a step compresses after the key's block is, in words,

    W₀…W₃   the start of `ADRSᶜ`, up to the first half of the chain address
    W₄      the chain address `i ≪ 16`, the hash address's first half being 0
    W₅…W₉   the hash address `j ≪ 16`, then the value, 16 bits off its words
    W₉…W₁₅  the delimiter `0x8000`, zeros, and the bit length 816

`W₀…W₄` are the same in every step of a chain, so `enter` does what depends
on them alone, the first four rounds and SHA256SU0 of the first four
schedule words, and leaves it in the first 96 bytes of `scratch`. `v27` is
`[i ≪ 16, j ≪ 16, 0, 0]`, which the shuffles of the value fill.

The signature element stays in `v26`. `v29` and `v30` hold, for the lanes of
the pair, the digit if the lane's key pair is `idx` and otherwise all ones,
which no step number `j` (`v31`) is: before every step, and after the last,
each lane's value replaces the element where the two are equal.

`v28` is the first half of the hash value after the key's block; only the
first half of each result is needed. No callee-saved register is written.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.WotsSha2

open VG.AArch64
open VG.Impl.Sha256.AArch64.Sha2 (kName kTable)

def tabName : String := "VG_SLHDSA_SHA2_CHAIN"

/-- The shuffles of `ADRSᶜ` and of the value (into W₄…W₇ and W₈…W₁₁), the
delimiter, W₁₂…W₁₅, and what a step adds to `v27` and `v31`. -/
def tab : List (BitVec 64) :=
  [0x0e0d0c0b0a090803, 0x191817161514130f, 0xffff0302ffffffff, 0x05040b0a01000706,
    0x0d0cffff09080f0e, 0xffffffffffffffff, 0x0000800000000000, 0, 0, 0x0000033000000000,
    0x0001000000000000, 0, 0x0000000100000001, 0x0000000100000001]

/-- Vector `j` of the table. -/
def con (r : VReg) (j : Nat) : Instr := .ldrqTbl r .x13 (16 * j) tabName tab

/-! ## A step -/

/-- The registers of schedule words `4i` to `4i + 3` of the two lanes. -/
def wA (i : Nat) : VReg := [.v4, .v5, .v6, .v7].getD (i % 4) .v4
def wB (i : Nat) : VReg := [.v20, .v21, .v22, .v23].getD (i % 4) .v20

/-- The value of each lane replaces the signature element if the lane's is step `j`. -/
def capture : List Instr :=
  [.vop (.cmeq .s4 .v2 .v29 .v31), .vop (.cmeq .s4 .v3 .v30 .v31),
    .vop (.bsel .bit .v26 .v0 .v2), .vop (.bsel .bit .v26 .v16 .v3)]

/-- W₄…W₁₅ of the two lanes. -/
def message : List Instr :=
  [.vop (.tbl .v5 .v0 .v24), .vop (.tbl .v6 .v0 .v25), .vop (.tbl .v21 .v16 .v24), .vop (.tbl .v22 .v16 .v25),
    con .v18 3, con .v7 4, .vop (.logic .orr .v5 .v5 .v27), .vop (.logic .orr .v21 .v21 .v27),
    .vop (.logic .orr .v6 .v6 .v18), .vop (.logic .orr .v22 .v22 .v18), .vop (.mov .v23 .v7)]

/-- The states after four rounds, and W₁₆…W₁₉. -/
def resume : List Instr :=
  [.ldpq .v0 .v1 .x19 0, .ldpq .v16 .v17 .x19 32, .ldpq .v4 .v20 .x19 64,
    .vop (.sha256su1 .v4 .v6 .v7), .vop (.sha256su1 .v20 .v22 .v23)]

/-- Rounds `4i` to `4i + 3` of the two lanes, with their schedule words in `a` and `e`. -/
def four (i : Nat) (a e : VReg) : List Instr :=
  [.ldrqTbl .v2 .x9 (16 * i) kName kTable, .vop (.add .s4 .v3 .v2 a), .vop (.add .s4 .v19 .v2 e),
    .vop (.mov .v2 .v0), .vop (.mov .v18 .v16),
    .vop (.sha256h .v0 .v1 .v3), .vop (.sha256h2 .v1 .v2 .v3),
    .vop (.sha256h .v16 .v17 .v19), .vop (.sha256h2 .v17 .v18 .v19)]

/-- The next four schedule words of a lane, over the first of the last sixteen. -/
def sched (a b c d e f g h : VReg) : List Instr :=
  [.vop (.sha256su0 a b), .vop (.sha256su0 e f), .vop (.sha256su1 a c d), .vop (.sha256su1 e g h)]

def middle (i : Nat) : List Instr :=
  four i (wA i) (wB i) ++
    sched (wA i) (wA (i + 1)) (wA (i + 2)) (wA (i + 3)) (wB i) (wB (i + 1)) (wB (i + 2)) (wB (i + 3))

/-- The last 16 rounds; the second half of the state after them is not needed. -/
def final : List Instr :=
  four 12 .v4 .v20 ++ four 13 .v5 .v21 ++ four 14 .v6 .v22 ++
    [.ldrqTbl .v2 .x9 (16 * 15) kName kTable, .vop (.add .s4 .v3 .v2 .v7), .vop (.add .s4 .v19 .v2 .v23),
      .vop (.sha256h .v0 .v1 .v3), .vop (.sha256h .v16 .v17 .v19)]

/-- The results, and the next hash address and step number. -/
def advance : List Instr :=
  [con .v2 5, con .v3 6, .vop (.add .s4 .v0 .v0 .v28), .vop (.add .s4 .v16 .v16 .v28),
    .vop (.add .s4 .v27 .v27 .v2), .vop (.add .s4 .v31 .v31 .v3)]

/-- A step, in the order it is easiest to follow. -/
def plain : List Instr :=
  capture ++ (message ++ (resume ++ ((List.range 11).flatMap (fun i => middle (i + 1)) ++ (final ++ advance))))

/-- The order of its instructions in the code. -/
def order : List Nat :=
  [8, 8, 15, 7, 0, 0, 2, 3, 2, 0, 6, 1, 1, 1, 0, 5, 1, 2, 4, 3, 3, 0, 0, 2, 6, 2, 0, 0, 5, 4, 0, 0, 2, 2, 9, 3, 0, 8,
    1, 1, 2, 1, 4, 1, 6, 4, 7, 3, 1, 7, 2, 7, 4, 0, 1, 1, 3, 4, 3, 0, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 2, 9, 0, 1,
    1, 1, 1, 1, 2, 4, 0, 3, 0, 4, 2, 8, 2, 0, 5, 3, 3, 9, 1, 1, 3, 4, 3, 6, 3, 3, 4, 3, 0, 10, 6, 7, 10, 1, 5, 5, 5,
    5, 10, 5, 2, 0, 8, 9, 7, 7, 0, 8, 6, 2, 5, 10, 10, 5, 0, 10, 2, 7, 10, 7, 0, 6, 7, 6, 10, 0, 9, 9, 0, 8, 9, 1, 7,
    8, 0, 6, 0, 5, 9, 10, 9, 9, 1, 9, 0, 7, 7, 7, 8, 0, 6, 9, 0, 6, 5, 5, 5, 5, 0, 6, 0, 3, 4, 1, 2, 4, 2, 0, 1, 1, 1,
    0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1]

def body : List Instr := AArch64Schedule.schedule order plain

/-! ## Before and after the steps -/

/-- `r ← digit i` if lane `k`'s key pair is `idx`, all ones otherwise (`x11` the digit, `x15` all ones). -/
def target (r : Reg) (k : Nat) : List Instr :=
  [.addImm .x .x14 .x20 k, .subs .x .x14 .x14 .x23, .cselc .x r .x11 .x15 .eq]

/-- The lanes `k` and `k + 1` of `A`, chain `i` of the signature, the digit, and the tables. -/
def pointers (k : Nat) : List Instr :=
  [.adrSym .x9 kName, .adrSym .x13 tabName, .addImm .x .x0 .x19 (Layout.laneA k),
    .addImm .x .x12 .x19 (Layout.laneA (k + 1)), .add .x .x11 .x19 .x21, .ldrb .x11 .x11 Layout.oDigits,
    .lsl .x .x14 .x21 4, .add .x .x3 .x14 .x24, .movn .x .x15 0 0] ++ target .x4 k ++ target .x5 (k + 1) ++
    [.lsl .x .x14 .x21 16]

/-- W₀…W₃ of the lane at `p`, to `a`. -/
def head (p : Reg) (a b : VReg) : List Instr :=
  [.ldrq a p 16, .ldrq b p 32, .vop (.tblN false 2 a a .v24), .vop (.rev .rev32b a a)]

/-- What the steps of the pair share. -/
def constants : List Instr :=
  [.vop (.dup .s4 .v29 .x4), .vop (.dup .s4 .v30 .x5), .vop (.movi0 .v31), .fmovSW .v27 .x14,
    .ldrq .v28 .x19 3072, .ldrq .v1 .x19 3088, .ldrq .v26 .x3 0, .vop (.rev .rev32b .v26 .v26), con .v24 0]

/-- The first four rounds of the lanes, and SHA256SU0 of their first schedule words, to `scratch`. -/
def shared : List Instr :=
  [.vop (.mov .v17 .v1), .vop (.mov .v0 .v28), .vop (.mov .v16 .v28)] ++ four 0 .v4 .v20 ++
    [.vop (.sha256su0 .v4 .v27), .vop (.sha256su0 .v20 .v27), .stpq .v0 .v1 .x19 0, .stpq .v16 .v17 .x19 32,
      .stpq .v4 .v20 .x19 64]

/-- The private key values, the shuffles, and the number of steps. -/
def values : List Instr :=
  [.ldrq .v0 .x0 48, .vop (.rev .rev32b .v0 .v0), .ldrq .v16 .x12 48, .vop (.rev .rev32b .v16 .v16),
    con .v24 1, con .v25 2, .movz .x .x10 15 0]

def enter (k : Nat) : List Instr :=
  pointers k ++ (constants ++ (head .x0 .v4 .v5 ++ (head .x12 .v20 .v21 ++ (shared ++ values))))

/-- The last capture, and the ends of the chains and the signature element to memory. -/
def leave : List Instr :=
  capture ++ [.vop (.rev .rev32b .v26 .v26), .strq .v26 .x3 0, .vop (.rev .rev32b .v0 .v0), .strq .v0 .x0 48,
    .vop (.rev .rev32b .v16 .v16), .strq .v16 .x12 48]

/-- The chains `i` of the lanes `k` and `k + 1`. -/
def pair (k : Nat) : Prog isa :=
  .seq (.block (enter k)) (.seq (.loop (.block (body ++ [.subImm .x .x10 .x10 1])) (.nonzero .x .x10)) (.block leave))

/-- The chains `i` of the four lanes. -/
def steps : Prog isa := .seq (pair 0) (pair 2)

end VG.Impl.SlhDsa.AArch64.WotsSha2
