module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2Pair

/-!
# Four SHA-256 states in AdvSIMD registers

One 32-bit lane per message. Each iteration computes a single SHA-256
round and extends the message schedule by one word. The two copies of
the sixteen-word schedule allow fixed offsets across the wrap point.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Sha2Neon

open VG.AArch64

def ror (d x : VReg) (n : Nat) : List Instr :=
  [.vop (.shift .shl .s4 d x (32 - n)), .vop (.shift .sri .s4 d x n)]

def sigma (d x : VReg) (a b c : Nat) (small : Bool) : List Instr :=
  ror d x a ++ ror .v21 x b ++ [.vop (.logic .eor d d .v21)] ++
    (if small then [.vop (.shift .ushr .s4 .v22 x c)] else ror .v22 x c) ++
    [.vop (.logic .eor d d .v22)]

def schedule : List Instr :=
  sigma .v23 .v17 7 18 3 true ++ sigma .v24 .v19 17 19 10 true ++
  [.vop (.add .s4 .v16 .v16 .v18), .vop (.add .s4 .v23 .v23 .v24), .vop (.add .s4 .v16 .v16 .v23)]

def mix : List Instr :=
  [.vop (.mov .v25 .v6), .vop (.bsel .bit .v25 .v5 .v4),
   .vop (.add .s4 .v7 .v7 .v23), .vop (.add .s4 .v7 .v7 .v25),
   .vop (.logic .eor .v23 .v0 .v1), .vop (.bsel .bsl .v23 .v2 .v0),
   .vop (.add .s4 .v24 .v24 .v23), .vop (.add .s4 .v3 .v3 .v7), .vop (.add .s4 .v24 .v24 .v7)]

def move : List Instr :=
  [.vop (.mov .v7 .v6), .vop (.mov .v6 .v5), .vop (.mov .v5 .v4), .vop (.mov .v4 .v3),
   .vop (.mov .v3 .v2), .vop (.mov .v2 .v1), .vop (.mov .v1 .v0), .vop (.mov .v0 .v24)]

def update : List Instr :=
  sigma .v23 .v4 6 11 25 false ++ sigma .v24 .v0 2 13 22 false ++ mix ++ move

def addK : List Instr :=
  [.vop (.dup .s4 .v20 .x14), .vop (.add .s4 .v20 .v20 .v16), .vop (.add .s4 .v7 .v7 .v20)]

def loadStep : List Instr :=
  [.ldrq .v16 .x11 0, .ldrq .v17 .x11 16, .ldrq .v18 .x11 144, .ldrq .v19 .x11 224, .ldr .w .x14 .x12 0]

def saveStep : List Instr := [.strq .v16 .x11 0, .strq .v16 .x11 256]

def bump : List Instr :=
  [.addImm .x .x11 .x11 16, .addImm .x .x12 .x12 4, .subImm .x .x13 .x13 1]

def step : Prog isa :=
  .block (loadStep ++ (addK ++ (schedule ++ (saveStep ++ (update ++ bump)))))

def cycle : Prog isa :=
  .seq (.block [.addImm .x .x11 .x4 0, .movz .x .x13 16 0])
    (.seq (.loop step (.nonzero .x .x13)) (.block [.subImm .x .x10 .x10 1]))

def rounds : Prog isa := .loop cycle (.nonzero .x .x10)

open VG.Impl.Sha256.AArch64.Sha2 (kName kTable)
open VG.Impl.SlhDsa.AArch64.Sha2Pair (maskName masks)

/-- Four rows become four columns. Reuse the same transpose for the output. -/
def transposeFrom (a b c d : VReg) : List Instr :=
  [.vop (.perm .zip1 .s4 .v20 a b), .vop (.perm .zip2 .s4 .v21 a b),
   .vop (.perm .zip1 .s4 .v22 c d), .vop (.perm .zip2 .s4 .v23 c d),
   .vop (.perm .zip1 .d2 .v16 .v20 .v22), .vop (.perm .zip2 .d2 .v17 .v20 .v22),
   .vop (.perm .zip1 .d2 .v18 .v21 .v23), .vop (.perm .zip2 .d2 .v19 .v21 .v23)]

def transpose := transposeFrom .v16 .v17 .v18 .v19

def init : List Instr :=
  [.adrSym .x13 maskName,
   .ldrqTbl .v24 .x13 0 maskName masks, .ldrqTbl .v25 .x13 16 maskName masks, .ldrqTbl .v26 .x13 32 maskName masks,
   .ldrq .v28 .x4 3072, .ldrq .v29 .x4 3088,
   .addImm .x .x10 .x0 0, .addImm .x .x11 .x4 512, .movz .x .x12 4 0]

def rows : List VReg := [.v16, .v17, .v18, .v19]

def storeRows (offset : Nat) : List Instr :=
  [.strq .v16 .x11 offset, .strq .v17 .x11 (offset + 16), .strq .v18 .x11 (offset + 32), .strq .v19 .x11 (offset + 48)]

def packOne : Prog isa :=
  .block ([.vop (.mov .v19 .v25)] ++ (Sha2Pair.pack .x10 .v16 .v17 .v18 .v19 .v0 .v1 ++
    (storeRows 0 ++ [.addImm .x .x11 .x11 64, .add .x .x10 .x10 .x1, .subImm .x .x12 .x12 1])))

def prep : Prog isa := .seq (.block init) (.loop packOne (.nonzero .x .x12))

def loadRows : List Instr := [.ldrq .v16 .x10 0, .ldrq .v17 .x10 64, .ldrq .v18 .x10 128, .ldrq .v19 .x10 192]

def copyOne : Prog isa :=
  .block (loadRows ++ (transpose ++ (storeRows 0 ++ (storeRows 256 ++
    [.addImm .x .x10 .x10 16, .addImm .x .x11 .x11 64, .subImm .x .x12 .x12 1]))))

def copy : Prog isa :=
  .seq (.block [.addImm .x .x10 .x4 512, .addImm .x .x11 .x4 0, .movz .x .x12 4 0])
    (.loop copyOne (.nonzero .x .x12))

def copyK (i : Nat) : List Instr :=
  [.ldrqTbl .v16 .x9 (16 * i) kName kTable, .strq .v16 .x4 (512 + 16 * i)]

def seed : List Instr :=
  [.vop (.dupE .s4 .v0 .v28 0), .vop (.dupE .s4 .v1 .v28 1), .vop (.dupE .s4 .v2 .v28 2),
   .vop (.dupE .s4 .v3 .v28 3), .vop (.dupE .s4 .v4 .v29 0), .vop (.dupE .s4 .v5 .v29 1),
   .vop (.dupE .s4 .v6 .v29 2), .vop (.dupE .s4 .v7 .v29 3)]

def start : Prog isa :=
  .block (.adrSym .x9 kName :: ((List.range 16).flatMap copyK ++
    (seed ++ [.addImm .x .x12 .x4 512, .movz .x .x10 4 0])))

def finish : List Instr := transposeFrom .v0 .v1 .v2 .v3

def feed (r : VReg) : List Instr := [.vop (.add .s4 r r .v28), .vop (.rev .rev32b r r)]

def swap : List Instr := feed .v16 ++ feed .v17 ++ feed .v18 ++ feed .v19

def output : List Instr :=
  [.strq .v16 .x0 48, .add .x .x0 .x0 .x1, .strq .v17 .x0 48, .add .x .x0 .x0 .x1,
   .strq .v18 .x0 48, .add .x .x0 .x0 .x1, .strq .v19 .x0 48]

def fast : Prog isa :=
  .seq prep (.seq copy (.seq start (.seq rounds (.block (finish ++ (swap ++ output))))))

def dispatch (slow : Prog isa) : Prog isa :=
  .seq (.block [.subImm .x .x14 .x2 64]) (.ite (.nonzero .x .x14) slow fast)

end VG.Impl.SlhDsa.AArch64.Sha2Neon
