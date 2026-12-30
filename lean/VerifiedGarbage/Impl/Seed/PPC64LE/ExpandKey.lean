module

public import VerifiedGarbage.Impl.Aes.PPC64LE.Sbox
public import VerifiedGarbage.Impl.Seed.PPC64LE.Layers

/-!
# SEED key expansion on PPC64LE

`vg_seed_expand_key(key = r3, schedule = r4)`. RFC 4269 §2.3's round keys are
`Ki0 = G(Key0 + Key2 - KCi)` and `Ki1 = G(Key1 - Key3 + KCi)`: the inputs of
`G` do not depend on its outputs, so the four of two rounds go through one
`gV` (`Layers.lean`), which leaves them in the order of the schedule, and
eight such steps make the schedule (`keyPair`).

`Key0 || Key1` is kept in `r6` and `Key2 || Key3` in `r7`, as 64-bit words,
so that the rotations by eight bits are `rotldi`s. The sums and differences
are 64-bit, of whose low 32 bits two make a doubleword (`keyInputs`). `KCi`
is in `r8`, a rotation by one bit of the one before. Nothing depends on the
key but the data: only the count in `r9` decides the branches.
-/

@[expose] public section

namespace VG.Impl.Seed.PPC64LE

open VG.PPC64LE VG.Impl.Aes.PPC64LE VG.Impl.VBlocks.PPC64LE

/-- A round's inputs of `G` to `r10`, `Ki1`'s in the high half. -/
def keyInputs : List Instr :=
  [shrI .r10 .r6 32, shrI .r11 .r7 32, .add .r10 .r10 .r11, .sub .r10 .r10 .r8, .lsr .w .r10 .r10 0,
   .sub .r11 .r6 .r7, .add .r11 .r11 .r8, .lsl .r11 .r11 32, .logic .or .r10 .r10 .r11, .rotr .w .r8 .r8 31]

/-- The two rounds' round keys to the schedule at `r4`, which moves on, and
the steps left in `r9`. -/
def keyPair : List Instr :=
  keyInputs ++ [.mtvsrd .v0 .r10, rorI .r6 .r6 8] ++ keyInputs ++ [.mtvsrd .v1 .r10, rorI .r7 .r7 56] ++
  [vperm .v0 .v0 .v1 .v5] ++ gV ++ [.li .r11 0, .stxvd2x .v0 .r4 .r11, .addi .r4 .r4 16, .subi .r9 .r9 1]

/-- The key to `r6 = Key0 || Key1` and `r7 = Key2 || Key3`, `KC1` to `r8` and
the count to `r9`. -/
def keyLoad : List Instr :=
  [.li .r9 0, .loadRev .d .r6 .r3 .r9, .li .r9 8, .loadRev .d .r7 .r3 .r9, .lis .r8 0x9E37, .ori .r8 .r8 0x79B9, .li .r9 8]

def expandKey : Prog isa :=
  .seq (.block tableAddr) (.seq (.block (loadTbls tableSym tableWords 2 [.v5] ++ loadConsts ++ keyLoad))
    (.loop (.block keyPair) (.nonzero .d .r9)))

end VG.Impl.Seed.PPC64LE
