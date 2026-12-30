module

public import VerifiedGarbage.Impl.Camellia.PPC64LE.Modes

/-!
# Camellia ECB on PPC64LE

`ecb d(schedule = r3, rounds = r4, data = r5, n = r6, scratch = r7)`:
`vg_camellia_ecb_encrypt` and `vg_camellia_ecb_decrypt`, with four slots of
the stack in which they save the return address and the caller's `r28`, `r30`
and `r31`. The blocks are transformed in place, eight at a time while eight
are left and then one at a time, by the modes' calls (`call8`, `call1`),
which take the data pointer in `r5` as they do the modes' buffer. They keep
`r5`, `r3`, the number of rounds in `r28`, the blocks left in `r30` and the
scratch buffer's address in `r31`.
-/

@[expose] public section

namespace VG.Impl.Camellia.PPC64LE

open VG.PPC64LE
open VG.Impl.Modes.PPC64LE (mov)
open VG.Spec.Camellia (Direction)

/-- ECB's working space, in slots. -/
def ecbSlots : Nat := 4

/-- The return address and the caller's `r28`, `r30` and `r31` to the scratch
buffer; the number of rounds to `r28`, `n` to `r30` and the scratch buffer's
address to `r31`. -/
def ecbEntry : List Instr :=
  [.mflr .r0, .store .d .r0 .r7 0, .store .d .r28 .r7 8, .store .d .r30 .r7 16, .store .d .r31 .r7 24,
   mov .r28 .r4, mov .r30 .r6, mov .r31 .r7]

/-- The return address and the caller's registers restored. -/
def ecbExit : List Instr :=
  [.load .d .r28 .r31 8, .load .d .r30 .r31 16, .load .d .r0 .r31 0, .load .d .r31 .r31 24, .mtlr .r0]

/-- The groups of eight blocks left, to `r4`. -/
def groupsLeft : Instr := .lsr .d .r4 .r30 3

def ecb (d : Direction) : Prog isa :=
  .seq (.block (ecbEntry ++ [groupsLeft]))
    (.seq (.ite (.zero .d .r4) (.block [])
        (.loop (.seq (call8 d) (.block [.addi .r5 .r5 128, .subi .r30 .r30 8, groupsLeft])) (.nonzero .d .r4)))
      (.seq (.ite (.zero .d .r30) (.block [])
          (.loop (.seq (call1 d) (.block [.addi .r5 .r5 16, .subi .r30 .r30 1])) (.nonzero .d .r30)))
        (.block ecbExit)))

end VG.Impl.Camellia.PPC64LE
