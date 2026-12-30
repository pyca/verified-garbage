module

public import VerifiedGarbage.Impl.Sm4.PPC64LE.Layers
public import VerifiedGarbage.Spec.Sm4

/-!
# The SM4 key schedule on PPC64LE

`expandKey(key = r3, schedule = r4, scratch = r5)`: `vg_sm4_expand_key`'s
code, on vector registers (`Layers.lean`): one group of four copies of the
key, whose words start as `MK ⊕ FK`, with `L'` for `L` and `CK` for the round
keys, both from the static `keySym`. After every four rounds the state's
words are the schedule's next four, which move through `r10`. It does not
use the scratch buffer.

`r3`, `r4` (the schedule), `r9` (the rounds left, by fours), `r11` (offsets)
and the static's address in `r12` are all it addresses or counts with; no
address and no branch depends on anything secret.

`vg_sm4_expand_key` and `vg_sm4_gcm_init` call it as one function,
`vg_sm4_expand_key_core` (`expandKeyCall`, `Impl/Sm4Gcm/PPC64LE.lean`).
-/

@[expose] public section

namespace VG.Impl.Sm4.PPC64LE

open VG.PPC64LE VG.Impl.VBlocks.PPC64LE

/-- Word `i` of `FK`, then `CK`. -/
def keyConst (i : Nat) : BitVec 32 := if i < 4 then Spec.Sm4.fk.getD i 0 else Spec.Sm4.ck (i - 4)

/-- `FK` and `CK`, two words to a doubleword, the first the most significant. -/
def keyWords : List (BitVec 64) := (List.range 18).map fun i => keyConst (2 * i) ++ keyConst (2 * i + 1)

def keySym : String := "VG_SM4_PPC64LE_KEY"

/-- The statics' addresses, into `r10` and `r12`. -/
def keyAddr : List Instr := [.mflr .r0, .adrSym .r10 tableSym, .adrSym .r12 keySym, .mtlr .r0]

/-- `MK ⊕ FK` in group 0, and the loop's offset and count. -/
def keyHead : List Instr :=
  loadTables ++ setRots .key ++ loadGroup .r3 (fun _ => 0) 0 ++
  [.li .r11 0, .lxvd2xTbl .v16 .r12 .r11 keySym keyWords] ++
  (List.range 4).flatMap (fun w => [.vop (.splat true .v17 .v16 w), vxor (xr w) (xr w) (.v .v17)]) ++
  [.li .r11 16, .li .r9 8]

/-- The four new round keys to the schedule at `r4`. -/
def extract : List Instr :=
  (List.range 4).flatMap fun w => [vmov (.v .v0) (xr w), .mfvsrd .r10 .v0, .store .w .r10 .r4 (4 * w)]

/-- Four rounds of the key schedule, and their round keys to the schedule. -/
def keyBody : List Instr :=
  [.lxvd2xTbl .v16 .r12 .r11 keySym keyWords] ++ rounds4 1 .key id ++ extract ++
  [.addi .r4 .r4 16, .addi .r11 .r11 16, .subi .r9 .r9 1]

def expandKey : Prog isa :=
  .seq (.block keyAddr) (.seq (.block keyHead) (.loop (.block keyBody) (.nonzero .d .r9)))

/-- The slot of `vg_sm4_expand_key`'s working space that keeps the return
address, past the code's 48 (`slots`): 50 slots in all, a 16-byte
multiple. -/
def keyLr : Nat := slots

/-- `vg_sm4_expand_key`'s body: a call of `vg_sm4_expand_key_core`
(`expandKey`), which `vg_sm4_gcm_init` calls too, with the return address
kept in the working space's slot `keyLr` (at `r5`, which `expandKey` does not
write). -/
def expandKeyCall : Prog isa :=
  .seq (.block [.mflr .r0, .store .d .r0 .r5 (8 * keyLr)])
    (.seq (.call "vg_sm4_expand_key_core" expandKey) (.block [.load .d .r0 .r5 (8 * keyLr), .mtlr .r0]))

end VG.Impl.Sm4.PPC64LE
