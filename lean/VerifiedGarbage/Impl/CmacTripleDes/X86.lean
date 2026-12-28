module

public import VerifiedGarbage.Impl.CmacTripleDes.X86.Round
public import VerifiedGarbage.Impl.TripleDes.X86.Block

/-!
# TDEA-CMAC (3DES-CMAC): x86 (32-bit) implementation

`vg_cmac_triple_des_init(key, key_len, out, scratch)`,
`vg_cmac_triple_des_update(schedule, state, data, n, scratch)` and
`vg_cmac_triple_des_finalize(key, state, last, last_len, scratch)`, every argument on the
stack (cdecl). Each encrypts a block in place by calling Triple DES's block
function, `vg_triple_des_encrypt_block` (`blockCall`, `Impl/TripleDes/X86/Block.lean`:
CMAC's `block`, `X86/Round.lean`, on the 8 bytes at its second argument), with
the key schedule at `esi` and the scratch buffer, reloaded from the stack,
as its working space. The functions save our caller's `ebx`, `esi`, `edi` and
`ebp` in the scratch buffer, and reload their arguments from the stack.

The scratch buffer: bytes `[0, 84)` and `[128, 144)` are the block
function's (its slots, and the registers it keeps); `[84, 100)` hold our
caller's `ebx`, `esi`, `edi` and `ebp`; `[100, 124)` are `init`'s three DES
keys (each as its high and low words); and `[136, 144)` `finalize`'s last
block `Mₙ`, until it is chained.

* `init` reads the three DES keys (the third is the first for a 16-byte
  key), writes their round keys (`roundKeys`, 128 bytes each) to `out`
  (`edi`, advancing), and then encrypts the zero block with them, at
  `out + 384` (`L`), and doubles it twice, as a 64-bit integer: shifted left by one bit (`add r,
  r`), and XORed with `0x1b` masked by the bit shifted out.
* `update` keeps the data pointer in `edi` and the blocks left in `ebx`,
  which the block function keeps, and stores `C ⊕ Mᵢ` to the state, which
  the block function encrypts in place.
* `finalize` forms `Mₙ` in `eax:edx` as little-endian words: `Mₙ* ⊕ K1` for
  a complete block, else `Mₙ*` copied a byte at a time onto zeros, `0x80`
  after it, and XORed with `K2`.

Only the pointers, `key_len`, `n` and `last_len` can affect timing: the
branches are on them and on counters, and the doubling is masked.
-/

@[expose] public section

namespace VG.Impl.CmacTripleDes.X86

open VG.X86

/-- `[esp + d]`: on entry, the argument `d / 4 - 1`. -/
def stk (d : Nat) : Src := .mem (at_ .esp d)

/-- Our caller's callee-saved registers, and where they are saved (`ebp`
the base of the restore, last). -/
def saved : List (Reg × Nat) := [(.ebx, 84), (.esi, 88), (.edi, 92), (.ebp, 96)]

/-- Saves the registers to the scratch buffer at `eax`. -/
def save : List Instr := saved.map fun (r, d) => .store (at_ .eax d) r

/-- Restores the registers from the scratch buffer, its address loaded into
`eax` from the stack argument at `[esp + d]`. -/
def restore (d : Nat) : List Instr := .mov .eax (stk d) :: saved.map fun (r, o) => .mov r (.mem (at_ .eax o))

/-- `vg_triple_des_encrypt_block` (`Impl.TripleDes.X86.encryptBlock`) on the
block at `ecx`, in place, with the key schedule at `edx` and the working
space at `eax`, pushed as its arguments. It keeps `ebx`, `esi`, `edi` and
`ebp`, and writes only bytes `[0, 84)` and `[128, 144)` of the working space. -/
def blockCall : Prog isa :=
  .frame (.push [.eax, .ecx, .edx]) (.call "vg_triple_des_encrypt_block" Impl.TripleDes.X86.encryptBlock) (.pop .eax 3)

/-! ## `vg_cmac_triple_des_init` -/

/-- The word at `[ecx + d]`, byte-reversed, to `[esi + o]`. -/
def keyWord (d o : Nat) : List Instr := [.mov .eax (.mem (at_ .ecx d)), .bswap .eax, .store (at_ .esi o) .eax]

/-- Saves the registers, and the three DES keys to `[esi]`, the scratch
buffer's byte 100 (`K3` is `K1` if `key_len` is 16), with `edi` pointing at
`out` and `edx` counting them. -/
def initPre : Prog isa :=
  .seq (.block ([.mov .eax (stk 16)] ++ save ++ [.mov .esi (.reg .eax), .alu .add .esi (.imm 100),
      .mov .ecx (stk 4)] ++ keyWord 0 0 ++ keyWord 4 4 ++ keyWord 8 8 ++ keyWord 12 12 ++
      [.mov .eax (stk 8), .alu .cmp .eax (.imm 16)]))
    (.seq (.ite .e (.block [.mov .eax (.mem (at_ .ecx 0)), .mov .edx (.mem (at_ .ecx 4))])
        (.block [.mov .eax (.mem (at_ .ecx 16)), .mov .edx (.mem (at_ .ecx 20))]))
      (.block [.bswap .eax, .bswap .edx, .store (at_ .esi 16) .eax, .store (at_ .esi 20) .edx,
        .mov .edi (stk 12), .mov .edx (.imm 3)]))

/-- The round keys of the DES key at `[esi]` to `[edi]`, and on to the next. -/
def keysBody : List Instr :=
  roundKeys ++ [.alu .add .edi (.imm 128), .alu .add .esi (.imm 8), .alu .sub .edx (.imm 1)]

/-- The block in `eax:edx`, doubled (`VG.Spec.Cmac.dbl 8`), and stored at
`[edi + d]` (as bytes). -/
def dbl (d : Nat) : List Instr :=
  [.mov .ecx (.reg .eax), .shift .shr .ecx 31, .mov .ebx (.imm 0), .alu .sub .ebx (.reg .ecx),
   .alu .and .ebx (.imm 0x1b), .mov .ecx (.reg .edx), .shift .shr .ecx 31, .alu .add .eax (.reg .eax),
   .alu .or .eax (.reg .ecx), .alu .add .edx (.reg .edx), .alu .xor .edx (.reg .ebx),
   .mov .ecx (.reg .eax), .bswap .ecx, .store (at_ .edi d) .ecx, .mov .ecx (.reg .edx), .bswap .ecx,
   .store (at_ .edi (d + 4)) .ecx]

/-- The zero block at `out + 384`, and the arguments of its encryption in
place: the schedule (`out`) in `edx`, the block in `ecx` and the working
space (the scratch buffer) in `eax`. -/
def initMid : List Instr :=
  [.mov .ecx (stk 12), .alu .add .ecx (.imm 384), .mov .eax (.imm 0), .store (at_ .ecx 0) .eax,
   .store (at_ .ecx 4) .eax, .mov .edx (stk 12), .mov .eax (stk 16)]

/-- `L`, from `out + 384`, as a big-endian integer into `eax:edx`, with `edi`
pointing there. -/
def initL : List Instr :=
  [.mov .edi (stk 12), .alu .add .edi (.imm 384), .mov .eax (.mem (at_ .edi 0)), .mov .edx (.mem (at_ .edi 4)),
   .bswap .eax, .bswap .edx]

def init : Prog isa :=
  .seq initPre (.seq (.loop (.block keysBody) .ne)
    (.seq (.block initMid) (.seq blockCall (.block (initL ++ dbl 0 ++ dbl 8 ++ restore 16)))))

/-! ## `vg_cmac_triple_des_update` -/

/-- Saves the registers and loads the arguments: the key schedule in `esi`,
the data in `edi` and the number of blocks in `ebx`; ZF is set if there are
none. -/
def updPre : List Instr :=
  [.mov .eax (stk 20)] ++ save ++
  [.mov .esi (stk 4), .mov .edi (stk 12), .mov .ebx (stk 16), .alu .cmp .ebx (.imm 0)]

/-- `C ⊕ Mᵢ` to the state, and the arguments of its encryption in place: the
key schedule in `edx`, the state in `ecx` and the working space in `eax`. -/
def chainIn : List Instr :=
  [.mov .ecx (stk 8), .mov .eax (.mem (at_ .ecx 0)), .mov .edx (.mem (at_ .ecx 4)),
   .alu .xor .eax (.mem (at_ .edi 0)), .alu .xor .edx (.mem (at_ .edi 4)), .store (at_ .ecx 0) .eax,
   .store (at_ .ecx 4) .edx, .mov .edx (.reg .esi), .mov .eax (stk 20)]

/-- On to the next block (ZF is set when none are left). -/
def chainOut : List Instr := [.alu .add .edi (.imm 8), .alu .sub .ebx (.imm 1)]

def updBody : Prog isa := .seq (.block chainIn) (.seq blockCall (.block chainOut))

def update : Prog isa :=
  .seq (.block updPre) (.seq (.ite .e (.block []) (.loop updBody .ne)) (.block (restore 20)))

/-! ## `vg_cmac_triple_des_finalize` -/

/-- `Mₙ = Mₙ* ⊕ K1` (`K1` at `esi + 384`) into `eax:edx`, for a complete last block. -/
def full : List Instr :=
  [.mov .ecx (stk 12), .mov .eax (.mem (at_ .ecx 0)), .mov .edx (.mem (at_ .ecx 4)),
   .alu .xor .eax (.mem (at_ .esi 384)), .alu .xor .edx (.mem (at_ .esi 388))]

/-- The scratch buffer's bytes `[136, 144)` zeroed, with `edi` pointing at
them, `ecx` at the last bytes and `edx` counting them; ZF is set if
`last_len` is 0. -/
def zero : List Instr :=
  [.mov .edi (stk 20), .alu .add .edi (.imm 136), .mov .eax (.imm 0), .store (at_ .edi 0) .eax,
   .store (at_ .edi 4) .eax, .mov .ecx (stk 12), .mov .edx (stk 16), .alu .cmp .edx (.imm 0)]

/-- The `edx` (nonzero) bytes at `ecx` copied to `edi`, advancing both. -/
def copy : Prog isa :=
  .loop (.block [.movzx8 .eax (at_ .ecx 0), .store8 (at_ .edi 0) .al, .alu .add .ecx (.imm 1),
    .alu .add .edi (.imm 1), .alu .sub .edx (.imm 1)]) .ne

/-- `0x80` after the bytes (at `edi`), and the block XORed with `K2` (at
`esi + 392`) into `eax:edx`. -/
def padK2 : List Instr :=
  [.mov .eax (.imm 0x80), .store8 (at_ .edi 0) .al, .mov .edx (stk 20), .mov .eax (.mem (at_ .edx 136)),
   .mov .edx (.mem (at_ .edx 140)), .alu .xor .eax (.mem (at_ .esi 392)), .alu .xor .edx (.mem (at_ .esi 396))]

/-- `Mₙ = K2 ⊕ (Mₙ* ‖ 10ʲ)` into `eax:edx`, for a partial last block (`last_len < 8`). -/
def partialBlock : Prog isa :=
  .seq (.block zero) (.seq (.ite .e (.block []) copy) (.block padK2))

/-- Saves the registers and sets them up; `Mₙ` into `eax:edx`. -/
def finPre : Prog isa :=
  .seq (.block ([.mov .eax (stk 20)] ++ save ++
      [.mov .esi (stk 4), .mov .eax (stk 16), .alu .cmp .eax (.imm 8)]))
    (.ite .e (.block full) partialBlock)

/-- `C ⊕ Mₙ` to the state, and the arguments of its encryption in place: the
key schedule in `edx`, the state in `ecx` and the working space in `eax`. -/
def finMid : List Instr :=
  [.mov .ecx (stk 8), .alu .xor .eax (.mem (at_ .ecx 0)), .alu .xor .edx (.mem (at_ .ecx 4)),
   .store (at_ .ecx 0) .eax, .store (at_ .ecx 4) .edx, .mov .edx (.reg .esi), .mov .eax (stk 20)]

def finalize : Prog isa := .seq finPre (.seq (.block finMid) (.seq blockCall (.block (restore 20))))

end VG.Impl.CmacTripleDes.X86
