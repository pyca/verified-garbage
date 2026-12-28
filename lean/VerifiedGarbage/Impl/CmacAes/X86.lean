module

public import VerifiedGarbage.Impl.Aes.X86.Callee
public import VerifiedGarbage.Impl.Aes.X86.Chain

/-!
# AES-CMAC: x86 (32-bit) implementation

`vg_cmac_aes_subkeys(schedule, rounds, subkeys, scratch)`,
`vg_cmac_aes_update(schedule, rounds, state, data, n, scratch)` and
`vg_cmac_aes_finalize(key, rounds, state, last, last_len, scratch)`, every argument on the
stack (cdecl), composed of calls of the verified `vg_aes_ctr32_to`, one block
at a time: with a counter block `X` and a zero data block, it leaves
`CIPH_K(X)` in the data block.

Each call pushes the seven arguments of `vg_aes_ctr32_to` (`schedule`,
`rounds`, the counter block, the data block, `n = 1`, the working space and
the data block again, as the destination, last to first) in a frame of its
own, popped (into `eax`) when it returns: with the return address the call
stores, it uses the 32 bytes below `esp`. The
callee preserves `ebx`, `esi`, `edi` and `ebp`; our caller's values of the
first three are saved in the scratch buffer, and no instruction writes `ebp`.

The scratch buffer (2176 bytes): `[0, 2048)` is the working space of
`vg_aes_ctr32_to`, `[2048, 2064)` the counter block, `[2064, 2080)` our
caller's `ebx`, `esi` and `edi` (the last word unused), and `[2080, 2084)` the pointer to
the next block during `update`'s calls.

* `subkeys` computes `L = CIPH_K(0)` into the first block of `subkeys`, and
  doubles it there (`K1`) and into the second block (`K2`): the block as a
  big-endian 128-bit integer in `eax:ecx:edx:esi`, shifted left by one bit
  (`add r, r`), and XORed with `0x87` masked by the bit shifted out.
* `update` keeps only the pointer to the next block across the calls, in
  the scratch buffer (the call's seven arguments take every other register),
  and reloads its other arguments from the stack; it stops when the pointer
  reaches `data + 16 n`. Each block, the counter block is `C ⊕ Mᵢ`
  and the state, zeroed, receives `CIPH_K(C ⊕ Mᵢ)`. Over an implementation
  of `vg_aes_ctr32_to` whose cipher it can run in place (`Chain.of`: AES-NI
  and SSSE3) it makes no call (`updateChain`): the keys are set up once, the
  chaining value stays in `xmm0` for all the blocks, loaded from the state
  once and stored once, and each block is XORed into it and enciphered
  there.
* `finalize` forms `Mₙ` in the counter block: `Mₙ* ⊕ K1` for a complete
  block, else `Mₙ*` copied a byte at a time onto zeros, `0x80` after it, and
  XORed with `K2`. It XORs in the chaining value and calls `vg_aes_ctr32_to`
  last.

Only the pointers, `rounds`, `n` and `last_len` can affect timing: the
branches are on `n` and `last_len`, and the doubling is masked.
-/

@[expose] public section

namespace VG.Impl.CmacAes.X86

open VG.X86

/-- `[b + d]` -/
def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-- The stack argument `i` (from 0), `[esp + 4 + 4 i]`. -/
def argOp (i : Nat) : Src := .mem (at_ .esp (4 + 4 * i))

/-- The offset of the counter block in the scratch buffer. -/
def cOff : Nat := 2048

/-- The callee-saved registers, and where they are saved in the scratch buffer:
`ebx`, `esi` and `edi` (`2076` is unused), since no instruction writes `ebp`. -/
def saved : List (Reg × Nat) := [(.ebx, 2064), (.esi, 2068), (.edi, 2072)]

/-- Save them, with the scratch buffer in `eax`. -/
def save : List Instr := saved.map fun (r, d) => .store (at_ .eax d) r

/-- Restore them, with the scratch buffer (the stack argument `i`) loaded into `eax`. -/
def restore (i : Nat) : List Instr := .mov .eax (argOp i) :: saved.map fun (r, d) => .mov r (.mem (at_ .eax d))

/-- The call of `vg_aes_ctr32_to(eax, ecx, edx, ebx, edi, w, ebx)`, in
place, its arguments pushed last to first. -/
def ctrCall (c : Impl.Aes.X86.Ctr32) (w : Reg := .ebp) : Prog isa :=
  .frame (.push [.ebx, w, .edi, .ebx, .edx, .ecx, .eax]) (.call c.name c.code) (.pop .eax 7)

/-- The arguments of `vg_aes_ctr32_to` but the data block (`ebx`) and the
working space (`w`): the schedule and the rounds (our stack arguments 0
and 1), the counter block in the scratch buffer and `n = 1`. -/
def ctrArgs (w : Reg := .ebp) : List Instr :=
  [.mov .eax (argOp 0), .mov .ecx (argOp 1), .mov .edx (.reg w), .alu .add .edx (.imm (BitVec.ofNat 32 cOff)),
   .mov .edi (.imm 1)]

/-- The four words at `pb + pd` and `qb + qd` XORed into `cb + cd`, with
`eax` and `ecx`. -/
def xor4 (pb qb cb : Reg) (pd qd cd : Nat) : List Instr :=
  (List.range 4).flatMap fun i =>
    [.mov .eax (.mem (at_ pb (pd + 4 * i))), .mov .ecx (.mem (at_ qb (qd + 4 * i))), .alu .xor .eax (.reg .ecx),
     .store (at_ cb (cd + 4 * i)) .eax]

/-- The block at `b + d` zeroed, with `eax`. -/
def zero4 (b : Reg) (d : Nat) : List Instr :=
  .mov .eax (.imm 0) :: (List.range 4).map fun i => .store (at_ b (d + 4 * i)) .eax

/-! ## `vg_cmac_aes_subkeys` -/

/-- Saves the registers, keeps `subkeys` in `ebx` and the scratch buffer in
`esi`, zeroes the counter block and the first block of `subkeys`, and sets
up the arguments of `vg_aes_ctr32_to`. -/
def subkeysPre : List Instr :=
  [.mov .eax (argOp 3)] ++ save ++ [.mov .esi (.reg .eax), .mov .ebx (argOp 2)] ++ zero4 .esi cOff ++
    zero4 .ebx 0 ++ ctrArgs .esi

/-- The block at `ebx + src`, doubled (`VG.Spec.Cmac.dbl 16`), to `ebx + dst`:
its four words, byte-reversed, shifted left one bit together through the
carry (`add`, then `adc` from the lowest word up), and `0x87` XORed into the
lowest word if the top bit was set (`sbb edi, edi`, all ones then). -/
def dbl (src dst : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ebx src)), .mov .ecx (.mem (at_ .ebx (src + 4))), .mov .edx (.mem (at_ .ebx (src + 8))),
   .mov .esi (.mem (at_ .ebx (src + 12))), .bswap .eax, .bswap .ecx, .bswap .edx, .bswap .esi,
   .alu .add .esi (.reg .esi), .alu .adc .edx (.reg .edx), .alu .adc .ecx (.reg .ecx), .alu .adc .eax (.reg .eax),
   .alu .sbb .edi (.reg .edi), .alu .and .edi (.imm 0x87), .alu .xor .esi (.reg .edi),
   .bswap .eax, .bswap .ecx, .bswap .edx, .bswap .esi,
   .store (at_ .ebx dst) .eax, .store (at_ .ebx (dst + 4)) .ecx, .store (at_ .ebx (dst + 8)) .edx,
   .store (at_ .ebx (dst + 12)) .esi]

/-- `K1` over `L`, `K2` after it, and the saved registers restored. -/
def subkeysPost : List Instr := dbl 0 0 ++ dbl 0 16 ++ restore 3

def subkeys (c : Impl.Aes.X86.Ctr32) : Prog isa := .seq (.block subkeysPre) (.seq (ctrCall c .esi) (.block subkeysPost))

/-! ## `vg_cmac_aes_update` -/

/-- Saves the registers, and the pointer to the first block in `esi`; ZF is
set if there are no blocks. -/
def setup : List Instr :=
  [.mov .eax (argOp 5)] ++ save ++ [.mov .esi (argOp 3), .mov .eax (argOp 4), .alu .test .eax (.reg .eax)]

/-- Where `update` keeps the pointer to the next block across a call. -/
def pOff : Nat := 2080

/-- The counter block `C ⊕ Mᵢ` (the state at `ebx`, the block at `esi`), the
state zeroed, the pointer to the block saved, and the arguments of
`vg_aes_ctr32_to`, the working space in `esi`. -/
def chainIn : List Instr :=
  [.mov .ebx (argOp 2), .mov .edi (argOp 5)] ++ xor4 .ebx .esi .edi 0 0 cOff ++ zero4 .ebx 0 ++
    [.store (at_ .edi pOff) .esi, .mov .esi (.reg .edi)] ++ ctrArgs .esi

/-- On to the next block; ZF is set once `esi` reaches `data + 16 n`. -/
def advance : List Instr :=
  [.alu .add .esi (.imm 16), .mov .eax (argOp 4), .alu .add .eax (.reg .eax), .alu .add .eax (.reg .eax),
   .alu .add .eax (.reg .eax), .alu .add .eax (.reg .eax), .alu .add .eax (argOp 3), .alu .cmp .esi (.reg .eax)]

/-- The pointer to the block reloaded, and on to the next block. -/
def reload : List Instr := [.mov .eax (argOp 5), .mov .esi (.mem (at_ .eax pOff))] ++ advance

/-- One block. -/
def body (c : Impl.Aes.X86.Ctr32) : Prog isa := .seq (.block chainIn) (.seq (ctrCall c .esi) (.block reload))

/-- The chaining by calls of `c`, a block a call. -/
def updateCalls (c : Impl.Aes.X86.Ctr32) : Prog isa :=
  .seq (.block setup) (.seq (.ite .e (.block []) (.loop (body c) .ne)) (.block (restore 5)))

/-- The chaining around a chain (`Impl/Aes/X86/Chain.lean`), the chaining value
in `xmm0` for all the blocks. It uses no stack, and of the scratch buffer only
what the chain writes and the 16 bytes where it saves the registers. -/
def updateChain (c : Impl.Aes.X86.Chain) : Prog isa :=
  .seq (.block setup) (.seq (.ite .e (.block []) (c.mid Impl.Aes.X86.Chain.cmac)) (.block (restore 5)))

/-- `vg_cmac_aes_update` over `c`: the chaining around its chain if it has one
(`Chain.choose`); otherwise the chaining by calls of `c`. -/
def update (c : Impl.Aes.X86.Ctr32) : Prog isa :=
  Impl.Aes.X86.Chain.choose c.name updateChain (updateCalls c)

/-! ## `vg_cmac_aes_finalize` -/

/-- Saves the registers, keeps the scratch buffer in `esi`; ZF is set if
`last_len` is 16. -/
def finSave : List Instr :=
  [.mov .eax (argOp 5)] ++ save ++ [.mov .esi (.reg .eax), .mov .ecx (argOp 4), .alu .cmp .ecx (.imm 16)]

/-- `Mₙ = Mₙ* ⊕ K1` (`K1` at `key + 240`), for a complete last block. -/
def full : List Instr := [.mov .ebx (argOp 3), .mov .edx (argOp 0)] ++ xor4 .ebx .edx .esi 0 240 cOff

/-- The counter block zeroed, `edi` pointing at it, `esi` at the last bytes
and `ecx` their number; ZF is set if there are none. -/
def zero : List Instr :=
  zero4 .esi cOff ++ [.mov .edi (.reg .esi), .alu .add .edi (.imm (BitVec.ofNat 32 cOff)), .mov .esi (argOp 3),
    .mov .ecx (argOp 4), .alu .test .ecx (.reg .ecx)]

/-- The `ecx` (nonzero) bytes at `esi` copied to `edi`, advancing both. -/
def copy : Prog isa :=
  .loop (.block [.movzx8 .eax (at_ .esi 0), .store8 (at_ .edi 0) .al, .alu .add .esi (.imm 1),
    .alu .add .edi (.imm 1), .alu .sub .ecx (.imm 1)]) .ne

/-- `0x80` after the bytes (at `edi`), the scratch buffer back in `esi`, and
the block XORed with `K2` (at `key + 256`). -/
def padK2 : List Instr :=
  [.mov .eax (.imm 0x80), .store8 (at_ .edi 0) .al, .mov .edx (argOp 0), .mov .esi (argOp 5)] ++
    xor4 .esi .edx .esi cOff 256 cOff

/-- `Mₙ = K2 ⊕ (Mₙ* ‖ 10ʲ)`, for a partial last block (`last_len < 16`). -/
def partialBlock : Prog isa :=
  .seq (.block zero) (.seq (.ite .e (.block []) copy) (.block padK2))

/-- The counter block `C ⊕ Mₙ` (the state at `ebx`), the state zeroed, and
the arguments of `vg_aes_ctr32_to`. -/
def finArgs : List Instr :=
  [.mov .ebx (argOp 2)] ++ xor4 .esi .ebx .esi cOff 0 cOff ++ zero4 .ebx 0 ++ ctrArgs .esi

/-- Everything before the call. -/
def finPre : Prog isa :=
  .seq (.block finSave) (.seq (.ite .e (.block full) partialBlock) (.block finArgs))

def finalize (c : Impl.Aes.X86.Ctr32) : Prog isa := .seq finPre (.seq (ctrCall c .esi) (.block (restore 5)))

end VG.Impl.CmacAes.X86
