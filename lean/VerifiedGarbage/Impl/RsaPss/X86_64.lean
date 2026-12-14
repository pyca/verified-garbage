module

public import VerifiedGarbage.Impl.RsaPss.X86_64.Buffers
public import VerifiedGarbage.Impl.Pbkdf2.Md.X86_64
public import VerifiedGarbage.Impl.Mgf1.X86_64.Table

/-!
# RSASSA-PSS (RFC 8017 §8.1, EMSA-PSS §9.1) on x86-64

`sign` and `verify`, for a Merkle–Damgård hash function `H` (an
`Impl.Pbkdf2.Md.X86_64.Hash`: MD5, SHA-1, SHA-224, SHA-256 or the SHA-512
family) as both the hash function and MGF1's, calling `H`'s compression
function and streaming `init`, and the RSA operation: the private-key
operation checked against `e` (`vg_rsa_private_checked`) when signing, the
public-key operation within BoringSSL's limits (`vg_rsa_public_checked`) when
verifying.

Everything runs in a frame of `frameBytes` bytes: at `rsp`, the stack
arguments of the RSA operation; then the slots, which hold the arguments,
the values computed from the public key and the counters of the loops (the
callees keep no caller-saved register), and our caller's `rbx`, `rbp` and
`r12`, which the hash function's length field and digest code (`P.len`,
`P.out`) use. The first 8192 bytes of `scratch` are ours (`oCW`, …); the
RSA operation gets the rest.

## Hashing a message of secret length (`ctHash`)

The message is the first `ℓ` bytes (`ℓ` in the slot `sL`) of the buffer
`Y` (`scratch + oY`), whose bytes after it are zero up to `nbm` blocks
(`nbm` in `sNb`), with `ℓ + 1 + L ≤ nbm B`. The code depends only on `nbm`,
never on `ℓ`, which verification computes from the signature:

1. `init` sets the hash value to the initial one;
2. `0x80` is ORed into byte `i` of `Y` under the mask of `i = ℓ`, for every
   `i < nbm B`;
3. `P.len` writes the length field of `ℓ` to `scratch + oLen`, and it is
   ORed into the last `L` bytes of block `b` under the mask of
   `b = ⌊(ℓ + L) / B⌋`, the last block of the padded message, for every
   `b < nbm`;
4. every block `b < nbm` is compressed, and the hash value is copied to
   `scratch + oSel` under the mask of `b = ⌊(ℓ + L) / B⌋`;
5. `P.out` writes the digest of that hash value to `scratch + oDig`.

## MGF1 (`mgfXor`)

With `DB` at `scratch + oEm + lo` (`sEb`), `dbLen` bytes (`sDb`), and `H`
after it: `Impl.Mgf1.X86_64`'s MGF1 with the streaming functions of the
table of `MdHash` (`mgfRound`): for each counter `c`, the digest of
`H ‖ I2OSP(c, 4)`, whose first `min(hLen, dbLen - c hLen)` bytes are XORed
into `DB` at `c hLen`.

## The encoding's parameters (`params`)

From `n`'s first byte `n₀`: `n₀ = 0` makes the modulus invalid (both
operations refuse it); otherwise `v = smear(n₀ >> 1)` (every bit below the
top one of `n₀ >> 1`, by three shifts and ORs) is `0xFF >> z` for
`z = 8 emLen - emBits`, unless it is zero (`n₀ = 1`), in which case
`emLen = k - 1` (`lo = 1`) and the mask is `0xFF`.

## Signing

The checks (`n₀ ≠ 0`, `emLen ≥ hLen + 2`, `emLen - hLen - 2 ≥ sLen`) fail
with zeros to `out` and 0. Then `Y = 0⁸ ‖ mHash ‖ salt` is hashed into
`H`; `EM = 0^lo ‖ 0…0 ‖ 0x01 ‖ salt ‖ H ‖ 0xbc` is written to
`scratch + oEm`; MGF1 masks `DB`; its top bits are cleared; and
`vg_rsa_private_checked` is called on it, whose result is ours.

## Verifying

The public checks return 0. Then `vg_rsa_public_checked` writes the
signature's RSAVP1 (or zeros) to `scratch + oEm`, and everything after
depends only on public data: an accumulator `acc` ORs together every
byte or value that is nonzero exactly when a check fails (the leading
zero byte, `0xbc`, the top bits of `maskedDB`); MGF1 unmasks `DB`; the first
nonzero byte of `DB` is found by masks over all of it (`posScan`), and must
be `0x01`, with the salt after it of the expected length if one is. When that
length `sLen` is given and less than `dbLen`, the padding must instead end at
the public `pos = dbLen - sLen - 1`, so `prefixCheck` ORs into `acc` `DB`'s
first `pos` bytes, eight at a time, and `DB[pos] ⊕ 0x01` (`scanCheck`); and
since the length of `M' = 0⁸ ‖ mHash ‖ salt` is then public, `M'`, its `0x80`
and zeros fill only the `nbm` blocks it is hashed in, its length field is
copied to the last one, and every block is compressed with no masks
(`fixedSaltBack`, `fixedHash`). Otherwise `Y =
0⁸ ‖ mHash ‖ DB` is shifted left by `pos + 1` bytes after its first
`8 + hLen` (`shift`: ten passes, pass `j` moving every byte `2^j` bytes
under the mask of bit `j` of `pos + 1`), leaving `0⁸ ‖ mHash ‖ salt` and
zeros; it is hashed (`ctHash`), and the digest compared with `H`. The
result is 1 if `acc = 0`, computed without a branch.
-/

@[expose] public section

namespace VG.Impl.RsaPss.X86_64

open VG.X86_64
open VG.Impl.Pbkdf2.Md.X86_64 (Hash)

/-- `c₁; c₂; …`. -/
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [c] => c
  | c :: cs => .seq c (seqs cs)

/-- `[rsp + d]`. -/
def sp (d : Nat) : MemOp := { base := .rsp, disp := (d : Int) }

/-- `[b + i + d]`. -/
def ix (b i : Reg) (d : Nat := 0) : MemOp := { base := b, index := some i, disp := (d : Int) }

/-- `[b + d]`. -/
def at_ (b : Reg) (d : Nat := 0) : MemOp := { base := b, disp := (d : Int) }

/-! ## The frame -/

/-- The frame: the RSA operation's stack arguments (14 words) at `rsp`,
then the slots. `≡ 8 (mod 16)`, so that `rsp` is a multiple of 16 at the
calls. -/
def frameBytes : Nat := 392

def sOut : Nat := 128
def sK : Nat := 136
def sN : Nat := 144
def sE : Nat := 152
def sEl : Nat := 160
def sScr : Nat := 168
def sScrLen : Nat := 176
def sEb : Nat := 184
def sDb : Nat := 192
def sC : Nat := 200
def sLo : Nat := 208
def sL : Nat := 216
def sNb : Nat := 224
def sB : Nat := 232
def sFb : Nat := 240
def sCtr : Nat := 248
def sDone : Nat := 256
def sAcc : Nat := 264
def sPos : Nat := 272
def sAny : Nat := 280
def sSlen : Nat := 288
def sDig : Nat := 296
def sSig : Nat := 304
def sSalt : Nat := 312
def sSaltLen : Nat := 320
def sRbx : Nat := 328
def sRbp : Nat := 336
def sR12 : Nat := 344
def sJ : Nat := 352
def sA : Nat := 360
def sD : Nat := 368

/-- The function's stack argument `j`. -/
def arg (j : Nat) : MemOp := sp (frameBytes + 8 + 8 * j)

/-! ## Our part of `scratch` -/

/-- The compression function's working space (`so` bytes, less than 2048). -/
def oCW : Nat := 0
/-- The streaming state `init` sets: its first `N` bytes are the hash value. -/
def oSt : Nat := 2048
/-- The hash value selected after the last block. -/
def oSel : Nat := 2240
/-- The digest. -/
def oDig : Nat := 2304
/-- The length field. -/
def oLen : Nat := 2368
/-- `EM` (signing), or the signature's RSAVP1 (verifying): `k` bytes. -/
def oEm : Nat := 2560
/-- The message hashed by `ctHash`, and its padding: 2048 bytes. -/
def oY : Nat := 3584
/-- Where the RSA operation's working space starts. -/
def oRsa : Nat := 8192

/-! ## The tables

`encode` and `checkEncoding` take the hash function as a table of the
interface `MdHash` (`Spec/MdHashTable.lean`), their stack argument 2, and
MGF1's as a table of `MdHash` too, their stack argument
3. On entry they copy the words of the tables they use to slots (`hSlots`, `gSlots`,
in the part of the frame that only their callers use for the RSA
operation's arguments): the former's `init` (word 0), compression function
(word 3) and digest of a hash value (word 4), and later its digest length
(word 6, `hlSlot`), and the latter's `init`,
`update` and `finalize` and digest length (words 0, 1, 2 and 6). Each call
of one of them is indirect (`scall`: the slot into `r11`, then `call r11`,
of whichever of the functions the list names is at that address). -/

/-- The functions an indirect call of each of the functions of a table of
`MdHash` that the code calls may reach: for each of `init`, the compression
function and the digest, that function of every table of the interface. -/
structure MdFns where
  init : List (String × Prog isa)
  comp : List (String × Prog isa)
  dig : List (String × Prog isa)

/-- The slots of the tables' words. -/
def sIniH : Nat := 64
def sCmpH : Nat := 72
def sDigH : Nat := 80
def sIniG : Nat := 88
def sUpdG : Nat := 96
def sFinG : Nat := 104
def sDG : Nat := 112
/-- The digest length `hLen` of the table of `MdHash` (its word 6), in
`encode` and `checkEncoding`. -/
def sHl : Nat := 120

/-- The `MdHash` table's words 0, 3, 4 and 6 (the table at `r11`) to their
slots. -/
def hSlots : List Instr :=
  [.mov .rax (.mem (at_ .r11 0)), .store (sp sIniH) .rax, .mov .rax (.mem (at_ .r11 24)), .store (sp sCmpH) .rax,
    .mov .rax (.mem (at_ .r11 32)), .store (sp sDigH) .rax]

/-- `hLen`, word 6 of the table at `r11` (`hash`'s, our argument 2), to its
slot. `checkEncoding` copies it after copying in the encoding: before
it, the copy's loop would start 9 bytes later in the code. -/
def hlSlot : List Instr := [.mov .rax (.mem (at_ .r11 48)), .store (sp sHl) .rax]

/-- The MGF1 table's words 0, 1, 2 and 6 (the table at `r11`) to their
slots. -/
def gSlots : List Instr :=
  [.mov .rax (.mem (at_ .r11 0)), .store (sp sIniG) .rax, .mov .rax (.mem (at_ .r11 8)), .store (sp sUpdG) .rax,
    .mov .rax (.mem (at_ .r11 16)), .store (sp sFinG) .rax, .mov .rax (.mem (at_ .r11 48)), .store (sp sDG) .rax]

/-- The call of the function whose address is in the slot `s`, among `ts`. -/
def scall (s : Nat) (ts : List (String × Prog isa)) : Prog isa :=
  .seq (.block [.mov .r11 (.mem (sp s))]) (Code.icalls (.callr .r11) ts)

variable (f : MdFns)

variable (H : Hash)

/-- `log₂ B`. -/
def lgB : Nat := Nat.log2 H.P.B

/-- `d ← [scratch] + o`. -/
def scr (d : Reg) (o : Nat) : List Instr :=
  [.mov d (.mem (sp sScr)), .alu .add d (.imm (BitVec.ofNat 32 o))]

/-- `d ← -(a = b)`, from `a` (`rax` is used): all ones if `a = b`, zero
otherwise. -/
def eqMask (d a : Reg) (b : Src) : List Instr :=
  [.mov d (.reg a), .alu .xor d b, .alu .cmp d (.imm 1), .alu .sbb d (.reg d)]

/-- `add r8, 1; cmp r8, n`: the counter of a byte loop. -/
def step (n : Src) : List Instr := [.alu .add .r8 (.imm 1), .alu .cmp .r8 n]

/-- A loop over `r8` while it differs from `n` after the step. -/
def byteLoop (body : List Instr) (n : Src) : Prog isa := .loop (.block (body ++ step n)) .ne

/-! ## `ctHash`: hashing a message of secret length -/

/-- `init` on the state at `scratch + oSt`. -/
def ctInit : Prog isa := .seq (.block (scr .rdi oSt)) (scall sIniH f.init)

/-- `0x80` ORed into byte `ℓ` of `Y`, a mask for each of its `nbm B` bytes. -/
def pad80 : Prog isa :=
  .seq (.block (scr .rcx oY ++ ([.mov .rdx (.mem (sp sL)), .mov .r10 (.mem (sp sNb)),
      .shift .ror .r10 (64 - lgB H), .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (byteLoop ([.mov .rax (.reg .r8), .alu .xor .rax (.reg .rdx), .alu .cmp .rax (.imm 1),
      .alu .sbb .rax (.reg .rax), .alu .and .rax (.imm 0x80), .movzx8 .r9 (ix .rcx .r8),
      .alu .or .r9 (.reg .rax), .store8 (ix .rcx .r8) .r9]) (.reg .r10))

/-- The length field of `ℓ` to `scratch + oLen` (`P.len` with `rbx` placed
so that it writes there), and the last block's index `⌊(ℓ + L) / B⌋` to
`sFb`. -/
def lenField : List Instr :=
  scr .rbx (oLen - (H.P.N + H.P.B - H.P.L)) ++ ([.mov .r12 (.mem (sp sL))] : List Instr) ++ H.P.len ++
    ([.mov .rax (.mem (sp sL)), .alu .add .rax (.imm (BitVec.ofNat 32 H.P.L)), .shift .shr .rax (lgB H),
      .store (sp sFb) .rax] : List Instr)

/-- The length field ORed into the last `L` bytes of block `b` (`r8`, the
counter, at `rcx`) under the mask of `b = ⌊(ℓ + L) / B⌋`, for every block. -/
def lenLoop : Prog isa :=
  .seq (.block (scr .rcx (oY + H.P.B - H.P.L) ++ scr .rsi oLen ++
      ([.mov .rdx (.mem (sp sFb)), .mov .r10 (.mem (sp sNb)), .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (.loop (.seq (.block (eqMask .r11 .r8 (.reg .rdx) ++ ([.alu32 .xor .r9 (.reg .r9)] : List Instr)))
      (.seq (.loop (.block [.movzx8 .rax (ix .rsi .r9), .alu .and .rax (.reg .r11), .movzx8 .rdi (ix .rcx .r9),
          .alu .or .rdi (.reg .rax), .store8 (ix .rcx .r9) .rdi, .alu .add .r9 (.imm 1),
          .alu .cmp .r9 (.imm (BitVec.ofNat 32 H.P.L))]) .ne)
        (.block [.alu .add .rcx (.imm (BitVec.ofNat 32 H.P.B)), .alu .add .r8 (.imm 1), .alu .cmp .r8 (.reg .r10)])))
      .ne)

/-- The arguments of the compression function: the hash value at
`scratch + oSt`, block `b` (`sB`) of `Y`, one block, the working space. -/
def compArgs : List Instr :=
  scr .rdi oSt ++ ([.mov .rcx (.mem (sp sScr)), .mov .rsi (.mem (sp sB)), .shift .ror .rsi (64 - lgB H),
    .alu .add .rsi (.reg .rcx), .alu .add .rsi (.imm (BitVec.ofNat 32 oY)), .mov32 .rdx (.imm 1)] : List Instr)

/-- The hash value copied to `scratch + oSel` under the mask of
`b = ⌊(ℓ + L) / B⌋`. -/
def select : Prog isa :=
  .seq (.block ([.mov .rcx (.mem (sp sScr)), .mov .rax (.mem (sp sB)), .alu .xor .rax (.mem (sp sFb)),
      .alu .cmp .rax (.imm 1), .alu .sbb .r11 (.reg .r11), .alu32 .xor .r8 (.reg .r8)]))
    (byteLoop [.movzx8 .rax (ix .rcx .r8 oSt), .movzx8 .rdx (ix .rcx .r8 oSel), .alu .xor .rax (.reg .rdx),
      .alu .and .rax (.reg .r11), .alu .xor .rdx (.reg .rax), .store8 (ix .rcx .r8 oSel) .rdx]
      (.imm (BitVec.ofNat 32 H.P.N)))

/-- The next block, and ZF set after the last. -/
def nextBlock : List Instr :=
  [.mov .rax (.mem (sp sB)), .alu .add .rax (.imm 1), .store (sp sB) .rax, .mov .rdx (.mem (sp sNb)),
    .alu .cmp .rax (.reg .rdx)]

/-- Every block compressed, the last one's hash value selected. -/
def compLoop : Prog isa :=
  .seq (.block [.alu32 .xor .rax (.reg .rax), .store (sp sB) .rax])
    (.loop (seqs [.block (compArgs H), scall sCmpH f.comp, select H, .block nextBlock]) .ne)

/-- The digest of the hash value at `scratch + o` to `scratch + oDig`, by the
table's function 4 (`digest(value = rdi, out = rsi)`). -/
def digestAt (o : Nat) : Prog isa := .seq (.block (scr .rdi o ++ scr .rsi oDig)) (scall sDigH f.dig)

/-- The digest of the selected hash value. -/
def digestOut : Prog isa := digestAt f oSel

/-- The shared hash computation, with its padding step supplied by the caller. -/
def ctHashWith (padding : Prog isa) : Prog isa :=
  seqs [ctInit f, padding, .block (lenField H), lenLoop H, compLoop f H, digestOut f]

/-- The digest of the first `ℓ` bytes of `Y` (`sL`), padded in `nbm`
blocks (`sNb`), to `scratch + oDig`, without revealing `ℓ`. -/
def ctHash : Prog isa := ctHashWith f H (pad80 H)

/-! ## MGF1

`Impl.Mgf1.X86_64`'s, with the hash function `G` of the table of `MdHash`
whose words `gSlots` copied: its seed `H`, `hLen` bytes at `DB + dbLen`,
and its mask `DB` (`dbLen` bytes at `sEb`), in the slots `sB` and `sFb`
(free while MGF1 runs) and `sEb` and `sDb`; its state at `scratch + oSt`,
the counter's bytes at `scratch + oLen`, the digest at `scratch + oDig`,
and the working space of `update` and `finalize` at `scratch + oCW`; its
digest length in `sDG`. -/

/-- MGF1's layout. -/
def mgfLay : Impl.Mgf1.X86_64.Layout :=
  ⟨sScr, sB, sFb, sEb, sDb, sCtr, sDone, oSt, oLen, oDig, oCW⟩

variable (g : Impl.Mgf1.X86_64.Table.Fns)

/-- MGF1's seed, `H` at `DB + dbLen`, and its length, to their slots. -/
def mgfSeed : List Instr :=
  [.mov .rax (.mem (sp sEb)), .alu .add .rax (.mem (sp sDb)), .store (sp sB) .rax,
    .mov .rax (.mem (sp sHl)), .store (sp sFb) .rax]

/-- One block: the digest of `H ‖ I2OSP(c, 4)`, XORed into `DB`. -/
def mgfRound : Prog isa :=
  seqs [.block (Impl.Mgf1.X86_64.initArgs mgfLay), scall sIniG g.init, .block (Impl.Mgf1.X86_64.updSrcArgs mgfLay),
    scall sUpdG g.upd, .block (Impl.Mgf1.X86_64.updCtrArgs mgfLay), scall sUpdG g.upd,
    .block (Impl.Mgf1.X86_64.finArgs mgfLay), scall sFinG g.fin, Impl.Mgf1.X86_64.Table.xorOut mgfLay sDG,
    .block (Impl.Mgf1.X86_64.Table.nextCtr mgfLay sDG)]

/-- `DB ⊕= MGF1(H, dbLen)`. -/
def mgfXor : Prog isa :=
  .seq (.block (mgfSeed ++ [.alu32 .xor .rax (.reg .rax), .store (sp sCtr) .rax, .store (sp sDone) .rax]))
    (.loop (mgfRound g) .b)

/-- `DB`'s first byte ANDed with the mask `0xFF >> z` (`sC`). -/
def clearTop : List Instr :=
  [.mov .rdi (.mem (sp sEb)), .movzx8 .rax (at_ .rdi), .alu .and .rax (.mem (sp sC)), .store8 (at_ .rdi) .rax]

/-! ## The encoding's parameters -/

/-- `n₀`, and ZF set if it is zero. -/
def n0 : List Instr := [.mov .rsi (.mem (sp sN)), .movzx8 .rax (at_ .rsi), .alu .test .rax (.reg .rax)]

/-- `rax := emLen - hLen - 2`, the longest salt, and CF set if it is less
than the salt's length in `rdx`. -/
def saltFits : List Instr :=
  [.mov .r10 (.mem (sp sHl)), .alu .sub .rax (.reg .r10), .alu .sub .rax (.imm 2), .alu .cmp .rax (.reg .rdx)]

/-- `dbLen = emLen - hLen - 1` (from `rax = emLen - hLen - 2`) and
`DB = scratch + oEm + lo` into their slots. -/
def dbSlots : List Instr :=
  ([.alu .add .rax (.imm 1), .store (sp sDb) .rax] : List Instr) ++ scr .rax oEm ++
    ([.mov .rdx (.mem (sp sLo)), .alu .add .rax (.reg .rdx), .store (sp sEb) .rax] : List Instr)

/-! ## Common pieces -/

/-- `Y` cleared (2048 bytes, a word at a time), and `rcx` = `Y`. -/
def clearY : Prog isa :=
  .seq (.block (scr .rcx oY ++ ([.alu32 .xor .rax (.reg .rax), .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (.loop (.block [.store (ix .rcx .r8) .rax, .alu .add .r8 (.imm 8), .alu .cmp .r8 (.imm 2048)]) .ne)

/-- The digest `mHash` after the 8 zero bytes of `Y` (in `rcx`). -/
def copyDigest : Prog isa :=
  .seq (.block [.mov .rsi (.mem (sp sDig)), .mov .r10 (.mem (sp sHl)), .alu32 .xor .r8 (.reg .r8)])
    (byteLoop [.movzx8 .rax (ix .rsi .r8), .store8 (ix .rcx .r8 8) .rax] (.reg .r10))

/-- Our caller's `rbx`, `rbp` and `r12`, saved. -/
def saveRegs : List Instr := [.store (sp sRbx) .rbx, .store (sp sRbp) .rbp, .store (sp sR12) .r12]

/-- And restored. -/
def restoreRegs : List Instr :=
  [.mov .rbx (.mem (sp sRbx)), .mov .rbp (.mem (sp sRbp)), .mov .r12 (.mem (sp sR12))]

/-! ## Signing

`sign(out = rdi, out_len = rsi, n = rdx, n_len = rcx, e = r8, e_len = r9,
p, p_len, q, q_len, dp, dp_len, dq, dq_len, qinv, qinv_len, digest,
digest_len, salt, salt_len, scratch, scratch_len, hash, mgf1)`, the last
eighteen on the stack. -/

/-- The arguments into their slots. -/
def signPrologue : List Instr :=
  saveRegs ++ ([.store (sp sOut) .rdi, .store (sp sN) .rdx, .store (sp sK) .rcx, .store (sp sE) .r8,
    .store (sp sEl) .r9, .mov .rax (.mem (arg 10)), .store (sp sDig) .rax, .mov .rax (.mem (arg 12)),
    .store (sp sSalt) .rax, .mov .rax (.mem (arg 13)), .store (sp sSaltLen) .rax, .mov .rax (.mem (arg 14)),
    .store (sp sScr) .rax, .mov .rax (.mem (arg 15)), .store (sp sScrLen) .rax] : List Instr)

/-- Zeros to `out` and 0 returned. -/
def signFail : Prog isa :=
  .seq (.block [.mov .rdi (.mem (sp sOut)), .mov .r10 (.mem (sp sK)), .alu32 .xor .rax (.reg .rax), .alu32 .xor .r8 (.reg .r8)])
    (byteLoop [.store8 (ix .rdi .r8) .rax] (.reg .r10))

/-- The salt after `mHash` in `Y` (in `rcx`), if it is not empty. -/
def copySaltY : Prog isa :=
  .seq (.block [.mov .rdi (.mem (sp sHl)), .alu .add .rdi (.reg .rcx), .mov .rsi (.mem (sp sSalt)),
      .mov .r10 (.mem (sp sSaltLen)), .alu32 .xor .r8 (.reg .r8), .alu .test .r10 (.reg .r10)])
    (.ite .e (.block []) (byteLoop [.movzx8 .rax (ix .rsi .r8), .store8 (ix .rdi .r8 8) .rax] (.reg .r10)))

/-- `ℓ = 8 + hLen + sLen` and `nbm = ⌊(ℓ + L) / B⌋ + 1`. -/
def hashSaltLen (k : Nat) : List Instr :=
  [.mov .rax (.mem (sp (8 * k))), .mov .r10 (.mem (sp sHl)), .alu .add .rax (.reg .r10), .alu .add .rax (.imm 8), .store (sp sL) .rax,
    .alu .add .rax (.imm (BitVec.ofNat 32 H.P.L)), .shift .shr .rax (lgB H), .alu .add .rax (.imm 1),
    .store (sp sNb) .rax]

/-- Signing supplies its salt length in slot 40. -/
def signLen : List Instr := hashSaltLen H 40

/-- `EM`'s `k` bytes cleared. -/
def clearEm : Prog isa :=
  .seq (.block (scr .rcx oEm ++ ([.mov .r10 (.mem (sp sK)), .alu32 .xor .rax (.reg .rax), .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (byteLoop [.store8 (ix .rcx .r8) .rax] (.reg .r10))

/-- `0x01` at `DB + dbLen - sLen - 1`, and the salt after it. -/
def putSalt : Prog isa :=
  .seq (.block [.mov .rdi (.mem (sp sEb)), .mov .rax (.mem (sp sDb)), .alu .add .rdi (.reg .rax),
      .mov .rax (.mem (sp sSaltLen)), .alu .sub .rdi (.reg .rax), .alu .sub .rdi (.imm 1), .mov32 .rax (.imm 1),
      .store8 (at_ .rdi) .rax])
    (.seq (.block [.mov .rsi (.mem (sp sSalt)), .mov .r10 (.mem (sp sSaltLen)), .alu32 .xor .r8 (.reg .r8),
        .alu .test .r10 (.reg .r10)])
      (.ite .e (.block []) (byteLoop [.movzx8 .rax (ix .rsi .r8), .store8 (ix .rdi .r8 1) .rax] (.reg .r10))))

/-- `H` (the digest) at `DB + dbLen`, and `0xbc` at `EM`'s last byte. -/
def putH : Prog isa :=
  .seq (.block (([.mov .rdi (.mem (sp sEb)), .mov .rax (.mem (sp sDb)), .alu .add .rdi (.reg .rax)] : List Instr) ++ scr .rsi oDig ++
      ([.mov .r10 (.mem (sp sHl)), .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (.seq (byteLoop [.movzx8 .rax (ix .rsi .r8), .store8 (ix .rdi .r8) .rax] (.reg .r10))
      (.block (scr .rdi oEm ++ ([.mov .rax (.mem (sp sK)), .alu .add .rdi (.reg .rax), .alu .sub .rdi (.imm 1),
        .mov32 .rax (.imm 0xbc),
        .store8 (at_ .rdi) .rax] : List Instr))))

/-- The arguments of `vg_rsa_private_checked`: `out`, `n` (`k` bytes), `e`,
`EM` as the input (`k` bytes), the private key, and the rest of `scratch`. -/
def privArgs : List Instr :=
  (List.range 10).flatMap (fun j => [.mov .rax (.mem (arg j)), .store (sp (16 + 8 * j)) .rax]) ++
  scr .rax oEm ++ ([.store (sp 0) .rax, .mov .rax (.mem (sp sK)), .store (sp 8) .rax] : List Instr) ++
  scr .rax oRsa ++ ([.store (sp 96) .rax, .mov .rax (.mem (sp sScrLen)), .alu .sub .rax (.imm 1024),
    .store (sp 104) .rax] : List Instr) ++
  ([.mov .rdi (.mem (sp sOut)), .mov .rsi (.mem (sp sK)), .mov .rdx (.mem (sp sN)), .mov .rcx (.mem (sp sK)),
    .mov .r8 (.mem (sp sE)), .mov .r9 (.mem (sp sEl))] : List Instr)

/-- After the checks: `EM` at `scratch + oEm`. -/
def signEnc : Prog isa :=
  seqs [.block dbSlots, clearY, copyDigest, copySaltY, .block (signLen H), ctHash f H, clearEm,
    putSalt, putH, mgfXor g, .block clearTop]

/-! ## Verifying

`verify(n = rdi, n_len = rsi, e = rdx, e_len = rcx, digest = r8,
digest_len = r9, sig, sig_len, salt_len, any_salt_len, scratch, scratch_len,
pre, pre_len, hash, mgf1)`, the last ten on the stack. -/

def verifyPrologue : List Instr :=
  saveRegs ++ ([.store (sp sN) .rdi, .store (sp sK) .rsi, .store (sp sE) .rdx, .store (sp sEl) .rcx,
    .store (sp sDig) .r8, .mov .rax (.mem (arg 0)), .store (sp sSig) .rax, .mov .rax (.mem (arg 4)),
    .store (sp sScr) .rax, .mov .rax (.mem (arg 5)), .store (sp sScrLen) .rax] : List Instr)

/-- 0 returned. -/
def verifyFail : Prog isa := .block [.alu32 .xor .rax (.reg .rax)]

/-- `acc :=` the leading byte if `lo = 1`, `EM`'s last byte `⊕ 0xbc`, and the
top bits of `maskedDB`'s first byte. -/
def acc0 : List Instr :=
  scr .rcx oEm ++ ([.mov .rdi (.mem (sp sK)), .alu .add .rdi (.reg .rcx), .alu .sub .rdi (.imm 1),
    .movzx8 .rax (at_ .rdi), .alu .xor .rax (.imm 0xbc),
    .movzx8 .r9 (at_ .rcx), .mov .r10 (.mem (sp sLo)), .alu32 .xor .r11 (.reg .r11), .alu .sub .r11 (.reg .r10),
    .alu .and .r9 (.reg .r11),
    .alu .or .rax (.reg .r9),
    .mov .rdi (.mem (sp sEb)), .movzx8 .r9 (at_ .rdi), .mov .r11 (.mem (sp sC)), .alu .xor .r11 (.imm 0xFF),
    .alu .and .r9 (.reg .r11), .alu .or .rax (.reg .r9), .store (sp sAcc) .rax] : List Instr)

/-- The first nonzero byte of `DB`: its index into `rsi`, its value into
`r11`, and `rdx` all ones if there is one. -/
def posScan : Prog isa :=
  .seq (.block [.mov .rdi (.mem (sp sEb)), .mov .r10 (.mem (sp sDb)), .alu32 .xor .r8 (.reg .r8), .alu32 .xor .rdx (.reg .rdx),
      .alu32 .xor .rsi (.reg .rsi), .alu32 .xor .r11 (.reg .r11)])
    (byteLoop [.movzx8 .rax (ix .rdi .r8), .mov .r9 (.reg .rax), .alu .cmp .r9 (.imm 1), .alu .sbb .r9 (.reg .r9),
      .alu .xor .r9 (.imm 0xFFFFFFFF), .mov .rcx (.reg .rdx), .alu .xor .rcx (.imm 0xFFFFFFFF),
      .alu .and .r9 (.reg .rcx), .mov .rcx (.reg .r8), .alu .and .rcx (.reg .r9), .alu .or .rsi (.reg .rcx),
      .alu .and .rax (.reg .r9), .alu .or .r11 (.reg .rax), .alu .or .rdx (.reg .r9)] (.reg .r10))

/-- `acc |= (val ⊕ 1) | ¬found`, the salt's length `dbLen - pos - 1`
compared with the expected one if there is one, `pos` and `ℓ` into their
slots. -/
def posCheck : Prog isa :=
  .seq (.block [.alu .xor .r11 (.imm 1), .alu .xor .rdx (.imm 0xFFFFFFFF), .alu .or .r11 (.reg .rdx),
      .mov .rax (.mem (sp sAcc)), .alu .or .rax (.reg .r11), .store (sp sPos) .rsi,
      .mov .rcx (.mem (sp sDb)), .alu .sub .rcx (.reg .rsi), .alu .sub .rcx (.imm 1),
      .mov .r9 (.mem (sp sAny)), .alu .test .r9 (.reg .r9)])
    (.seq (.ite .e (.block [.mov .r9 (.reg .rcx), .alu .xor .r9 (.mem (sp sSlen)), .alu .or .rax (.reg .r9)])
        (.block []))
      (.block [.store (sp sAcc) .rax, .mov .r10 (.mem (sp sHl)), .alu .add .rcx (.reg .r10), .alu .add .rcx (.imm 8), .store (sp sL) .rcx]))

/-- `rax |=` the words of `DB` (at `rdi`) from `r8` up to `rcx`. -/
def prefixWords : Prog isa :=
  .loop (.block [.alu .or .rax (.mem (ix .rdi .r8)), .alu .add .r8 (.imm 8), .alu .cmp .r8 (.reg .rcx)]) .ne

/-- `rax |=` its bytes from `r8` up to `rsi`. -/
def prefixBytes : Prog isa :=
  .loop (.block [.movzx8 .rdx (ix .rdi .r8), .alu .or .rax (.reg .rdx), .alu .add .r8 (.imm 1),
    .alu .cmp .r8 (.reg .rsi)]) .ne

/-- `posScan` and `posCheck` for a given salt length less than `dbLen`
(`saltBack`'s fixed case), where the padding ends at the public
`pos = dbLen - sLen - 1`: `acc` is ORed with `DB`'s first `pos` bytes, a word
at a time and then a byte at a time, and with `DB[pos] ⊕ 0x01`, and `pos` and
`ℓ = 8 + hLen + sLen` go to their slots, as `posCheck` leaves them. -/
def prefixCheck : Prog isa :=
  seqs [.block [.mov .rdi (.mem (sp sEb)), .mov .rsi (.mem (sp sDb)), .mov .rdx (.mem (sp sSlen)), .alu .sub .rsi (.reg .rdx),
      .alu .sub .rsi (.imm 1), .mov .rcx (.reg .rsi), .shift .shr .rcx 3, .shift .shl .rcx 3, .mov .rax (.mem (sp sAcc)),
      .alu32 .xor .r8 (.reg .r8), .alu .test .rcx (.reg .rcx)],
    .ite .e (.block []) prefixWords,
    .block [.alu .cmp .r8 (.reg .rsi)],
    .ite .e (.block []) prefixBytes,
    .block [.movzx8 .rdx (ix .rdi .rsi), .alu .xor .rdx (.imm 1), .alu .or .rax (.reg .rdx),
      .store (sp sPos) .rsi, .store (sp sAcc) .rax, .mov .rax (.mem (sp sSlen)),
      .mov .r10 (.mem (sp sHl)), .alu .add .rax (.reg .r10), .alu .add .rax (.imm 8), .store (sp sL) .rax]]

/-- The checks of `DB`'s padding: by `prefixCheck` for a given salt length less
than `dbLen`, by `posScan` and `posCheck` otherwise. -/
def scanCheck : Prog isa :=
  .seq (.block [.mov .rax (.mem (sp sAny)), .alu .test .rax (.reg .rax)])
    (.ite .e (.seq (.block [.mov .rax (.mem (sp sSlen)), .alu .cmp .rax (.mem (sp sDb))])
      (.ite .b (prefixCheck) (.seq posScan (posCheck)))) (.seq posScan (posCheck)))

/-- `DB` after `mHash` in `Y` (in `rcx`). -/
def copyDb : Prog isa :=
  .seq (.block [.mov .rdi (.mem (sp sHl)), .alu .add .rdi (.reg .rcx), .mov .rsi (.mem (sp sEb)),
      .mov .r10 (.mem (sp sDb)), .alu32 .xor .r8 (.reg .r8)])
    (byteLoop [.movzx8 .rax (ix .rsi .r8), .store8 (ix .rdi .r8 8) .rax] (.reg .r10))

/-- One pass of the shift: every byte of `DB`'s place in `Y` replaced by
the one `d` (`sD`) bytes after it if bit 0 of `a` (`sA`) is set. -/
def shiftPass : Prog isa :=
  .seq (.block (scr .rcx (oY + 8) ++ ([.mov .r10 (.mem (sp sHl)), .alu .add .rcx (.reg .r10), .mov .rsi (.mem (sp sD)), .alu .add .rsi (.reg .rcx),
      .mov .r11 (.mem (sp sA)), .alu .and .r11 (.imm 1), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .r11),
      .mov .r10 (.mem (sp sDb)), .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (byteLoop [.movzx8 .rax (ix .rcx .r8), .movzx8 .rdi (ix .rsi .r8), .alu .xor .rdi (.reg .rax),
      .alu .and .rdi (.reg .r9), .alu .xor .rax (.reg .rdi), .store8 (ix .rcx .r8) .rax] (.reg .r10))

/-- The next pass: `a >>= 1`, `d *= 2`, ZF set after the tenth. -/
def nextPass : List Instr :=
  [.mov .rax (.mem (sp sA)), .shift .shr .rax 1, .store (sp sA) .rax, .mov .rax (.mem (sp sD)),
    .alu .add .rax (.reg .rax), .store (sp sD) .rax, .mov .rax (.mem (sp sJ)), .alu .sub .rax (.imm 1),
    .store (sp sJ) .rax]

/-- `DB`'s place in `Y` shifted left by `pos + 1` bytes. -/
def shift : Prog isa :=
  .seq (.block [.mov .rax (.mem (sp sPos)), .alu .add .rax (.imm 1), .store (sp sA) .rax, .mov32 .rax (.imm 1),
      .store (sp sD) .rax, .mov32 .rax (.imm 10), .store (sp sJ) .rax])
    (.loop (.seq (shiftPass) (.block nextPass)) .ne)

/-- `nbm = ⌊(8 + hLen + dbLen - 1 + L) / B⌋ + 1`, enough for the longest
salt. -/
def verifyNb : List Instr :=
  [.mov .rax (.mem (sp sDb)), .mov .r10 (.mem (sp sHl)), .alu .add .rax (.reg .r10), .alu .add .rax (.imm (BitVec.ofNat 32 (7 + H.P.L))),
    .shift .shr .rax (lgB H),
    .alu .add .rax (.imm 1), .store (sp sNb) .rax]

/-- `acc` ORed with the digest `⊕ H`, and the result: 1 if `acc = 0`. -/
def cmpH : Prog isa :=
  .seq (.block (scr .rcx oDig ++ ([.mov .rdi (.mem (sp sEb)), .mov .rdx (.mem (sp sDb)), .alu .add .rdi (.reg .rdx),
      .mov .rdx (.mem (sp sAcc)), .mov .r10 (.mem (sp sHl)), .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (.seq (byteLoop [.movzx8 .rax (ix .rcx .r8), .movzx8 .r9 (ix .rdi .r8), .alu .xor .rax (.reg .r9),
        .alu .or .rdx (.reg .rax)] (.reg .r10))
      (.block [.alu .cmp .rdx (.imm 1), .alu .sbb .rax (.reg .rax), .alu .and .rax (.imm 1)]))

/-- Copy a fixed-length salt from the end of `DB`; both the address and
count depend only on the public requested salt length. -/
def copyFixedSalt : Prog isa :=
  .seq (.block [.mov .rsi (.mem (sp sEb)), .mov .rax (.mem (sp sDb)),
    .alu .add .rsi (.reg .rax), .mov .r10 (.mem (sp sSlen)), .alu .sub .rsi (.reg .r10),
    .mov .rdi (.mem (sp sHl)), .alu .add .rdi (.reg .rcx), .alu32 .xor .r8 (.reg .r8), .alu .test .r10 (.reg .r10)])
    (.ite .e (.block []) (byteLoop [.movzx8 .rax (ix .rsi .r8),
      .store8 (ix .rdi .r8 8) .rax] (.reg .r10)))

/-- `Y`'s first `nbm` blocks (`sNb`) cleared, a word at a time, and `rcx` =
`Y`. -/
def clearNb : Prog isa :=
  .seq (.block (scr .rcx oY ++ ([.mov .r10 (.mem (sp sNb)), .shift .ror .r10 (64 - lgB H), .alu32 .xor .rax (.reg .rax),
      .alu32 .xor .r8 (.reg .r8)] : List Instr)))
    (.loop (.block [.store (ix .rcx .r8) .rax, .alu .add .r8 (.imm 8), .alu .cmp .r8 (.reg .r10)]) .ne)

/-- `0x80` to byte `ℓ = 8 + hLen + sLen` of `Y`, after the salt. -/
def padSalt : List Instr :=
  scr .rcx oY ++ ([.mov .rax (.mem (sp sHl)), .alu .add .rcx (.reg .rax), .mov .rdx (.mem (sp sSlen)), .mov32 .rax (.imm 0x80),
    .store8 (ix .rcx .rdx 8) .rax] : List Instr)

/-- `ℓ` and `nbm` for the given salt length, `nbm` blocks of `Y` cleared,
and `mHash` after their first 8 bytes. -/
def fixedHead : Prog isa := seqs [.block (hashSaltLen H 36), clearNb H, copyDigest]

/-- Build only the requested salt's hash input, avoiding the masked shift:
`0⁸ ‖ mHash ‖ salt ‖ 0x80` and zeros, in the `nbm` blocks it is hashed in. -/
def fixedSaltPrefix : Prog isa := seqs [fixedHead H, copyFixedSalt, .block (padSalt)]

/-- The length field (at `scratch + oLen`) copied to the last `L` bytes of the
last block, `nbm - 1`. -/
def lenLast : Prog isa :=
  .seq (.block (scr .rsi oLen ++ ([.mov .rcx (.mem (sp sScr)), .mov .rax (.mem (sp sNb)),
      .shift .ror .rax (64 - lgB H), .alu .add .rcx (.reg .rax),
      .alu .add .rcx (.imm (BitVec.ofNat 32 (oY - H.P.L)))] : List Instr)))
    (if H.P.L % 8 = 0 then .block (copyWords64 .rsi .rcx 0 0 (H.P.L / 8))
    else .seq (.block [.alu32 .xor .r8 (.reg .r8)])
      (byteLoop [.movzx8 .rax (ix .rsi .r8), .store8 (ix .rcx .r8) .rax]
        (.imm (BitVec.ofNat 32 H.P.L))))

/-- Every block compressed; the last one's hash value is the digest's. -/
def compAll : Prog isa :=
  .seq (.block [.alu32 .xor .rax (.reg .rax), .store (sp sB) .rax])
    (.loop (seqs [.block (compArgs H), scall sCmpH f.comp, .block nextBlock]) .ne)

/-- The digest of `Y`'s first `ℓ` bytes, padded in `nbm` blocks, for a public
`ℓ` whose `0x80` is already in place: the length field written to the last
block, every block compressed, and no masks. -/
def fixedHash : Prog isa :=
  seqs [ctInit f, .block (lenField H), lenLast H, compAll f H, digestAt f oSt]

/-- Hash and compare the fixed-length verification input. -/
def fixedSaltBack : Prog isa := .seq (fixedSaltPrefix H) (.seq (fixedHash f H) (cmpH))

/-- Verification with an inferred salt length keeps the masked shift. -/
def genericSaltBack : Prog isa := seqs [clearY, copyDigest, copyDb,
  shift, .block (verifyNb H), ctHash f H, cmpH]

/-- The fast path's length check also makes this tail safe independently
of the outer verification entry checks. -/
def saltBack : Prog isa :=
  .seq (.block [.mov .rax (.mem (sp sAny)), .alu .test .rax (.reg .rax)])
    (.ite .e (.seq (.block [.mov .rax (.mem (sp sSlen)), .alu .cmp .rax (.mem (sp sDb))])
      (.ite .b (fixedSaltBack f H) (genericSaltBack f H))) (genericSaltBack f H))

end VG.Impl.RsaPss.X86_64
