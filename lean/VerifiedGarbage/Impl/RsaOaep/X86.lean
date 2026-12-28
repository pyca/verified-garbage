module

public import VerifiedGarbage.Impl.RsaPss.X86
public import VerifiedGarbage.Impl.Pbkdf2.Stream.X86
public import VerifiedGarbage.Impl.ICall

/-!
# RSAES-OAEP (RFC 8017 §7.1) on x86 (32-bit)

`encryptPrecomputed` and `decrypt`, with the label's hash function and
MGF1's those of two tables of the interface `MdHash` (`Spec/MdHashTable.lean`),
the last two arguments, each a streaming hash function's `init`, `update`
and `finalize` (`Impl.Pbkdf2.Stream.X86.Hash`), and, where it
uses the label's hash function's digest length, reading it from that table
(`dLoad`), with
the steps of ARMv7 (`Impl/RsaOaep/Arm.lean`) and the frame, slots, byte loops
and RSA calls of the x86 RSASSA-PSS functions (`Impl/RsaPss/X86.lean`),
whose definitions this file reuses: the public-key operation with the
precomputed modulus (`vg_rsa_public_precomputed_checked`) when encrypting,
the private-key operation checked against `e` (`vg_rsa_private_checked`)
when decrypting.

Each function runs in the frames of `wrap`: a push of `ebx`, `ebp`, `esi`
and `edi`, and a frame of `frameBytes` bytes whose first 80 hold the RSA
operation's arguments and the rest the slots. Our part of `scratch`, its
first 8192 bytes (`oW`, …), is addressed from `scratch`'s argument word
(`sj`: 12 when encrypting, 21 when decrypting), which each piece loads into
the register it addresses through (`atS`); the RSA operation gets the rest.
Every other value lives in a slot between the pieces of code, and each
piece loads what it needs. The streaming functions take their arguments on
the stack: each call of them is in a frame that pushes those, from
registers (`callInit`, `callUpd`, `callFin`), below our frame, and their
working space is the first 512 bytes of `scratch`, from `esi`. Their
address is loaded after the push, into `eax`, whose argument they never
read (`tcall`), as every other register holds one.

## MGF1

`mgfXor`: `dst ⊕= MGF1(src, dstLen)` with the hash function of the table
that is our argument `j`, the addresses and lengths in the slots `sSrc`,
`sSrcLen`, `sDst`, `sDstLen`, as on ARMv7. The table's address is copied to
the slot `sTab`, and its digest length `hLen` (its word 6) to `sHl`; the
hash function's `init`, `update` and `finalize` are the table's functions
0, 1 and 2, which it calls indirectly (`tcall`: their address, the table's
word `j`, into `esi`, then the frame of their arguments around `call esi`,
of whichever of the functions `Fns` lists is at that address). For each counter
`c` from 0, while `done = c hLen` is below `dstLen`, the state at
`scratch + oSt` is set by `init`, `update` absorbs `src` and `I2OSP(c, 4)` (at
`scratch + oCtr`), `finalize` writes the digest to `scratch + oDig`, and its
first `min(hLen, dstLen - done)` bytes are XORed into `dst + done`
(`Impl.RsaPss.X86.xorBody`). Every length is public.

## Encryption

`encryptPrecomputed(out, out_len, n, n_len, e, e_len, label, label_len, msg,
msg_len, seed, seed_len, scratch, scratch_len, pre, pre_len, hash, mgf1)`,
all on the stack. If
`k < 2 hLen + 2` or `msg_len > k - 2 hLen - 2` (public), it writes zeros to
`out` and returns 0. Otherwise it writes `EM = 0x00 ‖ seed ‖ DB` to
`scratch` (`DB = lHash ‖ 0… ‖ 0x01 ‖ M`, the label hashed with `H`), masks
`DB` with MGF1 of the seed and then the seed with MGF1 of `maskedDB` (`G`),
and returns the precomputed public operation of `EM` into `out`, `H` being
the hash function of the table `hash` and MGF1's that of the table `mgf1`.

## Decryption

`decrypt(out, out_len, msg_len, n, n_len, e, e_len, p, p_len, q, q_len, dp,
dp_len, dq, dq_len, qinv, qinv_len, label, label_len, ct, ct_len, scratch,
scratch_len, hash, mgf1)`, all on the stack, as on ARMv7: `vg_rsa_private_checked`
writes `EM` (or zeros) to `scratch` and returns `r` (1, 0 or 2), which only
selects values without a branch. If `k < 2 hLen + 2` (public), the result is
`r = 2 ? 2 : 0`, with zeros to `out` and `*msg_len`. Otherwise, without a
branch on anything secret: the label is hashed (`H`) to `scratch + oLh`, the
seed and `DB` unmasked in place (MGF1 over the hash function of `mgf1`); the accumulator `acc` ORs `EM`'s
first byte into the comparison of `lHash'` with `lHash`
(`Impl.RsaPss.X86.cmpBody`); the scan of `T = DB[hLen..]`
(`t = k - 2 hLen - 1` bytes, `Impl.RsaPss.X86.scanBody`) finds the index
`idx` and the value of its first byte that is not zero, if any, and `acc`
takes in that this byte is `0x01`; `T` is copied into the 2048-byte buffer
`scratch + oBuf`, zeros after it, and shifted left by `idx + 1` bytes in ten
passes (`Impl.RsaPss.X86.passBody`), pass `j` moving each of its first 1024
bytes `2^j` bytes under the mask of bit `j` of `idx + 1`: the message, then
zeros. With `ok` all ones exactly when `r = 1` and `acc = 0`, `out` receives
the buffer's first `k` bytes ANDed with `ok` (`outBody`), `*msg_len`
receives `(t - idx - 1) ∧ ok`, and the result is `(ok ∧ 1) ∨ (r = 2 ? 2 : 0)`.

Every comparison of a secret is the borrow of a subtraction (`cmp` or `sub`,
then `sbb` of a register with itself), and every selection a mask.
-/

@[expose] public section

namespace VG.Impl.RsaOaep.X86

open VG VG.X86
open VG.Impl.RsaPkcs1Sig.X86 (wrap stk at_)
open VG.Impl.RsaPss.X86 (seqs ld st mi addi atS addSlot countLoop zeroLoop clrArgs copyArg arg frameBytes sCtr
  sDone sAcc sPos sVal oCW oSt oDig oEm oRsa)
open VG.Impl.Pbkdf2.Stream.X86 (Hash)

/-! ## The slots

Besides those of `Impl/RsaPss/X86.lean` that we use as it does (`sCtr`,
`sDone`, `sAcc`, and `sPos`, `sVal`, `sA`, `sD`, `sPc` for the scan and the
shift). -/

/-- MGF1's source and destination: their addresses and lengths. -/
def sSrc : Nat := 80
def sSrcLen : Nat := 84
def sDst : Nat := 88
def sDstLen : Nat := 92
/-- The private-key operation's result. -/
def sRes : Nat := 96
/-- The mask `ok`. -/
def sOk : Nat := 100
/-- MGF1's slots of its hash function's table: the table's address, and its
digest length. -/
def sTab : Nat := 132
def sHl : Nat := 136

/-! ## Our part of `scratch`

The working space of `update` and `finalize` (at most 512 bytes) is at
`oCW`, the streaming state (at most 256 bytes) at `oSt`, the digest
`finalize` writes (at most 64 bytes) at `oDig` and `EM` (`k` bytes) at
`oEm`, as for RSASSA-PSS. -/

/-- MGF1's counter. -/
def oCtr : Nat := 768
/-- `lHash`, when decrypting (at most 64 bytes). -/
def oLh : Nat := 896
/-- The buffer in which decryption shifts `T`: 2048 bytes. -/
def oBuf : Nat := 2048

/-! ## Calls of the streaming functions -/

/-- The registers `update`'s frame pushes: the state (`ebx`), the count
(`edi`, and `eax` its high word), the data (`edx`) and its length (`ecx`),
the working space (`esi`). -/
abbrev upd6 : List Reg := [.esi, .ecx, .edx, .eax, .edi, .ebx]

/-- The registers `finalize`'s frame pushes: the state (`ebx`), the count
(`eax`, and `ecx` its high word), the digest's place (`edx`), the working
space (`esi`). -/
abbrev fin5 : List Reg := [.esi, .edx, .ecx, .eax, .ebx]

/-- The functions an indirect call of each of a table's functions may
reach: for each of `init`, `update` and `finalize`, that function of every
table of the interface, by name. -/
structure Fns where
  init : List (String × Prog isa)
  upd : List (String × Prog isa)
  fin : List (String × Prog isa)

/-- The call of the table's function `j`, among `ts`, in a frame pushing
`rs` (its arguments): after the push, the table's address (the slot `sTab`,
now `4 |rs|` bytes further from `esp`) into `eax`, its word `j` into `eax`,
then `call eax`. The callee never reads the `eax` it was given in place of
the argument pushed from it. -/
def tcall (j : Nat) (ts : List (String × Prog isa)) (rs : List Reg) : Prog isa :=
  .frame (.push rs)
    (.seq (.block [.mov .eax (.mem (stk (4 * rs.length + sTab)))])
      (.seq (.block [.mov .eax (.mem (at_ .eax (4 * j)))]) (Code.icalls (.callr .eax) ts)))
    (.pop .eax rs.length)

/-- The calls of `H`'s functions in their frames, which a call through a
table (`tcall`) runs as. -/
def hInit (H : Hash) : Prog isa := H.callInit .ebx
def hUpd (H : Hash) : Prog isa := .frame (.push upd6) (.call H.updN H.updC) (.pop .eax 6)
def hFin (H : Hash) : Prog isa := .frame (.push fin5) (.call H.finN H.finC) (.pop .eax 5)

variable (f : Fns)

def callInit : Prog isa := tcall 0 f.init [.ebx]
def callUpd : Prog isa := tcall 1 f.upd upd6
def callFin : Prog isa := tcall 2 f.fin fin5

/-! ## MGF1 -/

variable (sj : Nat)

/-- `init(scratch + oSt)`. -/
def initArgs : List Instr := atS sj .ebx oSt

/-- `update(state, 0, src, srcLen)`, with the working space `scratch`. -/
def updSrcArgs : List Instr :=
  atS sj .ebx oSt ++ [mi .edi 0, mi .eax 0, ld .edx sSrc, ld .ecx sSrcLen] ++ [ld .esi (arg sj)]

/-- The counter, big-endian, in `eax`, and `scratch` in `edx`, for `updCtrArgs`. -/
def ctrSet : List Instr := [ld .eax sCtr, .bswap .eax, ld .edx (arg sj)]

/-- The counter to `scratch + oCtr` (through `edx`), then
`update(state, srcLen, scratch + oCtr, 4)`. -/
def updCtrArgs : List Instr :=
  [.store (at_ .edx oCtr) .eax] ++ atS sj .ebx oSt ++ [ld .edi sSrcLen, mi .eax 0] ++ atS sj .edx oCtr ++
    [mi .ecx 4] ++ [ld .esi (arg sj)]

/-- `finalize(state, srcLen + 4, scratch + oDig)`. -/
def finArgs : List Instr :=
  atS sj .ebx oSt ++ [ld .eax sSrcLen, addi .eax 4, mi .ecx 0] ++ atS sj .edx oDig ++ [ld .esi (arg sj)]

/-- `dst + done` (`edi`), the digest (`esi`) and `min(hLen, dstLen - done)`
(`ecx`), for `xorBody`: `hLen` unless `dstLen - done < hLen`, the borrow of
the difference. -/
def xorSet : List Instr :=
  [ld .edi sDst, addSlot .edi sDone] ++ atS sj .esi oDig ++
    [ld .ecx sDstLen, .alu .sub .ecx (.mem (stk sDone)), .mov .eax (.reg .ecx),
      .alu .sub .eax (.mem (stk sHl)), .alu .sbb .edx (.reg .edx), .alu .and .eax (.reg .edx),
      .alu .add .eax (.mem (stk sHl)), .mov .ecx (.reg .eax)]

/-- The next counter, and the flags of `done < dstLen`. -/
def mgfNext : List Instr :=
  [ld .eax sCtr, addi .eax 1, st .eax sCtr, ld .eax sDone, .alu .add .eax (.mem (stk sHl)), st .eax sDone,
    .alu .cmp .eax (.mem (stk sDstLen))]

/-- One block of the mask: the digest of `src ‖ I2OSP(c, 4)`, XORed into
`dst`. -/
def mgfRound : Prog isa :=
  seqs [.block (initArgs sj), callInit f, .block (updSrcArgs sj), callUpd f, .block (ctrSet sj),
    .block (updCtrArgs sj), callUpd f, .block (finArgs sj), callFin f, .block (xorSet sj),
    countLoop Impl.RsaPss.X86.xorBody, .block mgfNext]

/-- The table that is our argument `j` to `sTab`, and its digest length (its
word 6) to `sHl`. -/
def tabArgs (j : Nat) : List Instr := [ld .eax (arg j), st .eax sTab, .mov .eax (.mem (at_ .eax 24)), st .eax sHl]

/-- `dst ⊕= MGF1(src, dstLen)`, for `dstLen > 0`, with the hash function of
the table that is our argument `j`. -/
def mgfXor (j : Nat) : Prog isa := .seq (.block (tabArgs j ++ Impl.RsaPss.X86.mgfInit)) (.loop (mgfRound f sj) .b)

/-! ## Common pieces -/

section Common

/-- `update(state, 0, label, label_len)`, with the label argument `j` and its
length `j + 1`. -/
def updLabArgs (j : Nat) : List Instr :=
  atS sj .ebx oSt ++ [mi .edi 0, mi .eax 0, ld .edx (arg j), ld .ecx (arg (j + 1))] ++ [ld .esi (arg sj)]

/-- `finalize(state, label_len, scratch + o)`. -/
def finLabArgs (j o : Nat) : List Instr :=
  atS sj .ebx oSt ++ [ld .eax (arg (j + 1)), mi .ecx 0] ++ atS sj .edx o ++ [ld .esi (arg sj)]

/-- The label's hash to `scratch + o`, the label being argument `j`, with
the hash function of the table whose address is in `sTab`: its `init`,
`update` and `finalize`, each called indirectly (`tcall`). -/
def hashLabelT (j o : Nat) : Prog isa :=
  seqs [.block (initArgs sj), callInit f, .block (updLabArgs sj j), callUpd f, .block (finLabArgs sj j o), callFin f]

/-- MGF1's slots for masking `DB` (`k - hLen - 1` bytes at `EM + 1 + hLen`)
with the seed (`hLen` bytes at `EM + 1`), `k` being argument `j`. -/
def dbArgs (j : Nat) : List Instr :=
  atS sj .eax (oEm + 1) ++ [.alu .add .eax (.reg .edx), st .eax sDst, ld .eax (arg j), .alu .sub .eax (.reg .edx),
    .alu .sub .eax (.imm 1), st .eax sDstLen] ++ atS sj .eax (oEm + 1) ++ [st .eax sSrc, .mov .eax (.reg .edx),
    st .eax sSrcLen]

/-- MGF1's slots for masking the seed with `DB`. -/
def seedArgs (j : Nat) : List Instr :=
  atS sj .eax (oEm + 1) ++ [st .eax sDst, .mov .eax (.reg .edx), st .eax sDstLen] ++ atS sj .eax (oEm + 1) ++
    [.alu .add .eax (.reg .edx), st .eax sSrc, ld .eax (arg j), .alu .sub .eax (.reg .edx), .alu .sub .eax (.imm 1),
      st .eax sSrcLen]

end Common

/-! ## The label's hash function's digest length -/

/-- The table that is our argument `j` to `sTab` (through `edx`). -/
def tabSlot (j : Nat) : List Instr := [ld .edx (arg j), st .edx sTab]

/-- The digest length `hLen` of the table that is our argument `j` (its
word 6), to `r`, for the block after it. -/
def dLoad (r : Reg) (j : Nat) : List Instr := [ld r (arg j), .mov r (.mem (at_ r 24))]

/-- The digest lengths of the hash functions whose tables the functions take
(SHA-1, SHA-224 and SHA-512/224, SHA-256 and SHA-512/256, SHA-384,
SHA-512, MD5). -/
def lens : List Nat := [20, 28, 32, 48, 64, 16]

/-- The shape of a hash function with only the digest length `d`, which is
all the code with the hash function's calls through a table uses of it. -/
def ofLen (d : Nat) : Hash := ⟨0, 0, d, 0, 0, "", .block [], "", .block [], "", .block []⟩

/-- `b d` for the digest length `d` in `edx`, among `ds`: the last if it is
none of the others. -/
def byLen (b : Nat → Prog isa) : List Nat → Prog isa
  | [] => .block []
  | [d] => b d
  | d :: ds => .seq (.block [.alu .cmp .edx (.imm (BitVec.ofNat 32 d))]) (.ite .e (b d) (byLen b ds))

/-! ## Encryption -/

section Enc

variable (f : Fns)

/-- `ebx` nonzero if `k < 2 hLen + 2` (the borrow of
`k - 2 hLen - 2`) or `msg_len > k - 2 hLen - 2` (the borrow of their
comparison), with the flags of `ebx = 0`. -/
def encChk : List Instr :=
  [ld .eax (arg 3), .alu .add .ecx (.reg .ecx), .alu .add .ecx (.imm 2), .alu .sub .eax (.reg .ecx),
    .alu .sbb .ebx (.reg .ebx), .alu .cmp .eax (.mem (stk (arg 9))), .alu .sbb .edx (.reg .edx),
    .alu .or .ebx (.reg .edx), .alu .test .ebx (.reg .ebx)]

/-- Zeros to `out`, and 0 returned. -/
def encFail : Prog isa := seqs [.block [ld .esi (arg 0), ld .ecx (arg 3), mi .eax 0], zeroLoop, .block [mi .eax 0]]

/-- `EM`'s `k` bytes, for `zeroLoop`. -/
def clrEm : List Instr := atS 12 .esi oEm ++ [ld .ecx (arg 3), mi .eax 0]

/-- The seed to `EM + 1`, for `copyBytes`. -/
def seedSet : List Instr := [ld .esi (arg 10)] ++ atS 12 .ebx (oEm + 1)

/-- `lHash` (the digest at `scratch + oDig`) to `EM + 1 + hLen`, for
`copyBytes`. -/
def lhSet : List Instr := atS 12 .esi oDig ++ atS 12 .ebx (oEm + 1) ++ [.alu .add .ebx (.reg .ecx)]

/-- `EM + k - mLen - 1` (`ebx`). -/
def msgPos : List Instr :=
  atS 12 .ebx oEm ++ [addSlot .ebx (arg 3), .alu .sub .ebx (.mem (stk (arg 9))), .alu .sub .ebx (.imm 1)]

/-- `0x01` there, `ebx` after it, the message (`esi`) and its length
(`ecx`), and the flags of an empty message. -/
def put1 : List Instr :=
  [mi .eax 1, .store8 (at_ .ebx 0) .al, addi .ebx 1, ld .esi (arg 8), ld .ecx (arg 9), .alu .test .ecx (.reg .ecx)]

/-- `EM`, before masking: zeros, the seed, `lHash` (with the hash function
of the table `hash`, our argument 16, whose address it stores to `sTab`
first), `0x01` and the message. -/
def encEm : Prog isa :=
  seqs [.block clrEm, zeroLoop, .block (dLoad .ecx 16), .block seedSet, Impl.Bignum.X86.copyBytes,
    .block (tabSlot 16), hashLabelT f 12 6 oDig, .block (dLoad .ecx 16), .block lhSet, Impl.Bignum.X86.copyBytes,
    .block msgPos, .block put1,
    .ite .e (.block []) Impl.Bignum.X86.copyBytes]

/-- The arguments of the precomputed public operation: `out` (`k` bytes),
`pre` (`pre_len` words), `e`, `EM` as the input (`k` bytes), and the rest
of `scratch`. -/
def pubArgs : List Instr :=
  copyArg 0 0 ++ copyArg 3 1 ++ copyArg 14 2 ++ copyArg 15 3 ++ copyArg 4 4 ++ copyArg 5 5 ++ atS 12 .eax oEm ++
    [st .eax 24] ++ copyArg 3 7 ++ atS 12 .eax oRsa ++ [st .eax 32, ld .eax (arg 13), .alu .sub .eax (.imm 1024), st .eax 36]

variable (pubN : String) (pubC : Prog isa)

/-- After the checks. -/
def encMain : Prog isa :=
  seqs [encEm f, .block (dLoad .edx 16), .block (dbArgs 12 3), mgfXor f 12 17, .block (dLoad .edx 16),
    .block (seedArgs 12 3), mgfXor f 12 17, .block pubArgs, .call pubN pubC]

/-- The inner frame's body: the checks, with the digest length of the table
`hash` (our argument 16, `dLoad`), then `encMain`. The code is the same for
every hash function: it reads the digest length where it uses it. -/
def encBody : Prog isa :=
  seqs [.block (dLoad .ecx 16), .block encChk, .ite .ne encFail (encMain f pubN pubC)]

/-- `vg_rsa_oaep_encrypt_precomputed`, calling a precomputed public operation
by its name, with the label's hash function the table that is its argument
16 (`hash`) and MGF1's the table that is its argument 17 (`mgf1`). -/
def encryptPrecomputed : Prog isa := wrap frameBytes (encBody f pubN pubC)

end Enc

/-! ## Decryption -/

section Dec

variable (f : Fns)


/-- The arguments of `vg_rsa_private_checked`: `EM`'s place (`k` bytes), `n`,
`e`, the ciphertext as the input (`k` bytes), the private key, and the rest
of `scratch`. -/
def privArgs : List Instr :=
  atS 21 .eax oEm ++ [st .eax 0] ++ copyArg 4 1 ++ copyArg 3 2 ++ copyArg 4 3 ++ copyArg 5 4 ++ copyArg 6 5 ++
    copyArg 19 6 ++ copyArg 4 7 ++ copyArg 7 8 ++ copyArg 8 9 ++ copyArg 9 10 ++ copyArg 10 11 ++
    copyArg 11 12 ++ copyArg 8 13 ++ copyArg 13 14 ++ copyArg 10 15 ++ copyArg 15 16 ++ copyArg 8 17 ++
    atS 21 .eax oRsa ++ [st .eax 72, ld .eax (arg 22), .alu .sub .eax (.imm 1024), st .eax 76]

/-- The arguments of `vg_rsa_private_checked_precomputed`: `privArgs`, then
`pre` and `pre_len` (`vg_rsa_oaep_decrypt_precomputed`'s arguments 25 and
26). -/
def privArgsP : List Instr := privArgs ++ copyArg 25 20 ++ copyArg 26 21

/-- The result to its slot; the flags of `k < 2 hLen + 2`. -/
def decChk : List Instr :=
  [st .eax sRes, ld .eax (arg 4), .alu .add .edx (.reg .edx), .alu .add .edx (.imm 2), .alu .cmp .eax (.reg .edx)]

/-- `eax := (r = 2) ? 2 : 0`, for `r` (in its slot) 0, 1 or 2: the borrow of
`(r ⊕ 2) - 1`, as a mask, and 2. -/
def faultBit : List Instr :=
  [ld .eax sRes, .alu .xor .eax (.imm 2), .alu .cmp .eax (.imm 1), .alu .sbb .eax (.reg .eax),
    .alu .and .eax (.imm 2)]

/-- `out` (`esi`), its `k` bytes and zero, for `zeroLoop`. -/
def outClr : List Instr := [ld .esi (arg 0), ld .ecx (arg 4), mi .eax 0]

/-- `*msg_len := 0`, as two words. -/
def mlZero : List Instr := [ld .esi (arg 2), mi .eax 0, .store (at_ .esi 0) .eax, .store (at_ .esi 4) .eax]

/-- Zeros to `out` and `*msg_len`, and the result `(r = 2) ? 2 : 0`. -/
def decFail : Prog isa := seqs [.block outClr, zeroLoop, .block (mlZero ++ faultBit)]

/-- `lHash'` (`EM + 1 + hLen`, `esi`) and `lHash` (`edi`), the differences
(`edx`) and the bytes (`ecx`), for `cmpBody`. -/
def cmpSet : List Instr := atS 21 .esi (oEm + 1) ++ [.alu .add .esi (.reg .ecx)] ++ atS 21 .edi oLh ++ [mi .edx 0]

/-- `scratch` into `esi`, for `accPut`. -/
def accLoad : List Instr := [ld .esi (arg 21)]

/-- `acc := EM[0] ∨ edx`, to its slot, `EM` at `esi + oEm`. -/
def accPut : List Instr := [.movzx8 .eax (at_ .esi oEm), .alu .or .edx (.reg .eax), st .edx sAcc]

/-- The scan's registers: `T` (`esi`), the index (`edi`), the bytes left
(`ecx = t`), all ones while no nonzero byte is found (`ebx`), and the first
nonzero byte's index and value, zero in their slots. -/
def scanSet : List Instr :=
  atS 21 .esi (oEm + 1) ++ [.alu .add .esi (.reg .edx), .alu .add .esi (.reg .edx), ld .ecx (arg 4),
    .alu .add .edx (.reg .edx), .alu .add .edx (.imm 1), .alu .sub .ecx (.reg .edx), mi .edi 0, mi .eax 0, st .eax sPos, st .eax sVal, mi .ebx 0, .alu .sub .ebx (.imm 1)]

/-- `acc |= (val ⊕ 1) | notFound`. -/
def scanEnd : List Instr :=
  [ld .eax sAcc, ld .edx sVal, .alu .xor .edx (.imm 1), .alu .or .eax (.reg .edx),
    .shift .shr .ebx 31, .alu .or .eax (.reg .ebx), st .eax sAcc]

/-- `T` to the buffer, for `copyBytes`. -/
def tSet : List Instr :=
  atS 21 .esi (oEm + 1) ++ [.alu .add .esi (.reg .edx), .alu .add .esi (.reg .edx)] ++ atS 21 .ebx oBuf ++
    [ld .ecx (arg 4), .alu .add .edx (.reg .edx), .alu .add .edx (.imm 1), .alu .sub .ecx (.reg .edx)]

/-- A pass's registers: the buffer (`esi`), the byte `d` after it (`edi`),
its first 1024 bytes (`ecx`) and the mask of bit 0 of the distance left
(`edx`). -/
def passSet : List Instr :=
  atS 21 .esi oBuf ++ [.mov .edi (.reg .esi), addSlot .edi Impl.RsaPss.X86.sD, ld .eax Impl.RsaPss.X86.sA,
    .alu .and .eax (.imm 1), mi .edx 0, .alu .sub .edx (.reg .eax), mi .ecx 1024]

def passOne : Prog isa := seqs [.block passSet, countLoop Impl.RsaPss.X86.passBody, .block Impl.RsaPss.X86.passNext]

/-- The buffer shifted left by `idx + 1` bytes, in ten passes. -/
def shift : Prog isa := .seq (.block Impl.RsaPss.X86.shInit) (.loop passOne .ne)

/-- `ok`: all ones exactly when `r = 1` and `acc = 0`, the borrow of
`((r ⊕ 1) ∨ acc) - 1`, to its slot. -/
def okMask : List Instr :=
  [ld .eax sRes, .alu .xor .eax (.imm 1), .alu .or .eax (.mem (stk sAcc)), .alu .cmp .eax (.imm 1),
    .alu .sbb .eax (.reg .eax), st .eax sOk]

/-- The buffer (`esi`), `out` (`edi`), its `k` bytes (`ecx`) and `ok`
(`edx`), for `outBody`. -/
def outSet : List Instr := atS 21 .esi oBuf ++ [ld .edi (arg 0), ld .ecx (arg 4), ld .edx sOk]

/-- A byte of the buffer, ANDed with `ok`, to `out`. -/
def outBody : List Instr :=
  [.movzx8 .eax (at_ .esi 0), .alu .and .eax (.reg .edx), .store8 (at_ .edi 0) .al, addi .esi 1, addi .edi 1,
    .alu .sub .ecx (.imm 1)]

/-- `*msg_len := (t - idx - 1) ∧ ok`, as two words. -/
def mlSet : List Instr :=
  [ld .eax (arg 4), .alu .add .edx (.reg .edx), .alu .add .edx (.imm 2), .alu .sub .eax (.reg .edx),
    .alu .sub .eax (.mem (stk sPos)),
    .alu .and .eax (.mem (stk sOk)), ld .esi (arg 2), .store (at_ .esi 0) .eax, mi .eax 0,
    .store (at_ .esi 4) .eax]

/-- The result `(ok ∧ 1) ∨ ((r = 2) ? 2 : 0)`. -/
def decRet : List Instr := faultBit ++ [ld .edx sOk, .alu .and .edx (.imm 1), .alu .or .eax (.reg .edx)]

/-- After the private operation and the check of `k`: the decoding. -/
def decMain : Prog isa :=
  seqs [.block (tabSlot 23), hashLabelT f 21 17 oLh, .block (dLoad .edx 23), .block (seedArgs 21 4), mgfXor f 21 24,
    .block (dLoad .edx 23), .block (dbArgs 21 4), mgfXor f 21 24, .block (dLoad .ecx 23), .block cmpSet,
    countLoop Impl.RsaPss.X86.cmpBody, .block accLoad, .block accPut, .block (dLoad .edx 23), .block scanSet,
    countLoop Impl.RsaPss.X86.scanBody, .block scanEnd, .block (clrArgs 21 oBuf 2048), zeroLoop, .block (dLoad .edx 23),
    .block tSet, Impl.Bignum.X86.copyBytes, shift, .block okMask, .block outSet, countLoop outBody,
    .block (dLoad .edx 23), .block mlSet, .block decRet]

variable (privN : String) (privC : Prog isa)

/-- After the private operation: the digest length of the table `hash` (our
argument 23, `dLoad`), the result to its slot, the check of `k`, and the
decoding. The code is the same for every hash function: it reads the digest
length where it uses it. -/
def decTail : Prog isa := seqs [.block (dLoad .edx 23), .block decChk, .ite .b decFail (decMain f)]

/-- The inner frame's body: the private operation, with the call's
arguments `pa` (`privArgs`, or `privArgsP` for
`vg_rsa_private_checked_precomputed`), then the tail. -/
def decBody (pa : List Instr := privArgs) : Prog isa :=
  seqs [.block pa, .call privN privC, decTail f]

/-- `vg_rsa_oaep_decrypt`, calling a checked private operation by its name
with the arguments `pa`, with the label's hash function the table that is its
argument 23 (`hash`) and MGF1's the table that is its argument 24
(`mgf1`). -/
def decrypt (pa : List Instr := privArgs) : Prog isa := wrap frameBytes (decBody f privN privC pa)

end Dec

end VG.Impl.RsaOaep.X86
