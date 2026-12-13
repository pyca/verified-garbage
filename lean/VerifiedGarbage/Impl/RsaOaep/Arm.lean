module

public import VerifiedGarbage.Impl.RsaPss.Arm
public import VerifiedGarbage.Impl.ICall
public import VerifiedGarbage.Impl.ICall.Arm

/-!
# RSAES-OAEP (RFC 8017 §7.1) on ARMv7

`encryptPrecomputed` and `decrypt`, with the label's hash function `H` and
MGF1's those of two tables of the interface `MdHash` (`Spec/MdHashTable.lean`),
the last two arguments, each a streaming hash function's `init`, `update`
and `finalize` (`Impl.Pbkdf2.Stream.Arm.Hash`), and, where
it uses `H`'s digest length, reading it from that table (`dLoad`), with
the steps of AArch64 (`Impl/RsaOaep/AArch64.lean`) and the frames, slots,
byte loops and RSA calls of the ARMv7 RSASSA-PSS functions
(`Impl/RsaPss/Arm.lean`), whose definitions this file reuses: the public-key
operation with the precomputed modulus (`vg_rsa_public_precomputed_checked`)
when encrypting, the private-key operation checked against `e`
(`vg_rsa_private_checked`) when decrypting.

Each function runs in the frames of `wrap`: a push of every register, and a
frame of `frameBytes` bytes whose first 64 hold the RSA operation's stack
arguments and the rest the slots. The first 8192 bytes of `scratch` are
ours (`oEm`, …); the RSA operation gets the rest. Every value lives in a
slot between the pieces of code: the blocks that only address the stack
(through `sp` and `r12 = sp`) set up the registers of the byte loops and of
the calls, which address our buffers through pointers alone. `update` and
`finalize` take some of their arguments on the stack: each call of them is
in a frame that pushes those (`Impl/Pbkdf2/Stream/Arm.lean`), below our
frame.

## MGF1

`mgfXor`: `dst ⊕= MGF1(src, dstLen)` with the hash function of the table
that is our argument `j`, the addresses and lengths in the slots `sSrc`,
`sSrcLen`, `sDst`, `sDstLen`, as on AArch64
(`Impl/RsaOaep/AArch64/Mgf1/Table.lean`). The table's address is copied to
the slot `sTab`, and its digest length `hLen` (its word 6) to `sHl`; the
hash function's `init`, `update` and `finalize` are the table's functions
0, 1 and 2, which it calls indirectly (`tcall`: their address, the table's
word `j`, into `r4`, then `blx r4`, in the frame of their stack arguments,
of whichever of the functions `Fns` lists is at that address). For each
counter `c` from 0, while
`done = c hLen` is below `dstLen`, the state at `scratch + oSt` is set by
`init`, `update` absorbs `src` and `I2OSP(c, 4)` (at `scratch + oCtr`),
`finalize` writes the digest to `scratch + oDig`, and its first
`min(hLen, dstLen - done)` bytes are XORed into `dst + done`
(`Impl.RsaPss.Arm.xorBody`). Every length is public.

## Encryption

`encryptPrecomputed(out = r0, out_len = r1, n = r2, n_len = r3, e, e_len,
label, label_len, msg, msg_len, seed, seed_len, scratch, scratch_len, pre,
pre_len, hash, mgf1)`, the last fourteen on the stack. If `k < 2 hLen + 2` or
`msg_len > k - 2 hLen - 2` (public), it writes zeros to `out` and returns 0.
Otherwise it writes `EM = 0x00 ‖ seed ‖ DB` to `scratch` (`DB = lHash ‖ 0… ‖
0x01 ‖ M`, the label hashed with `H`), masks `DB` with MGF1 of the seed and
then the seed with MGF1 of `maskedDB`, and returns the precomputed public
operation of `EM` into `out`, `H` being the hash function of the table
`hash` and MGF1's that of the table `mgf1`.

## Decryption

`decrypt(out = r0, out_len = r1, msg_len = r2, n = r3, n_len, e, e_len, p,
p_len, q, q_len, dp, dp_len, dq, dq_len, qinv, qinv_len, label, label_len,
ct, ct_len, scratch, scratch_len, hash, mgf1)`, the last twenty-one on the
stack.
`vg_rsa_private_checked` writes `EM` (or zeros) to `scratch` and returns `r`
(1, 0 or 2), which only selects values without a branch. If
`k < 2 hLen + 2` (public), the result is `r = 2 ? 2 : 0`, with zeros to
`out` and `*msg_len`. Otherwise, without a branch on anything secret: the
label is hashed (`H`) to `scratch + oLh`, the seed and `DB` unmasked in
place (MGF1 over the hash function of `mgf1`); the accumulator `acc` ORs `EM`'s first byte into the
comparison of `lHash'` with `lHash` (`Bignum.Arm.compareBytes`); the scan of
`T = DB[hLen..]` (`t = k - 2 hLen - 1` bytes, `Impl.RsaPss.Arm.scanBody`)
finds the index `idx` and the value of its first byte that is not zero, if
any, and `acc` takes in that this byte is `0x01`; `T` is copied into the
2048-byte buffer `scratch + oBuf`, zeros after it, and shifted left by
`idx + 1` bytes in ten passes (`Impl.RsaPss.Arm.passBody`), pass `j` moving
each of its first 1024 bytes `2^j` bytes under the mask of bit `j` of
`idx + 1`: the message, then zeros. With `ok` all ones exactly when `r = 1`
and `acc = 0`, `out` receives the buffer's first `k` bytes ANDed with `ok`,
`*msg_len` receives `(t - idx - 1) ∧ ok`, and the result is
`(ok ∧ 1) ∨ (r = 2 ? 2 : 0)`.

ARMv7 has no conditional select or subtraction with borrow: every
comparison of a secret is the top bit of a difference of numbers below
`2^31`, and every selection a mask.
-/

@[expose] public section

namespace VG.Impl.RsaOaep.Arm

open VG VG.Arm
open VG.Impl.RsaPkcs1Sig.Arm (wrap)
open VG.Impl.RsaPss.Arm (seqs mw sp0 st ld atS countLoop copyArg arg frameBytes sS sCtr sDone sAcc sPos sA sD
  sPc oRsa)
open VG.Impl.Pbkdf2.Stream.Arm (Hash)

/-! ## The slots

Besides those of `Impl/RsaPss/Arm.lean` that we use as it does (`sS`,
`sCtr`, `sDone`, `sAcc`, and `sPos` for `idx`, `sA`, `sD`, `sPc` for the
shift). -/

/-- MGF1's source and destination: their addresses and lengths. -/
def sSrc : Nat := 68
def sSrcLen : Nat := 72
def sDst : Nat := 76
def sDstLen : Nat := 80
/-- The private-key operation's result. -/
def sRes : Nat := 84
/-- The mask `ok`. -/
def sOk : Nat := 88
/-- MGF1's slots of its hash function's table: the table's address, and its
digest length. -/
def sTab : Nat := 120
def sHl : Nat := 124

/-! ## Our part of `scratch` -/

/-- `EM`: `k` bytes. -/
def oEm : Nat := 0
/-- The buffer in which decryption shifts `T`: 2048 bytes. -/
def oBuf : Nat := 1024
/-- The streaming state (at most 256 bytes). -/
def oSt : Nat := 3072
/-- The digest `finalize` writes (at most 64 bytes). -/
def oDig : Nat := 3328
/-- `lHash`, when decrypting (at most 64 bytes). -/
def oLh : Nat := 3392
/-- MGF1's counter. -/
def oCtr : Nat := 3456
/-- The working space of `update` and `finalize` (at most 512 bytes). -/
def oW : Nat := 3520

/-! ## Calls of the streaming functions -/

/-- `update`'s stack arguments pushed around its call (the data, its
length and the working space, in `r1`, `r7` and `r10`). -/
def updCall (G : Hash) : Prog isa := .frame (.push [.r1, .r7, .r10, .r12]) (.call G.updN G.updC) (.pop .r1 16)

/-- `finalize`'s stack arguments pushed around its call (`out` and the
working space, in `r1` and `r12`). -/
def finCall (G : Hash) : Prog isa := .frame (.push [.r1, .r12]) (.call G.finN G.finC) (.pop .r1 8)

/-- `r12 := r10`, the working space for `finalize`. -/
def toR12 : List Instr := [.mov .r12 (.reg .r10)]

/-- The functions an indirect call of each of a table's functions may
reach: for each of `init`, `update` and `finalize`, that function of every
table of the interface, by name. -/
structure Fns where
  init : List (String × Prog isa)
  upd : List (String × Prog isa)
  fin : List (String × Prog isa)

/-- The table's function `j`'s address (the table's word `j`) into `r4`. -/
def tload (j : Nat) : List Instr := [ld .r4 sTab, .ldr .r4 .r4 (4 * j)]

/-- The call of the table's function `j`, among `ts`: its address into
`r4`, then `blx r4`. -/
def tcall (j : Nat) (ts : List (String × Prog isa)) : Prog isa :=
  .seq (.block (tload j)) (Code.icalls (.blx .r4) ts)

/-- The same in a frame pushing `rs` (its stack arguments), popping `n`
bytes. -/
def tcallF (j : Nat) (ts : List (String × Prog isa)) (rs : List Reg) (n : Nat) : Prog isa :=
  .seq (.block (tload j)) (.frame (.push rs) (Code.icalls (.blx .r4) ts) (.pop .r1 n))

/-! ## MGF1 -/

section Mgf

variable (f : Fns)

/-- `init(state)`, `update` and `finalize` through the table. -/
def callInit : Prog isa := tcall 0 f.init
def callUpd : Prog isa := tcallF 1 f.upd [.r1, .r7, .r10, .r12] 16
def callFin : Prog isa := tcallF 2 f.fin [.r1, .r12] 8

/-- `init(state)`. -/
def initArgs : List Instr := sp0 :: atS .r0 oSt

/-- `update(state, 0, src, srcLen, work)`. -/
def updSrcArgs : List Instr :=
  sp0 :: (atS .r0 oSt ++ [ld .r1 sSrc, ld .r7 sSrcLen] ++ atS .r10 oW ++ [mw .r2 0, mw .r3 0])

/-- The counter's place (`r0`) and the counter (`r1`), for `ctrPut`. -/
def ctrSet : List Instr := sp0 :: (atS .r0 oCtr ++ [ld .r1 sCtr])

/-- `update(state, srcLen, scratch + oCtr, 4, work)`. -/
def updCtrArgs : List Instr :=
  sp0 :: (atS .r0 oSt ++ atS .r1 oCtr ++ [mw .r7 4] ++ atS .r10 oW ++ [ld .r2 sSrcLen, mw .r3 0])

/-- `finalize(state, srcLen + 4, scratch + oDig, work)`, the working space in
`r10` until `toR12`. -/
def finArgs : List Instr :=
  sp0 :: (atS .r0 oSt ++ atS .r1 oDig ++ atS .r10 oW ++ [ld .r2 sSrcLen, .dp .add .r2 .r2 (.imm 4), mw .r3 0])

/-- `dst + done` (`r0`), the digest (`r1`) and `min(hLen, dstLen - done)`
(`lr`), for `xorBody`: `hLen` unless `dstLen - done < hLen`, the top bit of
the difference, both below `2^31`. -/
def xorSet : List Instr :=
  sp0 :: ([ld .r0 sDst, ld .r2 sDone, .dp .add .r0 .r0 (.reg .r2)] ++ atS .r1 oDig ++
    [ld .r3 sDstLen, .dp .sub .r3 .r3 (.reg .r2), ld .r4 sHl, .dp .sub .r5 .r3 (.reg .r4),
      .mov .r5 (.shifted .r5 .lsr 31), mw .r6 0, .dp .sub .r5 .r6 (.reg .r5), .dp .eor .r6 .r3 (.reg .r4),
      .dp .and .r6 .r6 (.reg .r5), .dp .eor .lr .r4 (.reg .r6)])

/-- The next counter, and the flags of `done ≥ dstLen`. -/
def mgfNext : List Instr :=
  [sp0, ld .r0 sCtr, .dp .add .r0 .r0 (.imm 1), st .r0 sCtr, ld .r0 sDone, ld .r1 sHl, .dp .add .r0 .r0 (.reg .r1),
    st .r0 sDone, ld .r1 sDstLen, .dp .sub .r0 .r0 (.reg .r1), .mov .r0 (.shifted .r0 .lsr 31), .cmp .r0 (.imm 0)]

/-- One block of the mask: the digest of `src ‖ I2OSP(c, 4)`, XORed into
`dst`. -/
def mgfRound : Prog isa :=
  seqs [.block initArgs, callInit f, .block updSrcArgs, callUpd f, .block ctrSet,
    .block Impl.RsaPss.Arm.ctrPut, .block updCtrArgs, callUpd f, .block finArgs, .block toR12, callFin f,
    .block xorSet, countLoop Impl.RsaPss.Arm.xorBody, .block mgfNext]

/-- The table that is our argument `j` to `sTab`, and its digest length (its
word 6) to `sHl`. -/
def tabArgs (j : Nat) : List Instr := [sp0, ld .r0 (arg j), st .r0 sTab, .ldr .r0 .r0 24, st .r0 sHl]

/-- `dst ⊕= MGF1(src, dstLen)`, for `dstLen > 0`, with the hash function of
the table that is our argument `j`. -/
def mgfXor (j : Nat) : Prog isa := .seq (.block (tabArgs j ++ Impl.RsaPss.Arm.mgfInit)) (.loop (mgfRound f) .ne)

end Mgf

/-! ## Common pieces -/

section Common



/-- `update(state, 0, label, label_len, work)`, with the label argument `j`
and its length `j + 1`. -/
def updLabArgs (j : Nat) : List Instr :=
  sp0 :: (atS .r0 oSt ++ [ld .r1 (arg j), ld .r7 (arg (j + 1))] ++ atS .r10 oW ++ [mw .r2 0, mw .r3 0])

/-- `finalize(state, label_len, scratch + o, work)`. -/
def finLabArgs (j o : Nat) : List Instr :=
  sp0 :: (atS .r0 oSt ++ atS .r1 o ++ atS .r10 oW ++ [ld .r2 (arg (j + 1)), mw .r3 0])

/-- The label's hash to `scratch + o`, the label being argument `j`, with
the hash function of the table whose address is in `sTab`: its `init`,
`update` and `finalize`, each called indirectly (`tcall`, `tcallF`). -/
def hashLabelT (f : Fns) (j o : Nat) : Prog isa :=
  seqs [.block initArgs, callInit f, .block (updLabArgs j), callUpd f, .block (finLabArgs j o), .block toR12,
    callFin f]

/-- MGF1's slots for masking `DB` (`k - hLen - 1` bytes at `EM + 1 + hLen`)
with the seed (`hLen` bytes at `EM + 1`), `k` being argument `j` and `hLen`
in `r8` (`dLoad`). -/
def dbArgs (j : Nat) : List Instr :=
  sp0 :: (atS .r0 (oEm + 1) ++ [.dp .add .r0 .r0 (.reg .r8), ld .r1 (arg j), .dp .add .r2 .r8 (.imm 1),
    .dp .sub .r1 .r1 (.reg .r2)] ++ atS .r2 (oEm + 1) ++ [.mov .r3 (.reg .r8), st .r0 sDst, st .r1 sDstLen,
    st .r2 sSrc, st .r3 sSrcLen])

/-- MGF1's slots for masking the seed with `DB`, `hLen` in `r8`. -/
def seedArgs (j : Nat) : List Instr :=
  sp0 :: (atS .r0 (oEm + 1) ++ [.mov .r1 (.reg .r8)] ++ atS .r2 (oEm + 1) ++
    [.dp .add .r2 .r2 (.reg .r8), ld .r3 (arg j), .dp .add .r4 .r8 (.imm 1), .dp .sub .r3 .r3 (.reg .r4),
      st .r0 sDst, st .r1 sDstLen, st .r2 sSrc, st .r3 sSrcLen])

end Common

/-! ## The label's hash function's digest length -/

/-- The table that is our argument `j` to `sTab`. -/
def tabSlot (j : Nat) : List Instr := [sp0, ld .r0 (arg j), st .r0 sTab]

/-- The digest length `hLen` of the table that is our argument `j` (its
word 6), to `r8`, for the block after it, which addresses only the stack. -/
def dLoad (j : Nat) : List Instr := [ld .r8 (arg j), .ldr .r8 .r8 24]

/-- The digest lengths of the hash functions whose tables the functions take
(MD5, SHA-1, SHA-224 and SHA-512/224, SHA-256 and SHA-512/256, SHA-384,
SHA-512). -/
def lens : List Nat := [16, 20, 28, 32, 48, 64]

/-- The shape of a hash function with only the digest length `d`, which is
all the code with the hash function's calls through a table uses of it. -/
def ofLen (d : Nat) : Hash := ⟨0, 0, d, 0, 0, "", .block [], "", .block [], "", .block []⟩

/-- `b d` for the digest length `d` in `r1`, among `ds`: the last if it is
none of the others. -/
def byLen (b : Nat → Prog isa) : List Nat → Prog isa
  | [] => .block []
  | [d] => b d
  | d :: ds => .seq (.block [.cmp .r1 (.imm (BitVec.ofNat 32 d))]) (.ite .eq (b d) (byLen b ds))

/-! ## Encryption -/

section Enc

variable (f : Fns)

/-- `scratch` to its slot; the flags of `k < 2 hLen + 2` or
`msg_len > k - 2 hLen - 2`: the top bit of `k - 2 hLen - 2`, `msg_len ≥ 1024`,
or the top bit of `k - 2 hLen - 2 - msg_len`, all three of numbers below
`2^31` once the first two are clear. -/
def encChk : List Instr :=
  [sp0, ld .r0 (arg 12), st .r0 sS, ld .r0 (arg 3), .dp .add .r1 .r8 (.reg .r8), .dp .add .r1 .r1 (.imm 2),
    .dp .sub .r0 .r0 (.reg .r1),
    .mov .r1 (.shifted .r0 .lsr 31), ld .r2 (arg 9), .dp .orr .r1 .r1 (.shifted .r2 .lsr 10),
    .dp .sub .r3 .r0 (.reg .r2), .dp .orr .r1 .r1 (.shifted .r3 .lsr 31), .cmp .r1 (.imm 0)]

/-- Zeros to `out`, for `maskBytes`, and 0 returned. -/
def encFail : Prog isa :=
  seqs [.block [sp0, ld .r0 (arg 0), ld .lr (arg 3), mw .r2 0], Bignum.Arm.maskBytes, .block [mw .r0 0]]

/-- `EM`'s `k` bytes, for `maskBytes` with a zero mask. -/
def clrEm : List Instr := sp0 :: (atS .r0 oEm ++ [mw .r2 0, ld .lr (arg 3)])

/-- The seed to `EM + 1`, for `copyBytes`. -/
def seedSet : List Instr := sp0 :: (atS .r0 (oEm + 1) ++ [ld .r1 (arg 10), .mov .lr (.reg .r8)])

/-- `lHash` (the digest at `scratch + oDig`) to `EM + 1 + hLen`, for
`copyBytes`. -/
def lhSet : List Instr :=
  sp0 :: (atS .r0 (oEm + 1) ++ [.dp .add .r0 .r0 (.reg .r8)] ++ atS .r1 oDig ++ [.mov .lr (.reg .r8)])

/-- `EM + k - mLen - 1` (`r0`), the message (`r1`) and its length (`lr`). -/
def msgPos : List Instr :=
  sp0 :: (atS .r0 oEm ++ [ld .r1 (arg 3), .dp .add .r0 .r0 (.reg .r1), ld .lr (arg 9), .dp .sub .r0 .r0 (.reg .lr),
    .dp .sub .r0 .r0 (.imm 1), ld .r1 (arg 8)])

/-- `EM`, before masking: zeros, the seed, `lHash` (with the hash function
of the table `hash`, our argument 16, whose address it stores to `sTab`
first), `0x01` and the message. -/
def encEm : Prog isa :=
  seqs [.block clrEm, Bignum.Arm.maskBytes, .block (dLoad 16), .block seedSet, Bignum.Arm.copyBytes,
    .block (tabSlot 16), hashLabelT f 6 oDig, .block (dLoad 16), .block lhSet, Bignum.Arm.copyBytes, .block msgPos, .block Impl.RsaPss.Arm.put1,
    .ite .eq (.block []) Bignum.Arm.copyBytes]

/-- The arguments of the precomputed public operation: `out` (`k` bytes),
`pre` (`pre_len` words), `e`, `EM` as the input (`k` bytes), and the rest
of `scratch`. -/
def pubArgs : List Instr :=
  [sp0] ++ copyArg 4 0 ++ copyArg 5 1 ++ atS .r0 oEm ++ [st .r0 8] ++ copyArg 3 3 ++ atS .r0 oRsa ++
    [st .r0 16, ld .r0 (arg 13), mw .r1 1024, .dp .sub .r0 .r0 (.reg .r1), st .r0 20, ld .r0 (arg 0),
      ld .r1 (arg 3), ld .r2 (arg 14), ld .r3 (arg 15)]

variable (pubN : String) (pubC : Prog isa)

/-- The saved `r10`, the address of the RSA operation a body calls
(`Impl.Arm.callSlot`), from the inner frame's base. -/
def oFn : Nat := frameBytes + 40

/-- Encryption's body, the same for every public operation. -/
def encBodyName : String := "vg_rsa_oaep_encrypt_precomputed_body"

/-- After the checks, calling the public operation by its address, which
the caller leaves in `r10` and the push saves at `oFn`, so that the body is
the same code for every public operation (`encBodyName`), which `Fn` wraps
for each. -/
def encMain : Prog isa :=
  seqs [encEm f, .block (dLoad 16), .block (dbArgs 3), mgfXor f 17, .block (dLoad 16), .block (seedArgs 3),
    mgfXor f 17, .block pubArgs, Impl.Arm.callSlot pubN oFn pubC]

/-- The inner frame's body: the checks for the digest length of the table
`hash` (our argument 16, `dLoad`), then `encMain`. The code is the same for
every hash function: it reads the digest length where it uses it. -/
def encBody : Prog isa :=
  seqs [.block (dLoad 16), .block encChk, .ite .ne (encFail) (encMain f pubN pubC)]

/-- `vg_rsa_oaep_encrypt_precomputed`, calling a precomputed public operation
by its name, with the label's hash function the table that is its argument
16 (`hash`) and MGF1's the table that is its argument 17 (`mgf1`). -/
def encryptPrecomputed : Prog isa := wrap frameBytes (encBody f pubN pubC)

end Enc

/-! ## Decryption -/

section Dec

variable (f : Fns)

/-- `scratch` to its slot. -/
def decStart : List Instr := [sp0, ld .r0 (arg 21), st .r0 sS]

/-- The arguments of `vg_rsa_private_checked`: `EM`'s place (`k` bytes), `n`,
`e`, the ciphertext as the input (`k` bytes), the private key, and the rest
of `scratch`. -/
def privArgs : List Instr :=
  [sp0] ++ copyArg 5 0 ++ copyArg 6 1 ++ copyArg 19 2 ++ copyArg 4 3 ++ copyArg 7 4 ++ copyArg 8 5 ++
    copyArg 9 6 ++ copyArg 10 7 ++ copyArg 11 8 ++ copyArg 8 9 ++ copyArg 13 10 ++ copyArg 10 11 ++
    copyArg 15 12 ++ copyArg 8 13 ++ atS .r0 oRsa ++ [st .r0 56, ld .r0 (arg 22), mw .r1 1024,
    .dp .sub .r0 .r0 (.reg .r1), st .r0 60] ++ atS .r0 oEm ++ [ld .r1 (arg 4), ld .r2 (arg 3), ld .r3 (arg 4)]

/-- The result to its slot; the flags of `k < 2 hLen + 2`. -/
def decChk : List Instr :=
  [sp0, st .r0 sRes, ld .r0 (arg 4), .dp .add .r1 .r8 (.reg .r8), .dp .add .r1 .r1 (.imm 2), .dp .sub .r0 .r0 (.reg .r1),
    .mov .r0 (.shifted .r0 .lsr 31),
    .cmp .r0 (.imm 0)]

/-- `r0 := (r = 2) ? 2 : 0`, for `r` (in its slot) 0, 1 or 2: the top bit of
`(r ⊕ 2) - 1`, doubled. -/
def faultBit : List Instr :=
  [ld .r1 sRes, .dp .eor .r1 .r1 (.imm 2), .dp .sub .r1 .r1 (.imm 1), .mov .r1 (.shifted .r1 .lsr 31),
    .mov .r0 (.shifted .r1 .lsl 1)]

/-- `msg_len` (`r1`), and the length `r3` and zero (`r2`) to store there. -/
def mlFail : List Instr := [sp0, ld .r1 (arg 2), mw .r3 0, mw .r2 0]

/-- `*msg_len := r3`, as two words. -/
def mlStore : List Instr := [.str .r3 .r1 0, .str .r2 .r1 4]

/-- Zeros to `out` and `*msg_len`, and the result `(r = 2) ? 2 : 0`. -/
def decFail : Prog isa :=
  seqs [.block [sp0, ld .r0 (arg 0), ld .lr (arg 4), mw .r2 0], Bignum.Arm.maskBytes, .block mlFail, .block mlStore,
    .block (sp0 :: faultBit)]

/-- `lHash'` (`EM + 1 + hLen`) and `lHash`, for `compareBytes`. -/
def cmpSet : List Instr :=
  sp0 :: (atS .r0 (oEm + 1) ++ [.dp .add .r0 .r0 (.reg .r8)] ++ atS .r1 oLh ++ [mw .r2 0, .mov .lr (.reg .r8)])

/-- `EM` (`r0`), with the comparison in `r2`. -/
def accSet : List Instr := sp0 :: atS .r0 oEm

/-- `r2 := EM[0] ∨ r2`. -/
def accPut : List Instr := [.ldrb .r3 .r0 0, .dp .orr .r2 .r2 (.reg .r3)]

/-- `acc := r2`, to its slot. -/
def accSave : List Instr := [sp0, st .r2 sAcc]

/-- The scan's registers: `T` (`r0`), the index (`r1`), the bytes left
(`lr = t`), the first nonzero byte's index (`r4`) and value (`r5`), all ones
while none is found (`r6`), and 0 (`r7`). -/
def scanSet : List Instr :=
  sp0 :: (atS .r0 (oEm + 1) ++ [.dp .add .r0 .r0 (.reg .r8), .dp .add .r0 .r0 (.reg .r8), ld .lr (arg 4),
    .dp .add .r1 .r8 (.reg .r8), .dp .add .r1 .r1 (.imm 1), .dp .sub .lr .lr (.reg .r1),
    mw .r1 0, mw .r4 0, mw .r5 0, mw .r7 0, .dp .sub .r6 .r7 (.imm 1)])

/-- `acc |= (val ⊕ 1) | notFound`, and `idx` to its slot. -/
def scanEnd : List Instr :=
  [sp0, ld .r1 sAcc, .dp .eor .r5 .r5 (.imm 1), .dp .orr .r5 .r5 (.shifted .r6 .lsr 31), .dp .orr .r1 .r1 (.reg .r5),
    st .r1 sAcc, st .r4 sPos]

/-- The buffer's 2048 bytes, for `maskBytes` with a zero mask. -/
def clrBuf : List Instr := sp0 :: (atS .r0 oBuf ++ [mw .r2 0, mw .lr 2048])

/-- `T` to the buffer, for `copyBytes`. -/
def tSet : List Instr :=
  sp0 :: (atS .r0 oBuf ++ atS .r1 (oEm + 1) ++ [.dp .add .r1 .r1 (.reg .r8), .dp .add .r1 .r1 (.reg .r8),
    ld .lr (arg 4), .dp .add .r2 .r8 (.reg .r8), .dp .add .r2 .r2 (.imm 1),
    .dp .sub .lr .lr (.reg .r2)])

/-- A pass's registers: the buffer (`r0`), the byte `d` after it (`r1`), its
first 1024 bytes (`lr`) and the mask of bit 0 of the distance left (`r2`). -/
def passSet : List Instr :=
  sp0 :: (atS .r0 oBuf ++ [ld .r1 sD, .dp .add .r1 .r0 (.reg .r1), ld .r2 sA, .dp .and .r2 .r2 (.imm 1), mw .r3 0,
    .dp .sub .r2 .r3 (.reg .r2), mw .lr 1024])

def passOne : Prog isa := seqs [.block passSet, countLoop Impl.RsaPss.Arm.passBody, .block Impl.RsaPss.Arm.passNext]

/-- The buffer shifted left by `idx + 1` bytes, in ten passes. -/
def shift : Prog isa := .seq (.block Impl.RsaPss.Arm.shInit) (.loop passOne .ne)

/-- `ok`: all ones exactly when `r = 1` and `acc = 0` (each below `2^31`), to
its slot. -/
def okMask : List Instr :=
  [sp0, ld .r0 sRes, .dp .eor .r0 .r0 (.imm 1), .dp .sub .r0 .r0 (.imm 1), .mov .r0 (.shifted .r0 .lsr 31), ld .r1 sAcc,
    .dp .sub .r1 .r1 (.imm 1), .mov .r1 (.shifted .r1 .lsr 31), .dp .and .r0 .r0 (.reg .r1), mw .r1 0,
    .dp .sub .r0 .r1 (.reg .r0), st .r0 sOk]

/-- The buffer's first `k` bytes to `out`, for `copyBytes`. -/
def outSet : List Instr := sp0 :: (atS .r1 oBuf ++ [ld .r0 (arg 0), ld .lr (arg 4)])

/-- `out` ANDed with `ok`, for `maskBytes`. -/
def outMask : List Instr := [sp0, ld .r0 (arg 0), ld .lr (arg 4), ld .r2 sOk]

/-- `msg_len` (`r1`), its length `(t - idx - 1) ∧ ok` (`r3`) and zero (`r2`). -/
def mlSet : List Instr :=
  [sp0, ld .r3 (arg 4), .dp .add .r1 .r8 (.reg .r8), .dp .add .r1 .r1 (.imm 2), .dp .sub .r3 .r3 (.reg .r1),
    ld .r1 sPos, .dp .sub .r3 .r3 (.reg .r1),
    ld .r1 sOk, .dp .and .r3 .r3 (.reg .r1), ld .r1 (arg 2), mw .r2 0]

/-- The result `(ok ∧ 1) ∨ ((r = 2) ? 2 : 0)`. -/
def decRet : List Instr := sp0 :: (faultBit ++ [ld .r1 sOk, .dp .and .r1 .r1 (.imm 1), .dp .orr .r0 .r0 (.reg .r1)])

/-- After the private operation and the check of `k`: the decoding. -/
def decMain : Prog isa :=
  seqs [.block (tabSlot 23), hashLabelT f 17 oLh, .block (dLoad 23), .block (seedArgs 4), mgfXor f 24,
    .block (dLoad 23), .block (dbArgs 4), mgfXor f 24, .block (dLoad 23), .block cmpSet,
    Bignum.Arm.compareBytes, .block accSet, .block accPut, .block accSave, .block (dLoad 23), .block scanSet,
    countLoop Impl.RsaPss.Arm.scanBody, .block scanEnd, .block clrBuf, Bignum.Arm.maskBytes, .block (dLoad 23),
    .block tSet, Bignum.Arm.copyBytes, shift, .block okMask, .block outSet, Bignum.Arm.copyBytes, .block outMask,
    Bignum.Arm.maskBytes, .block (dLoad 23), .block mlSet,
    .block mlStore, .block decRet]

variable (privN : String) (privC : Prog isa)

/-- After the private operation: the digest length of the table `hash` (our
argument 23, `dLoad`), the result to its slot, the check of `k`, and the
decoding. The code is the same for every hash function: it reads the digest
length where it uses it. -/
def decTail : Prog isa := seqs [.block (dLoad 23), .block decChk, .ite .ne decFail (decMain f)]

/-- The inner frame's body: the private operation, then the tail. -/
def decBody : Prog isa := seqs [.block decStart, .block privArgs, .call privN privC, decTail f]

/-- `vg_rsa_oaep_decrypt`, calling a checked private operation by its name,
with the label's hash function the table that is its argument 23 (`hash`)
and MGF1's the table that is its argument 24 (`mgf1`). -/
def decrypt : Prog isa := wrap frameBytes (decBody f privN privC)

/-- The arguments of `vg_rsa_private_checked_precomputed`: those of
`vg_rsa_private_checked`, then `pre` and `pre_len` (our arguments 25 and 26)
as its stack arguments 16 and 17, the slots `sS` and `sSrc`, which nothing
reads before `fixScr`. -/
def privArgsP : List Instr := privArgs ++ [sp0, ld .r4 (arg 25), st .r4 64, ld .r4 (arg 26), st .r4 68]

/-- `scratch` back to its slot after the call (through `r4`, keeping the
result in `r0`). -/
def fixScr : List Instr := [sp0, ld .r4 (arg 21), st .r4 sS]

/-- Decryption's body, the same for every private operation. -/
def decBodyName : String := "vg_rsa_oaep_decrypt_precomputed_body"

/-- `decBody`, calling `vg_rsa_private_checked_precomputed` with `pre`, by its
address, which the caller leaves in `r10` and the push saves at `oFn`
(`Impl.Arm.callSlot`), so that the body is the same code for every private
operation (`decBodyName`), which `Fn` wraps for each. -/
def decBodyP : Prog isa :=
  seqs [.block decStart, .block privArgsP, Impl.Arm.callSlot privN oFn privC, .block fixScr, decTail f]

/-- `vg_rsa_oaep_decrypt_precomputed`: `decrypt`, with the key's precomputed
values `pre` and `pre_len` (after `mgf1`), which it passes to
`vg_rsa_private_checked_precomputed`. -/
def decryptP : Prog isa := wrap frameBytes (decBodyP f privN privC)

end Dec

end VG.Impl.RsaOaep.Arm
