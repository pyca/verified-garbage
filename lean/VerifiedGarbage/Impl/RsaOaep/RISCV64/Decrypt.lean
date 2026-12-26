module

public import VerifiedGarbage.Impl.RsaOaep.RISCV64
public import VerifiedGarbage.Impl.Rsa.RISCV64.Priv

/-!
# RSAES-OAEP decryption (RFC 8017 §7.1.2) on RISC-V

`vg_rsa_oaep_decrypt(out = a0, out_len = a1, msg_len = a2, n = a3,
n_len = a4, e = a5, e_len = a6, p = a7, p_len, q, q_len, dp, dp_len, dq,
dq_len, qinv, qinv_len, label, label_len, ct, ct_len, scratch, scratch_len,
hash, mgf1)`, the last seventeen on the stack, with the label's hash function
that of the table `hash` (its stack argument 15) and MGF1 over that of the
table `mgf1` (its stack argument 16), both of the interface `MdHash`, which it
calls, with `vg_rsa_private_checked`. The steps are those of PPC64LE
(`Impl/RsaOaep/PPC64LE/Decrypt.lean`): after the private operation, the
digest length of `hash` (its word 6) is read where it is used (`lenLoad`),
one body for every hash function.

It runs in the frame of encryption (`Impl/RsaOaep/RISCV64.lean`, `save` and
`restore`), with the same part of `scratch` and its MGF1 (`mgfXorT`,
`seedArgs`, `dbArgs`). The values the code keeps across the calls are in
`s1`–`s5`: `s5` = `scratch`, `s1` = `k = n_len`, `s2` = `out`, `s3` =
`msg_len`, and, after the private operation, `s4` its result `r` (1, 0 or
2), zero-extended from the 32 bits the calling convention gives it. The
label and its length are read from our stack arguments when they are hashed,
after MGF1 has used `s6`–`s11`.

`vg_rsa_private_checked` takes twelve arguments on the stack: it is called
from a frame of its own of `privBytes` bytes below ours, which holds them,
and writes `EM` (or zeros) to `EM`'s place in `scratch`, with the rest of
`scratch` from `oRsa` as its working space. Its result only selects values
without a branch. If `k < 2 hLen + 2` (public), the result is
`r = 2 ? 2 : 0`, with zeros to `out` and `*msg_len`. Otherwise, without a
branch on anything secret: the seed and `DB` are unmasked in place (`G`),
and the label is hashed (`H`) to `scratch + oDig`; an accumulator `acc`
(`s11`) ORs together `EM`'s first byte and `lHash' ⊕ lHash`; the scan over
`T = DB[hLen..]` (`t = k - 2 hLen - 1` bytes) finds the index `idx` (`s6`)
of its first `0x01` with masks, and ORs into `acc` a mask if a byte before
it is neither zero nor `0x01`, or if there is none; `T` is copied into the
2048-byte buffer `scratch + oBuf`, zeros after it, and shifted left by
`idx + 1` bytes in ten passes, pass `j` replacing each of its first `k`
bytes by the one `2^j` bytes after it under the mask of bit `j` of
`idx + 1`: the message, then zeros. With `ok` (`s7`) all ones exactly when
`r = 1` and `acc = 0`, `out` receives the buffer's first `k` bytes ANDed
with `ok`, `*msg_len` receives `(t - idx - 1) ∧ ok`, and the result is
`(ok ∧ 1) ∨ (r = 2 ? 2 : 0)`.

The buffer is past the reach of an immediate and so addressed from
`scratch + oBuf` (`bufBase`). A comparison `a < b` of values below `2⁶³` is
the top bit of `a - b`, and `x ≠ 0` is the top bit of `x ∨ -x`. Every
branch and address depends only on the pointers and the lengths.
-/

@[expose] public section

namespace VG.Impl.RsaOaep.RISCV64.Dec

open VG VG.RISCV64
open VG.Impl.Hmac.Stream.RISCV64 (Hash mov)
open VG.Impl.Bignum.RISCV64 (countLoop)
open VG.Impl.RsaPkcs1Sig.RISCV64 (copyLoop fillLoop)
open VG.Impl.RsaOaep.RISCV64 (frameBytes argBase save restore zeroOut oEm oSt oDig oRsa mgfXorT seedArgs dbArgs Fns
  chkK)

/-! ## More of our part of `scratch` -/

/-- The buffer in which `T` is shifted: 2048 bytes. -/
def oBuf : Nat := 2560

/-- `d := scratch + oBuf`. -/
def bufBase (d : Reg) : List Instr := [.addi d .s5 2047, .addi d d 513]

/-! ## The entry -/

/-- The arguments into the registers that keep them: `scratch` (our stack
argument 13), `k`, `out` and `msg_len`. -/
def prologue : List Instr := [argBase, .load .d .s5 .t6 104, mov .s1 .a4, mov .s2 .a0, mov .s3 .a2]

/-! ## The private operation -/

/-- The frame from which `vg_rsa_private_checked` is called: its twelve
stack arguments, at its `sp`; with `pc`, the fourteen of
`vg_rsa_private_checked_precomputed`. -/
def privBytes : Bool → Nat
  | false => 96
  | true => 112

/-- `vg_rsa_private_checked`, or with `pc` `vg_rsa_private_checked_precomputed`. -/
def privCall : Bool → Prog isa
  | false => .call "vg_rsa_private_checked" Impl.Rsa.RISCV64.Priv.code
  | true => .call "vg_rsa_private_checked_precomputed" Impl.Rsa.RISCV64.Priv.codeP

/-- Our stack argument `j` (`p_len` … `qinv_len`) to its stack argument
`j + 1`. -/
def copyArg (j : Nat) : List Instr := [.load .d .t1 .t6 (8 * j), .store .d .t1 .t0 (8 * (j + 1))]

/-- Its arguments, with `t0` its `sp` and `t6` our first stack argument: on
the stack `p` (`a7`) and our stack arguments 0 to 8, then the rest of
`scratch` from `oRsa` and `scratch_len - 1024`; in the registers `EM`'s
place (`k` bytes), `n`, `e` and the ciphertext (`k` bytes). -/
def privArgsM (pc : Bool) : List Instr :=
  [.addSp .t0 0, .addSp .t6 (privBytes pc + frameBytes), .store .d .a7 .t0 0] ++ (List.range 9).flatMap copyArg ++
    [.li .t1 1024, .shift .sll .d .t1 .t1 3, .add .t1 .s5 .t1, .store .d .t1 .t0 80, .load .d .t1 .t6 112,
      .addi .t1 .t1 (-1024), .store .d .t1 .t0 88, mov .a2 .a3, mov .a3 .s1, mov .a4 .a5, mov .a5 .a6,
      .load .d .a6 .t6 88, mov .a7 .s1, .addi .a0 .s5 oEm, mov .a1 .s1]

/-- With `pc`, `pre` and `pre_len` (our stack arguments 17 and 18) to its
stack arguments 12 and 13. -/
def privTail : Bool → List Instr
  | false => []
  | true => [.load .d .t1 .t6 136, .store .d .t1 .t0 96, .load .d .t1 .t6 144, .store .d .t1 .t0 104]

/-- Its arguments. -/
def privArgs (pc : Bool) : List Instr := privArgsM pc ++ privTail pc

/-- The private operation, from its frame; its result into `s4`,
zero-extended. -/
def priv (pc : Bool) : Prog isa :=
  .seq (.frame (.alloc (privBytes pc)) (.seq (.block (privArgs pc)) (privCall pc)) (.free (privBytes pc)))
    (.block [.shift .sll .d .s4 .a0 32, .shift .srl .d .s4 .s4 32])

/-! ## Failing -/

/-- `a0 := (r = 2) ? 2 : 0`, for `r < 2⁶³`. -/
def faultBit : List Instr :=
  [.li .a1 2, .logic .xor .a0 .s4 .a1, .addi .a0 .a0 (-1), .shift .srl .d .a0 .a0 63, .add .a0 .a0 .a0]

/-- Zeros to `out` and `*msg_len`, and the result `(r = 2) ? 2 : 0`. -/
def decFail : Prog isa := .seq zeroOut (.block ([.li .t1 0, .store .d .t1 .s3 0] ++ faultBit))

/-! ## The decoding -/

/-- `update`'s arguments for the label, the label and its length from our
stack arguments 9 and 10. -/
def labU : List Instr := [argBase, .addi .a0 .s5 oSt, .li .a1 0, .load .d .a2 .t6 72, .load .d .a3 .t6 80]

/-- `finalize`'s arguments for the label. -/
def labF : List Instr := [argBase, .addi .a0 .s5 oSt, .load .d .a1 .t6 80, .addi .a2 .s5 oDig]

/-- A byte of `lHash'` XORed with `lHash`'s, ORed into `acc`. -/
def accBody : List Instr :=
  [.load .b .t1 .a4 0, .load .b .t2 .a5 0, .logic .xor .t1 .t1 .t2, .logic .or .s11 .s11 .t1, .addi .a4 .a4 1,
    .addi .a5 .a5 1]

/-- `acc := EM[0] ∨ ⋁ (lHash'[i] ⊕ lHash[i])`, in `s11`. -/
def accLh : Prog isa :=
  .seq (.block [.addi .a4 .s5 ((oEm + 1 : Nat) : Int), .add .a4 .a4 .a0, .addi .a5 .s5 oDig, .load .b .s11 .s5 oEm,
    mov .a6 .a0]) (countLoop .a6 accBody)

/-- `T`'s address in `a1` and its length `t = k - 2 hLen - 1` in `a2`. -/
def tArgs : List Instr :=
  [.add .a2 .a0 .a0, .addi .a1 .s5 ((oEm + 1 : Nat) : Int), .add .a1 .a1 .a2, .sub .a2 .s1 .a2, .addi .a2 .a2 (-1)]

/-- A byte `b` of `T` (at `a1`, its index in `a3`): with `z = (b = 0)` and
`o = (b = 1)`, `acc ∨= looking ∧ ((z ∨ o) - 1)`, `idx ∨= i ∧ looking ∧ -o`,
`looking ∧= o - 1`; `looking` (`a4`) is all ones while no `0x01` has been
seen. -/
def scanBody : List Instr :=
  [.load .b .a7 .a1 0, .addi .t1 .a7 (-1), .shift .srl .d .t1 .t1 63, .li .t2 1, .logic .xor .t2 .a7 .t2,
    .addi .t2 .t2 (-1), .shift .srl .d .t2 .t2 63, .logic .or .t1 .t1 .t2, .addi .t1 .t1 (-1),
    .logic .and .t1 .t1 .a4, .logic .or .s11 .s11 .t1, .li .t3 0, .sub .t3 .t3 .t2, .logic .and .t1 .a3 .a4,
    .logic .and .t1 .t1 .t3, .logic .or .s6 .s6 .t1, .addi .t2 .t2 (-1), .logic .and .a4 .a4 .t2,
    .addi .a1 .a1 1, .addi .a3 .a3 1]

/-- The scan of `T`, then `acc ∨= looking`. -/
def scan : Prog isa :=
  .seq (.block (tArgs ++ [.li .a3 0, .li .a4 0, .addi .a4 .a4 (-1), .li .s6 0]))
    (.seq (countLoop .a2 (scanBody)) (.block [.logic .or .s11 .s11 .a4]))

/-- The buffer's 2048 bytes cleared (`2048 = 1 << 11`, past the reach of an
immediate). -/
def clearBuf : Prog isa := .seq (.block (bufBase .a1 ++ [.li .t5 1, .shift .sll .d .t5 .t5 11, .li .t0 0])) fillLoop

/-- `T` to the buffer. -/
def copyT : Prog isa :=
  .seq (.block ([.add .a5 .a0 .a0, .addi .a4 .s5 ((oEm + 1 : Nat) : Int), .add .a4 .a4 .a5] ++ bufBase .a1 ++
    [.sub .a5 .s1 .a5, .addi .a5 .a5 (-1)])) copyLoop

/-- A byte of the buffer replaced by the one `d` bytes after it under the
mask `a3`. -/
def passBody : List Instr :=
  [.load .b .t1 .a1 0, .load .b .t2 .a2 0, .logic .xor .t2 .t2 .t1, .logic .and .t2 .t2 .a3,
    .logic .xor .t1 .t1 .t2, .store .b .t1 .a1 0, .addi .a1 .a1 1, .addi .a2 .a2 1]

/-- A pass: each of the buffer's first `k` bytes replaced by the one `d`
(`s9`) bytes after it if bit 0 of `a` (`s8`) is set. -/
def shiftPass : Prog isa :=
  .seq (.block (bufBase .a1 ++ [.add .a2 .a1 .s9, .li .a3 1, .logic .and .a3 .s8 .a3, .li .a4 0,
      .sub .a3 .a4 .a3, mov .a5 .s1]))
    (countLoop .a5 passBody)

/-- The buffer shifted left by `idx + 1` (`a`, from `s6`) bytes, in ten
passes (`s10`), the `j`-th by `d = 2^j` (`s9`). -/
def shift : Prog isa :=
  .seq (.block [.addi .s8 .s6 1, .li .s9 1, .li .s10 10])
    (.loop (.seq shiftPass (.block [.shift .srl .d .s8 .s8 1, .add .s9 .s9 .s9, .addi .s10 .s10 (-1)]))
      (.nonzero .s10))

/-- `ok` (`s7`): all ones iff `r = 1` and `acc = 0`. -/
def okMask : List Instr :=
  [.li .a1 1, .logic .xor .a1 .s4 .a1, .addi .a1 .a1 (-1), .shift .srl .d .a1 .a1 63, .li .a2 0,
    .sub .a2 .a2 .s11, .logic .or .a2 .a2 .s11, .shift .srl .d .a2 .a2 63, .li .a3 1, .logic .xor .a2 .a2 .a3,
    .logic .and .a1 .a1 .a2, .li .s7 0, .sub .s7 .s7 .a1]

/-- A byte of the buffer, ANDed with `ok`, to `out`. -/
def outBody : List Instr :=
  [.load .b .t1 .a4 0, .logic .and .t1 .t1 .s7, .store .b .t1 .a5 0, .addi .a4 .a4 1, .addi .a5 .a5 1]

/-- The buffer's first `k` bytes, ANDed with `ok`, to `out`. -/
def outLoop : Prog isa := .seq (.block (bufBase .a4 ++ [mov .a5 .s2, mov .a6 .s1])) (countLoop .a6 outBody)

/-- `*msg_len := (t - idx - 1) ∧ ok`, and the result
`(ok ∧ 1) ∨ ((r = 2) ? 2 : 0)`. -/
def decRet : List Instr :=
  [.add .a1 .a0 .a0, .addi .a1 .a1 2, .sub .a1 .s1 .a1, .sub .a1 .a1 .s6, .logic .and .a1 .a1 .s7,
    .store .d .a1 .s3 0] ++
    faultBit ++ [.li .a1 1, .logic .and .a1 .s7 .a1, .logic .or .a0 .a0 .a1]

variable (f : Fns)

/-- After the private operation and the check of `k`: the decoding, with
MGF1's hash function the table `mgf1` (our stack argument 16) and the
label's the table `hash` (15). -/
def decMain : Prog isa :=
  .seq (.block (lenLoad 15)) (.seq (.block seedArgs) (.seq (mgfXorT f 16)
  (.seq (.block (lenLoad 15)) (.seq (.block dbArgs) (.seq (mgfXorT f 16)
  (.seq (hashLabelT f 15 labU labF)
  (.seq (.block (lenLoad 15)) (.seq accLh (.seq scan (.seq clearBuf
  (.seq copyT (.seq shift (.seq (.block okMask) (.seq outLoop (.block decRet)))))))))))))))

/-! ## The function -/

/-- The check of `k`, then zeros or the decoding. -/
def decTail : Prog isa :=
  .seq (.block (lenLoad 15)) (.seq (.block chkK) (.ite (.nonzero .a0) decFail (decMain f)))

/-- The frame's body: the private operation, then the tail, which reads the
digest length of the table `hash` (our stack argument 15) where it uses it
(`lenLoad`), so that the code is the same for every hash function. -/
def body (pc : Bool) : Prog isa :=
  .seq (.block (save ++ prologue)) (.seq (priv pc) (.seq (decTail f) (.block restore)))

/-- `vg_rsa_oaep_decrypt`, or with `pc` `vg_rsa_oaep_decrypt_precomputed`. -/
def decryptG (pc : Bool) : Prog isa := .frame (.alloc frameBytes) (body f pc) (.free frameBytes)

/-- `vg_rsa_oaep_decrypt`. -/
abbrev decrypt : Prog isa := decryptG f false

/-- `vg_rsa_oaep_decrypt_precomputed`: as `vg_rsa_oaep_decrypt`, but calling
`vg_rsa_private_checked_precomputed` with the key's precomputed values `pre`
and `pre_len` (our stack arguments 17 and 18) as its stack arguments 12 and
13, from a frame 16 bytes larger. -/
abbrev decryptP : Prog isa := decryptG f true

end VG.Impl.RsaOaep.RISCV64.Dec
