module

public import VerifiedGarbage.Impl.RsaPss.RISCV64
public import VerifiedGarbage.Impl.Rsa.RISCV64.Priv

/-!
# RSASSA-PSS signing (RFC 8017 §8.1.1) on RISC-V

`vg_rsa_pss_sign(out = a0, out_len = a1, n = a2, n_len = a3, e = a4,
e_len = a5, p = a6, p_len = a7, q, q_len, dp, dp_len, dq, dq_len, qinv,
qinv_len, digest, digest_len, salt, salt_len, scratch, scratch_len, hash,
mgf1)`, the last sixteen on the stack, with the hash function of the table
`hash`, of the interface `MdHash` (`Spec/MdHashTable.lean`), and MGF1's that
of the table `mgf1`, of the interface `MdHash` (`Spec/MdHashTable.lean`), which
it calls (`tcall`), with `vg_rsa_private_checked`. The steps are those of
PPC64LE (`Impl/RsaPss/PPC64LE/Sign.lean`). As verification does
(`Impl/RsaPss/RISCV64.lean`), the index of `hash`'s hash function (its word
5) selects the code for its family (`byFam`), before the frame.

It runs in the frame of RSAES-OAEP encryption (`Impl/RsaOaep/RISCV64.lean`),
with its part of `scratch` and its MGF1 (`mgfXorT`), and hashes
`M' = 0⁸ ‖ mHash ‖ salt` at `oY` as verification does for a given salt length
(`Impl/RsaPss/RISCV64.lean`, `hashFixed`). The values the code keeps across
the calls are in `s0`–`s4`, all public: `s0` = `scratch`, `s1` = `k = n_len`,
`s2` = `out`, `s3` = `lo` (1 if `emLen = k - 1`, else 0, from the modulus'
first byte `n₀`, as verification computes it) and `s4` = `salt_len`; `hLen`
is read from the table's word 6 where it is needed (`dLen`). `n`,
`e`, `e_len`, `p` and `p_len`, which arrive in registers and are only needed
for the private operation, are saved in our part of `scratch` at `oP`, past
what MGF1 and the hash calls write, and so is the mask `c` of `DB`'s top
bits, computed on entry from `n₀`; the digest, the salt and the rest of the
key are read from our stack arguments.

If `n₀ = 0`, `emLen < hLen + 2` or `salt_len > emLen - hLen - 2` (all public),
it writes zeros to `out` and returns 0. Otherwise it writes `M'` and hashes it
to `H` (at `oDig`); writes `EM` at `scratch`: zeros, `0x01` at
`k - salt_len - hLen - 2`, the salt after it, `H` at `k - hLen - 1` and
`0xbc` last; masks `DB` (`dbLen = k - lo - hLen - 1` bytes at `lo`) with
MGF1 of `H`, and clears its top bits with the mask `c` of verification; and
calls `vg_rsa_private_checked` on `EM`, from a frame of `privBytes` bytes
below ours that holds its twelve stack arguments, as RSAES-OAEP decryption
does. That function writes the signature (or zeros) to `out`, and its result
is ours. `vg_rsa_pss_sign_precomputed` (`signG true`) is the same code but
for that call: it calls `vg_rsa_private_checked_precomputed`, with the key's
precomputed values `pre` and `pre_len` (our stack arguments 16 and 17) as its
stack arguments 12 and 13, from a frame 16 bytes larger. Every branch and address depends only on the pointers, the lengths
and `n₀`; the digest and the salt are only copied and hashed.
-/

@[expose] public section

namespace VG.Impl.RsaPss.RISCV64.Sign

open VG VG.RISCV64
open VG.Impl.Hmac.Stream.RISCV64 (Hash mov)
open VG.Impl.RsaPkcs1Sig.RISCV64 (copyLoop fillLoop)
open VG.Impl.RsaOaep.RISCV64 (frameBytes argBase save restore encFail oEm oDig oRsa Fns mgfXorT clearEm tword)
open VG.Impl.RsaPss.RISCV64 (oY yBase clearY hashFixed MdFns idxLoad byFam ofIdx beOf)

/-! ## The saved arguments -/

/-- `n`, `e`, `e_len`, `p`, `p_len` and the mask `c`, six words. -/
def oP : Nat := 1352

/-! ## The entry -/

/-- `t2 := ` the bits of `t1 >> 1` smeared down, and `s3 := lo`. -/
def smear : List Instr :=
  [.shift .srl .d .t2 .t1 1, .shift .srl .d .t3 .t2 1, .logic .or .t2 .t2 .t3, .shift .srl .d .t3 .t2 2,
    .logic .or .t2 .t2 .t3, .shift .srl .d .t3 .t2 4, .logic .or .t2 .t2 .t3, .addi .t3 .t2 (-1),
    .shift .srl .d .s3 .t3 63]

/-- `c = smear(n₀ >> 1) ∨ (0xFF ∧ -lo)`, from `t2` and `lo`, to
`scratch + oP + 40`. -/
def cMask : List Instr :=
  [.li .t3 0, .sub .t3 .t3 .s3, .li .t4 0xFF, .logic .and .t3 .t3 .t4, .logic .or .t2 .t2 .t3,
    .store .d .t2 .s0 (oP + 40)]

/-- The arguments into the registers that keep them. -/
def prologue : List Instr := [argBase, .load .d .s0 .t6 96, mov .s1 .a3, mov .s2 .a0, .load .d .s4 .t6 88]

/-- `n`, `e`, `e_len`, `p` and `p_len` to `scratch + oP`; then `n₀` into
`t1`, `lo` into `s3` and `c` to `scratch + oP + 40`. A block of its own, as
it addresses through `s0`, which `prologue` loads. -/
def spill : List Instr :=
  [.store .d .a2 .s0 oP, .store .d .a4 .s0 (oP + 8), .store .d .a5 .s0 (oP + 16), .store .d .a6 .s0 (oP + 24),
    .store .d .a7 .s0 (oP + 32), .load .b .t1 .a2 0] ++ smear ++ cMask

/-- `d := hLen`, the word 6 of the table `hash` (our stack argument 14): the
code is then the same for every hash function of a family. -/
def dLen (d : Reg) : List Instr := tword d 14 6

variable (H : Hash)

/-! ## The checks -/

/-- In `a0`, 1 if `emLen < hLen + 2`, 0 if not. -/
def chkEm : List Instr :=
  dLen .a0 ++ [.sub .a0 .s1 .a0, .sub .a0 .a0 .s3, .addi .a0 .a0 (-2), .shift .srl .d .a0 .a0 63]

/-- In `a0`, nonzero exactly when `salt_len > emLen - hLen - 2`, for
`emLen ≥ hLen + 2`: the top bit of `salt_len`, or of
`(emLen - hLen - 2) - salt_len`. -/
def chkSalt : List Instr :=
  dLen .a0 ++ [.sub .a0 .s1 .a0, .sub .a0 .a0 .s3, .addi .a0 .a0 (-2), .sub .a0 .a0 .s4,
    .shift .srl .d .a0 .a0 63, .shift .srl .d .a2 .s4 63, .logic .or .a0 .a0 .a2]

/-! ## `M'` and its hash -/

/-- `salt_len` bytes of the salt (our stack argument 10) to `a1`, if it is
not empty. -/
def copySalt : Prog isa :=
  .seq (.block [argBase, .load .d .a4 .t6 80, mov .a5 .s4]) (.ite (.nonzero .a5) copyLoop (.block []))

/-- `M' = 0⁸ ‖ mHash ‖ salt` at `scratch + oY`. -/
def mPrime : Prog isa :=
  .seq (clearY [.li .t5 8])
    (.seq (.seq (.block (dLen .t1 ++ [argBase, .load .d .a4 .t6 64] ++ yBase .a1 ++ [.addi .a1 .a1 8, mov .a5 .t1]))
      copyLoop)
      (.seq (.block (dLen .t1 ++ yBase .a1 ++ [.add .a1 .a1 .t1, .addi .a1 .a1 8])) copySalt))

variable (be : Bool) (f : MdFns) (g : Fns)

/-- `H = Hash(M')` to `scratch + oDig`, with `salt_len` in `s6`, with the
table `hash`, our stack argument 14. -/
def hashM : Prog isa := .seq (.block [mov .s6 .s4]) (hashFixed H dLen be f 14)

/-! ## `EM` -/

/-- `0x01` at `EM + k - salt_len - hLen - 2`, and the salt after it. -/
def putSalt : Prog isa :=
  .seq (.block (dLen .t1 ++ [.add .a1 .s0 .s1, .sub .a1 .a1 .s4, .sub .a1 .a1 .t1, .addi .a1 .a1 (-2), .li .t1 1,
      .store .b .t1 .a1 0, .addi .a1 .a1 1])) copySalt

/-- `H` at `EM + k - hLen - 1`, and `0xbc` at `EM + k - 1`. -/
def putH : Prog isa :=
  .seq (.block (dLen .t1 ++
      [.addi .a4 .s0 oDig, .add .a1 .s0 .s1, .sub .a1 .a1 .t1, .addi .a1 .a1 (-1), mov .a5 .t1]))
    (.seq copyLoop (.block [.add .a1 .s0 .s1, .addi .a1 .a1 (-1), .li .t1 0xbc, .store .b .t1 .a1 0]))

/-- MGF1's registers for masking `DB` (`dbLen` bytes at `EM + lo`) with `H`
(`hLen` bytes at `EM + k - hLen - 1`). -/
def dbArgs : List Instr :=
  dLen .t1 ++ [mov .s7 .t1, .add .s6 .s0 .s1, .sub .s6 .s6 .s7, .addi .s6 .s6 (-1), .add .s8 .s0 .s3, .sub .s9 .s1 .s3,
    .sub .s9 .s9 .s7, .addi .s9 .s9 (-1)]

/-- `DB`'s first byte ANDed with `c`, saved on entry. -/
def clearTop : List Instr :=
  [.load .d .t2 .s0 (oP + 40), .add .a1 .s0 .s3, .load .b .a2 .a1 0, .logic .and .a2 .a2 .t2,
    .store .b .a2 .a1 0]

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

/-- Our stack argument `j` (`q` … `qinv_len`) to its stack argument
`j + 2`. -/
def copyArg (j : Nat) : List Instr := [.load .d .t1 .t6 (8 * j), .store .d .t1 .t0 (8 * (j + 2))]

/-- Its arguments, with `t0` its `sp` and `t6` our first stack argument: on
the stack `p` and `p_len` (saved at `oP`) and our stack arguments 0 to 7,
then the rest of `scratch` from `oRsa` and `scratch_len - 1024`; in the
registers `out` (`k` bytes), `n`, `e` (saved at `oP`) and `EM` (`k`
bytes). -/
def privArgsM (pc : Bool) : List Instr :=
  [.addSp .t0 0, .addSp .t6 (privBytes pc + frameBytes), .load .d .t1 .s0 (oP + 24), .store .d .t1 .t0 0,
    .load .d .t1 .s0 (oP + 32), .store .d .t1 .t0 8] ++ (List.range 8).flatMap copyArg ++
    [.li .t1 1024, .shift .sll .d .t1 .t1 3, .add .t1 .s0 .t1, .store .d .t1 .t0 80, .load .d .t1 .t6 104,
      .addi .t1 .t1 (-1024), .store .d .t1 .t0 88, mov .a0 .s2, mov .a1 .s1, .load .d .a2 .s0 oP, mov .a3 .s1,
      .load .d .a4 .s0 (oP + 8), .load .d .a5 .s0 (oP + 16), .addi .a6 .s0 oEm, mov .a7 .s1]

/-- With `pc`, `pre` and `pre_len` (our stack arguments 16 and 17) to its
stack arguments 12 and 13. -/
def privTail : Bool → List Instr
  | false => []
  | true => [.load .d .t1 .t6 128, .store .d .t1 .t0 96, .load .d .t1 .t6 136, .store .d .t1 .t0 104]

/-- Its arguments. -/
def privArgs (pc : Bool) : List Instr := privArgsM pc ++ privTail pc

/-- The private operation, from its frame. -/
def priv (pc : Bool) : Prog isa :=
  .frame (.alloc (privBytes pc)) (.seq (.block (privArgs pc)) (privCall pc)) (.free (privBytes pc))

/-! ## The function -/

/-- After the checks: `M'` and `H`, `EM`, and the private operation, with
MGF1 the table `mgf1`, our stack argument 15. -/
def signMain (pc : Bool) : Prog isa :=
  .seq mPrime (.seq (hashM H be f) (.seq clearEm (.seq putSalt (.seq putH
    (.seq (.block dbArgs) (.seq (mgfXorT g 15) (.seq (.block clearTop) (priv pc))))))))

/-- The checks, then `signMain`. -/
def checks (pc : Bool) : Prog isa :=
  .ite (.zero .t1) encFail
    (.seq (.block chkEm) (.ite (.nonzero .a0) encFail
      (.seq (.block chkSalt) (.ite (.nonzero .a0) encFail (signMain H be f g pc)))))

/-- The frame's body. -/
def body (pc : Bool) : Prog isa :=
  .seq (.block (save ++ prologue)) (.seq (.block spill) (.seq (checks H be f g pc) (.block restore)))

/-- The code for a hash function of the shape `H`, in its frame. -/
def signFor (pc : Bool) : Prog isa := .frame (.alloc frameBytes) (body H be f g pc) (.free frameBytes)

/-- `vg_rsa_pss_sign`, or with `pc` `vg_rsa_pss_sign_precomputed`: the code
for the hash function of the table `hash`, our stack argument 14, by its
index. -/
def signG (pc : Bool) : Prog isa :=
  .seq (.block (idxLoad 14)) (byFam (fun i => signFor (ofIdx i) (beOf i) f g pc))

/-- `vg_rsa_pss_sign`. -/
abbrev sign : Prog isa := signG f g false

/-- `vg_rsa_pss_sign_precomputed`. -/
abbrev signP : Prog isa := signG f g true

end VG.Impl.RsaPss.RISCV64.Sign
