module

public import VerifiedGarbage.Impl.RsaOaep.X86

/-!
# RSASSA-PSS on x86 (32-bit), with the hash functions as tables

`sign` and `verifyPrecomputed` take the hash function `H` as a table of the
interface `MdHash` (`Spec/MdHashTable.lean`), their argument `hash`, and
MGF1's `G` as a table of `MdHash` (`Spec/MdHashTable.lean`), their argument
`mgf1`, the last two. They run the pieces of `Impl/RsaPss/X86.lean` in its
frames and slots, with these differences:

* `ctHashT` hashes in constant time, with `H`'s streaming `init`, its
  compression function and its digest (`Impl/MdHashTable/X86.lean`) the
  table's functions 0, 3 and 4, each called indirectly through the table,
  whose address it first copies to the slot `sTab`
  (`tcallR`, in the frames `H.callInit` and `Impl.MdStream.X86.compressAt`
  push);
* `DB ⊕= MGF1(H, dbLen)` is RSAES-OAEP's MGF1 with the table `mgf1`
  (`Impl.RsaOaep.X86.mgfXor`), with `H` (`hLen` bytes at `DB + dbLen`) as
  its source and `DB` as its destination, in its slots (`mgfArgsT`);
* `hLen` is the table's word 6, which `idxLoad` copies to the slot `sDl`, and
  the code that depends on `H`'s other sizes (its block, hash value and length
  field) is chosen by the index of `H` in `Mgf1.hashes`, the table's word 5
  (`idxLoad`): the index of the first hash function of its family
  (`famKey`), by comparisons with each of `keys` (`byLen`). `ofIdx i` has the
  sizes of the hash function of index `i`, all the code reads of it, so that
  the hash functions of a family share their code.

Only the table's address and its index decide a branch or an address beyond
what `Impl/RsaPss/X86.lean` lets decide one; which tables are passed is
public.
-/

@[expose] public section

namespace VG.Impl.RsaPss.X86

open VG.X86
open VG.Impl.RsaPkcs1Sig.X86 (wrap stk at_)
open VG.Impl.Pbkdf2.Md.X86 (Hash)
open VG.Impl.RsaOaep.X86 (Fns sTab sSrc sSrcLen sDst sDstLen byLen)

/-- The functions an indirect call of each of the functions of a table of
`MdHash` that the code calls may reach: for each of `init`, the compression
function and the digest, that function of every table of the interface. -/
structure MdFns where
  init : List (String × Prog isa)
  comp : List (String × Prog isa)
  dig : List (String × Prog isa)

variable (f : MdFns) (H : Hash) (sj : Nat)

/-! ## Constant-time hashing through the table of `MdHash` -/

/-- The table that is our argument `j` to `sTab`. -/
def hTab (j : Nat) : List Instr := [ld .eax (arg j), st .eax sTab]

/-- The call of the table's function `j`, among `ts`, in a frame pushing
`rs`: its address into `r`, a register no argument is in, from the table
whose address is in the slot `sTab`, then `call r`. -/
def tcallR (r : Reg) (j : Nat) (ts : List (String × Prog isa)) (rs : List Reg) : Prog isa :=
  .seq (.block [ld r sTab, .mov r (.mem (at_ r (4 * j)))])
    (.frame (.push rs) (Code.icalls (.callr r) ts) (.pop .eax rs.length))

/-- The hash value set to the initial one: the table's function 0. -/
def initPartT : Prog isa := .seq (.block (initArgs sj)) (tcallR .esi 0 f.init [.ebx])

/-- One compression of the block at `eax` into the hash value at `ebx`,
with the scratch space at `esi`: the table's function 3, in the frame
`Impl.MdStream.X86.compressAt` pushes. -/
def cmpT : Prog isa := .seq (.block [.mov .ecx (.imm 1)]) (tcallR .edx 3 f.comp [.esi, .ecx, .eax, .ebx])

def compBodyT : Prog isa :=
  seqs [.block (blkSet H sj), Impl.Bignum.X86.copyBytes, .block (cmpSet H sj), cmpT f, .block (selSet H sj),
    countLoop selBody, .block compNext]

/-- Every block compressed, the last one's hash value selected. -/
def compLoopT : Prog isa := .seq (.block compInit) (.loop (compBodyT f H sj) .ne)

def outPartT : Prog isa := .seq (.block (outSet sj)) (tcallR .esi 4 f.dig [.ebx])

/-- Constant-time hashing, with the hash function of the table that is our
argument `j`. -/
def ctHashT (j : Nat) : Prog isa :=
  seqs [.block (hTab j), initPartT f sj, lenPart H sj, padPart H sj, compLoopT f H sj, outPartT f sj]

/-! ## MGF1 through the table of `MdHash` -/

/-- MGF1's slots: `H` (`hLen` bytes at `DB + dbLen`) its source, `DB`
(`dbLen` bytes) its destination. -/
def mgfArgsT : List Instr :=
  atDb sj .eax ++ [st .eax sDst, ld .ecx sDb, st .ecx sDstLen, .alu .add .eax (.reg .ecx), st .eax sSrc, ld .eax sDl,
    st .eax sSrcLen]

/-! ## The hash function of the table -/

/-- The indices in `Mgf1.hashes` of the hash functions whose tables of
`MdHash` the functions take: MD5, SHA-1, SHA-224, SHA-256, SHA-384,
SHA-512, SHA-512/224 and SHA-512/256. -/
def idxs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The block size, the sizes of the hash value and of the length field, and
the byte order of the hash function of index `i`: the same for the hash
functions of a family. -/
def sizesOf : Nat → Nat × Nat × Nat × Bool
  | 0 => (64, 16, 8, false)
  | 1 => (64, 20, 8, true)
  | 2 | 3 => (64, 32, 8, true)
  | _ => (128, 64, 16, true)

/-- A hash function's sizes, in the order of `sizesOf`. -/
def sizes (H : Hash) : Nat × Nat × Nat × Bool := (H.B, H.N, H.L, H.be)

/-- A hash function with the sizes `z`, no digest length and no code: all
that the pieces of code chosen by the index read of it. -/
def ofSizes (z : Nat × Nat × Nat × Bool) : Hash :=
  ⟨⟨z.1, 0, 0, 0, 0, "", .block [], "", .block [], "", .block []⟩, z.2.1, z.2.2.1, z.2.2.2, 0, "",
    .block [], []⟩

/-- The hash function of index `i`, as the code sees it. -/
def ofIdx (i : Nat) : Hash := ofSizes (sizesOf i)

/-- The index of the first hash function of the family of index `i`: the
keys `byLen` compares with. -/
def famKey (i : Nat) : Nat := if i = 3 then 2 else if 4 ≤ i then 4 else i

/-- The keys of the families: MD5, SHA-1, SHA-256's and SHA-512's. -/
def keys : List Nat := [0, 1, 2, 4]

/-- The digest length of the hash function of the table that is our argument
`j` (its word 6) to `sDl`, and its index (word 5) to `edx`. -/
def idxLoad (j : Nat) : List Instr :=
  [ld .edx (arg j), .mov .eax (.mem (at_ .edx 24)), st .eax sDl, .mov .edx (.mem (at_ .edx 20))]

/-- The index in `edx` made its family's key (`famKey`). -/
def famLoad : Prog isa :=
  .seq (.block [.alu .cmp .edx (.imm 3)]) <| .seq (.ite .e (.block [mi .edx 2]) (.block [])) <|
  .seq (.block [.alu .cmp .edx (.imm 4)]) (.ite .b (.block []) (.block [mi .edx 4]))

variable (g : Fns)

/-! ## Signing -/

/-- After the checks: `EM` at `scratch + oEm`. -/
def signEncT : Prog isa :=
  seqs [yDig 20 16, .block (cpSalt), .ite .e (.block []) Impl.Bignum.X86.copyBytes, .block (lenArgs H 19),
    ctHashT f H 20 22, .block clrEm, zeroLoop, .block oneSet, .block put1, .ite .e (.block []) Impl.Bignum.X86.copyBytes,
    .block (putH), Impl.Bignum.X86.copyBytes, .block bcSet, .block putBc, .block (mgfArgsT 20),
    Impl.RsaOaep.X86.mgfXor g 20 23, .block (topSet 20), .block topAnd]

variable (privN : String) (privC : Prog isa)

/-- The checks, the encoding and the private-key operation, for the hash
function `H`, with the call's arguments `pa` (`privArgs`, or `privArgsP` for
`vg_rsa_private_checked_precomputed`). -/
def signTail (pa : List Instr := privArgs) : Prog isa :=
  seqs [.block (signChk ++ params),
    .ite .ne signFail (seqs [signEncT f H g, .block pa, .call privN privC])]

/-- The inner frame's body: the tail for the table's hash function. -/
def signBodyT (pa : List Instr := privArgs) : Prog isa :=
  .seq (.block (idxLoad 22)) (.seq famLoad (byLen (fun i => signTail f (ofIdx i) g privN privC pa) keys))

/-- `vg_rsa_pss_sign`, calling a checked private operation by its name with
the arguments `pa`. -/
def sign (pa : List Instr := privArgs) : Prog isa := wrap frameBytes (signBodyT f g privN privC pa)

/-! ## Verifying -/

/-- A salt of the expected length: copied from the end of `DB`. -/
def fixedPathT : Prog isa :=
  seqs [yDig 10 4, .block (fxSalt), .ite .e (.block []) Impl.Bignum.X86.copyBytes, .block (lenArgs H 8),
    ctHashT f H 10 14, cmpH]

/-- A salt of any length: `DB` shifted into place, hashed over the blocks of
the longest salt. -/
def anyPathT : Prog isa :=
  seqs [yDig 10 4, .block (cpDb), Impl.Bignum.X86.copyBytes, shift, .block (anyLen H), ctHashT f H 10 14, cmpH]

variable (pubN : String) (pubC : Prog isa)

/-- After the public checks. -/
def verifyMainT : Prog isa :=
  seqs [.block pubArgs, .call pubN pubC, .block accSet, .block acc0, .block (mgfArgsT 10),
    Impl.RsaOaep.X86.mgfXor g 10 15, .block (topSet 10), .block topAnd, .block scanSet, countLoop scanBody, .block posChk,
    .ite .e (fixedPathT f H) (anyPathT f H)]

/-- The checks and the verification, for the hash function `H`. -/
def verifyTail : Prog isa :=
  seqs [.block (verifyChk ++ params), .ite .ne (.block [mi .eax 0]) (verifyMainT f H g pubN pubC)]

/-- The inner frame's body: the tail for the table's hash function. -/
def verifyBodyT : Prog isa :=
  .seq (.block (idxLoad 14)) (.seq famLoad (byLen (fun i => verifyTail f (ofIdx i) g pubN pubC) keys))

/-- `vg_rsa_pss_verify_precomputed`, calling a precomputed public operation
by its name. -/
def verifyPrecomputed : Prog isa := wrap frameBytes (verifyBodyT f g pubN pubC)

end VG.Impl.RsaPss.X86
