module

public import VerifiedGarbage.TCB.Sig

/-!
# Tables of GCM over a block cipher: the interface `Gcm`

**Trusted** (as every file in `Spec/`). A function that computes GCM (NIST
SP 800-38D) over a block cipher given at run time takes it as a table of the
interface `Gcm` (`FnTable`, `Abi.withTables`): a read-only array of
`wordCount` pointer-sized words (`param`, a `*const [usize; wordCount]`),
the `as_ptr()` of one of the statics of the type `Gcm` that the generated
crate declares (`fn_tables`), holding the addresses of `fns` functions,
which the function calls indirectly (`Code.icall`):

0. the block cipher's key expansion, which `vg_gcm_table_init` writes the
   key context's schedule with;
1. the block cipher in counter mode with GCM's 32-bit counter (`GCTR`'s
   blocks, §6.5), over whole blocks;
2. GHASH (§6.4), over whole blocks, with the hash subkey of the key
   context;

then one word of data: the index of the block cipher in `ciphers`, which
`cipherAt` reads (0 for AES, 1 for SM4). The table is named `VG_GCM_<C>`
for the cipher `C` (`tables`), with a suffix if there are several: the
emitter checks that its data is its cipher's (`dataOf`), and that every
table a registration lists is of this interface (`param`,
`Rust.checkFnTables`).

What the functions are, beyond their number, is not part of the
interface: a contract says what a function computes with the cipher its
table names (`Spec/GcmTable/Contract.lean`), not what the table's functions
do. The proof of each function taking a table runs the code of the
functions of every table of the interface (each table its registration
lists, `Artifact.tables`, which the emitter checks is every table of `Gcm`
on the target), so that it holds only if each table's functions compute
what the function needs of the cipher its data names. Which table is passed
is public (`Abi.withTables`): the Rust caller chooses it by the cipher and
the CPU's features.

One interface serves both ciphers because GCM uses its block cipher only
through `CIPH_K` on counter blocks (and once on the zero block, for the hash
subkey), and AES-GCM's and SM4-GCM's key contexts have one layout
(`Spec/Gcm.lean`, `Spec/Sm4/Gcm/Contract.lean`): the schedule first, the
hash subkey in bytes 240–255. So one function's code, calling the
cipher's counter mode and GHASH through the table, computes GCM over either
cipher, with each of their implementations, rather than a copy of it for
each cipher and each combination of the cipher's and GHASH's
implementations.
-/

@[expose] public section

namespace VG.Spec.GcmTable

/-- The block ciphers a table of `Gcm` may name. -/
inductive Cipher
  /-- AES (FIPS 197), with a key of 16, 24 or 32 bytes. -/
  | aes
  /-- SM4 (draft-ribose-cfrg-sm4-10, as `Spec/Sm4.lean`), with a key of 16
  bytes. -/
  | sm4
  deriving DecidableEq, Repr

/-- The ciphers, in the order of their indices in a table's data. -/
def ciphers : List Cipher := [.aes, .sm4]

/-- The index of `c` in `ciphers`. -/
def Cipher.index : Cipher → Nat
  | .aes => 0
  | .sm4 => 1

/-- `c`'s name in its tables' names. -/
def Cipher.rust : Cipher → String
  | .aes => "AES"
  | .sm4 => "SM4"

/-- The interface's name: the Rust type of its tables. -/
def iface : String := "Gcm"

/-- The number of functions of a table. -/
def fns : Nat := 3

/-- The number of words of a table: its functions', then one of data. -/
def wordCount : Nat := fns + 1

/-- The cipher that the table at `p` in the memory `m` names, on a target
with `ptrBits`-bit pointers: that of `ciphers` at the index in its word of
data (its word `fns`, `ptrBits` bits wide, as `Abi.tableHeld` lays the words
out), if there is one. -/
def cipherAt (ptrBits : Nat) (m : Mem) (p : Addr) : Option Cipher :=
  ciphers[(m.readW (p + BitVec.ofNat 64 (ptrBits / 8 * fns)) ptrBits).toNat]?

/-- The data of a table of GCM over `c`: its index in `ciphers`. -/
def dataOf (c : Cipher) : List (BitVec 64) := [BitVec.ofNat 64 c.index]

/-- The tables of the interface, one for each cipher: its name, and its
data. -/
def tables : List (String × List (BitVec 64)) :=
  ciphers.map fun c => (s!"VG_GCM_{c.rust}", dataOf c)

/-- A parameter taking a table of `Gcm`: a `*const [usize; wordCount]`. -/
def param : Param := .table { name := iface, words := wordCount, fns := fns, tables := tables }

/-- Whether `rounds` is the number of rounds of `c` that the functions take
with a key context of `c`: `Nr` for AES (10, 12 or 14, for a key of 16, 24
or 32 bytes; FIPS 197 §5), and SM4's 32 (draft-ribose-cfrg-sm4-10 §6). -/
def roundsOk : Cipher → Nat → Bool
  | .aes, r => r == 10 || r == 12 || r == 14
  | .sm4, r => r == 32

/-- Whether `len` is a key length of `c`, in bytes: 16, 24 or 32 for AES, 16
for SM4. -/
def keyLenOk : Cipher → Nat → Bool
  | .aes, n => n == 16 || n == 24 || n == 32
  | .sm4, n => n == 16

end VG.Spec.GcmTable
