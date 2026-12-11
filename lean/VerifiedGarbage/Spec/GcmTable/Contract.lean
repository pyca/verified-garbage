module

public import VerifiedGarbage.Spec.GcmTable
public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
public import VerifiedGarbage.Spec.Sm4.Gcm.Contract

/-!
# GCM with its block cipher given as a table: the contracts, on every target

**Trusted** (as every file in `Spec/`). The functions `vg_gcm_table_*`, in
the module `gcm_table`, are AES-GCM's and SM4-GCM's functions
(`Spec/Gcm/Contract.lean`, `Spec/Gcm/Contiguous.lean`,
`Spec/Gcm/OutOfPlace.lean`, `Spec/Sm4/Gcm/Contract.lean`) with the block
cipher given at run time: a last parameter `gcm`, a table of the interface
`Gcm` (`Spec/GcmTable.lean`), naming the cipher (`cipherAt`) and reaching
its implementation, and GHASH's, through the table's functions. So one
function serves both ciphers, with every implementation of each and of
GHASH, rather than a copy for each cipher and each combination of
implementations.

Each function's contract is, for the cipher its table names, that of the
function it follows, unchanged:

* for AES, AES-GCM's (`Gcm.initPost`, `Gcm.sealContiguousPost`,
  `Gcm.sealGatherPost`, `Gcm.openPost`, `Gcm.openToPost`, and the streaming
  functions'), stated for every key whose context is in memory with the
  number of rounds the function is given (`Gcm.KeyRounds`);
* for SM4, SM4-GCM's (`Sm4.Gcm.initPost`, `Sm4.Gcm.openPost` and the
  streaming functions'), with the cipher and the hash subkey the key context
  holds (`Sm4.Gcm.ctxCiph`, `Gcm.ctxH`); and, for the three functions that
  SM4-GCM has no function for (encryption from a source to a destination
  that may be the same buffer, encryption of a plaintext in pieces, and
  decryption out of place), AES-GCM's with that cipher and hash subkey in
  place of AES's (`sealContiguousSm4`, `sealGatherSm4`, `openToSm4`).

The functions that read only the hash subkey (`vg_gcm_table_stream_init`,
`vg_gcm_table_stream_aad`) have AES-GCM's contracts, which hold for any
cipher, as SM4-GCM's do; they take a table for GHASH's implementation.

Every function that computes with the cipher takes its number of rounds,
`rounds`, as AES-GCM's do: AES's `Nr`, or 32 for SM4 (`roundsOk`, a
precondition); `vg_gcm_table_init` takes a key of the cipher's length
(`keyLenOk`). Both are public, as which table `gcm` is (`Abi.withTables`).
What may leak is what the function followed may leak: whether a received tag
is right, for the functions that check one.

`A` is the target's calling convention. The signatures fix where the
arguments are, the memory each function may access, disjointness, and that
the pointers, the lengths and the number of rounds are public (see
`TCB/Sig.lean`); the contracts add the rest: everything else (keys, key
contexts, IVs, additional data, texts, tags and states) is secret, and the
table's own memory is read-only. The functions keep their working space on
their own stack: `stack` is the number of bytes below the stack pointer that
an implementation's calls and frames use (see `Sig.contract`). They may
overwrite their arguments passed in memory, where the calling convention
allows it (`writeArgs`), to pass arguments to the functions they call.
-/

@[expose] public section

namespace VG.Spec.GcmTable

open VG.Spec.Gcm (encryptWith openResult ctxH gathered gatheredLen)

/-! ## The key context -/

/-- `vg_gcm_table_init(key: *const u8, key_len: usize, ctx: *mut [u64; 32], gcm: *const [usize; 4])`. -/
def initSig : Sig where
  params := [("key", .slice false .u8 "key_len"), ("ctx", .array true .u64 32), ("gcm", param)]

/-- The key is of a length of the cipher the table names (`keyLenOk`). -/
def initPre (pb : Nat) : Curry (initSig.words pb) (Mem → Prop) :=
  fun _key keyLen _ctx gcm m =>
    ∀ c, cipherAt pb m gcm = some c → keyLenOk c keyLen.toNat

/-- For the cipher the table names: makes the 256 bytes at `ctx` the key
context of the key at `key`, AES-GCM's (`Gcm.KeyRepr`) or SM4-GCM's
(`Sm4.Gcm.KeyRepr`). -/
def initPost (pb : Nat) : initSig.Post pb :=
  fun key keyLen ctx gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.initPost pb key keyLen ctx m m' r
      | .sm4 => Sm4.Gcm.KeyRepr m' ctx (Aes.bytesAt m key keyLen.toNat)

/-- `initPre` and `initPost`. -/
def initContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  initSig.contract A (pre := initPre A.ptrBits) (post := initPost A.ptrBits) (writeArgs := true)
    (stack := stack)

/-! ## One-shot -/

/-- `vg_gcm_table_seal_contiguous(ctx: *const [u64; 32], rounds: usize, nonce: *const u8, nonce_len: usize, aad: *const u8, aad_len: usize, src: *const u8, dst: *mut u8, len: usize, tag: *mut [u8; 16], gcm: *const [usize; 4])`:
`Gcm.sealContiguousSig` with the table. -/
def sealContiguousSig : Sig where
  params := (Gcm.sealContiguousSig 32).params ++ [("gcm", param)]

/-- `rounds` is the number of rounds of the cipher the table names
(`roundsOk`). -/
def sealContiguousPre (pb : Nat) : Curry (sealContiguousSig.words pb) (Mem → Prop) :=
  fun _ctx rounds _nonce _nonceLen _aad _aadLen _src _dst _len _tag gcm m =>
    ∀ c, cipherAt pb m gcm = some c → roundsOk c rounds.toNat

/-- SM4-GCM's encryption from `src` to `dst`: with the key context at `ctx`
(its cipher and hash subkey, `Sm4.Gcm.ctxCiph` and `Gcm.ctxH`), the `len`
bytes at `dst` are the encryption of the `len` bytes at `src` on entry, with
the IV the `nonce_len` bytes at `nonce` and the `aad_len` bytes of
additional data at `aad` (GCM-AE, `encryptWith`), and the 16-byte tag is at
`tag`: `Gcm.sealContiguousPost` with SM4-GCM's cipher. -/
def sealContiguousSm4 (m m' : Mem) (ctx nonce : Addr) (nonceLen : Nat) (aad : Addr)
    (aadLen : Nat) (src dst : Addr) (len : Nat) (tag : Addr) : Prop :=
  encryptWith (Sm4.Gcm.ctxCiph m ctx) (ctxH m ctx) 16 (Aes.bytesAt m nonce nonceLen)
      (Aes.bytesAt m src len) (Aes.bytesAt m aad aadLen) =
    (Aes.bytesAt m' dst len, Aes.bytesAt m' tag 16)

/-- For the cipher the table names: AES-GCM's `Gcm.sealContiguousPost`, or
SM4-GCM's `sealContiguousSm4`. -/
def sealContiguousPost (pb : Nat) : sealContiguousSig.Post pb :=
  fun ctx rounds nonce nonceLen aad aadLen src dst len tag gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.sealContiguousPost pb ctx rounds nonce nonceLen aad aadLen src dst len tag m m' r
      | .sm4 => sealContiguousSm4 m m' ctx nonce nonceLen.toNat aad aadLen.toNat src dst len.toNat tag

/-- `sealContiguousPre` and `sealContiguousPost`. -/
def sealContiguousContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  sealContiguousSig.contract A (pre := sealContiguousPre A.ptrBits)
    (post := sealContiguousPost A.ptrBits) (writeArgs := true) (stack := stack)

/-- `vg_gcm_table_seal_gather(ctx: *const [u64; 32], rounds: usize, nonce: *const u8, nonce_len: usize, aad: *const u8, aad_len: usize, src: *const [usize; 2], src_count: usize, dst: *mut u8, len: usize, tag: *mut [u8; 16], gcm: *const [usize; 4])`:
`Gcm.sealGatherSig` with the table. -/
def sealGatherSig : Sig where
  params := Gcm.sealGatherSig.params ++ [("gcm", param)]

/-- `rounds` is the number of rounds of the cipher the table names
(`roundsOk`), and the slices `src` lists are `len` bytes long in all. -/
def sealGatherPre (pb : Nat) : Curry (sealGatherSig.words pb) (Mem → Prop) :=
  fun _ctx rounds _nonce _nonceLen _aad _aadLen src srcCount _dst len _tag gcm m =>
    (∀ c, cipherAt pb m gcm = some c → roundsOk c rounds.toNat) ∧
      gatheredLen pb m src srcCount.toNat = len.toNat

/-- SM4-GCM's encryption of a plaintext in pieces: for slices of `len` bytes
in all listed by `src`, the `len` bytes at `dst` are the encryption of their
concatenation (`gathered`), with the key context at `ctx`, the IV the
`nonce_len` bytes at `nonce` and the `aad_len` bytes of additional data at
`aad`, and the 16-byte tag is at `tag`: `Gcm.sealGatherPost` with SM4-GCM's
cipher. -/
def sealGatherSm4 (pb : Nat) (m m' : Mem) (ctx nonce : Addr) (nonceLen : Nat) (aad : Addr)
    (aadLen : Nat) (src : Addr) (srcCount : Nat) (dst : Addr) (len : Nat) (tag : Addr) : Prop :=
  gatheredLen pb m src srcCount = len →
    encryptWith (Sm4.Gcm.ctxCiph m ctx) (ctxH m ctx) 16 (Aes.bytesAt m nonce nonceLen)
        (gathered pb m src srcCount) (Aes.bytesAt m aad aadLen) =
      (Aes.bytesAt m' dst len, Aes.bytesAt m' tag 16)

/-- For the cipher the table names: AES-GCM's `Gcm.sealGatherPost`, or
SM4-GCM's `sealGatherSm4`. -/
def sealGatherPost (pb : Nat) : sealGatherSig.Post pb :=
  fun ctx rounds nonce nonceLen aad aadLen src srcCount dst len tag gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.sealGatherPost pb ctx rounds nonce nonceLen aad aadLen src srcCount dst len tag
          m m' r
      | .sm4 => sealGatherSm4 pb m m' ctx nonce nonceLen.toNat aad aadLen.toNat src srcCount.toNat
          dst len.toNat tag

/-- `sealGatherPre` and `sealGatherPost`. -/
def sealGatherContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  sealGatherSig.contract A (pre := sealGatherPre A.ptrBits) (post := sealGatherPost A.ptrBits)
    (writeArgs := true) (stack := stack)

/-- `vg_gcm_table_open(ctx: *const [u64; 32], rounds: usize, nonce: *const u8, nonce_len: usize, aad: *const u8, aad_len: usize, data: *mut u8, len: usize, tag: *const u8, tag_len: usize, gcm: *const [usize; 4]) -> u32`:
`Gcm.openSig` with the table. -/
def openSig : Sig where
  params := Gcm.openSig.params ++ [("gcm", param)]
  ret := some .u32

/-- `rounds` is the number of rounds of the cipher the table names
(`roundsOk`). -/
def openPre (pb : Nat) : Curry (openSig.words pb) (Mem → Prop) :=
  fun _ctx rounds _nonce _nonceLen _aad _aadLen _data _len _tag _tagLen gcm m =>
    ∀ c, cipherAt pb m gcm = some c → roundsOk c rounds.toNat

/-- For the cipher the table names: AES-GCM's `Gcm.openPost`, or SM4-GCM's
`Sm4.Gcm.openPost`. -/
def openPost (pb : Nat) : openSig.Post pb :=
  fun ctx rounds nonce nonceLen aad aadLen data len tag tagLen gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.openPost pb ctx rounds nonce nonceLen aad aadLen data len tag tagLen m m' r
      | .sm4 => Sm4.Gcm.openPost pb ctx nonce nonceLen aad aadLen data len tag tagLen m m' r

/-- What `vg_gcm_table_open` may leak: what the function it follows for the
table's cipher may (`Gcm.openLeak`, `Sm4.Gcm.openLeak`), whether it returns
1. -/
def openLeak (pb : Nat) : Curry (openSig.words pb) (Mem → List Nat) :=
  fun ctx rounds nonce nonceLen aad aadLen data len tag tagLen gcm m =>
    match cipherAt pb m gcm with
    | some .aes => Gcm.openLeak pb ctx rounds nonce nonceLen aad aadLen data len tag tagLen m
    | some .sm4 => Sm4.Gcm.openLeak pb ctx nonce nonceLen aad aadLen data len tag tagLen m
    | none => []

/-- `openPre` and `openPost`, leaking `openLeak`. -/
def openContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  openSig.contract A (pre := openPre A.ptrBits) (post := openPost A.ptrBits) (writeArgs := true)
    (stack := stack) (leak := some (openLeak A.ptrBits))

/-- `vg_gcm_table_open_to(ctx: *const [u64; 32], rounds: usize, nonce: *const u8, nonce_len: usize, aad: *const u8, aad_len: usize, src: *const u8, len: usize, dst: *mut u8, dst_len: usize, tag: *const u8, tag_len: usize, gcm: *const [usize; 4]) -> u32`:
`Gcm.openToSig` with the table. -/
def openToSig : Sig where
  params := Gcm.openToSig.params ++ [("gcm", param)]
  ret := some .u32

/-- `rounds` is the number of rounds of the cipher the table names
(`roundsOk`), and the output is as long as the input. -/
def openToPre (pb : Nat) : Curry (openToSig.words pb) (Mem → Prop) :=
  fun _ctx rounds _nonce _nonceLen _aad _aadLen _src len _dst dstLen _tag _tagLen gcm m =>
    (∀ c, cipherAt pb m gcm = some c → roundsOk c rounds.toNat) ∧ dstLen.toNat = len.toNat

/-- What SM4-GCM's decryption out of place computes, with the key context at
`ctx` (its cipher and hash subkey): GCM-AD of the `len` bytes of ciphertext
at `src` (`openResult`), as `Gcm.openToPost` states it for AES. -/
def openToResultSm4 (m : Mem) (ctx nonce : Addr) (nonceLen : Nat) (aad : Addr) (aadLen : Nat)
    (src : Addr) (len : Nat) (tag : Addr) (tagLen : Nat) : Option (List Byte) :=
  openResult (Sm4.Gcm.ctxCiph m ctx) (ctxH m ctx) tagLen (Aes.bytesAt m nonce nonceLen)
    (Aes.bytesAt m src len) (Aes.bytesAt m aad aadLen) (Aes.bytesAt m tag tagLen)

/-- SM4-GCM's decryption out of place: if `openToResultSm4` gives a
plaintext, the result is 1 and the plaintext is the `len` bytes at `dst`;
otherwise the result is 0 and the `len` bytes at `dst` are zero:
`Gcm.openToPost` with SM4-GCM's cipher. -/
def openToSm4 (m m' : Mem) (ctx nonce : Addr) (nonceLen : Nat) (aad : Addr) (aadLen : Nat)
    (src : Addr) (len : Nat) (dst tag : Addr) (tagLen : Nat) (r : BitVec 32) : Prop :=
  match openToResultSm4 m ctx nonce nonceLen aad aadLen src len tag tagLen with
  | some pt => r = 1 ∧ Aes.bytesAt m' dst len = pt
  | none => r = 0 ∧ Aes.bytesAt m' dst len = List.replicate len 0

/-- For the cipher the table names: AES-GCM's `Gcm.openToPost`, or SM4-GCM's
`openToSm4`. -/
def openToPost (pb : Nat) : openToSig.Post pb :=
  fun ctx rounds nonce nonceLen aad aadLen src len dst dstLen tag tagLen gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.openToPost pb ctx rounds nonce nonceLen aad aadLen src len dst dstLen tag tagLen
          m m' r
      | .sm4 => openToSm4 m m' ctx nonce nonceLen.toNat aad aadLen.toNat src len.toNat dst tag
          tagLen.toNat r

/-- What `vg_gcm_table_open_to` may leak: for AES, `Gcm.openToLeak`; for SM4,
whether `openToResultSm4` gives a plaintext, as `Sm4.Gcm.openLeak` for the
ciphertext at `src`: whether it returns 1. -/
def openToLeak (pb : Nat) : Curry (openToSig.words pb) (Mem → List Nat) :=
  fun ctx rounds nonce nonceLen aad aadLen src len dst dstLen tag tagLen gcm m =>
    match cipherAt pb m gcm with
    | some .aes => Gcm.openToLeak pb ctx rounds nonce nonceLen aad aadLen src len dst dstLen tag
        tagLen m
    | some .sm4 => [if (openToResultSm4 m ctx nonce nonceLen.toNat aad aadLen.toNat src len.toNat
        tag tagLen.toNat).isSome then 1 else 0]
    | none => []

/-- `openToPre` and `openToPost`, leaking `openToLeak`. -/
def openToContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  openToSig.contract A (pre := openToPre A.ptrBits) (post := openToPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (openToLeak A.ptrBits))

/-! ## Streaming -/

/-- `vg_gcm_table_stream_init(ctx: *const [u64; 32], nonce: *const u8, nonce_len: usize, state: *mut [u64; 10], gcm: *const [usize; 4])`:
`Gcm.streamInitSig` with the table. -/
def streamInitSig : Sig where
  params := Gcm.streamInitSig.params ++ [("gcm", param)]

/-- AES-GCM's `Gcm.streamInitPost`, which reads only the hash subkey and
holds for any cipher. -/
def streamInitPost (pb : Nat) : streamInitSig.Post pb :=
  fun ctx nonce nonceLen state _gcm m m' r => Gcm.streamInitPost pb ctx nonce nonceLen state m m' r

/-- `streamInitPost`. -/
def streamInitContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamInitSig.contract A (post := streamInitPost A.ptrBits) (writeArgs := true) (stack := stack)

/-- `vg_gcm_table_stream_aad(ctx: *const [u64; 32], state: *mut [u64; 10], aad_len: u64, data: *const u8, len: usize, gcm: *const [usize; 4])`:
`Gcm.streamAadSig` with the table. -/
def streamAadSig : Sig where
  params := Gcm.streamAadSig.params ++ [("gcm", param)]

/-- AES-GCM's `Gcm.streamAadPost`, which reads only the hash subkey and holds
for any cipher. -/
def streamAadPost (pb : Nat) : streamAadSig.Post pb :=
  fun ctx state aadLen data len _gcm m m' r => Gcm.streamAadPost pb ctx state aadLen data len m m' r

/-- `streamAadPost`. -/
def streamAadContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamAadSig.contract A (post := streamAadPost A.ptrBits) (writeArgs := true) (stack := stack)

/-- `vg_gcm_table_stream_encrypt(ctx: *const [u64; 32], rounds: usize, state: *mut [u64; 10], aad_len: u64, text_len: u64, data: *mut u8, len: usize, gcm: *const [usize; 4])`,
and `vg_gcm_table_stream_decrypt` with the same signature: `Gcm.streamCryptSig`
with the table. -/
def streamCryptSig : Sig where
  params := Gcm.streamCryptSig.params ++ [("gcm", param)]

/-- `rounds` is the number of rounds of the cipher the table names
(`roundsOk`). -/
def streamCryptPre (pb : Nat) : Curry (streamCryptSig.words pb) (Mem → Prop) :=
  fun _ctx rounds _state _aadLen _textLen _data _len gcm m =>
    ∀ c, cipherAt pb m gcm = some c → roundsOk c rounds.toNat

/-- For the cipher the table names: AES-GCM's `Gcm.streamEncryptPost`, or
SM4-GCM's `Sm4.Gcm.streamEncryptPost`. -/
def streamEncryptPost (pb : Nat) : streamCryptSig.Post pb :=
  fun ctx rounds state aadLen textLen data len gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.streamEncryptPost pb ctx rounds state aadLen textLen data len m m' r
      | .sm4 => Sm4.Gcm.streamEncryptPost pb ctx state aadLen textLen data len m m' r

/-- `streamCryptPre` and `streamEncryptPost`. -/
def streamEncryptContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamCryptSig.contract A (pre := streamCryptPre A.ptrBits) (post := streamEncryptPost A.ptrBits)
    (writeArgs := true) (stack := stack)

/-- For the cipher the table names: AES-GCM's `Gcm.streamDecryptPost`, or
SM4-GCM's `Sm4.Gcm.streamDecryptPost`. -/
def streamDecryptPost (pb : Nat) : streamCryptSig.Post pb :=
  fun ctx rounds state aadLen textLen data len gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.streamDecryptPost pb ctx rounds state aadLen textLen data len m m' r
      | .sm4 => Sm4.Gcm.streamDecryptPost pb ctx state aadLen textLen data len m m' r

/-- `streamCryptPre` and `streamDecryptPost`. -/
def streamDecryptContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamCryptSig.contract A (pre := streamCryptPre A.ptrBits) (post := streamDecryptPost A.ptrBits)
    (writeArgs := true) (stack := stack)

/-- `vg_gcm_table_stream_finish(ctx: *const [u64; 32], rounds: usize, state: *mut [u64; 10], aad_len: u64, text_len: u64, tag: *mut [u8; 16], gcm: *const [usize; 4])`:
`Gcm.streamFinishSig` with the table. `state` is left unspecified. -/
def streamFinishSig : Sig where
  params := Gcm.streamFinishSig.params ++ [("gcm", param)]

/-- `rounds` is the number of rounds of the cipher the table names
(`roundsOk`). -/
def streamFinishPre (pb : Nat) : Curry (streamFinishSig.words pb) (Mem → Prop) :=
  fun _ctx rounds _state _aadLen _textLen _tag gcm m =>
    ∀ c, cipherAt pb m gcm = some c → roundsOk c rounds.toNat

/-- For the cipher the table names: AES-GCM's `Gcm.streamFinishPost`, or
SM4-GCM's `Sm4.Gcm.streamFinishPost`. -/
def streamFinishPost (pb : Nat) : streamFinishSig.Post pb :=
  fun ctx rounds state aadLen textLen tag gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.streamFinishPost pb ctx rounds state aadLen textLen tag m m' r
      | .sm4 => Sm4.Gcm.streamFinishPost pb ctx state aadLen textLen tag m m' r

/-- `streamFinishPre` and `streamFinishPost`. -/
def streamFinishContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamFinishSig.contract A (pre := streamFinishPre A.ptrBits) (post := streamFinishPost A.ptrBits)
    (writeArgs := true) (stack := stack)

/-- `vg_gcm_table_stream_verify(ctx: *const [u64; 32], rounds: usize, state: *mut [u64; 10], aad_len: u64, text_len: u64, tag: *const u8, tag_len: usize, gcm: *const [usize; 4]) -> u32`:
`Gcm.streamVerifySig` with the table. `state` is left unspecified. -/
def streamVerifySig : Sig where
  params := Gcm.streamVerifySig.params ++ [("gcm", param)]
  ret := some .u32

/-- `rounds` is the number of rounds of the cipher the table names
(`roundsOk`). -/
def streamVerifyPre (pb : Nat) : Curry (streamVerifySig.words pb) (Mem → Prop) :=
  fun _ctx rounds _state _aadLen _textLen _tag _tagLen gcm m =>
    ∀ c, cipherAt pb m gcm = some c → roundsOk c rounds.toNat

/-- For the cipher the table names: AES-GCM's `Gcm.streamVerifyPost`, or
SM4-GCM's `Sm4.Gcm.streamVerifyPost`. -/
def streamVerifyPost (pb : Nat) : streamVerifySig.Post pb :=
  fun ctx rounds state aadLen textLen tag tagLen gcm m m' r =>
    ∀ c, cipherAt pb m gcm = some c →
      match c with
      | .aes => Gcm.streamVerifyPost pb ctx rounds state aadLen textLen tag tagLen m m' r
      | .sm4 => Sm4.Gcm.streamVerifyPost pb ctx state aadLen textLen tag tagLen m m' r

/-- `streamVerifyPre` and `streamVerifyPost`. -/
def streamVerifyContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamVerifySig.contract A (pre := streamVerifyPre A.ptrBits) (post := streamVerifyPost A.ptrBits)
    (writeArgs := true) (stack := stack)

/-! ## The functions in the Rust interface -/

/-- The `# Safety` item of `gcm`, for each function. -/
def gcmSafety : String :=
  "`gcm` is a table of GCM over a block cipher: AES or SM4, which its word of data names \
    (the `Gcm` tables of this crate, `fn_tables`, say which). The key context must be one \
    written for that cipher (by `vg_gcm_table_init` with a table of the same cipher, or by \
    the cipher's own `vg_aes_gcm_init` or `vg_sm4_gcm_init`); otherwise what the function \
    computes is unspecified."

/-- The `# Safety` item of `rounds`. -/
def roundsSafety : String :=
  "`rounds` must be the number of rounds of the cipher `gcm` names: 10, 12 or 14 for AES \
    (the key's, for a key of 16, 24 or 32 bytes), 32 for SM4."

/-- What a summary says of the cipher. -/
def cipherDoc : String :=
  "The block cipher, AES or SM4, and the implementations of it and of GHASH that the \
    function calls are those of the table `gcm` (`fn_tables`)."

/-- `vg_gcm_table_init` on every target. -/
def initApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_init"
  sig := initSig
  writeArgs := true
  contracts := some fun A stack => initContract A stack
  summary := "The GCM key setup, for the block cipher of the table `gcm`: writes the key \
    context of the `key_len`-byte key at `key` to `*ctx`, as `vg_aes_gcm_init` writes AES's \
    and `vg_sm4_gcm_init` SM4's: the cipher's key schedule first, and the hash subkey \
    `H = CIPH_K(0¹²⁸)` (NIST SP 800-38D §7.1 step 1) in bytes 240–255. The other bytes are \
    unspecified. " ++ cipherDoc ++ "\n\n\
    Contract: `VG.Spec.GcmTable.initContract`. Constant time: only the pointers, `key_len` \
    and which table `gcm` is may affect timing, not the key."
  safety := ["`key_len` must be a key length of the cipher `gcm` names: 16, 24 or 32 for \
      AES, 16 for SM4.", gcmSafety]

/-- `vg_gcm_table_seal_contiguous` on every target. -/
def sealContiguousApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_seal_contiguous"
  sig := sealContiguousSig
  writeArgs := true
  contracts := some fun A stack => sealContiguousContract A stack
  summary := "GCM authenticated encryption (NIST SP 800-38D §7.1, GCM-AE, with a 128-bit \
    tag), with the block cipher of the table `gcm`: with the key context `*ctx` and \
    `rounds`, encrypts the `len` bytes at `src` into `dst`, which may be `src` itself, \
    under the IV the `nonce_len` bytes at `nonce`, and writes the tag of the ciphertext \
    and the `aad_len` bytes of additional data at `aad` to `*tag`: \
    `vg_aes_gcm_seal_contiguous` for AES, and its equivalent for SM4. A shorter tag is the \
    first bytes of this one. " ++ cipherDoc ++ "\n\n\
    The function checks no length. GCM is secure only for a nonce of 1 to `2^61 - 1` bytes, \
    at most `2^36 - 32` bytes of data and at most `2^61 - 1` bytes of additional data \
    (§5.2.1.1), which the caller must ensure; and a nonce must never be used twice with the \
    same key.\n\n\
    Contract: `VG.Spec.GcmTable.sealContiguousContract`. Constant time: only the pointers, \
    `rounds`, the lengths and which table `gcm` is may affect timing, not the key context, \
    the nonce, the additional data or the data."
  safety := [roundsSafety, gcmSafety]

/-- `vg_gcm_table_seal_gather` on every target. -/
def sealGatherApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_seal_gather"
  sig := sealGatherSig
  writeArgs := true
  contracts := some fun A stack => sealGatherContract A stack
  summary := "GCM authenticated encryption (NIST SP 800-38D §7.1, GCM-AE, with a 128-bit \
    tag), out of place, of a plaintext in pieces, with the block cipher of the table `gcm`: \
    with the key context `*ctx` and `rounds`, encrypts the concatenation of the `src_count` \
    slices that `src` lists (each an address and a length, in bytes), under the IV the \
    `nonce_len` bytes at `nonce`, writes the ciphertext to the `len` bytes at `dst`, and \
    writes the tag of the ciphertext and the `aad_len` bytes of additional data at `aad` to \
    `*tag`: `vg_aes_gcm_seal_gather` for AES, and its equivalent for SM4. A shorter tag is \
    the first bytes of this one. " ++ cipherDoc ++ "\n\n\
    The function checks no length. GCM is secure only for a nonce of 1 to `2^61 - 1` bytes, \
    at most `2^36 - 32` bytes of data and at most `2^61 - 1` bytes of additional data \
    (§5.2.1.1), which the caller must ensure; and a nonce must never be used twice with the \
    same key.\n\n\
    Contract: `VG.Spec.GcmTable.sealGatherContract`. Constant time: only the pointers, \
    `rounds`, the lengths, `src_count`, where the slices are (their addresses and lengths) \
    and which table `gcm` is may affect timing, not the key context, the nonce, the \
    additional data or the data."
  safety := [roundsSafety, Gcm.gatherSafety, gcmSafety]

/-- `vg_gcm_table_open` on every target. -/
def openApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_open"
  sig := openSig
  writeArgs := true
  contracts := some fun A stack => openContract A stack
  summary := "GCM authenticated decryption (NIST SP 800-38D §7.2, GCM-AD), with the block \
    cipher of the table `gcm`: with the key context `*ctx` and `rounds` and the received tag \
    the `tag_len` bytes at `tag`, returns 1 if `tag_len` is between 4 and 16 and the tag is \
    the first `tag_len` bytes of that of the `len` bytes of ciphertext at `data` and the \
    `aad_len` bytes of additional data at `aad`, under the IV the `nonce_len` bytes at \
    `nonce`, having then decrypted the ciphertext in place; otherwise returns 0, and the \
    bytes at `data` are unchanged: `vg_aes_gcm_open` for AES, `vg_sm4_gcm_open` for SM4. \
    The tags are compared without a branch. " ++ cipherDoc ++ "\n\n\
    The function checks no other length: GCM requires a nonce of 1 to `2^61 - 1` bytes, at \
    most `2^36 - 32` bytes of ciphertext and at most `2^61 - 1` bytes of additional data \
    (§5.2.1.1), which the caller must check.\n\n\
    Contract: `VG.Spec.GcmTable.openContract`. Constant time but for the result: only the \
    pointers, `rounds`, the lengths, `tag_len`, which table `gcm` is and whether the \
    function returns 1 or 0 may affect timing, not the key context, the nonce, the \
    additional data, the data or the tag."
  safety := [roundsSafety, gcmSafety]

/-- `vg_gcm_table_open_to` on every target. -/
def openToApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_open_to"
  sig := openToSig
  writeArgs := true
  contracts := some fun A stack => openToContract A stack
  summary := "GCM authenticated decryption (NIST SP 800-38D §7.2, GCM-AD), out of place, \
    with the block cipher of the table `gcm`: with the key context `*ctx` and `rounds` and \
    the received tag the `tag_len` bytes at `tag`, returns 1 if `tag_len` is between 4 and \
    16 and the tag is the first `tag_len` bytes of that of the `len` bytes of ciphertext at \
    `src` and the `aad_len` bytes of additional data at `aad`, under the IV the `nonce_len` \
    bytes at `nonce`, having then written the plaintext to the `dst_len = len` bytes at \
    `dst`; otherwise returns 0, having written zeros to them: `vg_aes_gcm_open_to` for AES, \
    and its equivalent for SM4. `src` is not written, and `dst` is a buffer of its own: it \
    overlaps no other buffer, `src` included. The tags are compared without a branch. " ++
    cipherDoc ++ "\n\n\
    The function checks no other length: GCM requires a nonce of 1 to `2^61 - 1` bytes, at \
    most `2^36 - 32` bytes of ciphertext and at most `2^61 - 1` bytes of additional data \
    (§5.2.1.1), which the caller must check.\n\n\
    Contract: `VG.Spec.GcmTable.openToContract`. Constant time but for the result: only the \
    pointers, `rounds`, the lengths, `tag_len`, which table `gcm` is and whether the \
    function returns 1 or 0 may affect timing, not the key context, the nonce, the \
    additional data, the data or the tag."
  safety := [roundsSafety, Gcm.openToSafety, gcmSafety]

/-- `vg_gcm_table_stream_init` on every target. -/
def streamInitApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_stream_init"
  sig := streamInitSig
  writeArgs := true
  contracts := some fun A stack => streamInitContract A stack
  summary := "Starts an incremental GCM encryption or decryption (NIST SP 800-38D §7), with \
    GHASH's implementation of the table `gcm`: with the key context `*ctx`, makes the \
    streaming state `*state` represent the message with the IV the `nonce_len` bytes at \
    `nonce`, and no additional data or text yet: `vg_aes_gcm_stream_init`, which reads only \
    the hash subkey of the key context, of either cipher. Continue with \
    `vg_gcm_table_stream_aad`, then `vg_gcm_table_stream_encrypt` or \
    `vg_gcm_table_stream_decrypt`, then `vg_gcm_table_stream_finish` or \
    `vg_gcm_table_stream_verify`, with the same key context and a table of the same \
    cipher.\n\n\
    The function checks no length: GCM requires a nonce of 1 to `2^61 - 1` bytes (§5.2.1.1), \
    which the caller must check.\n\n\
    Contract: `VG.Spec.GcmTable.streamInitContract`. The streaming state is \
    `VG.Spec.Gcm.StreamRepr`. Constant time: only the pointers, `nonce_len` and which table \
    `gcm` is may affect timing, not the key context or the nonce."
  safety := [gcmSafety]

/-- `vg_gcm_table_stream_aad` on every target. -/
def streamAadApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_stream_aad"
  sig := streamAadSig
  writeArgs := true
  contracts := some fun A stack => streamAadContract A stack
  summary := "Absorbs additional data into an incremental GCM encryption or decryption, with \
    GHASH's implementation of the table `gcm`: with the key context `*ctx`, if the streaming \
    state `*state` represents a message with `aad_len` bytes (modulo 2⁶⁴) of additional data \
    and no text yet, it then represents that message with the `len` bytes at `data` \
    appended to its additional data: `vg_aes_gcm_stream_aad`, which reads only the hash \
    subkey of the key context, of either cipher. All of the additional data comes before \
    the text (§7.1 step 5): after text, the state represents no message.\n\n\
    Contract: `VG.Spec.GcmTable.streamAadContract`. Constant time: only the pointers, \
    `aad_len`, `len` and which table `gcm` is may affect timing, not the key context, the \
    state or the data."
  safety := [gcmSafety]

/-- `vg_gcm_table_stream_encrypt` on every target. -/
def streamEncryptApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_stream_encrypt"
  sig := streamCryptSig
  writeArgs := true
  contracts := some fun A stack => streamEncryptContract A stack
  summary := "Encrypts the next piece of the text of an incremental GCM encryption (NIST SP \
    800-38D §7.1), with the block cipher of the table `gcm`: with the key context `*ctx` and \
    `rounds`, if the streaming state `*state` represents a message with `aad_len` bytes of \
    additional data and the ciphertext of exactly `text_len` bytes of plaintext so far, \
    encrypts the `len` bytes at `data` in place, as the continuation of that plaintext, and \
    the state then represents the message with them appended: `vg_aes_gcm_stream_encrypt` \
    for AES, `vg_sm4_gcm_stream_encrypt` for SM4. " ++ cipherDoc ++ "\n\n\
    The function checks no length: GCM requires at most `2^36 - 32` bytes of text and at most \
    `2^61 - 1` bytes of additional data (§5.2.1.1), which the caller must check.\n\n\
    Contract: `VG.Spec.GcmTable.streamEncryptContract`. Constant time: only the pointers, \
    `rounds`, `aad_len`, `text_len`, `len` and which table `gcm` is may affect timing, not \
    the key context, the state or the data."
  safety := [roundsSafety, gcmSafety]

/-- `vg_gcm_table_stream_decrypt` on every target. -/
def streamDecryptApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_stream_decrypt"
  sig := streamCryptSig
  writeArgs := true
  contracts := some fun A stack => streamDecryptContract A stack
  summary := "Decrypts the next piece of the text of an incremental GCM decryption (NIST SP \
    800-38D §7.2), with the block cipher of the table `gcm`: with the key context `*ctx` and \
    `rounds`, if the streaming state `*state` represents a message with `aad_len` bytes of \
    additional data and exactly `text_len` bytes of ciphertext so far, decrypts the `len` \
    bytes of ciphertext at `data` in place, as the continuation of that ciphertext, and the \
    state then represents the message with them appended: `vg_aes_gcm_stream_decrypt` for \
    AES, `vg_sm4_gcm_stream_decrypt` for SM4. The plaintext is not authenticated until \
    `vg_gcm_table_stream_verify` has returned 1. " ++ cipherDoc ++ "\n\n\
    The function checks no length: GCM requires at most `2^36 - 32` bytes of text and at most \
    `2^61 - 1` bytes of additional data (§5.2.1.1), which the caller must check.\n\n\
    Contract: `VG.Spec.GcmTable.streamDecryptContract`. Constant time: only the pointers, \
    `rounds`, `aad_len`, `text_len`, `len` and which table `gcm` is may affect timing, not \
    the key context, the state or the data."
  safety := [roundsSafety, gcmSafety]

/-- `vg_gcm_table_stream_finish` on every target. -/
def streamFinishApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_stream_finish"
  sig := streamFinishSig
  writeArgs := true
  contracts := some fun A stack => streamFinishContract A stack
  summary := "Finishes an incremental GCM encryption or decryption (NIST SP 800-38D §7.1 \
    steps 5–6, §7.2 steps 6–7), with the block cipher of the table `gcm`: with the key \
    context `*ctx` and `rounds`, if the streaming state `*state` represents a message with \
    `aad_len` bytes of additional data and exactly `text_len` bytes of ciphertext, writes \
    its 128-bit tag to `*tag`: `vg_aes_gcm_stream_finish` for AES, \
    `vg_sm4_gcm_stream_finish` for SM4. A shorter tag is the first bytes of this one; to \
    check a received tag, use `vg_gcm_table_stream_verify`. " ++ cipherDoc ++ "\n\n\
    Contract: `VG.Spec.GcmTable.streamFinishContract`. Constant time: only the pointers, \
    `rounds`, `aad_len`, `text_len` and which table `gcm` is may affect timing, not the key \
    context or the state."
  safety := [roundsSafety, "The contents of `state` on return are unspecified.", gcmSafety]

/-- `vg_gcm_table_stream_verify` on every target. -/
def streamVerifyApi : Api where
  module := "gcm_table"
  name := "vg_gcm_table_stream_verify"
  sig := streamVerifySig
  writeArgs := true
  contracts := some fun A stack => streamVerifyContract A stack
  summary := "Finishes an incremental GCM decryption and checks its tag (NIST SP 800-38D \
    §7.2 steps 6–8), with the block cipher of the table `gcm`: with the key context `*ctx` \
    and `rounds` and the received tag the `tag_len` bytes at `tag`, if the streaming state \
    `*state` represents a message with `aad_len` bytes of additional data and exactly \
    `text_len` bytes of ciphertext, returns 1 if `tag_len` is between 4 and 16 and the \
    received tag is the first `tag_len` bytes of the message's 128-bit tag, and 0 \
    otherwise: `vg_aes_gcm_stream_verify` for AES, `vg_sm4_gcm_stream_verify` for SM4. The \
    tags are compared without a branch. " ++ cipherDoc ++ "\n\n\
    Contract: `VG.Spec.GcmTable.streamVerifyContract`. Constant time: only the pointers, \
    `rounds`, `aad_len`, `text_len`, `tag_len` and which table `gcm` is may affect timing, \
    not the key context, the state or the tags."
  safety := [roundsSafety, "The contents of `state` on return are unspecified.", gcmSafety]

end VG.Spec.GcmTable
