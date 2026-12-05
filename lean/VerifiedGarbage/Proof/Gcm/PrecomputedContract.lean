module

public import VerifiedGarbage.Spec.Gcm.OutOfPlace

/-! # The contracts of AES-GCM's functions with the powers in the key context

`vg_aes_gcm_init_precomputed`, `_seal_precomputed`, `_open_precomputed`,
`_stream_encrypt_precomputed`, `_stream_decrypt_precomputed`,
`_seal_gather_precomputed` and `_open_to_precomputed` take the 1024-byte key
context that also holds the powers of the hash subkey (`Spec.Gcm.PowersRepr`).
Only verified code calls them, so they are internal functions and their
contracts are here, not in `Spec/`. -/

@[expose] public section

namespace VG.Proof.Gcm

open VG.Spec.Gcm

/-- `vg_aes_gcm_open_precomputed(ctx: *const [u64; 128], rounds: usize, nonce: *const u8, nonce_len: usize, aad: *const u8, aad_len: usize, data: *mut u8, len: usize, tag: *const u8, tag_len: usize) -> u32`:
`openSig` with the larger key context. -/
def openPrecomputedSig : Sig where
  params := [("ctx", .array false .u64 128), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("data", .slice true .u8 "len"), ("tag", .slice false .u8 "tag_len")]
  ret := some .u32

/-- `vg_aes_gcm_stream_encrypt_precomputed(ctx: *const [u64; 128], rounds: usize, state: *mut [u64; 10], aad_len: u64, text_len: u64, data: *mut u8, len: usize)`,
and `vg_aes_gcm_stream_decrypt_precomputed` with the same signature:
`streamCryptSig` with the larger key context. -/
def streamCryptPrecomputedSig : Sig where
  params := [("ctx", .array false .u64 128), ("rounds", .int .usize true),
    ("state", .array true .u64 10), ("aad_len", .int .u64 true), ("text_len", .int .u64 true),
    ("data", .slice true .u8 "len")]

end VG.Proof.Gcm
