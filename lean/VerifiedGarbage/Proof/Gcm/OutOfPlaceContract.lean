module

public import VerifiedGarbage.Spec.Gcm.OutOfPlace
public import VerifiedGarbage.Proof.Gcm.Contract

/-!
# AES-GCM out of place: the contracts of its internal functions

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.Gcm

open VG.Spec VG.Spec.Gcm

/-- `vg_aes_gcm_seal_split(ctx: *const [u64; 32], rounds: usize, nonce: *const u8, nonce_len: usize, aad: *const u8, aad_len: usize, src: *const u8, src_len: usize, dst: *mut u8, len: usize, tag: *mut [u8; 16])`.
`rounds` is public. -/
def sealSplitSig : Sig where
  params := [("ctx", .array false .u64 32), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("src", .slice false .u8 "src_len"), ("dst", .slice true .u8 "len"),
    ("tag", .array true .u8 16)]

/-- `rounds` is 10, 12 or 14, and the input from `src` is at most as long
as the output. -/
def sealSplitPre (pb : Nat) : Curry (sealSplitSig.words pb) (Mem → Prop) :=
  fun _ctx rounds _nonce _nonceLen _aad _aadLen _src srcLen _dst len _tag _ =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧ srcLen.toNat ≤ len.toNat

/-- For `rounds` of 10, 12 or 14, with the key context at `ctx`, and an
input from `src` at most as long as the output: the `len` bytes at `dst` are
the encryption of the `src_len` bytes at `src` followed by the bytes at
`dst` from `src_len` on, with the IV the `nonce_len` bytes at `nonce` and the
`aad_len` bytes of additional data at `aad` (GCM-AE, `encryptWith`), and the
16-byte tag is at `tag`. (`sealPost`, with the data's first `src_len` bytes
read from `src`.) -/
def sealSplitPost (pb : Nat) : sealSplitSig.Post pb :=
  fun ctx rounds nonce nonceLen aad aadLen src srcLen dst len tag m m' _ =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) →
    srcLen.toNat ≤ len.toNat →
    encryptWith (ctxCiph m ctx rounds.toNat) (ctxH m ctx) 16 (Aes.bytesAt m nonce nonceLen.toNat)
        (Aes.bytesAt m src srcLen.toNat ++ (Aes.bytesAt m dst len.toNat).drop srcLen.toNat)
        (Aes.bytesAt m aad aadLen.toNat) =
      (Aes.bytesAt m' dst len.toNat, Aes.bytesAt m' tag 16)

/-- For `rounds` of 10, 12 or 14 and an input from `src` at most as long as
the output (`sealSplitPre`): `sealSplitPost`. The key context, the nonce,
the additional data and the data are secret. -/
def sealSplitContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  sealSplitSig.contract A (pre := sealSplitPre A.ptrBits) (post := sealSplitPost A.ptrBits)
    (writeArgs := true) (stack := stack)

end VG.Proof.Gcm
