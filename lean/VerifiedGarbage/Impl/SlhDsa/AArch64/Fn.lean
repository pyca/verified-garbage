module

public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Shake
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Verify
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-! # SLH-DSA (SHAKE) on AArch64: the functions as emitted

Each SHAKE entry puts the hash addresses in its frame and calls code
shared by all implementations (`shared`). Key generation and signing use
an additional 16-byte frame so their tree code and deterministic signing's
find the addresses at the same offsets. The cleanup clears every volatile
register except the return value and zeroes all the stack used, including
the table of addresses. SHA2 calls its functions directly.

`vg_slhdsa_shake_*_sign_deterministic(sk = x0, msg = x1, msg_len = x2,
ctx = x3, ctx_len = x4, sig = x5, scratch = x6)` (`signDetBody`) saves `x30`
in a frame of 16 bytes and calls the signing body with `sig` and
`scratch` moved to `x6` and `x7` and `addrnd = x5 = sk + 2n`, the private
key's `PK.seed`. Its cleanup zeroes all the stack it uses. `vg_slhdsa_shake_*_public_key(sk = x0, pk = x1)`
(`publicKeyBody`) copies the private key's last `2n` bytes to `pk` through
`v16`, with no stack, and clears the registers it writes (`scrubOf 0`).
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubAll scrubOf Clear)

/-- Key generation with direct calls, for SHA2. -/
def keyGen (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  scrubAll 32 0 Clear.all (Shake.keyGen p f)

/-- The arguments of signing, from those of deterministic signing: `sig` and
`scratch` one register up, and `addrnd = sk + 2n`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.addImm .x .x7 .x6 0, .addImm .x .x6 .x5 0, .addImm .x .x5 .x0 (2 * p.n)]

/-- Deterministic signing by a call of `body`, signing, named `name`, with
`x30` saved in a frame. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.push .x30) (.seq (.block (signDetArgs p)) (.call name body)) (.pop .x30)

/-- `vg_slhdsa_sha2_*_sign`, as emitted: the SHAKE code's cleanup, over SHA2's
hashes of the message (`Sha2.lean`), whose streaming functions' frames are
within the 48 bytes. -/
def signSha2 (p : Spec.SlhDsa.Params) (f : Sha2.Fns) : Prog isa :=
  scrubAll 48 32 Clear.all (Sha2.sign p f)

/-- `vg_slhdsa_sha2_*_verify`, as emitted. -/
def verifySha2 (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (g : Verify.VFns) : Prog isa :=
  scrubAll 48 32 Clear.all (Sha2.verify p f g)

/-- `vg_slhdsa_sha2_*_sign_deterministic`, as emitted: a call of
`vg_slhdsa_sha2_{set}_sign{sfx}` as emitted. -/
def signDeterministicSha2 (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  scrubAll 64 32 Clear.all (signDetBody p s!"vg_slhdsa_sha2_{set}_sign{sfx}" (signSha2 p f))

/-- The private key's last `2n` bytes, the public key, copied to `pk`. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block (copyWords .x1 0 .x0 (2 * p.n) (p.n / 4))

/-- `vg_slhdsa_shake_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa := scrubOf 0 0 (publicKeyBody p)

/-! ## Shared SHAKE callers

The tree code calls the variant's hash through its address in the entry
frame. The message hashes likewise call the three sponge functions. -/

open VG.Impl.Sha3.AArch64 (viaSAt entryS)

def targets (f : Shake.Fns) : List String :=
  [f.t4name, "vg_keccak_absorb_scratch" ++ f.keccak.suffix, "vg_keccak_pad_scratch" ++ f.keccak.suffix,
    "vg_keccak_squeeze_scratch" ++ f.keccak.suffix]

/-- Key generation and hedged signing call the tree code at the same
depth as deterministic signing, whose argument adapter saves the return
address. This makes every load of a hash address use the same offset. -/
def atDepth (inner : Option String) (c : Prog isa) : Prog isa :=
  match inner with
  | none => c
  | some name => entryS [] [] name c

def shared (W rb : Nat) (L : List String) (name : String) (c : Prog isa) : Prog isa :=
  Impl.Scrub.AArch64.scrubAllC W rb Clear.all (entryS L [] name (viaSAt L 0 c))

def keyGenShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  shared 80 0 [f.t4name] s!"vg_slhdsa_shake_{set}_keygen_entry"
    (atDepth (some s!"vg_slhdsa_shake_{set}_keygen_body") (Shake.keyGen p f))

def signShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  shared 112 32 (targets f) s!"vg_slhdsa_shake_{set}_sign_entry"
    (atDepth (some s!"vg_slhdsa_shake_{set}_sign_body") (Shake.sign p f))

def verifyShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) (set : String) : Prog isa :=
  shared 112 32 (f.t1name :: targets f) s!"vg_slhdsa_shake_{set}_verify_body" (Verify.verify p f g)

def detShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  shared 112 32 (targets f) s!"vg_slhdsa_shake_{set}_det_body"
    (signDetBody p s!"vg_slhdsa_shake_{set}_sign_body" (Shake.sign p f))

end VG.Impl.SlhDsa.AArch64.Fn
