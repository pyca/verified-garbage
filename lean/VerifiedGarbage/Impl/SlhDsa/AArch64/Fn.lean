module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Shake
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Verify
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2
public import VerifiedGarbage.Impl.Scrub.AArch64.Called
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-! # SLH-DSA on AArch64: the functions as emitted

Each entry puts the addresses of the variant's hashes in its frame and
calls code shared by all implementations (`shared`): for SHAKE, `thash4`
and the sponge's functions; for SHA2, `thash4`, `wotsLeaves4`, the compression function
and SHA-256's streaming functions. Every function that calls another saves
its frame record. Key
generation and signing call their code through a function that does only that,
so that their tree code and deterministic signing's find the addresses at the
same offsets. The cleanup clears every volatile
register except the return value and zeroes all the stack used, including
the table of addresses.

`vg_slhdsa_*_sign_deterministic(sk = x0, msg = x1, msg_len = x2,
ctx = x3, ctx_len = x4, sig = x5, scratch = x6)` (`signDetBody`) saves its
frame record and calls the signing body with `sig` and
`scratch` moved to `x6` and `x7` and `addrnd = x5 = sk + 2n`, the private
key's `PK.seed`. Its cleanup zeroes all the stack it uses. `vg_slhdsa_shake_*_public_key(sk = x0, pk = x1)`
(`publicKeyBody`) copies the private key's last `2n` bytes to `pk` through
`v16`, with no stack, and clears the registers it writes (`scrubOf 0`).
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubOf Clear)

/-- The arguments of signing, from those of deterministic signing: `sig` and
`scratch` one register up, and `addrnd = sk + 2n`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.addImm .x .x7 .x6 0, .addImm .x .x6 .x5 0, .addImm .x .x5 .x0 (2 * p.n)]

/-- Deterministic signing by a call of `body`, signing, named `name`, in a frame
that holds its frame record. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  Impl.Frame.AArch64.framed (.seq (.block (signDetArgs p)) (.call name body))

/-- The private key's last `2n` bytes, the public key, copied to `pk`. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block (copyWords .x1 0 .x0 (2 * p.n) (p.n / 4))

/-- `vg_slhdsa_shake_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa := scrubOf 0 0 (publicKeyBody p)

/-! ## Shared SHAKE callers

The tree code calls the variant's hash through its address in the entry
frame. The message hashes likewise call the sponge's functions. -/

open VG.Impl.Sha3.AArch64 (viaSAt entryS)

def targets (f : Shake.Fns) : List String :=
  [f.t4name, "vg_keccak_absorb_scratch" ++ f.keccak.suffix, "vg_keccak_pad_scratch" ++ f.keccak.suffix]

/-- `c`, with its frame record and those of the functions it calls. -/
def recorded (c : Prog isa) : Prog isa :=
  Impl.Frame.AArch64.framed (Impl.Frame.AArch64.recordCalls 3 c (lf := true))

/-- Key generation and hedged signing call the tree code at the same
depth as deterministic signing, whose argument adapter calls signing's.
Verification does too, and SHAKE's has signing's functions first in its frame, as
the hash of the message is a function they share.
This makes every load of a hash address use the same offset. -/
def atDepth (inner : Option String) (c : Prog isa) : Prog isa :=
  match inner with
  | none => c
  | some name => Impl.Frame.AArch64.framed (.call name c)

/-- The bytes below its frame record that every entry zeroes: as many as the one
that uses the most, so that they share the code that does. -/
abbrev wiped : Nat := 208

/-- The entry of `c`, named `name`, which calls the functions `L` through their
addresses in the entry's frame, then its cleanup. -/
def shared (rb : Nat) (L : List String) (name : String) (c : Prog isa) : Prog isa :=
  Impl.Frame.AArch64.framed <| Impl.Scrub.AArch64.scrubAllS wiped rb Clear.all (entryS L [] name (viaSAt L 0 c))

def keyGenShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  shared 0 [f.t4name] s!"vg_slhdsa_shake_{set}_keygen_entry"
    (atDepth (some s!"vg_slhdsa_shake_{set}_keygen_body") (recorded (Shake.keyGen p f)))

def signShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  shared 32 (targets f) s!"vg_slhdsa_shake_{set}_sign_entry"
    (atDepth (some s!"vg_slhdsa_shake_{set}_sign_body") (recorded (Shake.sign p f)))

def verifyShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) (set : String) : Prog isa :=
  shared 32 (targets f ++ [f.t1name]) s!"vg_slhdsa_shake_{set}_verify_entry"
    (atDepth (some s!"vg_slhdsa_shake_{set}_verify_body") (recorded (Verify.verify p f g)))

def detShared (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  shared 32 (targets f) s!"vg_slhdsa_shake_{set}_det_body"
    (signDetBody p s!"vg_slhdsa_shake_{set}_sign_body" (recorded (Shake.sign p f)))

/-! ## Shared SHA2 callers

As SHAKE's: the tree code calls the variant's `thash4`, `thash1` and
`wotsLeaves4`, and the hashes of the message and `thash4`'s table (`prep`) the variant's SHA-256
compression function (`cname`) and streaming functions, through their
addresses in the entry frame. -/

/-- The functions key generation calls through the entry frame. -/
def keyGenTargetsSha2 (f : Sha2.Fns) (cname : String) : List String := [f.t4name, cname, f.wotsName]

/-- The functions signing calls through the entry frame: key generation's
first, as they share tree code. -/
def signTargetsSha2 (f : Sha2.Fns) (cname : String) : List String :=
  [f.t4name, cname, f.wotsName, f.hs.updN, f.hs.finN]

/-- The functions verification calls through the entry frame: `thash4` and
`thash1` where SHAKE's has them, as the two share tree code. -/
def verifyTargetsSha2 (f : Sha2.Fns) (cname : String) : List String :=
  [f.t4name, cname, f.hs.updN, f.t1name, f.hs.finN]

def keyGenSha2Shared (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (cname set : String) : Prog isa :=
  shared 0 (keyGenTargetsSha2 f cname) s!"vg_slhdsa_sha2_{set}_keygen_entry"
    (atDepth (some s!"vg_slhdsa_sha2_{set}_keygen_body") (recorded (Shake.keyGen p f.toFns)))

def signSha2Shared (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (cname set : String) : Prog isa :=
  shared 32 (signTargetsSha2 f cname) s!"vg_slhdsa_sha2_{set}_sign_entry"
    (atDepth (some s!"vg_slhdsa_sha2_{set}_sign_body") (recorded (Sha2.sign p f)))

def verifySha2Shared (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (g : Verify.VFns) (cname set : String) : Prog isa :=
  shared 32 (verifyTargetsSha2 f cname) s!"vg_slhdsa_sha2_{set}_verify_entry"
    (atDepth (some s!"vg_slhdsa_sha2_{set}_verify_body") (recorded (Sha2.verify p f g)))

def detSha2Shared (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (cname set : String) : Prog isa :=
  shared 32 (signTargetsSha2 f cname) s!"vg_slhdsa_sha2_{set}_det_body"
    (signDetBody p s!"vg_slhdsa_sha2_{set}_sign_body" (recorded (Sha2.sign p f)))

end VG.Impl.SlhDsa.AArch64.Fn
