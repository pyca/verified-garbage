module

import VerifiedGarbage.TCB.Rust
meta import VerifiedGarbage.TCB.Rust
import VerifiedGarbage.Impl.Rc2.AArch64.Block
meta import VerifiedGarbage.Impl.Rc2.AArch64.Block
import VerifiedGarbage.Artifacts.Rc2.AArch64
meta import VerifiedGarbage.Artifacts.Rc2.AArch64
import VerifiedGarbage.Artifacts.Aes.AArch64
meta import VerifiedGarbage.Artifacts.Aes.AArch64
import VerifiedGarbage.Artifacts.AesXts.AArch64
meta import VerifiedGarbage.Artifacts.AesXts.AArch64
import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print

/-!
# Internal functions (`Rust.Internal`)

RC2's AArch64 artifacts: `init` calls `vg_rc2_expand_key`, and the CBC
functions (`rc2_cbc`) call `vg_rc2_encrypt_block` and `vg_rc2_decrypt_block`,
none of them an artifact. The emitter emits each as an internal function,
from the code the calls run: a file of its own, `internal/<name>.rs`, its
text in `assembly/internal/<name>.s`, which the module of their group
(`rc2`, the word after `vg_`), `internal_rc2`, includes; `rc2.rs` (the module
named as the group) declares that module, private to the crate, and the
callers name them there. AES-XTS's internal functions call AES's
block functions, internal too: an internal function names another.
-/

namespace VG.Test.Internal
open VG

def arts : List (Artifact AArch64.target) := Artifacts.Rc2.AArch64.artifacts

def filesOf (as : List (Artifact AArch64.target)) : List (String × String) :=
  match Rust.files [.of AArch64.target AArch64.emitter [("", as)]] with
  | .ok fs => fs
  | .error e => [("error", e)]

def out : List (String × String) := filesOf arts

def fileIn (fs : List (String × String)) (n : String) : String :=
  ((fs.find? (·.1 == s!"verified-garbage-asm-aarch64/{n}")).map (·.2)).getD ""

def file (n : String) : String := fileIn out n

def has (text part : String) : Bool := (text.splitOn part).length > 1

def internal : List String := ["vg_rc2_decrypt_block", "vg_rc2_encrypt_block", "vg_rc2_expand_key"]

#guard out.map (·.1) == ["verified-garbage-asm-aarch64/src/lib.rs",
    "verified-garbage-asm-aarch64/src/dispatch/mod.rs",
    "verified-garbage-asm-aarch64/src/dispatch/rc2.rs",
    "verified-garbage-asm-aarch64/src/dispatch/rc2_cbc.rs"] ++
  internal.flatMap (fun n => [s!"verified-garbage-asm-aarch64/src/internal/{n}.rs",
    s!"verified-garbage-asm-aarch64/assembly/internal/{n}.s"]) ++
  ["verified-garbage-asm-aarch64/src/internal/internal_rc2.rs"] ++
  ["verified-garbage-asm-aarch64/src/rc2.rs", "verified-garbage-asm-aarch64/assembly/rc2.s",
    "verified-garbage-asm-aarch64/src/rc2_cbc.rs", "verified-garbage-asm-aarch64/assembly/rc2_cbc.s"]

-- Their group's module includes each, in order of their names, and `rc2.rs`
-- declares it, private to the crate; `lib.rs` names none of them.
#guard file "src/internal/internal_rc2.rs" == Rust.header ++
  "//! The internal functions of the group `rc2` for `aarch64` (`VG.Rust.internalGroup`).\n" ++
  "#![allow(dead_code)]\n\n" ++
  String.join (internal.map fun n => s!"include!(\"{n}.rs\");\n")
#guard has (file "src/rc2.rs")
  "\n#[rustfmt::skip]\n#[path = \"internal/internal_rc2.rs\"]\npub(crate) mod internal_rc2;\n"
#guard (internal.all fun n => !has (file "src/rc2.rs") s!"mod {n};")
#guard !has (file "src/lib.rs") "internal"

-- An internal function's group: the longest module of the target it is named
-- after, or else the word of its name after `vg_`.
#guard Rust.internalGroup ["ec_brainpoolp224r1", "ecdh_brainpoolp224r1"] "vg_brainpoolp224r1_mul_mod_p" ==
  "brainpoolp224r1"
#guard Rust.internalGroup ["ec_p192", "ec_p256"] "vg_p256_mul_p" == "p256"
#guard Rust.internalGroup ["ecdsa_p256", "ecdsa_p384"] "vg_ecdsa_p256_sign_k" == "ecdsa_p256"
#guard Rust.internalGroup ["aes", "aes_gcm", "chacha20"] "vg_aes_gcm_ghash" == "aes_gcm"
#guard Rust.internalGroup ["aes", "aes_gcm"] "vg_aes_encrypt_block" == "aes"
#guard Rust.internalGroup [] "vg_x25519" == "x25519"

-- Where a group's module is declared: the target's module named as the
-- group, whether or not it calls its functions, or else the first module
-- calling one of them.
#guard Rust.internalOwner "sha256" ["ecdsa_p256", "hmac_sha256", "sha256"]
  ["hmac_sha256", "ecdsa_p256"] == "sha256"
#guard Rust.internalOwner "aes" ["aes", "aes_gcm", "chacha20"] ["aes_gcm"] == "aes"
#guard Rust.internalOwner "keccak" ["mlkem768", "sha3"] ["sha3", "mlkem768"] == "mlkem768"

-- Callers name them in their modules, from the module declaring them, from
-- another of the crate's modules, and from another internal function's.
#guard has (file "src/rc2.rs")
  "vg_rc2_expand_key = sym super::rc2::internal_rc2::vg_rc2_expand_key,\n"
#guard has (file "src/rc2_cbc.rs")
  "vg_rc2_encrypt_block = sym super::rc2::internal_rc2::vg_rc2_encrypt_block,\n"
#guard has (fileIn (filesOf (Artifacts.Aes.AArch64.artifacts ++ Artifacts.AesXts.AArch64.artifacts))
    "src/internal/vg_aes_xts_encrypt.rs")
  "vg_aes_encrypt_blocks_neon = sym crate::aes::internal_aes::vg_aes_encrypt_blocks_neon,\n"
#guard has (file "src/internal/vg_rc2_encrypt_block.rs")
  "#[unsafe(naked)]\npub(crate) unsafe extern \"C\" fn vg_rc2_encrypt_block() {\n"
#guard !has (file "src/internal/vg_rc2_encrypt_block.rs") "#!"
#guard !has (file "src/rc2.rs") "fn vg_rc2_encrypt_block"

/-- The lines of `vg_rc2_encrypt_block`'s function, from its code. -/
def blockLines : List Line :=
  Rust.bodyLines (.of AArch64.target AArch64.emitter) (AArch64.printer.function Impl.Rc2.AArch64.encryptBlock)

-- The internal function's code is the block function's, and so is its text.
#guard has (file "src/internal/vg_rc2_encrypt_block.rs")
  (Rust.asmOf (.of AArch64.target AArch64.emitter) blockLines (fun _ => "") "crate")
#guard has (file "assembly/internal/vg_rc2_encrypt_block.s")
  (Rust.moduleAssembly.functionAssembly (.of AArch64.target AArch64.emitter) "vg_rc2_encrypt_block" blockLines)

-- An internal function's name is a Rust function's.
#guard Rust.internalName "vg_rc2_encrypt_block" && Rust.internalName "vg_x25519_2"
#guard ["", "vg_", "rc2_encrypt", "vg_Rc2", "vg_a-b", "vg_a()", "vg_a b", "vg_é"].all
  (!Rust.internalName ·)

end VG.Test.Internal
