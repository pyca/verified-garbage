module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Sign
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyComb

/-!
# ECDSA on RISC-V for numbers of `C.len` bytes

`Impl/Ecdsa/RISCV64/Sign.lean`'s signatures and
`Impl/Ecdsa/RISCV64/VerifyComb.lean`'s verification, but with every number
(`k`, `d`, the digest, `r`, `s` and the public key's coordinates) of the
curve's `C.len` bytes, read and written by `loadLen` and `storeLen`
(`Impl/Ecdh/RISCV64.lean`) rather than in whole words: for a curve whose
numbers are not a whole number of words, as brainpoolP224r1's 28 bytes in
four words. The hash's integer `e` is the digest's `C.len` bytes, as `n`
has `8 C.len` bits.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Len

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdh.RISCV64 VG.Impl.Ecdsa.RISCV64.Sign VG.Impl.Ecdsa.RISCV64.Verify

namespace Cfg

variable (c : Cfg) (FN : Field)

/-- Signing's setup (`Sign.Cfg.setup`), with numbers of `C.len` bytes. -/
def signSetup : Prog isa :=
  .seq (.block (Ecdh.RISCV64.Cfg.saveCode .a4 ++ loadLen c.C.len (c.sl K) .a3 0 ++
    loadLen c.C.len (c.sl DD) .a1 0 ++
    loadLen c.C.len (c.sl EE) .a2 0 ++ [.li .t0 0, .addi .t0 .t0 (-1)] ++ sdAt .t0 wb (c.sl FLAG)))
  (.seq (Ecdh.RISCV64.Cfg.constsP c) (.block ((Sign.Cfg.nConsts c).flatMap (fun (i, x) => setConst c.n (c.sl i) x) ++
    Ecdh.RISCV64.Cfg.rangeOf c DD ++ copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY))))

/-- Signing's end (`Sign.Cfg.finish`), with numbers of `C.len` bytes. -/
def signFinish : List Instr :=
  Sign.Cfg.nonzeroFlag c RR ++ Sign.Cfg.nonzeroFlag c SS ++ ldAt .a7 wb (c.sl FLAG) ++
    storeLen c.C.len (c.sl RR) .s2 0 ++ storeLen c.C.len (c.sl SS) .s2 c.C.len ++ Ecdh.RISCV64.Cfg.retCode c

/-- `vg_ecdsa_<curve>_sign(out = a0, d = a1, digest = a2, k = a3, scratch = a4)`,
with `R = [k]G` by a call of `gName` (its code `gCode`). -/
def sign (gName : String) (gCode : Prog isa) : Prog isa :=
  .seq (signSetup c) <|
  .seq (Ecdh.RISCV64.Cfg.tail c gName gCode) <|
  .seq (.seq (addCall FN (c.sl RR) (c.sl XO) (c.sl ZERO)) (Sign.Cfg.scalars c FN))
    (.block (signFinish c))

/-- Verification's setup (`Verify.Cfg.setup`), with numbers of `C.len` bytes. -/
def verifySetup : Prog isa :=
  .seq (.block (Ecdh.RISCV64.Cfg.saveCode .a3 ++ loadLen c.C.len (c.sl CX) .a0 1 ++
    loadLen c.C.len (c.sl CY) .a0 (1 + c.C.len) ++ leadMask .a0 ++ sdAt .a7 wb (c.sl FLAG)))
  (.seq (Ecdh.RISCV64.Cfg.constsP c) (.block (loadLen c.C.len (c.sl VR) .a2 0 ++
    loadLen c.C.len (c.sl VS) .a2 c.C.len ++
    loadLen c.C.len (c.sl VE) .a1 0 ++ Ecdh.RISCV64.Cfg.rangeOf c VR ++ Ecdh.RISCV64.Cfg.rangeOf c VS)))

/-- `vg_ecdsa_<curve>_verify(public = a0, digest = a1, sig = a2, scratch = a3)`:
`VerifyComb.Cfg.verify` with `verifySetup`. -/
def verify (checkName : String) (checkCode : Prog isa) (mulName : String) (mulCode : Prog isa)
    (gName : String) (gCode : Prog isa) : Prog isa :=
  .seq (verifySetup c) <|
  .seq (Ecdh.RISCV64.Cfg.wsCall checkName checkCode) <|
  .seq (.block ((Sign.Cfg.nConsts c).flatMap (fun (i, x) => setConst c.n (c.sl i) x))) <|
  .seq (Verify.Cfg.uv c FN) <|
  .seq (VerifyComb.Cfg.joint c mulName mulCode gName gCode) <|
  .seq (Ecdh.RISCV64.Cfg.invP c) <|
  .seq (Ecdh.RISCV64.Cfg.affineCoord c XM XO RX) <|
  .seq (Verify.Cfg.compare c FN) (.block (Verify.Cfg.finish c))

end Cfg

end VG.Impl.Ecdsa.RISCV64.Len
