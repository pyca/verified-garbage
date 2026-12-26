module

public import VerifiedGarbage.Impl.Ecdh.RISCV64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.RISCV64
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb.BrainpoolP224r1
public import VerifiedGarbage.Impl.Weierstrass.Layout.CheckPoint
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64

/-! # brainpoolP224r1's check of a public point, ECDH and public keys on RISC-V -/

@[expose] public section

namespace VG.Impl.Ecdh.RISCV64

open VG.RISCV64 VG.Impl.Ecdsa.RISCV64

/-- `vg_brainpoolp224r1_check_point`. -/
def checkBrainpoolP224r1 : Prog isa := Cfg.checkFn brainpoolp224r1

/-- `vg_ecdh_brainpoolp224r1`. -/
def ecdhBrainpoolP224r1 : Prog isa :=
  Cfg.ecdhFn brainpoolp224r1 "vg_brainpoolp224r1_check_point" "vg_brainpoolp224r1_mul" checkBrainpoolP224r1 mulBrainpoolP224r1

/-- `vg_ec_brainpoolp224r1_public_key`, with `[d]G` by the comb, `vg_brainpoolp224r1_mul_g`. -/
def publicKeyBrainpoolP224r1 : Prog isa :=
  Cfg.publicKeyFn brainpoolp224r1 Ecdsa.RISCV64.Comb.mulGBrainpoolP224r1Name Ecdsa.RISCV64.Comb.mulGBrainpoolP224r1

end VG.Impl.Ecdh.RISCV64

/-! ## The functions as emitted

Each function, then its cleanup (`Impl.Scrub.RISCV64.scrubAll`): the
caller-saved registers cleared but the 32 bits of its result (it uses no
stack), so that it returns without secret residue. -/

namespace VG.Impl.Ecdh.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed)

open VG.RISCV64

/-- `vg_ecdh_brainpoolp224r1` as emitted. -/
def exchangeBrainpoolP224r1 : Prog isa := framed (Impl.Scrub.RISCV64.scrubAll 32 0 VG.Impl.Ecdh.RISCV64.ecdhBrainpoolP224r1)

/-- `vg_ec_brainpoolp224r1_public_key` as emitted. -/
def publicKeyBrainpoolP224r1 : Prog isa := framed (Impl.Scrub.RISCV64.scrubAll 32 0 VG.Impl.Ecdh.RISCV64.publicKeyBrainpoolP224r1)

end VG.Impl.Ecdh.RISCV64.Fn
