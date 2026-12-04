module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Window

/-! # ECDH over P-384 on x86-64 with AVX512_IFMA -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- `2^-384` modulo `p`. -/
def p384Ri : Nat := 183479889321925461653251752109332205360611897149516305954304919627392402791260477631193651879713439593005062

/-- `[d]P` for P-384, with the loop in vectors. -/
def mulQP384Ifma : Prog isa :=
  .seq (.block (Cfg.maskK p384x)) <| .seq (Cfg.jwinPrepO p384x (2 * p384x.C.n)) <|
  .seq (Impl.Fe48.X86_64.P384.vwindow (Cfg.jwinCfgO p384x) (Cfg.invJAProg p384x) (2 * (p384x.R * p384x.R) % p384x.C.p) p384Ri)
    (.block (Cfg.fixSign p384x))

/-- `vg_ecdh_p384_ifma`. -/
def exchangeP384Ifma : Prog isa := Cfg.exchangeWith p384x mulQP384Ifma

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p384_ifma` as emitted: its code, then its cleanup. -/
def exchangeP384Ifma : Prog isa := scrubAll .evex 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP384Ifma

end VG.Impl.Ecdh.X86_64.Fn
