module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.P521.X86_64.Shared

/-! # ECDH over P-521 on x86-64: nine-word field elements and scalars, by 4-bit
windows with a Jacobian accumulator (`Cfg.exchangeJ4`), every point of P-521
having order `n`, the end of its two complete additions a call of one function -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64

/-- The window method of `vg_ecdh_p521`: `Cfg.mulQJ4`, but the end of its
complete additions, of the table and of the last iteration, a call of one
function, `vg_p521_rcb3_tail`, and its doublings calls of one function,
`vg_p521_ecdh_double` (`WinCfg.quadG`). -/
def mulQJ4P521 : Prog isa :=
  let c := Impl.Ecdsa.X86_64.p521.divs
  let K := c.winCfg PX PY BP
  .seq (.block (Cfg.maskK c)) <| .seq (c.winPrep (c.sl Impl.Ecdsa.X86_64.K)) <|
    WinCfg.windowJ K (Cfg.invWinProg c) (WinCfg.rcb3Call K "vg_p521_rcb3_tail" K.E K.P K.D)
      (WinCfg.rcb3Call K "vg_p521_rcb3_tail" K.R K.E K.D) (.call "vg_p521_ecdh_double")

/-- `vg_ecdh_p521`, before its repeated code is shared. -/
def exchangeP521 : Prog isa := Cfg.exchangeWith Impl.Ecdsa.X86_64.p521.divs mulQJ4P521

/-- `exchangeP521`, its repeated code shared. -/
def exchangeP521S : Prog isa := exchangeP521.shareP521

/-- `vg_ecdh_p521` with its calls of `vg_p521_rcb3_tail` written out
(`Cfg.mulQJ4`), and the products of `vg_p521_check_point` too (`flat`),
as its proofs run it. -/
def exchangeP521F : Prog isa :=
  Cfg.exchangeWith Impl.Ecdsa.X86_64.p521 (Cfg.mulQJ4 Impl.Ecdsa.X86_64.p521) true

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p521` as emitted: its code, then its cleanup. -/
def exchangeP521.body : Prog isa := scrubAll .sse 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP521S

/-- `exchangeP521.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def exchangeP521 : Prog isa := Impl.Frame.X86_64.goFramed exchangeP521.body

end VG.Impl.Ecdh.X86_64.Fn
