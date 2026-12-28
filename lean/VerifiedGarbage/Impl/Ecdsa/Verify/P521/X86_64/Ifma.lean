module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdh.P521.X86_64.Ifma
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Impl.Fe48.X86_64.P521JointAvx2
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Ifma
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Jacobian

/-!
# ECDSA verification over P-521 on x86-64 with AVX512_IFMA or AVX2

With AVX512_IFMA, `[v]Q` by ECDH's six-base comb and `[u]G` by `vg_p521_mul_base_pub_ifma`, summed by the complete
addition (`points521Comb`). With AVX2, the public joint method (`Cfg.jointVerifyWith`) with the table of `Q`'s odd multiples and the loop over the
digits of both scalars in vectors (`jwindow`), and where that does not apply the baseline's points, a call of
`vg_p521_joint` (`pointsP521`).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- `p521vx` but for `invIfma`: `s⁻¹ mod n` by `vg_inv9_ifma`. -/
def p521vxi : Cfg := { p521vx with invIfma := true }

/-- `p521vxi` with the tables of constants of its points' functions, `vg_p521_mul_base_ifma`'s (`VG_P521_HCOMB6`)
and ECDH's comb (`VG_P521_ECDH_IFMA`), rather than the joint method's. -/
def p521vxc : Cfg :=
  { p521vxi with
    gtab := none
    xtabs := [("VG_P521_HCOMB6", p521s.combWords p521h.d),
      (Impl.Fe48.X86_64.P521C6.constsName, Impl.Fe48.X86_64.P521C6.constsWords)] }

section CombPoints

open VG.Impl.Ecdh.X86_64 (PX PY)
open VG.Impl.Weierstrass (Pt RcbSlots FOp rcb3)
open VG.Impl.Mont.X86_64 (sc)

/-- The point at `p` kept where the mask `rcx` is all ones (its scalar is not zero, `Cfg.nonzero`), else set to
`O = (0 : 1 : 0)`. -/
def keepSel521 (p : Pt) : List Instr :=
  let c := p521vxc
  sel c.n p.x (c.sl ZERO) p.x ++ sel c.n p.y (c.sl ONEP) p.y ++ sel c.n p.z (c.sl ZERO) p.z

/-- Where `r` is kept while the comb and `vg_p521_mul_base_pub_ifma` run, which write neither: `TY`. -/
def rAt521 : Nat := p521vxc.sl TY
/-- `v`'s mask (`Cfg.nonzero`), past `FLAG`'s word. -/
def vMaskAt521 : Nat := p521vxc.sl FLAG + 8

/-- The slots of `[u]G` (`R`), of `[v]Q` while `vg_p521_mul_base_pub_ifma` runs (`DY`, `DZ`, `TX`, which it does not
write), of their sum (`D`, `U`, `V`), and the addition's. -/
def comb521R : Pt := ⟨p521vxc.sl RX, p521vxc.sl RY, p521vxc.sl RZ⟩
def comb521T : Pt := ⟨p521vxc.sl DY, p521vxc.sl DZ, p521vxc.sl TX⟩
def comb521D : Pt := ⟨p521vxc.sl D, p521vxc.sl U, p521vxc.sl V⟩
def comb521S : RcbSlots :=
  ⟨p521vxc.sl AP, p521vxc.sl PT, p521vxc.sl T0, p521vxc.sl T1, p521vxc.sl T2, p521vxc.sl T3, p521vxc.sl T4,
    p521vxc.sl T5⟩

/-- Before the comb: `u` into `D`, `r` (at `K`) into `rAt521`, `v` into `K`, `v`'s low bit (the comb's
`bitsAt 9 0`) and `v`'s mask (`vMaskAt521`). -/
def comb521Pre : List Instr :=
  let c := p521vxc
  copy c.n (c.sl D) (c.sl U) ++ copy c.n rAt521 (c.sl K) ++ copy c.n (c.sl K) (c.sl V) ++
    [.mov .rax (.mem (sc (c.sl K))), .alu .and .rax (.imm 1), .store8 (sc (bitsAt c.n 0)) .rax] ++
    c.nonzero (c.sl V) ++ [.store (sc vMaskAt521) .rdx]

/-- Between the comb and `vg_p521_mul_base_pub_ifma`: `[v]Q` to `comb521T`, `u` back to `K`, and `rcx` set to the
working space's address, a public value: the base-point multiplication's first column reads it (`sbb rcx, rcx`). -/
def comb521Mid : List Instr :=
  let c := p521vxc
  copy c.n comb521T.x (c.sl RX) ++ copy c.n comb521T.y (c.sl RY) ++ copy c.n comb521T.z (c.sl RZ) ++
    copy c.n (c.sl K) (c.sl D) ++ [.mov .rcx (.reg .rdi)]

/-- After it: `O` for a zero scalar in place of what the comb leaves for it, and `b` (Montgomery) into `PT`,
where the addition (`rcb3`) reads it. -/
def comb521Zero : List Instr :=
  let c := p521vxc
  c.nonzero (c.sl D) ++ [.mov .rcx (.reg .rdx)] ++ keepSel521 comb521R ++ [.mov .rcx (.mem (sc vMaskAt521))] ++
    keepSel521 comb521T ++ setConst c.n (c.sl PT) (c.mont c.C.b)

/-- The sum, projective, in Jacobian coordinates into `R`: `(X Z, Y Z², Z)`. -/
def comb521Jac : List FOp :=
  let c := p521vxc
  [.mul (c.sl RX) comb521D.x comb521D.z, .mul (c.sl T0) comb521D.z comb521D.z, .mul (c.sl RY) comb521D.y (c.sl T0)]

/-- `R = [u]G + [v]Q` (Jacobian), `r` back at `K`: `[v]Q` by ECDH's comb, `[u]G` by
`vg_p521_mul_base_pub_ifma` (its comb for public scalars), both projective, then the complete addition (`rcb3`). -/
def points521Comb (ci : Cfg := Impl.Ecdh.X86_64.p521xi) : Prog isa :=
  let c := p521vxc
  .seq (.block comb521Pre) <| .seq (Impl.Ecdh.X86_64.callComb521 ci) <| .seq (.block comb521Mid) <|
  .seq callMulBasePubP521Ifma <| .seq (.block comb521Zero) <|
  .seq (fprogB c.MP' (rcb3 comb521S comb521R comb521T comb521D)) <| .seq (fprogB c.MP' comb521Jac) <|
  .block (copy c.n (c.sl RZ) comb521D.z ++ copy c.n (c.sl K) rAt521)

end CombPoints

/-- The verifier with AVX512_IFMA: `s⁻¹ mod n` by `vg_inv9_ifma` (`p521vxi`), its points by ECDH's comb and
`vg_p521_mul_base_pub_ifma` (`points521Comb`). -/
def jointVerifyP521Ifma : Prog isa := Cfg.jointVerifyWith p521vxc.divs (points521Comb Impl.Ecdh.X86_64.p521xi.divs)

/-- `jointVerifyP521Ifma`, its repeated code shared. -/
def jointVerifyP521IfmaS : Prog isa := jointVerifyP521Ifma.shareP521

/-- `[u]G + [v]Q` for CPUs with AVX2 and BMI2 but not ADX, by the joint method's loop in vectors (`jwindow`): its
scalar products those of the baseline's
verifier (`p521v`, `publicJoint`), the parts that run them under names of their own (`partNoAdx`). -/
def points521Avx2NoAdx (ci : Cfg := p521v) : Prog isa :=
  Impl.Fe48.X86_64.P521.Avx2.jwindow publicJoint p521v.MP' ci.pPow (p521v.sl U) (p521v.sl V) (p521v.sl TT) (p521v.sl SM) pointsP521
    (Impl.Fe48.X86_64.P521.Avx2.partNoAdx "add_or_set" (Impl.Fe48.X86_64.P521.Avx2.addOrSet Impl.Fe48.X86_64.P521.Avx2.partNoAdx))
    Impl.Fe48.X86_64.P521.Avx2.partNoAdx

/-- The verifier in vectors without ADX: the baseline's (`p521v`) with `points521Avx2NoAdx` for its points. -/
def jointVerifyP521Avx2NoAdx : Prog isa := Cfg.jointVerifyWith p521v.divs (points521Avx2NoAdx p521v.divs)

/-- `jointVerifyP521Avx2NoAdx`, its repeated code shared. -/
def jointVerifyP521Avx2NoAdxS : Prog isa := jointVerifyP521Avx2NoAdx.shareP521 hotP521

end VG.Impl.Ecdsa.Verify.X86_64
