module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Ifma
public import VerifiedGarbage.Impl.Fe48.X86_64.P384EcdhWin
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Jacobian

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA or AVX2

With AVX512_IFMA, `[v]Q` by ECDH's six-base comb and `[u]G` by `vg_p384_mul_base_ifma`, summed by the complete
addition (`points384Comb`). With AVX2 but not ADX, the public joint method (`Cfg.jointVerifyWith`) with the table
of `Q`'s odd multiples and the loop over the digits of both scalars in vectors (`jwindowP`), and where that does not
apply the loop in scalar code of the baseline verification (`windowP384`).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P384.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

open VG.Impl.Fe48.X86_64 (Vec)

/-- `p384vx` but for `invIfma`: `s⁻¹ mod n` by `vg_inv6_ifma`. -/
def p384vxi : Cfg := { p384vx with invIfma := true }

/-- `p384vxi` with the tables of constants of its points' functions, ECDH's comb (`VG_P384_ECDH_IFMA`) and
`vg_p384_mul_base_ifma`'s (`VG_P384_HCOMB64`, `VG_P384_COMB_IFMA`), rather than the joint method's. -/
def p384vxc : Cfg :=
  { p384vxi with
    gtab := none
    xtabs := [("VG_P384_HCOMB64", Impl.Fe48.X86_64.P384.Comb8.words),
      (Impl.Fe48.X86_64.P384EcdhWin.constsName, Impl.Fe48.X86_64.P384EcdhWin.constsWords),
      ("VG_P384_COMB_IFMA", Impl.Fe48.X86_64.P384Half.cwords)] }

section CombPoints

open VG.Impl.Ecdh.X86_64 (PX PY)
open VG.Impl.Weierstrass (Pt RcbSlots FOp rcb3)
open VG.Impl.Mont.X86_64 (sc)

/-- The point at `p` kept where the mask `rcx` is all ones (its scalar is not zero, `Cfg.nonzero`), else set to
`O = (0 : 1 : 0)`. -/
def keepSel (c : Cfg) (p : Pt) : List Instr :=
  sel c.n p.x (c.sl ZERO) p.x ++ sel c.n p.y (c.sl ONEP) p.y ++ sel c.n p.z (c.sl ZERO) p.z

/-- Where `r` is kept while the comb runs: the two words past `u`'s copy in `D`, and four past `FLAG`. -/
def rLo : Nat := p384vxc.sl D + 48
def rHi : Nat := p384vxc.sl FLAG + 8
/-- `v`'s mask (`Cfg.nonzero`), past `r`'s high words. -/
def vMaskAt : Nat := p384vxc.sl FLAG + 40

/-- The slots of `[u]G` (`R`), `[v]Q` (`T`, past what `vg_p384_mul_base_ifma` writes) and their sum (`D`), and the
addition's. -/
def combR : Pt := ⟨p384vxc.sl RX, p384vxc.sl RY, p384vxc.sl RZ⟩
def combT : Pt := ⟨p384vxc.sl 140, p384vxc.sl 141, p384vxc.sl 142⟩
def combD : Pt := ⟨p384vxc.sl DX, p384vxc.sl DY, p384vxc.sl DZ⟩
def combS : RcbSlots :=
  ⟨p384vxc.sl AP, p384vxc.sl PT, p384vxc.sl T0, p384vxc.sl T1, p384vxc.sl T2, p384vxc.sl T3, p384vxc.sl T4,
    p384vxc.sl T5⟩

/-- Before the comb: `u` into `D`, `r` (at `K`) into `rLo`/`rHi`, `v` into `K`, `v`'s low bit (the comb's
`bitsAt 6 0`) and `v`'s mask (`vMaskAt`). -/
def combPre : List Instr :=
  let c := p384vxc
  copy c.n (c.sl D) (c.sl U) ++ copy 2 rLo (c.sl K) ++ copy 4 rHi (c.sl K + 16) ++ copy c.n (c.sl K) (c.sl V) ++
    [.mov .rax (.mem (sc (c.sl K))), .alu .and .rax (.imm 1), .store8 (sc (bitsAt c.n 0)) .rax] ++
    c.nonzero (c.sl V) ++ [.store (sc vMaskAt) .rdx]

/-- Between the comb and `vg_p384_mul_base_ifma`: `[v]Q` to `T`, `u` back to `K`. -/
def combMid : List Instr :=
  let c := p384vxc
  copy c.n combT.x (c.sl RX) ++ copy c.n combT.y (c.sl RY) ++ copy c.n combT.z (c.sl RZ) ++
    copy c.n (c.sl K) (c.sl D)

/-- After it: `O` for a zero scalar in place of what the comb leaves for it, and `b` (Montgomery) into `PT`,
where the addition (`rcb3`) reads it. -/
def combZero : List Instr :=
  let c := p384vxc
  c.nonzero (c.sl D) ++ [.mov .rcx (.reg .rdx)] ++ keepSel c combR ++ [.mov .rcx (.mem (sc vMaskAt))] ++
    keepSel c combT ++ setConst c.n (c.sl PT) (c.mont c.C.b)

/-- The sum, projective, in Jacobian coordinates into `R`: `(X Z, Y Z², Z)`. -/
def combJac : List FOp :=
  let c := p384vxc
  [.mul (c.sl RX) (c.sl DX) (c.sl DZ), .mul (c.sl T0) (c.sl DZ) (c.sl DZ), .mul (c.sl RY) (c.sl DY) (c.sl T0)]

/-- `R = [u]G + [v]Q` (Jacobian), `r` back at `K`: `[v]Q` by ECDH's comb `cb`, `[u]G` by
`vg_p384_mul_base_ifma`, both projective, then the complete addition (`rcb3`). -/
def points384CombG (cb : Prog isa) : Prog isa :=
  let c := p384vxc
  .seq (.block combPre) <| .seq cb <| .seq (.block combMid) <| .seq callMulBaseP384Ifma <|
  .seq (.block combZero) <| .seq (fprogB c.MP' (rcb3 combS combR combT combD)) <| .seq (fprogB c.MP' combJac) <|
  .block (copy c.n (c.sl RZ) (c.sl DZ) ++ copy 2 (c.sl K) rLo ++ copy 4 (c.sl K + 16) rHi)

/-- `points384CombG` with ECDH's comb (`callComb6`), which inverts with `ci`. -/
def points384Comb (ci : Cfg := Impl.Ecdh.X86_64.p384xi) : Prog isa := points384CombG (Impl.Ecdh.X86_64.callComb6 ci)

end CombPoints

/-- The verifier with AVX512_IFMA: `s⁻¹ mod n` by `vg_inv6_ifma` (`p384vxi`), its points by ECDH's comb and
`vg_p384_mul_base_ifma` (`points384Comb`). -/
def jointVerifyP384Ifma : Prog isa := Cfg.jointVerifyWith p384vxc.divs (points384Comb Impl.Ecdh.X86_64.p384xi.divs)

/-- `jointVerifyP384Ifma`, its repeated code shared. -/
def jointVerifyP384IfmaS : Prog isa := jointVerifyP384Ifma.shareP384

/-- The verifier for Zen 5: `jointVerifyP384Ifma` with the comb of 512-bit products (`callComb6Z`). -/
def jointVerifyP384Zmm : Prog isa :=
  Cfg.jointVerifyWith p384vxc.divs (points384CombG (Impl.Ecdh.X86_64.callComb6Z Impl.Ecdh.X86_64.p384xi.divs))

/-- `jointVerifyP384Zmm`, its repeated code shared. -/
def jointVerifyP384ZmmS : Prog isa := jointVerifyP384Zmm.shareP384

/-- `points384Vec .avx2` for CPUs with AVX2 but not ADX: its scalar products without BMI2 and ADX, those of ECDH's
(`p384xNoAdx`) and of the baseline's verifier (`p384v`, `publicJoint`). `Q` is kept in the slots `D` and `E`. -/
def points384Avx2NoAdx (ci : Cfg := Impl.Ecdh.X86_64.p384xNoAdx) : Prog isa :=
  Impl.Fe48.X86_64.P384.jwindowP (Impl.Ecdh.X86_64.Cfg.jwinCfgO Impl.Ecdh.X86_64.p384xNoAdx) publicJoint (p384v.sl D) (p384v.sl E)
    (Impl.Ecdh.X86_64.Cfg.invJAProg ci)
    (2 * (Impl.Ecdh.X86_64.p384xNoAdx.R * Impl.Ecdh.X86_64.p384xNoAdx.R) % Impl.Ecdh.X86_64.p384xNoAdx.C.p) Impl.Fe48.X86_64.P384.rInv
    (p384v.sl U) (p384v.sl V) windowP384 .avx2
    (Impl.Fe48.X86_64.P384.part .avx2 "add_or_set" (Impl.Fe48.X86_64.P384.addOrSet .avx2 (Impl.Fe48.X86_64.P384.part .avx2)))
    (Impl.Fe48.X86_64.P384.part .avx2) digitsP384

/-- The verifier in vectors without ADX: the baseline's (`p384v`) with `points384Avx2NoAdx` for its points. -/
def jointVerifyP384Avx2NoAdx : Prog isa := Cfg.jointVerifyWith p384v.divs (points384Avx2NoAdx Impl.Ecdh.X86_64.p384xNoAdx.divs)

/-- `jointVerifyP384Avx2NoAdx`, its repeated code shared. -/
def jointVerifyP384Avx2NoAdxS : Prog isa := jointVerifyP384Avx2NoAdx.shareP384 "vg_ecdsa_p384_verify_avx2"

end VG.Impl.Ecdsa.Verify.X86_64
