module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Weierstrass.Layout.Mul
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # secp256k1 on AArch64, using complete general addition

`[k]P` (`vg_secp256k1_mul`) by signed 4-bit windows (`WinCfg.windowC`) whose
additions and doublings are all calls of verification's complete addition
(Algorithm 7, `GeneralSum.sum`, `vg_secp256k1_verify_add`), which reads `3 b R`
at `EXPP`'s slot. -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- Four-word arithmetic without a precomputed comb table. -/
def secp256k1 : Cfg := ⟨4, Spec.Secp256k1.curve, [], (0, 0), "", true,
  some Impl.Weierstrass.Inverse.secp256k1, none⟩

namespace Secp256k1

/-- The window's slots: `P` at `ACC`, `PT` and `ONEP`; `R`, `E` (`T`'s) and `D`
where the complete addition has them; the negation's scratch the scalar's
offset copy (`winK`), free once its bits are in their table. -/
def winK : WinCfg := { secp256k1.winCfg ACC PT with neg := secp256k1.winK }

/-- Where `vg_secp256k1_mul` keeps `x19` and `x30`, which the window's counter and
its calls change. -/
def mulSaveW : Nat := secp256k1.sl EXPN

/-- `vg_secp256k1_mul`: `Q` (in `R`'s first two slots) copied to `ACC` and `PT`,
`k + 8 Σ 16^j` and its bits (`winPrep`), then `R = [k]Q` by the windows. -/
def mulFnW : Prog isa :=
  .seq (.block ([.stp .x19 .x30 .x0 mulSaveW] ++
    copy 4 (secp256k1.sl ACC) (secp256k1.sl RX) ++ copy 4 (secp256k1.sl PT) (secp256k1.sl RY))) <|
  .seq (secp256k1.winPrep (secp256k1.sl K)) <|
  .seq (WinCfg.windowC winK (VG.Impl.Ecdsa.Verify.AArch64.GeneralSum.sum secp256k1))
    (.block [.ldp .x19 .x30 .x0 mulSaveW])

/-- `R = [k]P` for the `k` in `K`'s slot and the point at `px`, `py`, by a call
of `vg_secp256k1_mul`: `P` copied to `R`'s first two slots and `3 b R mod p` to
`EXPP`'s slot, where the function reads them. -/
def mulAtW (px py : Nat) : Prog isa :=
  .seq (.block (copy 4 (secp256k1.sl RX) (secp256k1.sl px) ++ copy 4 (secp256k1.sl RY) (secp256k1.sl py) ++
    setConst 4 (secp256k1.sl EXPP) (secp256k1.mont (3 * secp256k1.C.b))))
    (Cfg.invCall "vg_secp256k1_mul" mulFnW)

/-- `R = [k]G`, for the `k` in `K`'s slot, by a call of `vg_secp256k1_mul`. -/
def gMul : Prog isa := mulAtW GX GY

end Secp256k1

/-- `vg_ecdsa_secp256k1_sign`. -/
def signSecp256k1 : Prog isa := secp256k1.signWith Secp256k1.gMul

end VG.Impl.Ecdsa.AArch64
