module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.P521.CombTable75
public import VerifiedGarbage.Impl.P521.HTreeTable
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Comb
public import VerifiedGarbage.Impl.Mont.AArch64.P521

/-! # ECDSA over P-521 on AArch64: nine-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Fe58.AArch64.Area (at_ near)

/-- `v` in nine 58-bit limbs. -/
def limbs58 (v : Nat) : List (BitVec 64) := (List.range 9).map fun i => BitVec.ofNat 64 ((v >>> (58 * i)) % 2 ^ 58)

/-- Half of `v` modulo `p`. -/
def p521Half (v : Nat) : Nat := v * ((Spec.P521.curve.p + 1) / 2) % Spec.P521.curve.p

/-- The comb's table, half of each coordinate in nine 58-bit limbs, as the comb reads them (`Fe58.AArch64.Comb.pick`). -/
def p521LimbWords : List (BitVec 64) :=
  Impl.P521.htree.flatMap fun t => t.flatMap fun (x, y) => limbs58 (p521Half x) ++ limbs58 (p521Half y)

/-- P-521 as the code has it. -/
def p521 : Cfg := ⟨9, Spec.P521.curve, Impl.P521.htree, Impl.P521.p521Comb75Start, "VG_P521_COMB", true,
  some Impl.Weierstrass.Inverse.p521, none, some p521LimbWords, .whole⟩

/-- P-521 for public keys and signing, which take 5,952 bytes of working space. -/
def p521Compact : Cfg := { p521 with room := .compact }

/-- P-521 for compressing and decompressing public keys, which take 4 KiB. -/
def p521Points : Cfg := { p521 with room := .points }

/-- `[k]G` for `k` from 1 to `n - 1`, in 58-bit limbs in the working space from byte 3328
(`Impl/Fe58/AArch64/P521Comb.lean`). -/
def Cfg.comb58 (c : Cfg) : Prog isa :=
  .seq (.block (copy 9 (at_ 18 3328) (c.sl K))) <|
  .seq (near Fe58.AArch64.Comb.mult 320 3328) <|
  .block (Mont.AArch64.P521.add (c.sl RX) (at_ 22 3328) (at_ 23 3328) ++
    (Mont.AArch64.P521.add (c.sl RY) (at_ 24 3328) (at_ 25 3328) ++ Mont.AArch64.P521.add (c.sl RZ) (at_ 19 3328) (at_ 20 3328)))

/-- The body of `vg_p521_comb`, which signatures and public keys call. -/
def combP521 : Prog isa := p521Compact.comb58

/-- `[k]G`, by a call of `vg_p521_comb`: `x30` kept in lane 0 of `v27`, which the comb does not write. -/
def gMulP521 : Prog isa := combCall "vg_p521_comb" (.vec .v27) combP521

/-- `vg_ecdsa_p521_sign`. -/
def signP521 : Prog isa := p521Compact.signWith gMulP521

end VG.Impl.Ecdsa.AArch64
