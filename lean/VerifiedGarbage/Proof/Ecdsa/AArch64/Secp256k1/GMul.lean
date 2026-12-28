module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.GeneralWin
import VerifiedGarbage.Proof.Weierstrass.AArch64.Secp256k1Literals
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.AArch64
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Framework.Taint

/-! # secp256k1 multiplication by the base point, by a call of `vg_secp256k1_mul`

`vg_secp256k1_mul` is the shared window method by calls of the verification's
complete addition (`GeneralWin.mulFn`); `WinKit` states what its proofs need
of the curve and the function's code, here by `decide` and `lit_decide`. -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.Secp256k1

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.AArch64.Secp256k1 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

theorem mulFn_v : (GeneralWin.mulFn secp256k1).allInstrs (fun i => (!vclobbers i .v29) && keepsV i) = true := by
  lit_decide

theorem mulFn_nf : (GeneralWin.mulFn secp256k1).noFrames = true := by lit_decide

theorem kit : WinKit secp256k1 := ⟨rfl, by decide, mulFn_v, mulFn_nf⟩

/-- What a multiplication by a call of `vg_secp256k1_mul` writes. -/
abbrev gW : List (Nat × Nat) := gwAtW secp256k1

theorem gMul_ok (hc : BaseCfgOk secp256k1) (hC : Law secp256k1.C)
    {base : Addr} {g : Reg → BitVec 64} {s : State} (hs : Scr s base (size secp256k1))
    (F : Fixed secp256k1 base g s.mem) :
    WP isa gMul s fun s' => KeepRegs (powClob 4) s s' ∧ Unch base gW s.mem s'.mem ∧
      Fixed secp256k1 base g s'.mem ∧ ModOkA secp256k1.MP' (size secp256k1) secp256k1.C.p s'.mem base ∧
      (∀ x ∈ [secp256k1.sl RX, secp256k1.sl RY, secp256k1.sl RZ], wordsVal s'.mem base x 4 < secp256k1.C.p) ∧
      Rep secp256k1.C (tmv secp256k1.C 4 base s' (secp256k1.sl RX))
        (tmv secp256k1.C 4 base s' (secp256k1.sl RY))
        (tmv secp256k1.C 4 base s' (secp256k1.sl RZ)) (mul (sv secp256k1 base s K) (G secp256k1.C)) := by
  have hp3 := hc.p_ge
  have hmont : ∀ x, secp256k1.mont x < secp256k1.C.p := fun x => Nat.mod_lt _ (by omega_using [hp3])
  have eG : (Point.affine (tmv secp256k1.C secp256k1.n base s (secp256k1.sl GX)) (tmv secp256k1.C secp256k1.n base s (secp256k1.sl GY)) :
      Point secp256k1.C) = G secp256k1.C := by
    show Point.affine (toM _ _ (wordsVal s.mem base (secp256k1.sl GX) secp256k1.n))
      (toM _ _ (wordsVal s.mem base (secp256k1.sl GY) secp256k1.n)) = Point.affine _ _
    rw [F.gx, F.gy, toM_cmont hc, toM_cmont hc]
  have W := gwAt_ok hc kit hC (name := "vg_secp256k1_mul") (px := GX) (py := GY) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs F (lt_of_eq_of_lt F.gx (hmont _))
    (lt_of_eq_of_lt F.gy (hmont _)) (by rw [eG]; exact hc.onG)
  rw [eG] at W
  exact W

end VG.Proof.Ecdsa.AArch64.Secp256k1
