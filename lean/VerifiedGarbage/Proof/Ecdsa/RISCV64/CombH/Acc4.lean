module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Acc
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.Apart
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes

/-!
# Hamburg's comb on RISC-V with one accumulator over the rounds, for four-word coordinates

`Impl/Ecdsa/RISCV64/Comb.lean`'s `combFnA` on four-word coordinates (`c4 F`,
P-224 and P-256), from `Proof/Ecdsa/RISCV64/CombH/Main.lean`'s lemmas:

* the formulas on `J` (slots 49 to 51, at byte 1632) and on `T` (byte 704)
  in place: the mixed addition of `D` (`maddA_ok`), the doubling
  (`dblA_ok`), and at the end `R = J + T`;
* the entry of step `q`, of the comb `hCmbA nc q` (`selectA_ok`);
* a step (`stepA_ok`) keeps `HInvA`: `J` stands for `[aJ j]P` and `T` for
  `[aT j]P`, each exactly, since the accumulator before each incomplete
  addition is neither `O` nor `±` the entry (`hamb_acc_ne`, `hamb_top_ne`);
* the body (`bodyA_ok`) leaves `R` representing `[hHi B 7 2 nc 0]P`, as the
  comb of `body_ok` does.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.CombH

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg copy_ok)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass (Unch hIdx hTop combAt)
open VG.Proof.Ecdsa.RISCV64.Comb (entAddr RowOk selRegs montOf)
open VG.Impl.Ecdsa.RISCV64.Comb (maskReg treeRegs)

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-! ## The formulas -/

/-- The slots of the formulas: zero, `a`, `b`, `R`, `D`, `T`, the
temporaries and `J`. -/
abbrev accSl : List Nat :=
  [160, 256, 1344, 512, 544, 576, 608, 640, 672, 704, 736, 768, 800, 832, 864, 896, 928, 960, 1632, 1664, 1696]

theorem accLay : Lay p256.MP' (own 4) (· ∈ accSl) :=
  ⟨by decide, fun x y hx hy => apart_of (n := 8 * 4) (l := accSl) (by decide) x hx y hy, by decide, by decide⟩

/-- A field program on the slots `accSl`, from the values the state holds. -/
theorem fp4_ok {C : Curve} (F : Field) (hF : FieldOk F) (hk : F.S.k = 4) (hm : F.S.m = C.p)
    (hu : UnitMod C.p (2 ^ 256)) {s : State} {base : Addr} (hw : WsReg s base) (ops : List FOp) (V : List Nat)
    (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ accSl) (hV : ∀ x ∈ V, x ∈ accSl)
    (hlt : ∀ x ∈ V, wordsVal s.mem base x 4 < C.p) (hR : readsOk ops V = true) :
    WP isa (fprog F ops) s fun s' => KeepR 4 base (ops.map FOp.out) s s' ∧
      ∀ x ∈ validAfter ops V, wordsVal s'.mem base x 4 < C.p ∧
        tmv C 4 base s' x = runOps ops (fun y => tmv C 4 base s y) x := by
  obtain ⟨⟨cv, wh, m, k, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩ := F
  dsimp only at hk hm
  subst hk hm
  have hI : Inv 4 base C.p (· ∈ accSl) V (fun x => tmv C 4 base s x) s := ⟨hw, hV, hlt, fun _ _ => rfl⟩
  exact WP.mono (fprog_ok (M := p256.MP') (F := ⟨⟨cv, wh, C.p, 4, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩)
    hF rfl accLay (fun x hx => by have := (by decide : ∀ x ∈ accSl, x < 4095) x hx; exact this) hu ops hI hS hR)
    fun s' ⟨K, I⟩ => ⟨K, fun x hx => ⟨I.lt x hx, I.val x hx⟩⟩

end

end VG.Proof.Ecdsa.RISCV64.CombH
