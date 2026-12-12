module

public import VerifiedGarbage.Impl.Ecdsa.P256.X86_64
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Sig
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ECDSA over P-256 on x86-64: the comb's tables in statics

The full combs' table (`VG_P256_COMB`) and the top comb's (`VG_P256_COMB_TOP`), which the
contracts say are held where the calling convention says (`TblsHeld`); their lengths, from the
tables' shape alone; and a memory holding them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64
open VG.Impl.Ecdsa.X86_64 (p256 p256HComb p256HTop)

/-- The words of the full combs' table (`VG_P256_COMB`) and of the top comb's
(`VG_P256_COMB_TOP`). -/
abbrev p256W : List (BitVec 64) := p256.combWords p256HComb
abbrev p256TW : List (BitVec 64) := Impl.Weierstrass.tcombWords 4 p256.R Spec.P256.curve.p [p256HTop.2]

theorem p256_combConsts : p256.combConsts = [("VG_P256_COMB", p256W), ("VG_P256_COMB_TOP", p256TW)] := rfl

theorem p256HComb_len : p256HComb.tbl.length = 18 := by decide

/-- `p256W` has `18 · 64 · 8` words. -/
theorem p256W_length : p256W.length = 9216 :=
  (Proof.Weierstrass.tcombWords_length (n := 4) (R := 2 ^ 256) (p := Spec.P256.curve.p)
    (H := 64) (tbl := p256HComb.tbl) p256HComb_len (by decide)).trans rfl

/-- `p256TW` has `2 · 8` words. -/
theorem p256TW_length : p256TW.length = 16 :=
  (Proof.Weierstrass.tcombWords_length (n := 4) (R := 2 ^ 256) (p := Spec.P256.curve.p)
    (H := 2) (J := 1) (tbl := [p256HTop.2]) rfl (by decide)).trans rfl

theorem constRegions_single (f : String → BitVec 64) (n : String) (w : List (BitVec 64)) :
    Abi.constRegions f [(n, w)] = [⟨f n, 8 * w.length⟩] := rfl

/-- The memory of the contracts' witnesses: the full combs' table at `0x100000`, the top
comb's at `0x200000` (irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem2 0x100000 p256W 0x200000 p256TW

theorem satMem_held : ∀ i < p256W.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p256W.getD i 0 := by
  unfold satMem
  exact constMem2_held₁ _ _ _ _ (by rw [p256W_length]; decide) (by rw [p256TW_length]; decide)

theorem satMem_heldT : ∀ i < p256TW.length,
    satMem.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = p256TW.getD i 0 := by
  unfold satMem
  exact constMem2_held₂ _ _ _ _ (by rw [p256TW_length]; decide)

end VG.Proof.Ecdsa.X86_64
