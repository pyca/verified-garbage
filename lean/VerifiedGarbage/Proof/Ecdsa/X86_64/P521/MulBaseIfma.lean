module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Run
import VerifiedGarbage.Proof.P521.HComb64
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.Order
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# P-521 on x86-64 with AVX512_IFMA: `vg_p521_mul_base_ifma`

`[k]G` by the comb of eight lanes, which signing, public keys and verification call: from any state with the
constants, the table and the scalar (`mulBaseIfma_ok`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P521 (Cv)

theorem half_ok (hL : Law Spec.P521.curve) : VG.Proof.Weierstrass.Terms.Half Cv (ptN Cv Proof.P521.hcomb6P) :=
  have hT6 := Proof.P521.hcomb64Ok hL
  ⟨hL, hT6.onP, hT6.dbl, Proof.P521.mul_n_of hL, by decide, Proof.P521.n_cop, by decide +kernel⟩

/-- What `vg_p521_mul_base_ifma` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbW24 : List (Nat × Nat) := (2152, 72) :: VG.Proof.Fe48.X86_64.P521Comb8.fW8

/-- `vg_p521_mul_base_ifma` from any state with the constants, its table at `VG_P521_HCOMB64`, apart from the 24 KiB of
working space, and the scalar at `K`: `[k]G` at `R`, below `p`, writing only `mbW24`. -/
theorem mulBaseIfma_ok (hI : InvSounds) (hII : InvSoundsI) (hL : Law Spec.P521.curve)
    {base : Addr} {s : State} {g : Reg → BitVec 64} (hs : Scr s base 24576) (hF : Fixed p521xs base g s.mem)
    (hTM : TblMem s (s.syms "VG_P521_HCOMB64") (p521xs.combWords p521h.d))
    (hout : ∀ i < (p521xs.combWords p521h.d).length, ∀ b < 8,
      wide ≤ ofs base (s.syms "VG_P521_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hfar : VG.Proof.Fe48.X86_64.P521.HComb.Far24 base (s.syms "VG_P521_HCOMB64") 101376)
    {k : Nat} (hkv : wordsVal s.mem base 2296 9 = k) :
    WP isa mulBaseP521Ifma.inlineAll s fun s' => KeepRegs (powClob p521xs.n) s s' ∧ Unch base mbW24 s.mem s'.mem ∧
      ModOkW p521xs.MP' size p521xs.C.p s'.mem base ∧
      (∀ x ∈ [p521xs.sl RX, p521xs.sl RY, p521xs.sl RZ], wordsVal s'.mem base x p521xs.n < p521xs.C.p) ∧
      (0 < k → k < p521xs.C.n → Rep p521xs.C (tmv p521xs.C p521xs.n base s' (p521xs.sl RX))
        (tmv p521xs.C p521xs.n base s' (p521xs.sl RY)) (tmv p521xs.C p521xs.n base s' (p521xs.sl RZ))
        (mul k (G p521xs.C))) :=
  mulBaseWith_ok (cmb := (VG.Impl.Fe48.X86_64.P521Comb8.combCode p521xs.MP').inlineAll) (by decide) hI hII hL
    (hs.mono (by decide)) hF hTM hout hkv fun _ hs₁ hw hM hT hent hk =>
      VG.Proof.Fe48.X86_64.P521Comb8.comb8_ok ⟨rfl, rfl, rfl⟩ (by kernel_rfl) hs₁ (hs.regrow hs₁ hw) hfar hM hT
        (half_ok hL) (Proof.P521.hcomb64Ok hL).ord (p521xs_ok hI hII).am3 hent hk

end VG.Proof.Ecdsa.X86_64.P521
