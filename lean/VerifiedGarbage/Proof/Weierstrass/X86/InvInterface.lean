module

public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86.InvFinishPrep
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Framework.IsPrime
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.X86.MontShared
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Proof.Mont.X86.Loop
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.Weierstrass.X86.Pow

/-! ## `InvSpec` -/

@[expose] public section

section

/-! # The interface of the 256-bit divstep inversion -/
namespace VG.Proof.Weierstrass.X86.Inv
open VG VG.X86 VG.Impl.Weierstrass.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass

def invClob : List Reg := [.eax, .ebx, .ecx, .edx, .ebp, .esi]

/-- What the inversion writes: the copy of the modulus its shared function
reads (`InvCfg.sm`), its table and the arguments past it, `[out]`, the
temporary area, the functions' own working space and memory past the
working space (the final multiplication's call). -/
def invW (P : InvCfg) : List (Nat × Nat) :=
  [(P.sm, 32), (P.tbl, 420), (P.out, 32), (P.M.tmp, 32), (Mont.own 4, 256), Mont.outW]

structure InvOk (P : InvCfg) (p : Nat) : Prop where
  C : P.C = 2 ^ 40 * (2 ^ 256) ^ 3 % p
  Cpos : 0 < P.C
  Cn : P.Cn = p - P.C
  fn : Mont.FnOk P.F
  k : P.F.k = 4
  fm : P.F.m = p

/-- The inversion modulo `p` (`InvCfg.inv`, its call of the function `name`,
which calls the shared one, among it) is correct: from a state with 24 bytes of stack below `esp`
apart from the writable regions, as its call and its final multiplication's
need. -/
def InvSound (p : Nat) [NeZero p] : Prop :=
  ∀ {P : InvCfg} {name : String} {base : Addr} {size : Nat}, InvLayS P size → 2 < p → UnitMod p (2 ^ 256) →
    ∀ {s : State} {e : Nat}, Scr s base size (Mont.mulDepth P.F) →
      (∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + e)) r) →
      24 + e ≤ (s.gpr .esp).toNat → NoSp (P.inv name) →
      ModOkW P.M size p s.mem base → val32 s.mem base P.base 8 < p →
      InvOk P p → WP isa (P.inv name) s fun z =>
        Keeps powClob s z ∧ Unch base (invW P) s.mem z.mem ∧ val32 z.mem base P.out 8 < p ∧
        toM p (2 ^ 256) (val32 z.mem base P.out 8) = toM p (2 ^ 256) (val32 s.mem base P.base 8) ^ (p - 2)

def InvSounds : Prop := ∀ {p : Nat} [NeZero p], IsPrime p → InvSound p

structure HasLawInv (C : Spec.Weierstrass.Curve) : Type where
  law : Law C
  inv : InvSounds

theorem InvOk.ofMod {M : VG.Impl.Mont.Mod} {F : Impl.Weierstrass.Mont.Modulus} {out base tbl sm p : Nat}
    (hC : 0 < (InvCfg.ofMod M F out base tbl sm p).C) (hF : Mont.FnOk F) (hk : F.k = 4) (hm : F.m = p) :
    InvOk (InvCfg.ofMod M F out base tbl sm p) p :=
  ⟨rfl, hC, rfl, hF, hk, hm⟩

end VG.Proof.Weierstrass.X86.Inv

end


/-! ## `InvInterface` -/

section

/-! Proof interface for prime-order curves, including inversion soundness. -/
namespace VG.Proof.Weierstrass.X86.Inv

structure HasLawInvOrd (C : Spec.Weierstrass.Curve) extends HasLawInv C where
  prime : PrimeOrder C

end VG.Proof.Weierstrass.X86.Inv

end
