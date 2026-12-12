module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Mont.WordsCanonical
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX512_IFMA: the comb's vectors

The accumulators' layout (`geo`) and blocks (`wok`, `sok`, `stok`) of `[k]G`
in vectors, and the facts their code needs (`CR`), which the signed comb
(`P521HComb.lean`) is proved with.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.Comb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (Rd EntOk Sep RhoL RhoM pX eR En sX SumOk WideOk)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-- The layout of the working space (`Wide.lean`), and the checks of the code in it. -/
def geo : Wide.Geo := ⟨3328, 1952, 3328, 2560⟩
theorem mok : MaddOk par0 p 11 [(4736, 544)] 136 SLOTS (carI ++ sqrI) (car2I ++ mulI) where
  fld := pts.fld0
  len := rfl
  al := rfl
  run := by decide +kernel
  a4 k := by cases k <;> decide +kernel
  le k := by cases k <;> decide +kernel

theorem wok : WideOk par0 p 11 [(4736, 544)] geo 136 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) where
  ok := by constructor <;> decide
  madd := mok
  ctx hl hs h10 hk := ctxG_ok hs h10 (by have : geo.k = 2560 := rfl; omega) hk
  m1 := by kernel_rfl
  m2 := by kernel_rfl
  m3 := by kernel_rfl
  m4 := by kernel_rfl
  mz := by kernel_rfl
  q := by decide
  l := by decide

theorem sok : SumOk par0 11 136 [(4736, 544)] geo where
  pz := by rfl
  nar := by kernel_rfl
  ld := by decide +kernel
  le := by decide +kernel
  a := by decide +kernel
  b := by decide +kernel
theorem stok : Wide.StartOk par0 11 136 [(4736, 544)] geo where
  n1 := by kernel_rfl
  n2 := by kernel_rfl
  c1 := by decide +kernel
  l1 := by decide +kernel
  c2 := by decide +kernel
  l2 := by decide +kernel
  mul := by decide +kernel


section
variable {base : Addr}

/-- What the blocks need. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KAt base 2560 s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 2560

theorem CR.next {rs : List Reg} {s t : State} (h : CR base s) (k : KeepRegs rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 2800 ≤ w.1 ∨ w.1 + w.2 ≤ 2560) : CR base t :=
  ⟨h.scr.of_keepRegs k hr.1, h.kok.unch hU hW (by decide), (k.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctxG_ok h.scr h.r10 (cst := kwLit) (by decide) h.kok

theorem cr_iff {s : State} : CR base s ↔ Rd par0 geo base s := ⟨fun h => ⟨⟨h.scr, h.r10⟩, fun i hi => h.kok i hi⟩, fun h => ⟨h.scr, fun i hi => h.k i hi, h.r10⟩⟩

/-- What an entry writes. -/
def eW : List (Nat × Nat) := [(2880, 144), (7232, 576)]

/-- `1` in limbs. -/
def oneL (i : Nat) : Nat := if i = 0 then 1 else 0

theorem one_l : RhoL p 11 1 oneL := ⟨fun i _ => by unfold oneL; split <;> decide, by decide +kernel⟩

theorem one_of {m : Mem} (h : wordsVal m base 3104 11 = 1) : RhoM 11 3104 oneL base m := fun i hi => by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := 3104) hi, BitVec.toNat_ofNat]
  refine (congrArg (· / 2 ^ (64 * i) % 2 ^ 64) h).trans ?_
  exact (by decide +kernel : ∀ i < 11, 1 / 2 ^ (64 * i) % 2 ^ 64 = oneL i % 2 ^ 64) i hi

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (2560, 304), (2880, 144), (3024, 80), (3104, 88), (3328, 3904), (7232, 576)]

theorem mul1 (a : Fin p) : 2 * ((1 : Fin p) * 1 * 1 * 1 * (1 * 1 * 1 * 1) * a) = 2 * a := by simp only [Fin.one_mul]
theorem mul1' (a : Fin p) : 2 * ((1 : Fin p) * (1 * 1 * 1 * 1 * (1 * 1 * 1 * 1)) * a) = 2 * a := by simp only [Fin.one_mul]
end

end VG.Proof.Fe48.X86_64.P521.Comb
