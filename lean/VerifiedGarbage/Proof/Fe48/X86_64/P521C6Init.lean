module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhConst
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy

-- separate module: the constants' kernel checks, which build in parallel with the window's other phases

/-!
# P-521's six-base comb: the slots of constants

`setC` writes the biases and `24⁻¹` (`setC_ok`), and `setPS` the plane's constants (`setPS_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Spec.P521 (p)

section Consts
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass.X86_64 (constSteps_ok setConst_eq)
open VG.Proof.Fe48.X86_64.P384Ecdh (wi)

/-- A lane of a place whose words are `x`'s, from word `i0`, is the element of the limbs it reads. -/
theorem hdW_words {m : Nat} [NeZero m] {s : State} {base : Addr} (hdi : s.gpr .rdi = base) {o n x : Nat}
    (hw : ∀ j < n, VG.Proof.Mont.word s.mem base (o + 8 * j) = BitVec.ofNat 64 (x >>> (64 * j))) {q k i0 : Nat} (hq : 32 ≤ q)
    (hi0 : 32 * (q - 32) = o + 8 * i0) (hk : k < 4) (hn : i0 + 44 ≤ n) {hi lo : Int} {v : Fin m}
    (hb : ∀ j < 11, -(lo * UW j) ≤ wi x (i0 + 4 * j + k) ∧ wi x (i0 + 4 * j + k) ≤ hi * UW j)
    (hv : ofI m (numL (fun j => wi x (i0 + 4 * j + k)) 11) = v) :
    HdW UW 0 11 s ⟨q, k, hi, lo⟩ v := by
  have e : ∀ j < 11, pl 0 s (q + j) k = wi x (i0 + 4 * j + k) := fun j hj => by
    rw [pl_slot hdi (by omega), show 32 * (q + j - 32) + 8 * k = o + 8 * (i0 + 4 * j + k) by omega, hw _ (by omega)]
    rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 s (q + j) k ∧ pl 0 s (q + j) k ≤ _
    rw [e j hj]; exact hb j hj
  · show ofI m (numL (fun j => pl 0 s (q + j) k) 11) = v
    rw [numL_cg e]; exact hv

/-- The constants' lanes' bounds: `(hi, lo)`, with `24⁻¹` in lane 3. -/
def cBd (k : Nat) : Int × Int := [(16777216, -16777215), (134217728, -134217727), (1073741824, -1073741823), (11883862, 0)].getD k (0, 0)

/-- The constants' entry for lane `k`. -/
def cE (k : Nat) : EntS := ⟨147, k, (cBd k).1, (cBd k).2⟩

private theorem c0_lanes : ∀ k < 4, (∀ j < 11, -((cBd k).2 * UW j) ≤ wi (wordsNum constW 44) (0 + 4 * j + k) ∧
    wi (wordsNum constW 44) (0 + 4 * j + k) ≤ (cBd k).1 * UW j) ∧
    ofI p (numL (fun j => wi (wordsNum constW 44) (0 + 4 * j + k)) 11) =
      [0, 0, 0, Fin.ofNat p inv24].getD k 0 := by decide +kernel

/-- `setC`: the biases in lanes 0 to 2 of the slot of constants, `24⁻¹` in lane 3. -/
theorem setC_ok {base : Addr} {s : State} (hs : Scr s base 16384) :
    WP isa (.block setC) s fun t => (∀ k < 4, HdW UW 0 11 t (cE k) ([0, 0, 0, Fin.ofNat p inv24].getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(3680, 352)] s.mem t.mem := by
  rw [setC, setConst_eq]
  refine WP.mono (constSteps_ok hs 44 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdW_words hdi hw (q := 147) (i0 := 0) (by decide) (by decide) hl (by decide)
    (c0_lanes l hl).1 (c0_lanes l hl).2, k, O.unch⟩

/-- The value of lane `k` of the plane's slot of constants. -/
def psC {m : Nat} [NeZero m] (k : Nat) : Fin m := if k < 2 then 0 else 1

private theorem ps_lanes : ∀ k < 4, (∀ j < 11, -((0 : Int) * UW j) ≤ wi (wordsNum planeW 44) (0 + 4 * j + k) ∧
    wi (wordsNum planeW 44) (0 + 4 * j + k) ≤ (1 : Int) * UW j) ∧
    ofI p (numL (fun j => wi (wordsNum planeW 44) (0 + 4 * j + k)) 11) = psC k := by decide +kernel

/-- `setPS`: the plane's constants `(0, 0, 1, 1)`. -/
theorem setPS_ok {base : Addr} {s : State} (hs : Scr s base 16384) :
    WP isa (.block setPS) s fun t => (∀ k < 4, HdW UW 0 11 t ⟨271, k, 1, 0⟩ (psC k : Fin p)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(7648, 352)] s.mem t.mem := by
  rw [setPS, setConst_eq]
  refine WP.mono (constSteps_ok hs 44 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdW_words hdi hw (q := 271) (i0 := 0) (by decide) (by decide) hl (by decide)
    (ps_lanes l hl).1 (ps_lanes l hl).2, k, O.unch⟩

end Consts

end VG.Proof.Fe48.X86_64.P521C6
