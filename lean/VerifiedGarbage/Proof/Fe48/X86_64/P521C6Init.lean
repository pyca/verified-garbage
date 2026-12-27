module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6TRun
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhConst
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Chain
import VerifiedGarbage.Proof.Fe48.X86_64.FldWFast
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the chain's first lookup and steps, built in parallel with the end's blocks

/-!
# P-521's six-base comb: the chain's start

After the table phase, the slot of constants' lane 3 becomes 1 (`setOne`), the first column's entry is looked up
into place 414, and the start's blocks (`initSteps`, `iL`, checked by `i_run`) set the chain's elements `chK`: the
entry `T`, `R4 = (0, 0, 0, 1)` and `R5 = (y, 1, x, x_T)` for `2 P` at the table's scale.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Spec.P521 (p)

/-- What the start's blocks write: the products' own part and their slots. -/
def zI : List (Nat × Nat) := [(4736, 800), (6592, 352), (9408, 352), (12224, 352), (13632, 352)]

noncomputable def parI : Par := { parW with zs := zI }

theorem parI_sub : SubZ zI zK := by decide

theorem prodsI : ProdsW parI p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parI_sub

theorem parL_I : ParL parI := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def iK0 : List EntS := [⟨414, 2, 16777217, 0⟩, ⟨414, 3, 134217728, 0⟩, ⟨147, 0, 16777216, -16777215⟩, ⟨147, 1, 134217728, -134217727⟩, ⟨147, 2, 1073741824, -1073741823⟩, ⟨147, 3, 1, 0⟩, ⟨392, 0, 16777217, 0⟩, ⟨403, 0, 16777217, 0⟩]

def iL : List BlkW := [
  .loop [⟨414, 0, [⟨0, 1, false⟩]⟩, ⟨414, 1, [⟨1, 1, false⟩]⟩, ⟨414, 2, [⟨0, 1, false⟩]⟩, ⟨414, 3, [⟨1, 1, false⟩]⟩, ⟨238, 0, []⟩, ⟨238, 1, []⟩, ⟨238, 2, []⟩, ⟨238, 3, [⟨5, 1, false⟩]⟩, ⟨147, 0, [⟨2, 1, false⟩]⟩, ⟨147, 1, [⟨3, 1, false⟩]⟩, ⟨147, 2, [⟨4, 1, false⟩]⟩, ⟨147, 3, [⟨5, 1, false⟩]⟩, ⟨392, 0, [⟨6, 1, false⟩]⟩, ⟨403, 0, [⟨7, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [414, 147] [⟨414, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨238, [[], [], [], [⟨1, 3, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [414, 147] [⟨414, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨238, [[], [], [], [⟨1, 3, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [414, 147] [⟨414, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨238, [[], [], [], [⟨1, 3, 1, false⟩]]⟩]),
  .loop [⟨458, 0, [⟨12, 1, false⟩]⟩, ⟨458, 1, [⟨11, 1, false⟩]⟩, ⟨458, 2, [⟨13, 1, false⟩]⟩, ⟨458, 3, [⟨0, 1, false⟩]⟩, ⟨326, 0, [⟨11, 1, false⟩]⟩, ⟨326, 1, [⟨11, 1, false⟩]⟩, ⟨326, 2, [⟨11, 1, false⟩]⟩, ⟨326, 3, [⟨11, 1, false⟩]⟩, ⟨414, 0, [⟨0, 1, false⟩]⟩, ⟨414, 1, [⟨1, 1, false⟩]⟩, ⟨414, 2, [⟨2, 1, false⟩]⟩, ⟨414, 3, [⟨3, 1, false⟩]⟩, ⟨238, 0, [⟨4, 1, false⟩]⟩, ⟨238, 1, [⟨5, 1, false⟩]⟩, ⟨238, 2, [⟨6, 1, false⟩]⟩, ⟨238, 3, [⟨7, 1, false⟩]⟩, ⟨147, 0, [⟨8, 1, false⟩]⟩, ⟨147, 1, [⟨9, 1, false⟩]⟩, ⟨147, 2, [⟨10, 1, false⟩]⟩, ⟨147, 3, [⟨11, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [392, 147, 403, 414] [⟨458, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨326, [[⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [392, 147, 403, 414] [⟨458, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨326, [[⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [392, 147, 403, 414] [⟨458, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨326, [[⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]),
  .lin [⟨326, 0, [⟨4, 1, false⟩]⟩, ⟨326, 1, [⟨5, 1, false⟩]⟩, ⟨326, 2, [⟨6, 1, false⟩]⟩, ⟨326, 3, [⟨7, 1, false⟩]⟩, ⟨458, 0, [⟨0, 1, false⟩]⟩, ⟨458, 1, [⟨1, 1, false⟩]⟩, ⟨458, 2, [⟨2, 1, false⟩]⟩, ⟨458, 3, [⟨3, 1, false⟩]⟩, ⟨414, 0, [⟨8, 1, false⟩]⟩, ⟨414, 1, [⟨9, 1, false⟩]⟩, ⟨414, 2, [⟨10, 1, false⟩]⟩, ⟨414, 3, [⟨11, 1, false⟩]⟩, ⟨238, 0, [⟨12, 1, false⟩]⟩, ⟨238, 1, [⟨13, 1, false⟩]⟩, ⟨238, 2, [⟨14, 1, false⟩]⟩, ⟨238, 3, [⟨15, 1, false⟩]⟩, ⟨147, 0, [⟨16, 1, false⟩]⟩, ⟨147, 1, [⟨17, 1, false⟩]⟩, ⟨147, 2, [⟨18, 1, false⟩]⟩, ⟨147, 3, [⟨19, 1, false⟩]⟩] 16 16 [],
  .prod (.mul false false) 9408 13632 9408]

def iIds : List Nat := [2]

def iS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩]]

def iO : List (Nat × List Tm × List Tm) := [(8, [⟨5, 1, false⟩], [⟨6, 1, false⟩]),
  (9, [⟨5, 1, false⟩], [⟨5, 1, false⟩]),
  (10, [⟨5, 1, false⟩], [⟨7, 1, false⟩]),
  (11, [⟨5, 1, false⟩], [⟨0, 1, false⟩])]

def iK1 : List EntS := [⟨326, 0, 16777217, 0⟩, ⟨326, 1, 16777217, 0⟩, ⟨326, 2, 16777217, 0⟩, ⟨326, 3, 16777217, 0⟩, ⟨414, 0, 16777217, 0⟩, ⟨414, 1, 134217728, 0⟩, ⟨414, 2, 16777217, 0⟩, ⟨414, 3, 134217728, 0⟩, ⟨238, 0, 16777217, 0⟩, ⟨238, 1, 134217728, 0⟩, ⟨238, 2, 16777217, 0⟩, ⟨238, 3, 16777217, 0⟩, ⟨147, 0, 16777216, -16777215⟩, ⟨147, 1, 134217728, -134217727⟩, ⟨147, 2, 1073741824, -1073741823⟩, ⟨147, 3, 1, 0⟩]

def iS1 : List (List Tm) := [[⟨8, 1, false⟩], [⟨9, 1, false⟩], [⟨10, 1, false⟩], [⟨11, 1, false⟩], [⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨0, 1, false⟩], [⟨1, 1, false⟩], [], [], [], [⟨5, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩]]

theorem i_eq : (steps initSteps).inlineAll = seqCW (.block carA) mlW iL := by kernel_rfl

theorem i_run : RunW parI Ya Yb Yc Yo (2 ^ 39 - 1) zK iK0 iL iK1 :=
  .of_fast (by decide) (by decide +kernel)

theorem i_num : numbered (iL.flatMap BlkW.blks) iIds = true := by decide +kernel

theorem i_sym : symRun iS0 (iL.flatMap BlkW.blks) iIds = iS1 := by decide +kernel

theorem i_obl : oblig iS0 (iL.flatMap BlkW.blks) iIds = iO := by decide +kernel

theorem iO_ok : OkO 8 iO = true := by decide

/-- The start's blocks, run from their inputs' values. -/
theorem init_wp (I : Nat → Fin p) {s : State} (hc : Ctx parI s) (hk : KOk kFix s)
    (hH : HoldsW UW 0 11 s iK0 I) :
    WP isa (steps initSteps).inlineAll s fun t => VsL parI s t ∧ Ctx parI t ∧ KOk kFix t ∧
      HoldsW UW 0 11 t iK1 fun i => evF (envO I iO) (iS1.getD i []) := by
  rw [i_eq]
  refine run_okW parL_I hX39 (by decide) prodsI i_run hc hk (hH.congr (y := fun i =>
      evF (envO I iO) (iS0.getD i [])) fun i hi => ?_) fun _ _ => by
    rw [seqX_sym (envO I iO) (iL.flatMap BlkW.blks) iS0 iIds i_num (by rw [i_obl]; exact envO_ok iO 8 I iO_ok), i_sym]
  have hi' : i < 8 := hi
  rw [show iS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert, evF_one, envO_low iO 8 I iO_ok i hi']

/-! ## The slot of constants -/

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

/-- The constants' lanes' bounds after `setOne`, with 1 in lane 3. -/
def cBd1 (k : Nat) : Int × Int := [(16777216, -16777215), (134217728, -134217727), (1073741824, -1073741823), (1, 0)].getD k (0, 0)

/-- The constants' entry for lane `k` after `setOne`. -/
def cE1 (k : Nat) : EntS := ⟨147, k, (cBd1 k).1, (cBd1 k).2⟩

private theorem c0_lanes : ∀ k < 4, (∀ j < 11, -((cBd k).2 * UW j) ≤ wi (wordsNum constW 44) (0 + 4 * j + k) ∧
    wi (wordsNum constW 44) (0 + 4 * j + k) ≤ (cBd k).1 * UW j) ∧
    ofI p (numL (fun j => wi (wordsNum constW 44) (0 + 4 * j + k)) 11) =
      [0, 0, 0, Fin.ofNat p inv24].getD k 0 := by decide +kernel

private theorem c1_lanes : ∀ k < 4, (∀ j < 11, -((cBd1 k).2 * UW j) ≤ wi (wordsNum constW1 44) (0 + 4 * j + k) ∧
    wi (wordsNum constW1 44) (0 + 4 * j + k) ≤ (cBd1 k).1 * UW j) ∧
    ofI p (numL (fun j => wi (wordsNum constW1 44) (0 + 4 * j + k)) 11) =
      [0, 0, 0, 1].getD k 0 := by decide +kernel

/-- `setC`: the biases in lanes 0 to 2 of the slot of constants, `24⁻¹` in lane 3. -/
theorem setC_ok {base : Addr} {s : State} (hs : Scr s base 16384) :
    WP isa (.block setC) s fun t => (∀ k < 4, HdW UW 0 11 t (cE k) ([0, 0, 0, Fin.ofNat p inv24].getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(3680, 352)] s.mem t.mem := by
  rw [setC, setConst_eq]
  refine WP.mono (constSteps_ok hs 44 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdW_words hdi hw (q := 147) (i0 := 0) (by decide) (by decide) hl (by decide)
    (c0_lanes l hl).1 (c0_lanes l hl).2, k, O.unch⟩

/-- `setOne`: lane 3 of the slot of constants becomes 1. -/
theorem setOne_ok {base : Addr} {s : State} (hs : Scr s base 16384) :
    WP isa (.block setOne) s fun t => (∀ k < 4, HdW UW 0 11 t (cE1 k) (([0, 0, 0, 1] : List (Fin p)).getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(3680, 352)] s.mem t.mem := by
  rw [setOne, setConst_eq]
  refine WP.mono (constSteps_ok hs 44 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdW_words hdi hw (q := 147) (i0 := 0) (by decide) (by decide) hl (by decide)
    (c1_lanes l hl).1 (c1_lanes l hl).2, k, O.unch⟩

/-- The plane's constants' lanes' bounds: `3 p` and `2 p` in lanes 0 and 2. -/
def pBd (k : Nat) : Int × Int := [(50331648, -50331647), (0, 0), (33554432, -33554431), (0, 0)].getD k (0, 0)

private theorem ps_lanes : ∀ k < 4, (∀ j < 11, -((pBd k).2 * UW j) ≤ wi (wordsNum planeW 44) (0 + 4 * j + k) ∧
    wi (wordsNum planeW 44) (0 + 4 * j + k) ≤ (pBd k).1 * UW j) ∧
    ofI p (numL (fun j => wi (wordsNum planeW 44) (0 + 4 * j + k)) 11) = 0 := by decide +kernel

/-- `setPS`: the plane's constants `(3 p, 0, 2 p, 0)`, each of value 0. -/
theorem setPS_ok {base : Addr} {s : State} (hs : Scr s base 16384) :
    WP isa (.block setPS) s fun t => (∀ k < 4, HdW UW 0 11 t ⟨271, k, (pBd k).1, (pBd k).2⟩ (0 : Fin p)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(7648, 352)] s.mem t.mem := by
  rw [setPS, setConst_eq]
  refine WP.mono (constSteps_ok hs 44 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdW_words hdi hw (q := 271) (i0 := 0) (by decide) (by decide) hl (by decide)
    (ps_lanes l hl).1 (ps_lanes l hl).2, k, O.unch⟩

end Consts

/-! ## The first lookup -/

section Look0
variable {m : Nat} [NeZero m]

/-- The first lookup's index: column 86. -/
theorem pre0_ok (s : State) :
    WP isa (.block [.mov32 .rcx (.imm 86)]) s fun t =>
      t.gpr .rcx = BitVec.ofNat 64 86 ∧ (∀ r, r ≠ .rcx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧ t.kreg = s.kreg ∧ vmL s t = t := by
  xrun [setReg_kreg, setReg_syms]
  exact ⟨fun r h => by simp only [h, ↓reduceIte], vmL_setReg (vmL_self s) _ _⟩

/-- The first lookup, of column 86's entry into lanes 2 and 3 of place 414. -/
theorem look0_ok {s : State}
    (hdr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (MK + 86)) 1)
    (hdg : dg s 86 < 64) (hSel : SelOk s) (h45 : K45 s)
    (hR : LimbRd s 12224) :
    WP isa (lookup [.mov32 .rcx (.imm 86)] 12224) s fun u =>
      u.rd = s.rd ∧ u.wr = s.wr ∧ u.syms = s.syms ∧ (∀ kr, kr ≠ .k7 → u.kreg kr = s.kreg kr) ∧
      (∀ r, scr r = false → u.gpr r = s.gpr r) ∧ vmL s u = u ∧ Out (s.gpr .rdi) 12224 11 s.mem u.mem ∧
      ∀ j < 11, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (12224 + 32 * j + 8 * q)) 64 =
        limbV s.mem (s.gpr .rdi) 12224 (dg s 86 % 32) (decide (dg s 86 < 32)) j q := by
  unfold lookup
  rw [List.append_assoc]
  refine WP.seq (WP.block_append_iff.2 (WP.mono (pre0_ok s) fun t ⟨tc, tg, tm, td, tw, ty, tk, te⟩ => ?_))
  have hdi : t.gpr .rdi = s.gpr .rdi := tg _ (by decide)
  have hv : t.mem (t.ea dgM) = BitVec.ofNat 8 (dg s 86) := by
    rw [ea_dg tc, tm, hdi, dg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsel : SelOk t := by
    obtain ⟨a, b⟩ := hSel
    have t10 : t.gpr .r10 = s.gpr .r10 := tg _ (by decide)
    exact ⟨fun i hi => by rw [t10, td, tw]; exact a i hi, fun i hi => by rw [t10, tm]; exact b i hi⟩
  refine WP.mono (WP.seq_iff.1 (lookup_ok hdg (by rw [ea_dg tc, td, tw, hdi]; exact hdr) hv hsel (h45.of_eq (by rw [tk]) (by rw [tk]))
    (by unfold SepOk; decide) (limbRd_congr hdi td tw hR))) fun u hu => WP.mono hu ?_
  rintro w ⟨wd, ww, wy, wk, wg, we, wO, wv⟩
  rw [tm, hdi] at wO wv
  refine ⟨wd.trans td, ww.trans tw, wy.trans ty, fun kr h => by rw [wk kr h, tk], fun r hr => ?_, vmL_trans te we, wO, wv⟩
  have : r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .r9 ∧ r ≠ .r11 := by
    revert hr; cases r <;> decide
  rw [wg r this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2, tg r this.2.1]

/-- The start's elements the first lookup keeps: those outside place 414. -/
def Kept0 (e : EntS) : Prop :=
  32 ≤ e.b ∧ e.k < 4 ∧ (32 * (e.b + 11 - 32) ≤ 12224 ∨ 12576 ≤ 32 * (e.b - 32)) ∧ 32 * (e.b + 11 - 32) ≤ 16384

instance (e : EntS) : Decidable (Kept0 e) := by unfold Kept0; infer_instance

theorem iK0_kept : ∀ i < 8, 2 ≤ i → Kept0 (iK0.getD i .zero) := by decide

variable {s u : State} {v : Nat}
  (hd : u.gpr .rdi = s.gpr .rdi) (hO : Out (s.gpr .rdi) 12224 11 s.mem u.mem)
  (hw : ∀ j < 11, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (12224 + 32 * j + 8 * q)) 64 =
    limbV s.mem (s.gpr .rdi) 12224 (v % 32) (decide (v < 32)) j q)
include hd

include hO in
theorem pl_kept0 {e : EntS} (he : Kept0 e) {j : Nat} (hj : j < 11) : pl 0 u (e.b + j) e.k = pl 0 s (e.b + j) e.k := by
  obtain ⟨hb, hk, hc, hz⟩ := he
  rw [pl_slotA 0 u (by omega), pl_slotA 0 s (by omega), hd]
  exact congrArg _ (readW_off hO (by decide) (by decide) (by omega) (by omega))

include hO hw in
/-- After the first lookup of the digit `v`, place 414's lanes 2 and 3 hold its entry. -/
theorem look0_hold (hv : v < 64) {I X N : Nat → Fin m}
    (hH : ∀ i < 8, 2 ≤ i → HdW UW 0 11 s (iK0.getD i .zero) (I i)) (h3 : I 3 = 0)
    (hT : Tab s X N) :
    HoldsW UW 0 11 u iK0 fun i => if i = 0 then (entOf X N v).1 else if i = 1 then (entOf X N v).2 else I i := by
  intro i hi
  have hi8 : i < 8 := hi
  obtain ⟨tx, tn⟩ := hT (v % 32) (Nat.mod_lt _ (by decide))
  obtain ⟨a1, -, -⟩ := tab_al1 (v % 32 / 4) (by omega)
  obtain ⟨a2, -, -⟩ := tab_al2 (v % 32 / 4) (by omega)
  by_cases e0 : i = 0
  · subst e0
    simp only [↓reduceIte, entOf]
    refine hdW_mv (a := tX (v % 32)) (fun j hj => ?_) (Int.le_refl _) (Int.le_refl _) tx
    show pl 0 u (414 + j) 2 = _
    rw [pl_T hd hw hj (show 2 < 4 by decide), pl_slotA 0 s (by simp only [tX]; omega)]
    simp only [limbV, ↓reduceIte, tX]
    rw [show 0 + 32 * (32 + (tab.getD (v % 32 / 4) (0, 0)).1 / 32 + j - 32) + 8 * (v % 32 % 4) =
      (tab.getD (v % 32 / 4) (0, 0)).1 + 32 * j + 8 * (v % 32 % 4) by omega]
  by_cases e1 : i = 1
  · subst e1
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, entOf]
    have pN : ∀ j < 11, pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k =
        (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 ((tab.getD (v % 32 / 4) (0, 0)).2 + 32 * j + 8 * (v % 32 % 4))) 64).toInt :=
      fun j _ => by
        rw [pl_slotA 0 s (by simp only [tN]; omega)]
        simp only [tN]
        rw [show 0 + 32 * (32 + (tab.getD (v % 32 / 4) (0, 0)).2 / 32 + j - 32) + 8 * (v % 32 % 4) =
          (tab.getD (v % 32 / 4) (0, 0)).2 + 32 * j + 8 * (v % 32 % 4) by omega]
    by_cases hn : v < 32
    · simp only [hn, ↓reduceIte]
      have hB := hH 3 (by decide) (by decide)
      simp only [iK0, List.getD_cons_succ, List.getD_cons_zero, h3] at hB
      have e : ∀ j < 11, pl 0 u (414 + j) 3 = pl 0 s (147 + j) 1 - pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k := by
        intro j hj
        rw [pl_T hd hw hj (show 3 < 4 by decide), pN j hj, pl_slotA 0 s (show 32 ≤ 147 + j by omega)]
        simp only [limbV, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hn, decide_true]
        rw [show 0 + 32 * (147 + j - 32) + 8 * 1 = CS + 8 + 32 * j by simp only [CS]; omega]
        have hU := UW_le j hj
        obtain ⟨b1, b2⟩ : -((-134217727 : Int) * UW j) ≤ pl 0 s (147 + j) 1 ∧ pl 0 s (147 + j) 1 ≤ 134217728 * UW j :=
          hB.bd j hj
        obtain ⟨n1, n2⟩ : -((0 : Int) * UW j) ≤ pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ≤ 16777217 * UW j := tn.bd j hj
        rw [pN j hj] at n1 n2
        rw [pl_slotA 0 s (show 32 ≤ 147 + j by omega),
          show 0 + 32 * (147 + j - 32) + 8 * 1 = CS + 8 + 32 * j by simp only [CS]; omega] at b1 b2
        refine toInt_sub_sm ?_ ?_ <;> omega
      refine ⟨fun j hj => ?_, ?_⟩
      · show _ ≤ pl 0 u (414 + j) 3 ∧ pl 0 u (414 + j) 3 ≤ _
        rw [e j hj]
        have hU := UW_le j hj
        obtain ⟨b1, b2⟩ : -((-134217727 : Int) * UW j) ≤ pl 0 s (147 + j) 1 ∧ pl 0 s (147 + j) 1 ≤ 134217728 * UW j :=
          hB.bd j hj
        obtain ⟨n1, n2⟩ : -((0 : Int) * UW j) ≤ pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ≤ 16777217 * UW j := tn.bd j hj
        show -((0 : Int) * UW j) ≤ _ ∧ _ ≤ 134217728 * (UW j : Int)
        constructor <;> omega
      · show ofI _ (numL (fun j => pl 0 u (414 + j) 3) 11) = _
        rw [numL_cg e, numL_sub, ofI_sub, hB.val, tn.val]
        exact fin_zero_sub _
    · simp only [hn, ↓reduceIte]
      refine hdW_mv (a := tN (v % 32)) (fun j hj => ?_) (show (16777217 : Int) ≤ 134217728 by decide) (Int.le_refl _) tn
      show pl 0 u (414 + j) 3 = _
      rw [pl_T hd hw hj (show 3 < 4 by decide), pN j hj]
      simp only [limbV, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hn, decide_false, Bool.false_eq_true]
  · simp only [e0, e1, ↓reduceIte]
    exact hdW_mv (fun j hj => pl_kept0 hd hO (iK0_kept i hi8 (by omega)) hj) (Int.le_refl _) (Int.le_refl _)
      (hH i hi8 (by omega))

end Look0

/-! ## The chain's first state -/

section Start
variable {m : Nat} [NeZero m]

/-- Where element `i` of the chain's elements `chK` is among the start's outputs `iK1`. -/
def chMap (i : Nat) : Nat := [4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 12, 13, 14, 15].getD i 0

theorem chMap_ok : ∀ i < 16, chMap i < 16 ∧ chK.getD i .zero = iK1.getD (chMap i) .zero := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- The start's outputs, as the chain's elements. -/
theorem start_holds {s : State} {I : Nat → Fin m} (H : HoldsW UW 0 11 s iK1 I) :
    HoldsW UW 0 11 s chK fun i => I (chMap i) := fun i hi => by
  obtain ⟨h1, h2⟩ := chMap_ok i hi
  rw [h2]
  exact H _ h1

/-- The start's outputs' values, in the chain's order, from the inputs' `J`. -/
theorem start_vals (J : Nat → Fin m) : ∀ i < 16, evF (envO J iO) (iS1.getD (chMap i) []) =
    [J 0, J 1, J 0, J 1, 0, 0, 0, J 5, J 5 * J 6, J 5 * J 5, J 5 * J 7, J 5 * J 0, J 2, J 3, J 4, J 5].getD i 0 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [chMap, iS1, iO, List.getD_cons_succ, List.getD_cons_zero, evF_one, envO, upd] <;> rfl

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open Fin.CommRing

/-- The chain's first state: `R = 2 P` at the table's scale (`t = 1`), the first column's entry in `T`. -/
theorem qc0 {C : Curve} {S : Fe C} {P : Point C} {e : Nat → Nat → Int} {E : Nat → Fe C × Fe C} (J : Nat → Fe C)
    (h2 : J 2 = 0) (h3 : J 3 = 0) (h5 : J 5 = 1) (hE0 : J 0 = (E 86).1) (hE1 : J 1 = (E 86).2)
    (hS : Sc S (J 7) (J 6) (zmul 2 P)) :
    QC S P e E 0 fun i => evF (envO J iO) (iS1.getD (chMap i) []) := by
  obtain ⟨hz, x, y, hR, hX, hY⟩ := hS
  have v := start_vals J
  have h1 : (1 : Fe C) ≠ 0 := fun h => hz (by rw [← mul_one S, h, mul_zero])
  refine ⟨?_, ?_, ?_, ?_, ?_, 1, ?_⟩
  · beta_reduce; rw [v 0 (by decide)]; exact hE0
  · beta_reduce; rw [v 1 (by decide)]; exact hE1
  · beta_reduce; rw [v 11 (by decide), v 0 (by decide), v 7 (by decide)]; simp only [List.getD_cons_succ, List.getD_cons_zero]; ring
  · beta_reduce; rw [v 12 (by decide)]; exact h2
  · beta_reduce; rw [v 13 (by decide)]; exact h3
  · beta_reduce; rw [v 4 (by decide), v 5 (by decide), v 8 (by decide), v 9 (by decide), v 10 (by decide), v 7 (by decide)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨h1, by rw [h5]; ring, by rw [h5]; ring, x, y, hR, by rw [h5, hX]; ring, by rw [h5, hY]; ring⟩

end Start

end VG.Proof.Fe48.X86_64.P521C6
