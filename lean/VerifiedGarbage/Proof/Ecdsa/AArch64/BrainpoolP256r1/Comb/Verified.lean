module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb.Lit
import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Weierstrass.AArch64.BrainpoolP256r1Literals
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
meta import VerifiedGarbage.Proof.Weierstrass.CombW
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.BrainpoolP256r1Literals
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Ecdsa.Contract
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP256r1
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.AArch64.Comb
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Spec.Ecdsa.BrainpoolP256r1
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.AArch64.Comb
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP256r1.Config
import VerifiedGarbage.Proof.BrainpoolP256r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP256r1.Prime
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombZ
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP256r1.Config
meta import VerifiedGarbage.Proof.BrainpoolP256r1.HComb2
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.CombZ
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce

/-! ### `Ecdsa.AArch64.BrainpoolP256r1.Comb.Correct`, which only this module used -/

section

/-! # brainpoolP256r1 signing: the signed comb computes [k]G -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.AArch64.BrainpoolP256r1
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

theorem cfg_ok (hI : InvSounds) : BaseCfgOk combCfg where
  n0 := (brainpoolp256r1_ok hI).n0
  n10 := (brainpoolp256r1_ok hI).n10
  onG := (brainpoolp256r1_ok hI).onG
  p_odd := (brainpoolp256r1_ok hI).p_odd
  n_odd := (brainpoolp256r1_ok hI).n_odd
  p_lt := (brainpoolp256r1_ok hI).p_lt
  n_lt := (brainpoolp256r1_ok hI).n_lt
  p_ge := (brainpoolp256r1_ok hI).p_ge
  n_ge := (brainpoolp256r1_ok hI).n_ge
  p_lt_2n := (brainpoolp256r1_ok hI).p_lt_2n
  minv_p := (brainpoolp256r1_ok hI).minv_p
  minv_n := (brainpoolp256r1_ok hI).minv_n
  red_p := (brainpoolp256r1_ok hI).red_p
  red_n := (brainpoolp256r1_ok hI).red_n
  len8 := (brainpoolp256r1_ok hI).len8
  len_lo := (brainpoolp256r1_ok hI).len_lo
  len_hi := (brainpoolp256r1_ok hI).len_hi
  sh := (brainpoolp256r1_ok hI).sh
  n4 := (brainpoolp256r1_ok hI).n4
  sound_p := (brainpoolp256r1_ok hI).sound_p
  inv_p := (brainpoolp256r1_ok hI).inv_p
  inv_n := (brainpoolp256r1_ok hI).inv_n
  chain_n := (brainpoolp256r1_ok hI).chain_n
  call_p := (brainpoolp256r1_ok hI).call_p
  call_n := (brainpoolp256r1_ok hI).call_n
  inv_at := (brainpoolp256r1_ok hI).inv_at
  inv_fn := (brainpoolp256r1_ok hI).inv_fn
  check_fn := (brainpoolp256r1_ok hI).check_fn
  padd := fun h => absurd rfl h

/-- The comb's facts: its table checked by `Proof.BrainpoolP256r1.hcomb2Rows`, and its last addition of
distinct points for every `k < n` (`safe62_of_checks`). -/
private theorem combZOk (hC : Law Spec.BrainpoolP256r1.curve) :
    CombZOk combCfg 21 2 (ptN Spec.BrainpoolP256r1.curve Proof.BrainpoolP256r1.hcomb2P) where
  len := by decide
  hamb := hambOk_of_gRows (Proof.BrainpoolP256r1.hcomb2Rows hC) (nf := 21) (w := 6) (by decide) (by decide)
  top := hRows_top hC (Proof.BrainpoolP256r1.hcomb2Rows hC) (nf := 21) (b := 126) (t := 2) (by decide) (by decide)
  tb := by decide
  nfb := by decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.BrainpoolP256r1.n_prime
  safe := by
    rw [show Impl.Ecdsa.AArch64.CombZ.c0 combCfg 21 2 =
      19453566420135425601380619189843129380266226440613017250351032472424796640428 by decide +kernel]
    exact safe62_of_checks (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem correct (hC : Law Spec.BrainpoolP256r1.curve) (hI : InvSounds) :
    CombCorrect combCfg comb :=
  combZ_ok (cfg_ok hI) hC (combZOk hC)

/-- A call of the comb's function does what the comb does. -/
theorem correctG (hC : Law Spec.BrainpoolP256r1.curve) (hI : InvSounds) :
    CombCorrect combCfg combG :=
  combCorrect_call (correct hC hI) (by lit_decide)

end VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb

end

end

/-! ### `Ecdsa.AArch64.BrainpoolP256r1.Comb.Contract`, which this module and modules that import it used -/

section

/-! ### `Ecdsa.AArch64.BrainpoolP256r1.Comb.Tables`, which this module and modules that import it used -/

section

/-!
# ECDSA over brainpoolP256r1 on AArch64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `combCfg.tsym`, not wrapping
around, and apart from the writable regions; their length
(`combCfg_combWords_length`, from the tables' shape alone); and a memory
holding them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb

open VG VG.AArch64
open VG.Impl.Ecdsa.AArch64.BrainpoolP256r1 (combCfg)

/-- The comb's tables at the static `combCfg.tsym`, held, not wrapping around, and
apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < combCfg.combWords.length,
    s.mem.readW (s.syms combCfg.tsym + BitVec.ofNat 64 (8 * i)) 64 = combCfg.combWords.getD i 0) ∧
  (s.syms combCfg.tsym).toNat + 8 * combCfg.combWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms combCfg.tsym, 8 * combCfg.combWords.length⟩ r

/-- `combCfg.combWords` has `(21 · 32 + 2) · 8` words. -/
theorem combCfg_combWords_length : combCfg.combWords.length = 5392 :=
  (combWords_length_of (nf := 21) (H := 32) (H' := 2) (by decide) (by decide) (by decide)).trans rfl

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 combCfg.combWords

theorem satMem_held : ∀ i < combCfg.combWords.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = combCfg.combWords.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [combCfg_combWords_length]; omega_using [])

end VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb

end

end

/-!
# ECDSA over brainpoolP256r1 on AArch64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP256r1.inst` for AArch64, under the
calling convention with the comb's tables (`Abi.withConsts combCfg.combConsts`),
by name: `vg_ecdsa_combCfg_sign(out = x0, d = x1, digest = x2, k = x3,
scratch = x4)`, the result in `w0`, and the tables at the address of the
static `combCfg.tsym`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb

open VG VG.AArch64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.AArch64.BrainpoolP256r1 (combCfg)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.BrainpoolP256r1.curve (ofBytes (bytesAt m d 32)) (hashToInt Spec.BrainpoolP256r1.curve (bytesAt m digest 32))
    (ofBytes (bytesAt m k 32))

def signAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 64⟩
    let d : Region := ⟨s.gpr .x1, 32⟩
    let digest : Region := ⟨s.gpr .x2, 32⟩
    let k : Region := ⟨s.gpr .x3, 32⟩
    let scratch : Region := ⟨s.gpr .x4, 8192⟩
    s.rd = [d, digest, k, ⟨s.syms combCfg.tsym, 8 * combCfg.combWords.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      (s.gpr .x0).toNat + 64 ≤ 2 ^ 64 ∧ (s.gpr .x4).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch]
  post s s' :=
    match sig s.mem (s.gpr .x1) (s.gpr .x2) (s.gpr .x3) with
    | some rs => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 64 = encode Spec.BrainpoolP256r1.curve rs
    | none => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 64 = List.replicate 64 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp ∧
    s₁.syms combCfg.tsym = s₂.syms combCfg.tsym

end VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb

end

end

/-! # brainpoolP256r1 fixed-base signing: correctness, ABI and constant time

The generic signing proof composes the XYZZ comb (`CombZ.comb`) with the existing
input validation, inversions, scalar arithmetic and output masking.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.AArch64.BrainpoolP256r1
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

theorem pre_of {s : State} (h : signAArch64.pre s) : Pre combCfg s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨by rw [h1]; simp, held, fit, hdw _ (by simp)⟩⟩

theorem sign_a64 (hL : Weierstrass.Law Spec.BrainpoolP256r1.curve) (hI : Weierstrass.AArch64.InvSounds)
    (s : State)
    (hs : signAArch64.pre s) :
    ∃ t s', Exec isa signComb s t s' ∧ abiPreserved s s' ∧ signAArch64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := signWith_ok (cfg_ok hI) hL combG (correctG hL hI) (pre_of hs)
  exact ⟨t, s', he, abiPreserved_ofK he (by lit_decide) hsv, hpost⟩

theorem sign_ct : ConstantTime isa signAArch64.pre signAArch64.pub signComb :=
  VG.Taint.constantTime (A := taintS [combCfg.tsym]) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsp, hsy⟩ => ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩) (by taint_decide)

end VG.Proof.Ecdsa.AArch64.BrainpoolP256r1.Comb
