module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.P224.HComb2
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Lit
import VerifiedGarbage.Proof.P224.Point
import VerifiedGarbage.Proof.P224.Prime
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
meta import VerifiedGarbage.Proof.P224.HComb2
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Lit
meta import VerifiedGarbage.Proof.P224.Point
meta import VerifiedGarbage.Proof.P224.Prime
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.Ecdsa.P224
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Ecdsa.P224
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
public import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Sig
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.TCB.Sig
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.P224.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! ### `Ecdsa.X86_64.P224.Tables`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-224 on x86-64: the comb's tables in statics

The full combs' table (`VG_P224_HCOMB`) and the top comb's (`VG_P224_HCOMB_TOP`), which the
contracts say are held where the calling convention says (`TblsHeld`); their lengths, from the
tables' shape alone; and a memory holding them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P224

open VG VG.X86_64
open VG.Impl.Ecdsa.X86_64 (p224 p224HComb p224HTop)

/-- The words of the full combs' table (`VG_P224_HCOMB`) and of the top comb's
(`VG_P224_HCOMB_TOP`). -/
abbrev p224W : List (BitVec 64) := p224.combWords p224HComb
abbrev p224TW : List (BitVec 64) := Impl.Weierstrass.tcombWords 4 p224.R Spec.P224.curve.p [p224HTop.2]

theorem p224_combConsts : p224.combConsts = [("VG_P224_HCOMB", p224W), ("VG_P224_HCOMB_TOP", p224TW)] := rfl

theorem p224HComb_len : p224HComb.tbl.length = 18 := by decide

/-- `p224W` has `18 · 32 · 8` words. -/
theorem p224W_length : p224W.length = 4608 :=
  (Proof.Weierstrass.tcombWords_length (n := 4) (R := 2 ^ 256) (p := Spec.P224.curve.p)
    (H := 32) (tbl := p224HComb.tbl) p224HComb_len (by decide)).trans rfl

/-- `p224TW` has `8 · 8` words. -/
theorem p224TW_length : p224TW.length = 64 :=
  (Proof.Weierstrass.tcombWords_length (n := 4) (R := 2 ^ 256) (p := Spec.P224.curve.p)
    (H := 8) (J := 1) (tbl := [p224HTop.2]) rfl (by decide)).trans rfl

theorem constRegions_single (f : String → BitVec 64) (n : String) (w : List (BitVec 64)) :
    Abi.constRegions f [(n, w)] = [⟨f n, 8 * w.length⟩] := rfl

/-- The memory of the contracts' witnesses: the full combs' table at `0x100000`, the top
comb's at `0x200000` (irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem2 0x100000 p224W 0x200000 p224TW

theorem satMem_held : ∀ i < p224W.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p224W.getD i 0 := by
  unfold satMem
  exact constMem2_held₁ _ _ _ _ (by rw [p224W_length]; decide) (by rw [p224TW_length]; decide)

theorem satMem_heldT : ∀ i < p224TW.length,
    satMem.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = p224TW.getD i 0 := by
  unfold satMem
  exact constMem2_held₂ _ _ _ _ (by rw [p224TW_length]; decide)

end VG.Proof.Ecdsa.X86_64.P224

end

end

/-! ### `Ecdsa.X86_64.P224.Contract`, which only this module used -/

section

/-!
# ECDSA over P-224 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.P224.inst` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts p224.combConsts`),
by name: `vg_ecdsa_p224_sign(out = rdi, d = rsi, digest = rdx, k = rcx,
scratch = r8)`, the result in `eax`, with the comb's tables (`p224.combConsts`, the statics
`VG_P224_HCOMB` and `VG_P224_HCOMB_TOP`) readable where the calling convention says.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P224

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64 (p224)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.P224.curve (ofBytes (bytesAt m d 28)) (hashToInt Spec.P224.curve (bytesAt m digest 28))
    (ofBytes (bytesAt m k 28))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 56⟩
    let d : Region := ⟨s.gpr .rsi, 28⟩
    let digest : Region := ⟨s.gpr .rdx, 28⟩
    let k : Region := ⟨s.gpr .rcx, 28⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k] ++ Abi.constRegions (fun n => s.syms n) p224.combConsts ∧
      s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 56 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧
      TblsHeld p224 s [out, scratch, ret]
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 56 = encode Spec.P224.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 56 = List.replicate 56 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    ∀ c ∈ p224.combConsts, s₁.syms c.1 = s₂.syms c.1

end VG.Proof.Ecdsa.X86_64.P224

end

end

/-!
# ECDSA over P-224 on x86-64: `Verified`

P-224 is a curve the proof supports (`p224_ok`, and `Law` for its group law,
its signed comb's tables (`p224_htop`) and `InvSounds` for its inversions,
which the registration file supplies: `Proof.P224.law` and the variant's
`inv`), so `sign_ok` gives the contract's
postcondition; the callee-saved registers are restored, `rsp` is never
written, and every store is to `out` or `scratch`, which the return address
is apart from (`abiPreserved`). Constant time by taint tracking with the
addresses of the comb's statics public (`taintSym`): the only branches are on
loop counters, and every address is an argument or the static's address
plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P224

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p224_nBits : Spec.Ecdsa.nBits p224.C = 224 := by
  show Spec.P224.curve.n.log2 + 1 = 224
  have h1 : 223 ≤ Spec.P224.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.P224.curve.n.log2 < 224 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- No bit of a hash of `28` bytes is dropped. -/
theorem p224_sh : p224.sh = 0 := by
  unfold Cfg.sh
  rw [p224_nBits]
  rfl

theorem p224_ok (hI : InvSounds) : CfgOk p224 where
  n0 := by decide
  n10 := by decide
  onG := Proof.P224.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask h := absurd h (by decide)
  sh := by rw [p224_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P224.curve.p
    rw [show Spec.P224.curve.p = 26959946667150639794667015087019630673557916260026308143510066298881 by decide +kernel]
    exact Proof.P224.prime_26959946667150639794667015087019630673557916260026308143510066298881),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p224.C.n_ne_zero Proof.P224.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem p224_tbls : CombTbls p224 := ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

theorem p224_c0 : p224.hcombC0T p224HComb 2 4 = 2366589668354058090379710443940577 := by
  decide +kernel

/-- The last addition of the comb is of distinct points (`n ∤ k - d`, `d` its first digit) for
every `k < n` but `1235` and `n - 1235` (`Proof.P224.hcomb2Lo`, `hcomb2Hi`). -/
theorem p224_safe : ∀ k < p224.C.n, (∀ f ∈ p224.hfix, f.1 ≠ k) →
    ¬ (p224.C.n : Int) ∣ ((k : Int) - hDig (k + p224.hcombC0T p224HComb 2 (Cfg.topTeeth p224HTop.2)) p224HComb.w 2 0 0) := by
  rw [show Cfg.topTeeth p224HTop.2 = 4 by decide, p224_c0]
  show ∀ k < Spec.P224.curve.n, (∀ f ∈ p224.hfix, f.1 ≠ k) →
    ¬ (Spec.P224.curve.n : Int) ∣ ((k : Int) - hDig (k + 2366589668354058090379710443940577) 6 2 0 0)
  intro k hk hfx ⟨m, hm⟩
  have hn : 2732 < Spec.P224.curve.n := by decide +kernel
  have h1 : k ≠ 1235 := fun e => hfx _ (List.mem_cons_self ..) e.symm
  have h2 : k ≠ Spec.P224.curve.n - 1235 := fun e => hfx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) e.symm
  obtain ⟨b1, b2⟩ := hDig62_le (k + 2366589668354058090379710443940577)
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 0 with h | h
    · have : (Spec.P224.curve.n : Int) * m ≤ -(Spec.P224.curve.n : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (Int.natCast_nonneg Spec.P224.curve.n); omega
      omega
    · rcases Int.lt_or_le 1 m with h' | h'
      · have : (Spec.P224.curve.n : Int) * 2 ≤ (Spec.P224.curve.n : Int) * m :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
        omega
      · omega
  rcases hm01 with rfl | rfl
  · exact Proof.P224.hcomb2Lo k (by omega) h1 (by omega)
  · have e : Spec.P224.curve.n - 1 - (Spec.P224.curve.n - 1 - k) = k := by omega
    refine Proof.P224.hcomb2Hi (Spec.P224.curve.n - 1 - k) (by omega) (fun e' => h2 (by omega)) ?_
    rw [e]; omega

/-- The signed comb: 18 combs of 6 teeth and a top comb of 4, in 2 rounds, its tables
checked by `Proof.P224.hcomb2Rows`. -/
theorem p224_htop (hL : Law Spec.P224.curve) :
    HCombTBase p224 p224HComb 2 (Cfg.topTeeth p224HTop.2) p224HTop.2 (ptN Spec.P224.curve Proof.P224.hcomb2P) where
  hamb := by
    rw [p224HComb_len]
    exact hambOk_of_gRows (Proof.P224.hcomb2Rows hL) (nf := 18) (w := 6) (by decide) (by decide)
  top := by
    rw [p224HComb_len, show Cfg.topTeeth p224HTop.2 = 4 by decide]
    exact hRows_top hL (Proof.P224.hcomb2Rows hL) (nf := 18) (b := 108) (t := 4) (by decide) (by decide)
  s2 := rfl
  wb := by decide
  tb := by decide
  nc := by rw [p224HComb_len]; decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.P224.n_prime

/-- The scalars the comb's last addition fails for, with their `[k]G`. -/
theorem p224_fix (hL : Law Spec.P224.curve) :
    ∀ f ∈ p224.hfix, f.1 < p224.C.n ∧ f.2.1 < p224.C.p ∧ f.2.2 < p224.C.p ∧ mul f.1 (G p224.C) = ptN p224.C f.2 := by
  intro f hf
  simp only [Impl.Ecdsa.X86_64.p224, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P224.mul1235 hL⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P224.mulN1235 hL⟩

theorem p224_hN : Cfg.hcombNT p224HComb 2 (Cfg.topTeeth p224HTop.2) ≤ 64 * p224.n := by
  rw [show Cfg.topTeeth p224HTop.2 = 4 by decide]
  show 6 * 2 * p224HComb.tbl.length + 4 * 2 ≤ 256
  rw [p224HComb_len]; decide

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre p224 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, held, fun r hr => ⟨(fit r hr).1, fun w hw => ?_⟩⟩
  rw [h2] at hw
  exact (fit r hr).2 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h <;> simp [h])

/-- `[k]G` is a call of `vg_p224_mul_base`, which calls its comb's addition and doubling
(`vg_p224_comb_madd`, `vg_p224_comb_dbl`): the signed comb with a top comb (`mulBaseT_ok`). -/
theorem p224_mulBase (hL : Law Spec.P224.curve) (hI : InvSounds) : MulBaseOkI p224 :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun _ d hd => by
    cases hd
    intro _ _ hs hmp hz hTM hout htop
    rw [mulBaseBody_top (st := 1) rfl rfl rfl rfl]
    obtain ⟨hT, ho⟩ := htop (n := p224HTop.1) (row := p224HTop.2) rfl
    exact mulBaseT_ok (c := p224) (d := p224HComb) (st := 2) (top := p224HTop) (p224_ok hI).toBaseCfgOk hL
      (p224_htop hL) p224_hN (p224_fix hL) p224_safe hs hmp hz hTM hout hT ho⟩

theorem sign_checks : signP224.InlineOkNB 2 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested two deep (`vg_p224_mul_base` calls the comb's
addition and doubling), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signP224.InlineOkN 2 = true := Code.inlineOkN_of_B sign_checks

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll : signP224.inlineAll = signI p224 := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`tailX`). -/
private theorem sign_tailX : tailX signP224.inlineAll = true := by lit_decide

theorem sign_x86 (hL : Law Spec.P224.curve) (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signP224.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okI (p224_ok hI).toBaseCfgOk hL p224_tbls (pre_of hs) (p224_mulBase hL hI)
    (by have hx := sign_tailX; rw [sign_inlineAll] at hx; exact hx)
  rw [← sign_inlineAll] at he
  have hok := sign_inlineOk
  have hsp := Code.clobbers_rsp_of_inlineOkN hok
  have hmx : signP224.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true :=
    Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks))
  have hfp := Code.clobbers_of_allInstrs (r := .rbp) (c := signP224.inlineAll)
    (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks)))
  have F := (Exec.regions he (Code.noCalls_inlineAll hok)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

/-- `signP224` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def signP224Erased : Prog isa := Code.erase signP224

materialize_shared signP224Erased

/-- Constant time by taint tracking, which follows the calls: `rsp` is
public, as the return addresses they store are. -/
theorem sign_ct : ConstantTime isa signX86_64.pre signX86_64.pub signP224 :=
  VG.Taint.constantTime_mapBlocks (c' := signP224Erased) (taintSym_eraseInv ["VG_P224_HCOMB", "VG_P224_HCOMB_TOP"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hsy _ (gtab_mem_consts (c := p224) rfl)
        · exact hsy _ (gtop_mem_consts (c := p224) rfl)⟩)
    rfl (by taint_decide)

/-- The output is apart from the calls' return addresses. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 56) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem signS_inlineOk : signP224S.InlineOkN 3 = true := by lit_decide

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 24 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.P224.curve) (hI : InvSounds) (s : State) (hs : signX86_64.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP224S s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) signS_inlineOk (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86 hL hI s hs;
      ⟨t, s', Proof.P224.X86_64.Shared.same signP224 Proof.P224.X86_64.Shared.fns_ok _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP224` is. -/
theorem signS_ct (hL : Law Spec.P224.curve) (hI : InvSounds) :
    ConstantTime isa (signX86_64.clearN 3).pre signX86_64.pub signP224S :=
  ConstantTime.outlined (Code.OkN_succ sign_inlineOk) signS_inlineOk (Proof.P224.X86_64.Shared.same signP224 Proof.P224.X86_64.Shared.fns_ok) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86 hL hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64.P224
