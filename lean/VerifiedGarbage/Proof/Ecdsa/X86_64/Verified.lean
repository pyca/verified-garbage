module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
public import VerifiedGarbage.Proof.P256.HComb7
import VerifiedGarbage.Proof.Weierstrass.HambDec
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
import VerifiedGarbage.Proof.Ecdsa.X86_64.Lit
import VerifiedGarbage.Proof.P256.Point
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.P256.Order
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
meta import VerifiedGarbage.Proof.P256.HComb7
meta import VerifiedGarbage.Proof.Weierstrass.HambDec
meta import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Lit
meta import VerifiedGarbage.Proof.P256.Point
meta import VerifiedGarbage.Proof.P256.Prime
meta import VerifiedGarbage.Proof.P256.Order
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.Ecdsa.P256
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Tables
import VerifiedGarbage.Proof.P256.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Spec.Ecdsa.P256
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Tables
meta import VerifiedGarbage.Proof.Ecdsa.Contract

/-! ### `Ecdsa.X86_64.Contract`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-256 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.P256.inst` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts p256.combConsts`),
by name: `vg_ecdsa_p256_sign(out = rdi, d = rsi, digest = rdx, k = rcx,
scratch = r8)`, the result in `eax`, with the comb's tables (`p256.combConsts`, the statics
`VG_P256_COMB` and `VG_P256_COMB_TOP`) readable where the calling convention says.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64 (p256)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.P256.curve (ofBytes (bytesAt m d 32)) (hashToInt Spec.P256.curve (bytesAt m digest 32))
    (ofBytes (bytesAt m k 32))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 64⟩
    let d : Region := ⟨s.gpr .rsi, 32⟩
    let digest : Region := ⟨s.gpr .rdx, 32⟩
    let k : Region := ⟨s.gpr .rcx, 32⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k] ++ Abi.constRegions (fun n => s.syms n) p256.combConsts ∧
      s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 64 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧
      TblsHeld p256 s [out, scratch, ret]
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 64 = encode Spec.P256.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 64 = List.replicate 64 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    ∀ c ∈ p256.combConsts, s₁.syms c.1 = s₂.syms c.1

end VG.Proof.Ecdsa.X86_64

end

end

/-!
# ECDSA over P-256 on x86-64: `Verified`

P-256 is a curve the proof supports (`p256_ok`, and `Law` for its group law,
its signed comb's tables (`p256_htop`) and `InvSounds` for its inversions,
which the registration file supplies: `Proof.P256.law` and the variant's
`inv`), so `sign_ok` gives the contract's
postcondition; the callee-saved registers are restored, `rsp` is never
written, and every store is to `out` or `scratch`, which the return address
is apart from (`abiPreserved`). Constant time by taint tracking with the
addresses of the comb's statics public (`taintSym`): the only branches are on
loop counters, and every address is an argument or the static's address
plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p256_nBits : 64 * p256.n ≤ Spec.Ecdsa.nBits p256.C := by
  show 256 ≤ Spec.P256.curve.n.log2 + 1
  have : 255 ≤ Spec.P256.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  omega_using [this]

/-- No bit of a hash of `32` bytes is dropped. -/
theorem p256_sh : p256.sh = 0 := by
  have h : 64 * 4 ≤ Spec.Ecdsa.nBits p256.C := p256_nBits
  show 8 * 32 - Spec.Ecdsa.nBits p256.C = 0; omega_using [h]

theorem p256_ok (hI : InvSounds) : CfgOk p256 where
  n0 := by decide
  n10 := by decide
  onG := Proof.P256.onCurve_G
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
  sh := by rw [p256_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ p256.C.p_ne_zero Proof.P256.p_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p256.C.n_ne_zero Proof.P256.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem p256_tbls : CombTbls p256 := ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

theorem p256_c0 : p256.hcombC0T p256HComb 2 2 = 13479973330436769029640167161636514720752401848517662473422308797783 := by
  decide +kernel

/-- The comb's first digit is at most `Σ_{j<7} 4^j = 5461` in size. -/
theorem p256_hDig_le (B : Nat) : -5461 ≤ hDig B 7 2 0 0 ∧ hDig B 7 2 0 0 ≤ 5461 := by
  have e0 := hEps_pm B ((0 * 7 + 0) * 2 + 0)
  have e1 := hEps_pm B ((0 * 7 + 1) * 2 + 0)
  have e2 := hEps_pm B ((0 * 7 + 2) * 2 + 0)
  have e3 := hEps_pm B ((0 * 7 + 3) * 2 + 0)
  have e4 := hEps_pm B ((0 * 7 + 4) * 2 + 0)
  have e5 := hEps_pm B ((0 * 7 + 5) * 2 + 0)
  have e6 := hEps_pm B ((0 * 7 + 6) * 2 + 0)
  simp only [hDig, isum]
  omega

/-- The comb's first digit `d` (of `B = k + c₀`, `c₀ = (2^256 - 1 - n) / 2`)
is `k` only for `k = 2731`, ... -/
theorem p256_lo : ∀ k < 5462, k ≠ 2731 →
    hDig (k + 13479973330436769029640167161636514720752401848517662473422308797783) 7 2 0 0 ≠ (k : Int) := by
  intro k _ h
  rw [← Int.sub_zero (k : Int)]
  exact firstDigit_ne 0 (fun d => d = 2731) (by decide +kernel) (by omega)

/-- ... and `k - n` only for `k = n - 2731`. -/
theorem p256_hi : ∀ j < 5462, j ≠ 2730 →
    hDig (Spec.P256.curve.n - 1 - j + 13479973330436769029640167161636514720752401848517662473422308797783) 7 2 0 0 ≠
      ((Spec.P256.curve.n - 1 - j : Nat) : Int) - Spec.P256.curve.n := by
  intro j hj h
  exact firstDigit_ne Spec.P256.curve.n (fun d => d = -2731) (by decide +kernel) (by
    have hn : 5462 < Spec.P256.curve.n := by decide +kernel
    omega)

/-- The last addition of the comb is of distinct points (`n ∤ k - d`, `d` its first digit) for
every `k < n` but `2731` and `n - 2731` (`p256_lo`, `p256_hi`). -/
theorem p256_safe : ∀ k < p256.C.n, (∀ f ∈ p256.hfix, f.1 ≠ k) →
    ¬ (p256.C.n : Int) ∣ ((k : Int) - hDig (k + p256.hcombC0T p256HComb 2 (Cfg.topTeeth p256HTop.2)) p256HComb.w 2 0 0) := by
  rw [show Cfg.topTeeth p256HTop.2 = 2 by decide, p256_c0]
  show ∀ k < Spec.P256.curve.n, (∀ f ∈ p256.hfix, f.1 ≠ k) →
    ¬ (Spec.P256.curve.n : Int) ∣
      ((k : Int) - hDig (k + 13479973330436769029640167161636514720752401848517662473422308797783) 7 2 0 0)
  intro k hk hfx ⟨m, hm⟩
  have hn : 10924 < Spec.P256.curve.n := by decide +kernel
  have h1 : k ≠ 2731 := fun e => hfx _ (List.mem_cons_self ..) e.symm
  have h2 : k ≠ Spec.P256.curve.n - 2731 := fun e => hfx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) e.symm
  obtain ⟨b1, b2⟩ := p256_hDig_le (k + 13479973330436769029640167161636514720752401848517662473422308797783)
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 0 with h | h
    · have : (Spec.P256.curve.n : Int) * m ≤ -(Spec.P256.curve.n : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (Int.natCast_nonneg Spec.P256.curve.n); omega
      omega
    · rcases Int.lt_or_le 1 m with h' | h'
      · have : (Spec.P256.curve.n : Int) * 2 ≤ (Spec.P256.curve.n : Int) * m :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
        omega
      · omega
  rcases hm01 with rfl | rfl
  · exact p256_lo k (by omega) h1 (by omega)
  · have e : Spec.P256.curve.n - 1 - (Spec.P256.curve.n - 1 - k) = k := by omega
    refine p256_hi (Spec.P256.curve.n - 1 - k) (by omega) (fun e' => h2 (by omega)) ?_
    rw [e]; omega

/-- The signed comb: 18 combs of 7 teeth and a top comb of 2, in 2 rounds, its tables
checked by `Proof.P256.hcomb7Rows`. -/
theorem p256_htop (hL : Law Spec.P256.curve) :
    HCombTBase p256 p256HComb 2 (Cfg.topTeeth p256HTop.2) p256HTop.2 (ptN Spec.P256.curve Proof.P256.hcomb7P) where
  hamb := by
    rw [p256HComb_len]
    exact hambOk_of_gRows (Proof.P256.hcomb7Rows hL) (nf := 18) (w := 7) (by decide) (by decide)
  top := by
    rw [p256HComb_len, show Cfg.topTeeth p256HTop.2 = 2 by decide]
    exact hRows_top hL (Proof.P256.hcomb7Rows hL) (nf := 18) (b := 126) (t := 2) (by decide) (by decide)
  s2 := rfl
  wb := by decide
  tb := by decide
  nc := by rw [p256HComb_len]; decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.P256.n_prime

/-- The scalars the comb's last addition fails for, with their `[k]G`. -/
theorem p256_fix (hL : Law Spec.P256.curve) :
    ∀ f ∈ p256.hfix, f.1 < p256.C.n ∧ f.2.1 < p256.C.p ∧ f.2.2 < p256.C.p ∧ mul f.1 (G p256.C) = ptN p256.C f.2 := by
  intro f hf
  simp only [Impl.Ecdsa.X86_64.p256, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P256.mul2731 hL⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P256.mulN2731 hL⟩

theorem p256_hN : Cfg.hcombNT p256HComb 2 (Cfg.topTeeth p256HTop.2) ≤ 64 * p256.n := by
  rw [show Cfg.topTeeth p256HTop.2 = 2 by decide]
  show 7 * 2 * p256HComb.tbl.length + 2 * 2 ≤ 256
  rw [p256HComb_len]

/-- `[k]G` is a call of `vg_p256_mul_base`, which calls its comb's addition and doubling
(`vg_p256_comb_madd`, `vg_p256_comb_dbl`): the signed comb with a top comb (`mulBaseT_ok`). -/
theorem p256_mulBase (hL : Law Spec.P256.curve) (hI : InvSounds) : MulBaseOkI p256 :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun _ d hd => by
    cases hd
    intro _ _ hs hmp hz hTM hout htop
    rw [mulBaseBody_top (st := 1) rfl rfl rfl rfl]
    obtain ⟨hT, ho⟩ := htop (n := p256HTop.1) (row := p256HTop.2) rfl
    exact mulBaseT_ok (c := p256) (d := p256HComb) (st := 2) (top := p256HTop) (p256_ok hI).toBaseCfgOk hL
      (p256_htop hL) p256_hN (p256_fix hL) p256_safe hs hmp hz hTM hout hT ho⟩

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre p256 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, held, fun r hr => ⟨(fit r hr).1, fun w hw => ?_⟩⟩
  rw [h2] at hw
  exact (fit r hr).2 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h <;> simp [h])

/-- The signature `code` of a curve `c` (P-256, with either multiplication) that
the proof supports, whose precondition the contract's gives (`hpre`), never
loading MXCSR, its calls, nested two deep, inlined (which its literal decides). -/
theorem sign_x86_of {c : Cfg} {code : Prog isa} (hc : CfgOk c) (hL : Law c.C) (hT : CombTbls c) (hmb : MulBaseOkI c)
    (hpre : ∀ s, signX86_64.pre s → Pre c s) (hpost : ∀ s s', SignPost c s s' → signX86_64.post s s')
    (hcode : code.inlineAll = signI c)
    (hnc : code.InlineOkN 2 = true) (hmx : code.allInstrs (fun i => !loadsMxcsr i) = true)
    (hfp : code.allInstrs (fun i => !Taint.clobbers i .rbp) = true)
    (hx : tailX code.inlineAll = true) (s : State) (hs : signX86_64.pre s) :
    ∃ t s', Exec isa code.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost'⟩ := sign_okI hc.toBaseCfgOk hL hT (hpre s hs) hmb
    (by rw [hcode] at hx; exact hx)
  rw [← hcode] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN hnc
  have F := (Exec.regions he (Code.noCalls_inlineAll hnc)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (Code.allInstrs_inlineAll hmx) he ⟨fun r hr => ?_, ?_⟩, hpost _ _ hpost'⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll hfp)) he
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

/-- `InlineOkN`, calls nested two deep (`vg_p256_mul_base` calls the comb's
addition and doubling), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signP256.InlineOkN 2 = true := by lit_decide

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll : signP256.inlineAll = signI p256 := by kernel_rfl

theorem sign_x86 (hL : Law Spec.P256.curve) (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signP256.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  sign_x86_of (p256_ok hI) hL p256_tbls (p256_mulBase hL hI) (fun _ => pre_of) (fun _ _ => id) sign_inlineAll
    sign_inlineOk (by lit_decide) (by lit_decide) (by lit_decide) s hs

/-- `signP256` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def signP256Erased : Prog isa := Code.erase signP256

materialize_shared signP256Erased

theorem sign_ct : ConstantTime isa signX86_64.pre signX86_64.pub signP256 :=
  VG.Taint.constantTime_mapBlocks (c' := signP256Erased) (taintSym_eraseInv ["VG_P256_COMB", "VG_P256_COMB_TOP"])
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
        · exact hsy _ (gtab_mem_consts (c := p256) rfl)
        · exact hsy _ (gtop_mem_consts (c := p256) rfl)⟩)
    rfl (by taint_decide)

/-- The output is apart from the calls' return addresses. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 64) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem signS_inlineOk : signP256S.InlineOkN 3 = true := by lit_decide

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 24 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.P256.curve)
    (hI : InvSounds) (s : State) (hs : signX86_64.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP256S s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) signS_inlineOk (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86 hL hI s hs;
      ⟨t, s', Proof.P256.X86_64.Shared.same signP256 _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP256` is. -/
theorem signS_ct (hL : Law Spec.P256.curve) (hI : InvSounds) :
    ConstantTime isa (signX86_64.clearN 3).pre signX86_64.pub signP256S :=
  ConstantTime.outlined (Code.OkN_succ sign_inlineOk) signS_inlineOk (Proof.P256.X86_64.Shared.same signP256) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86 hL hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64
