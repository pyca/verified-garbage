module

import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
public import VerifiedGarbage.Proof.BrainpoolP320r1.HComb2
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTopL
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.BrainpoolP320r1.Point
import VerifiedGarbage.Proof.BrainpoolP320r1.Prime
import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Lit
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86_64
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.BrainpoolP320r1.Point
meta import VerifiedGarbage.Proof.BrainpoolP320r1.Prime
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Lit
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP320r1
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Spec.Ecdsa.BrainpoolP320r1
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
import VerifiedGarbage.Proof.BrainpoolP320r1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! ### `Ecdsa.X86_64.BrainpoolP320r1.Contract`, which only this module used -/

section

/-!
# ECDSA over brainpoolP320r1 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP320r1.inst` for x86-64, by name:
`vg_ecdsa_brainpoolp320r1_sign(out = rdi, d = rsi, digest = rdx, k = rcx, scratch = r8)`,
the result in `eax`, with the comb's tables (`brainpoolp320r1S.combConsts`, the
static `VG_BRAINPOOLP320R1_COMB`) readable where the calling convention says.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.BrainpoolP320r1

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.BrainpoolP320r1.curve (ofBytes (bytesAt m d 40)) (hashToInt Spec.BrainpoolP320r1.curve (bytesAt m digest 40))
    (ofBytes (bytesAt m k 40))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 80⟩
    let d : Region := ⟨s.gpr .rsi, 40⟩
    let digest : Region := ⟨s.gpr .rdx, 40⟩
    let k : Region := ⟨s.gpr .rcx, 40⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k] ++ Abi.constRegions (fun n => s.syms n) Impl.Ecdsa.X86_64.brainpoolp320r1S.combConsts ∧
      s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 80 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧
      TblsHeld Impl.Ecdsa.X86_64.brainpoolp320r1S s [out, scratch, ret]
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 80 = encode Spec.BrainpoolP320r1.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 80 = List.replicate 80 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    ∀ c ∈ Impl.Ecdsa.X86_64.brainpoolp320r1S.combConsts, s₁.syms c.1 = s₂.syms c.1

end VG.Proof.Ecdsa.X86_64.BrainpoolP320r1

end

end

/-! # brainpoolP320r1 signing on x86-64: correctness, memory safety and constant time

The general complete-addition ladder works for any `a`. Field and scalar
inversions use the existing divsteps implementation, instantiated with
kernel-checked primality certificates.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.BrainpoolP320r1

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp320r1_nBits : Spec.Ecdsa.nBits brainpoolp320r1.C = 320 := by
  show Spec.BrainpoolP320r1.curve.n.log2 + 1 = 320
  have h1 : 319 ≤ Spec.BrainpoolP320r1.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.BrainpoolP320r1.curve.n.log2 < 320 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- No bit of a hash of `40` bytes is dropped. -/
theorem brainpoolp320r1_sh : brainpoolp320r1.sh = 0 := by
  unfold Cfg.sh
  rw [brainpoolp320r1_nBits]
  rfl

theorem brainpoolp320r1_ok (hI : InvSounds) : BaseCfgOk brainpoolp320r1 where
  n0 := by decide
  n10 := by decide
  onG := Proof.BrainpoolP320r1.onCurve_G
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
  sh := by rw [brainpoolp320r1_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.BrainpoolP320r1.curve.p
    exact Proof.BrainpoolP320r1.p_prime),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ brainpoolp320r1.C.n_ne_zero Proof.BrainpoolP320r1.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun h => by cases h
  comb_am3 := fun _ h => by cases h
  even h := absurd h (by decide)

theorem brainpoolp320r1_tbls : CombTbls brainpoolp320r1 := ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

/-- ECDH's, verification's and the public key's `[k]G` is a call of
`vg_brainpoolp320r1_mul`, which calls no other function. -/
theorem brainpoolp320r1_mulBase : MulBaseOk brainpoolp320r1 :=
  ⟨fun h => absurd h (by decide), fun _ => ⟨.inr (.inr (.inr rfl)), fun h => absurd h (by decide), fun _ => rfl⟩, fun h => absurd h (by decide)⟩

theorem brainpoolp320r1S_sh : brainpoolp320r1S.sh = 0 := brainpoolp320r1_sh

/-- `brainpoolp320r1_ok` for the signature's configuration, which only declares
the comb's tables. -/
theorem brainpoolp320r1S_ok (hI : InvSounds) : BaseCfgOk brainpoolp320r1S where
  n0 := by decide
  n10 := by decide
  onG := Proof.BrainpoolP320r1.onCurve_G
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
  sh := by rw [brainpoolp320r1S_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.BrainpoolP320r1.curve.p
    exact Proof.BrainpoolP320r1.p_prime),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ brainpoolp320r1S.C.n_ne_zero Proof.BrainpoolP320r1.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun h => by cases h
  comb_am3 := fun _ h => by cases h
  even h := absurd h (by decide)

theorem brainpoolp320r1Comb_len : brainpoolp320r1Comb.tbl.length = 26 := by decide

theorem brainpoolp320r1S_c0 : brainpoolp320r1S.hcombC0T brainpoolp320r1Comb 2 4 =
    Proof.BrainpoolP320r1.hcomb2Offset := by
  decide +kernel

/-- The last addition is of distinct points: the first digit `d` (at most `1365`) is `k mod n`
for no `k < 1366` nor `n - k`. -/
theorem brainpoolp320r1S_safe : ∀ k < brainpoolp320r1S.C.n, ¬ (brainpoolp320r1S.C.n : Int) ∣
    ((k : Int) - hDig (k + brainpoolp320r1S.hcombC0T brainpoolp320r1Comb 2 4) brainpoolp320r1Comb.w 2 0 0) := by
  rw [brainpoolp320r1S_c0]
  exact Proof.BrainpoolP320r1.hcomb2Safe

/-- The signed comb: 26 combs of 6 teeth and a top comb of 4, in 2 rounds, its tables
checked by `Proof.BrainpoolP320r1.hcomb2Rows`. -/
theorem brainpoolp320r1S_htop (hL : Law Spec.BrainpoolP320r1.curve) :
    HCombTOk brainpoolp320r1S brainpoolp320r1Comb 2 4 brainpoolp320r1Top.2
      (ptN Spec.BrainpoolP320r1.curve Proof.BrainpoolP320r1.hcomb2P) where
  hamb := by
    rw [brainpoolp320r1Comb_len]
    exact hambOk_of_gRows (Proof.BrainpoolP320r1.hcomb2Rows hL) (nf := 26) (w := 6) (by decide) (by decide)
  top := by
    rw [brainpoolp320r1Comb_len]
    exact hRows_top hL (Proof.BrainpoolP320r1.hcomb2Rows hL) (nf := 26) (b := 156) (t := 4) (by decide) (by decide)
  s2 := rfl
  wb := by decide
  tb := by decide
  nc := by rw [brainpoolp320r1Comb_len]; decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.BrainpoolP320r1.n_prime
  safe := brainpoolp320r1S_safe

/-- The comb's rounds write no `xmm8`, where they count, but where they count it down. -/
theorem brainpoolp320r1S_x8 : roundsKeep8 (brainpoolp320r1S.combCfgGT brainpoolp320r1Comb 2) ((brainpoolp320r1S.combCfgGT brainpoolp320r1Comb 2).topCfg 2 4 brainpoolp320r1Top.1) 2 = true := by
  lit_decide

/-- `[k]G` from slot `src` by the comb with a top comb. -/
theorem brainpoolp320r1S_src (hI : InvSounds) (hL : Law Spec.BrainpoolP320r1.curve) {src : Nat} (hsrc : src < 45)
    (hsT : src ≠ TMP) :
    GMulSrc brainpoolp320r1S (.seq (brainpoolp320r1S.hPrepT brainpoolp320r1Comb 2 4 (brainpoolp320r1S.sl src))
      (brainpoolp320r1S.gMulGTL brainpoolp320r1Comb 2 4 brainpoolp320r1Top.1)) src :=
  gMulHTL_src (brainpoolp320r1S_ok hI) hL (brainpoolp320r1S_htop hL) rfl rfl brainpoolp320r1S_x8 hsrc hsT

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre brainpoolp320r1S s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, held, fun r hr => ⟨(fit r hr).1, fun w hw => ?_⟩⟩
  rw [h2] at hw
  exact (fit r hr).2 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h <;> simp [h])

theorem sign_checks : signBrainpoolP320r1.InlineOkNB 2 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested two deep (`vg_brainpoolp320r1_add_complete` calls
`vg_brainpoolp320r1_mul_p`), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signBrainpoolP320r1.InlineOkN 2 = true := Code.inlineOkN_of_B sign_checks

/-- The signature inlined at every depth is `signGW` with the comb inline,
the code the proofs run. -/
private theorem sign_inlineAll : signBrainpoolP320r1.joinCalls.inlineAll =
    (brainpoolp320r1S.signGW (.seq (brainpoolp320r1S.hPrepT brainpoolp320r1Comb 2 4 (brainpoolp320r1S.sl K))
      (brainpoolp320r1S.gMulGTL brainpoolp320r1Comb 2 4 brainpoolp320r1Top.1))).inline := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`tailX`). -/
private theorem sign_tailX : tailX signBrainpoolP320r1.joinCalls.inlineAll = true := by lit_decide

theorem sign_x86 (hL : Law Spec.BrainpoolP320r1.curve)
    (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signBrainpoolP320r1.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := signGM_ok (brainpoolp320r1S_ok hI) hL
    (brainpoolp320r1S_src hI hL (by decide) (by decide))
    (signTail_of_tailX (sign_inlineAll ▸ sign_tailX)) (pre_of hs)
  replace he := SameRuns.of_joinCalls sign_inlineAll _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk
  have hmx : signBrainpoolP320r1.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true :=
    Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks))
  have hfp := Code.clobbers_of_allInstrs (r := .rbp) (c := signBrainpoolP320r1.inlineAll)
    (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks)))
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk)).2.2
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

/-- `signBrainpoolP320r1` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def signBrainpoolP320r1Erased : Prog isa := Code.erase signBrainpoolP320r1

materialize_shared signBrainpoolP320r1Erased

theorem sign_ct : ConstantTime isa signX86_64.pre signX86_64.pub signBrainpoolP320r1 :=
  VG.Taint.constantTime_mapBlocks (c' := signBrainpoolP320r1Erased)
    (taintSym_eraseInv ["VG_BRAINPOOLP320R1_COMB", "VG_BRAINPOOLP320R1_COMB_TOP"])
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
        · exact hsy _ (gtab_mem_consts (c := brainpoolp320r1S) rfl)
        · exact hsy _ (gtop_mem_consts (c := brainpoolp320r1S) rfl)⟩)
    rfl (by taint_decide)

/-- The output is apart from the calls' return address. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 80) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem signS_inlineOk : signBrainpoolP320r1S.InlineOkN 2 = true := by lit_decide

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 16 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.BrainpoolP320r1.curve) (hI : InvSounds) (s : State) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signBrainpoolP320r1S s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) signS_inlineOk (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86 hL hI s hs;
      ⟨t, s', (Proof.BrainpoolP320r1.X86_64.Shared.same signBrainpoolP320r1) _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signBrainpoolP320r1` is. -/
theorem signS_ct (hL : Law Spec.BrainpoolP320r1.curve) (hI : InvSounds) :
    ConstantTime isa (signX86_64.clearN 2).pre signX86_64.pub signBrainpoolP320r1S :=
  ConstantTime.outlined sign_inlineOk signS_inlineOk (Proof.BrainpoolP320r1.X86_64.Shared.same signBrainpoolP320r1) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86 hL hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct _ _ _ _ _ _ h₁.1 h₂.1

/-! ## The comb's tables -/

/-- The words of the comb's tables: the full combs' (`VG_BRAINPOOLP320R1_COMB`) and the top
comb's (`VG_BRAINPOOLP320R1_COMB_TOP`). -/
abbrev brainpoolp320r1W : List (BitVec 64) :=
  Impl.Ecdsa.X86_64.brainpoolp320r1S.combWords Impl.Ecdsa.X86_64.brainpoolp320r1Comb
abbrev brainpoolp320r1TW : List (BitVec 64) :=
  tcombWords 5 Impl.Ecdsa.X86_64.brainpoolp320r1S.R Spec.BrainpoolP320r1.curve.p [Impl.Ecdsa.X86_64.brainpoolp320r1Top.2]

theorem brainpoolp320r1_combConsts : Impl.Ecdsa.X86_64.brainpoolp320r1S.combConsts =
    [("VG_BRAINPOOLP320R1_COMB", brainpoolp320r1W), ("VG_BRAINPOOLP320R1_COMB_TOP", brainpoolp320r1TW)] := rfl

/-- `brainpoolp320r1W` has `26 · 32 · 10` words. -/
theorem brainpoolp320r1W_length : brainpoolp320r1W.length = 8320 :=
  (Proof.Weierstrass.tcombWords_length (n := 5) (R := Impl.Ecdsa.X86_64.brainpoolp320r1S.R) (p := Spec.BrainpoolP320r1.curve.p)
    (H := 32) (tbl := Impl.Ecdsa.X86_64.brainpoolp320r1Comb.tbl) brainpoolp320r1Comb_len (by decide)).trans rfl

/-- `brainpoolp320r1TW` has `8 · 10` words. -/
theorem brainpoolp320r1TW_length : brainpoolp320r1TW.length = 80 :=
  (Proof.Weierstrass.tcombWords_length (n := 5) (R := Impl.Ecdsa.X86_64.brainpoolp320r1S.R) (p := Spec.BrainpoolP320r1.curve.p)
    (H := 8) (J := 1) (tbl := [Impl.Ecdsa.X86_64.brainpoolp320r1Top.2]) rfl (by decide)).trans rfl

/-- The memory of the contracts' witnesses: the full combs' table at `0x100000`, the top
comb's at `0x200000` (irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def brainpoolp320r1SatMem : Mem :=
  constMem2 0x100000 brainpoolp320r1W 0x200000 brainpoolp320r1TW

theorem brainpoolp320r1SatMem_held : ∀ i < brainpoolp320r1W.length,
    brainpoolp320r1SatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp320r1W.getD i 0 := by
  unfold brainpoolp320r1SatMem
  exact constMem2_held₁ _ _ _ _ (by rw [brainpoolp320r1W_length]; decide) (by rw [brainpoolp320r1TW_length]; decide)

theorem brainpoolp320r1SatMem_heldT : ∀ i < brainpoolp320r1TW.length,
    brainpoolp320r1SatMem.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp320r1TW.getD i 0 := by
  unfold brainpoolp320r1SatMem
  exact constMem2_held₂ _ _ _ _ (by rw [brainpoolp320r1TW_length]; decide)

end VG.Proof.Ecdsa.X86_64.BrainpoolP320r1
