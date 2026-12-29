module

import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
public import VerifiedGarbage.Proof.BrainpoolP384r1.HComb2
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTopL
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.BrainpoolP384r1.Point
import VerifiedGarbage.Proof.BrainpoolP384r1.Prime
import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP384r1.Lit
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.X86_64
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.BrainpoolP384r1.Point
meta import VerifiedGarbage.Proof.BrainpoolP384r1.Prime
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP384r1.Lit
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP384r1
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Spec.Ecdsa.BrainpoolP384r1
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
import VerifiedGarbage.Proof.BrainpoolP384r1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! ### `Ecdsa.X86_64.BrainpoolP384r1.Contract`, which only this module used -/

section

/-!
# ECDSA over brainpoolP384r1 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP384r1.inst` for x86-64, by name:
`vg_ecdsa_brainpoolp384r1_sign(out = rdi, d = rsi, digest = rdx, k = rcx, scratch = r8)`,
the result in `eax`, with the comb's tables (`brainpoolp384r1S.combConsts`, the
static `VG_BRAINPOOLP384R1_COMB`) readable where the calling convention says.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.BrainpoolP384r1

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.BrainpoolP384r1.curve (ofBytes (bytesAt m d 48)) (hashToInt Spec.BrainpoolP384r1.curve (bytesAt m digest 48))
    (ofBytes (bytesAt m k 48))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 96⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let digest : Region := ⟨s.gpr .rdx, 48⟩
    let k : Region := ⟨s.gpr .rcx, 48⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k] ++ Abi.constRegions (fun n => s.syms n) Impl.Ecdsa.X86_64.brainpoolp384r1S.combConsts ∧
      s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧
      TblsHeld Impl.Ecdsa.X86_64.brainpoolp384r1S s [out, scratch, ret]
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 96 = encode Spec.BrainpoolP384r1.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 96 = List.replicate 96 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    ∀ c ∈ Impl.Ecdsa.X86_64.brainpoolp384r1S.combConsts, s₁.syms c.1 = s₂.syms c.1

end VG.Proof.Ecdsa.X86_64.BrainpoolP384r1

end

end

/-! # brainpoolP384r1 signing on x86-64: correctness, memory safety and constant time

The general complete-addition ladder works for any `a`. Field and scalar
inversions use the existing divsteps implementation, instantiated with
kernel-checked primality certificates.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.BrainpoolP384r1

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp384r1_nBits : Spec.Ecdsa.nBits brainpoolp384r1.C = 384 := by
  show Spec.BrainpoolP384r1.curve.n.log2 + 1 = 384
  have h1 : 383 ≤ Spec.BrainpoolP384r1.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.BrainpoolP384r1.curve.n.log2 < 384 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- No bit of a hash of `48` bytes is dropped. -/
theorem brainpoolp384r1_sh : brainpoolp384r1.sh = 0 := by
  unfold Cfg.sh
  rw [brainpoolp384r1_nBits]
  rfl

theorem brainpoolp384r1_ok (hI : InvSounds) : BaseCfgOk brainpoolp384r1 where
  n0 := by decide
  n10 := by decide
  onG := Proof.BrainpoolP384r1.onCurve_G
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
  sh := by rw [brainpoolp384r1_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.BrainpoolP384r1.curve.p
    exact Proof.BrainpoolP384r1.p_prime),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ brainpoolp384r1.C.n_ne_zero Proof.BrainpoolP384r1.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun h => by cases h
  comb_am3 := fun _ h => by cases h
  even _ := by decide

theorem brainpoolp384r1_tbls : CombTbls brainpoolp384r1 := ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

/-- ECDH's, verification's and the public key's `[k]G` is a call of
`vg_brainpoolp384r1_mul`, which calls no other function. -/
theorem brainpoolp384r1_mulBase : MulBaseOk brainpoolp384r1 :=
  ⟨fun h => absurd h (by decide), fun _ => ⟨.inr (.inl rfl), fun h => absurd h (by decide), fun _ => rfl⟩, fun h => absurd h (by decide)⟩

theorem brainpoolp384r1S_sh : brainpoolp384r1S.sh = 0 := brainpoolp384r1_sh

/-- `brainpoolp384r1_ok` for the signature's configuration, which only declares
the comb's tables. -/
theorem brainpoolp384r1S_ok (hI : InvSounds) : BaseCfgOk brainpoolp384r1S where
  n0 := by decide
  n10 := by decide
  onG := Proof.BrainpoolP384r1.onCurve_G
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
  sh := by rw [brainpoolp384r1S_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.BrainpoolP384r1.curve.p
    exact Proof.BrainpoolP384r1.p_prime),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ brainpoolp384r1S.C.n_ne_zero Proof.BrainpoolP384r1.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun h => by cases h
  comb_am3 := fun _ h => by cases h
  even _ := by decide

theorem brainpoolp384r1Comb_len : brainpoolp384r1Comb.tbl.length = 31 := by decide

theorem brainpoolp384r1S_c0 : brainpoolp384r1S.hcombC0T brainpoolp384r1Comb 2 6 =
    Proof.BrainpoolP384r1.hcomb2Offset := by
  decide +kernel

/-- The last addition is of distinct points: the first digit `d` (at most `1365`) is `k mod n`
for no `k < 1366` nor `n - k`. -/
theorem brainpoolp384r1S_safe : ∀ k < brainpoolp384r1S.C.n, ¬ (brainpoolp384r1S.C.n : Int) ∣
    ((k : Int) - hDig (k + brainpoolp384r1S.hcombC0T brainpoolp384r1Comb 2 6) brainpoolp384r1Comb.w 2 0 0) := by
  rw [brainpoolp384r1S_c0]
  exact Proof.BrainpoolP384r1.hcomb2Safe

/-- The signed comb: 31 combs of 6 teeth and a top comb of 6, in 2 rounds, its tables
checked by `Proof.BrainpoolP384r1.hcomb2Rows`. -/
theorem brainpoolp384r1S_htop (hL : Law Spec.BrainpoolP384r1.curve) :
    HCombTOk brainpoolp384r1S brainpoolp384r1Comb 2 6 brainpoolp384r1Top.2
      (ptN Spec.BrainpoolP384r1.curve Proof.BrainpoolP384r1.hcomb2P) where
  hamb := by
    rw [brainpoolp384r1Comb_len]
    exact hambOk_of_gRows (Proof.BrainpoolP384r1.hcomb2Rows hL) (nf := 31) (w := 6) (by decide) (by decide)
  top := by
    rw [brainpoolp384r1Comb_len]
    exact hRows_top hL (Proof.BrainpoolP384r1.hcomb2Rows hL) (nf := 31) (b := 186) (t := 6) (by decide) (by decide)
  s2 := rfl
  wb := by decide
  tb := by decide
  nc := by rw [brainpoolp384r1Comb_len]; decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.BrainpoolP384r1.n_prime
  safe := brainpoolp384r1S_safe

/-- The comb's rounds write no `xmm8`, where they count, but where they count it down. -/
theorem brainpoolp384r1S_x8 : roundsKeep8 (brainpoolp384r1S.combCfgGT brainpoolp384r1Comb 2) ((brainpoolp384r1S.combCfgGT brainpoolp384r1Comb 2).topCfg 2 6 brainpoolp384r1Top.1) 2 = true := by
  lit_decide

/-- `[k]G` from slot `src` by the comb with a top comb. -/
theorem brainpoolp384r1S_src (hI : InvSounds) (hL : Law Spec.BrainpoolP384r1.curve) {src : Nat} (hsrc : src < 45)
    (hsT : src ≠ TMP) :
    GMulSrc brainpoolp384r1S (.seq (brainpoolp384r1S.hPrepT brainpoolp384r1Comb 2 6 (brainpoolp384r1S.sl src))
      (brainpoolp384r1S.gMulGTL brainpoolp384r1Comb 2 6 brainpoolp384r1Top.1)) src :=
  gMulHTL_src (brainpoolp384r1S_ok hI) hL (brainpoolp384r1S_htop hL) rfl rfl brainpoolp384r1S_x8 hsrc hsT

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre brainpoolp384r1S s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, held, fun r hr => ⟨(fit r hr).1, fun w hw => ?_⟩⟩
  rw [h2] at hw
  exact (fit r hr).2 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h <;> simp [h])

theorem sign_checks : signBrainpoolP384r1.InlineOkNB 2 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested two deep (`vg_brainpoolp384r1_add_complete` calls
`vg_brainpoolp384r1_mul_p`), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signBrainpoolP384r1.InlineOkN 2 = true := Code.inlineOkN_of_B sign_checks

/-- The signature inlined at every depth is `signGW` with the comb inline,
the code the proofs run. -/
private theorem sign_inlineAll : signBrainpoolP384r1.joinCalls.inlineAll =
    (brainpoolp384r1S.signGW (.seq (brainpoolp384r1S.hPrepT brainpoolp384r1Comb 2 6 (brainpoolp384r1S.sl K))
      (brainpoolp384r1S.gMulGTL brainpoolp384r1Comb 2 6 brainpoolp384r1Top.1))).inline := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`tailX`). -/
private theorem sign_tailX : tailX signBrainpoolP384r1.joinCalls.inlineAll = true := by lit_decide

theorem sign_x86 (hL : Law Spec.BrainpoolP384r1.curve)
    (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signBrainpoolP384r1.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := signGM_ok (brainpoolp384r1S_ok hI) hL
    (brainpoolp384r1S_src hI hL (by decide) (by decide))
    (signTail_of_tailX (sign_inlineAll ▸ sign_tailX)) (pre_of hs)
  replace he := SameRuns.of_joinCalls sign_inlineAll _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk
  have hmx : signBrainpoolP384r1.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true :=
    Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks))
  have hfp := Code.clobbers_of_allInstrs (r := .rbp) (c := signBrainpoolP384r1.inlineAll)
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

/-- `signBrainpoolP384r1` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def signBrainpoolP384r1Erased : Prog isa := Code.erase signBrainpoolP384r1

materialize_shared signBrainpoolP384r1Erased

theorem sign_ct : ConstantTime isa signX86_64.pre signX86_64.pub signBrainpoolP384r1 :=
  VG.Taint.constantTime_mapBlocks (c' := signBrainpoolP384r1Erased)
    (taintSym_eraseInv ["VG_BRAINPOOLP384R1_COMB", "VG_BRAINPOOLP384R1_COMB_TOP"])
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
        · exact hsy _ (gtab_mem_consts (c := brainpoolp384r1S) rfl)
        · exact hsy _ (gtop_mem_consts (c := brainpoolp384r1S) rfl)⟩)
    rfl (by taint_decide)

/-- The output is apart from the calls' return address. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 96) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem signS_inlineOk : signBrainpoolP384r1S.InlineOkN 2 = true := by lit_decide

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 16 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.BrainpoolP384r1.curve) (hI : InvSounds) (s : State) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signBrainpoolP384r1S s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) signS_inlineOk (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86 hL hI s hs;
      ⟨t, s', (Proof.BrainpoolP384r1.X86_64.Shared.same signBrainpoolP384r1) _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signBrainpoolP384r1` is. -/
theorem signS_ct (hL : Law Spec.BrainpoolP384r1.curve) (hI : InvSounds) :
    ConstantTime isa (signX86_64.clearN 2).pre signX86_64.pub signBrainpoolP384r1S :=
  ConstantTime.outlined sign_inlineOk signS_inlineOk (Proof.BrainpoolP384r1.X86_64.Shared.same signBrainpoolP384r1) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86 hL hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct _ _ _ _ _ _ h₁.1 h₂.1

/-! ## The comb's tables -/

/-- The words of the comb's tables: the full combs' (`VG_BRAINPOOLP384R1_COMB`) and the top
comb's (`VG_BRAINPOOLP384R1_COMB_TOP`). -/
abbrev brainpoolp384r1W : List (BitVec 64) :=
  Impl.Ecdsa.X86_64.brainpoolp384r1S.combWords Impl.Ecdsa.X86_64.brainpoolp384r1Comb
abbrev brainpoolp384r1TW : List (BitVec 64) :=
  tcombWords 6 Impl.Ecdsa.X86_64.brainpoolp384r1S.R Spec.BrainpoolP384r1.curve.p [Impl.Ecdsa.X86_64.brainpoolp384r1Top.2]

theorem brainpoolp384r1_combConsts : Impl.Ecdsa.X86_64.brainpoolp384r1S.combConsts =
    [("VG_BRAINPOOLP384R1_COMB", brainpoolp384r1W), ("VG_BRAINPOOLP384R1_COMB_TOP", brainpoolp384r1TW)] := rfl

/-- `brainpoolp384r1W` has `31 · 32 · 12` words. -/
theorem brainpoolp384r1W_length : brainpoolp384r1W.length = 11904 :=
  (Proof.Weierstrass.tcombWords_length (n := 6) (R := Impl.Ecdsa.X86_64.brainpoolp384r1S.R) (p := Spec.BrainpoolP384r1.curve.p)
    (H := 32) (tbl := Impl.Ecdsa.X86_64.brainpoolp384r1Comb.tbl) brainpoolp384r1Comb_len (by decide)).trans rfl

/-- `brainpoolp384r1TW` has `32 · 12` words. -/
theorem brainpoolp384r1TW_length : brainpoolp384r1TW.length = 384 :=
  (Proof.Weierstrass.tcombWords_length (n := 6) (R := Impl.Ecdsa.X86_64.brainpoolp384r1S.R) (p := Spec.BrainpoolP384r1.curve.p)
    (H := 32) (J := 1) (tbl := [Impl.Ecdsa.X86_64.brainpoolp384r1Top.2]) rfl (by decide)).trans rfl

/-- The memory of the contracts' witnesses: the full combs' table at `0x100000`, the top
comb's at `0x200000` (irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def brainpoolp384r1SatMem : Mem :=
  constMem2 0x100000 brainpoolp384r1W 0x200000 brainpoolp384r1TW

theorem brainpoolp384r1SatMem_held : ∀ i < brainpoolp384r1W.length,
    brainpoolp384r1SatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp384r1W.getD i 0 := by
  unfold brainpoolp384r1SatMem
  exact constMem2_held₁ _ _ _ _ (by rw [brainpoolp384r1W_length]; decide) (by rw [brainpoolp384r1TW_length]; decide)

theorem brainpoolp384r1SatMem_heldT : ∀ i < brainpoolp384r1TW.length,
    brainpoolp384r1SatMem.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp384r1TW.getD i 0 := by
  unfold brainpoolp384r1SatMem
  exact constMem2_held₂ _ _ _ _ (by rw [brainpoolp384r1TW_length]; decide)

end VG.Proof.Ecdsa.X86_64.BrainpoolP384r1
