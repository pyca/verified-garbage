module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
import VerifiedGarbage.Proof.Secp256k1.Point
import VerifiedGarbage.Proof.Secp256k1.Prime
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulWin
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.Lit
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86_64
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Secp256k1.Point
meta import VerifiedGarbage.Proof.Secp256k1.Prime
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulWin
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.Lit
meta import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.Ecdsa.Secp256k1
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Ecdsa.Secp256k1
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Secp256k1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! ### `Ecdsa.X86_64.Secp256k1.Contract`, which only this module used -/

section

/-!
# ECDSA over secp256k1 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.Secp256k1.inst` for x86-64, by name:
`vg_ecdsa_secp256k1_sign(out = rdi, d = rsi, digest = rdx, k = rcx, scratch = r8)`,
the result in `eax`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.Secp256k1

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.Secp256k1.curve (ofBytes (bytesAt m d 32)) (hashToInt Spec.Secp256k1.curve (bytesAt m digest 32))
    (ofBytes (bytesAt m k 32))

def signX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 64⟩
    let d : Region := ⟨s.gpr .rsi, 32⟩
    let digest : Region := ⟨s.gpr .rdx, 32⟩
    let k : Region := ⟨s.gpr .rcx, 32⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 64 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match sig s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 64 = encode Spec.Secp256k1.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 64 = List.replicate 64 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8

end VG.Proof.Ecdsa.X86_64.Secp256k1

end

end

/-! # secp256k1 signing on x86-64: correctness, memory safety and constant time

`[k]G` is a call of `vg_secp256k1_mul`, by windows for `a = 0` (`gMulW_gMul`). Field and scalar
inversions use the existing divsteps implementation, instantiated with
kernel-checked primality certificates.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.Secp256k1

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem secp256k1_nBits : Spec.Ecdsa.nBits secp256k1.C = 256 := by
  show Spec.Secp256k1.curve.n.log2 + 1 = 256
  have h1 : 255 ≤ Spec.Secp256k1.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.Secp256k1.curve.n.log2 < 256 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- No bit of a hash of `32` bytes is dropped. -/
theorem secp256k1_sh : secp256k1.sh = 0 := by
  unfold Cfg.sh
  rw [secp256k1_nBits]
  rfl

theorem secp256k1_ok (hI : InvSounds) : BaseCfgOk secp256k1 where
  n0 := by decide
  n10 := by decide
  onG := Proof.Secp256k1.onCurve_G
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
  sh := by rw [secp256k1_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.Secp256k1.curve.p
    rw [show Spec.Secp256k1.curve.p = 115792089237316195423570985008687907853269984665640564039457584007908834671663 by decide +kernel]
    exact Proof.Secp256k1.prime_115792089237316195423570985008687907853269984665640564039457584007908834671663),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ secp256k1.C.n_ne_zero Proof.Secp256k1.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun h => by cases h
  comb_am3 := fun _ h => by cases h
  even _ := by decide

theorem secp256k1_tbls : CombTbls secp256k1 := ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

theorem pre_of {s : State} (h : signX86_64.pre s) : Pre secp256k1 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, by simp [TblsHeld, Cfg.combConsts, secp256k1, Abi.constsHeld, Abi.constRegions]⟩

/-- secp256k1's `a` is zero. -/
theorem secp256k1_a0 : A0 secp256k1.C := Fin.ext (by decide +kernel)

/-- `[k]G` and ECDH's `[k]P` are a call of `vg_secp256k1_mul`, by windows for
`a = 0` (`mulFnW_ok`): four words, `a = 0`, and the scalars' 256 bits. -/
theorem secp256k1_gMul (hL : Law Spec.Secp256k1.curve) (hI : InvSounds) :
    GMul secp256k1 secp256k1.callsMul (gMulW secp256k1) (gMulWW secp256k1) :=
  gMulW_gMul (secp256k1_ok hI) rfl hL (.inl ⟨rfl, secp256k1_a0⟩) (by decide)

theorem sign_checks : signSecp256k1.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested three deep (`vg_secp256k1_mul` calls `vg_secp256k1_add0`, which calls
`vg_secp256k1_mul_p`), checked once for every theorem that needs it. -/
theorem sign_inlineOk : signSecp256k1.InlineOkN 3 = true := Code.inlineOkN_of_B sign_checks

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll : signSecp256k1.inlineAll = signP secp256k1 (gMulW secp256k1) := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`tailX`). -/
private theorem sign_tailX : tailX signSecp256k1.inlineAll = true := by lit_decide

theorem sign_x86 (hL : Law Spec.Secp256k1.curve)
    (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signSecp256k1.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okP (secp256k1_ok hI) hL (secp256k1_gMul hL hI)
    (by have hx := sign_tailX; rw [sign_inlineAll] at hx; exact hx) (pre_of hs)
  rw [← sign_inlineAll] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk
  have hmx : signSecp256k1.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true :=
    Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks))
  have hfp := Code.clobbers_of_allInstrs (r := .rbp) (c := signSecp256k1.inlineAll)
    (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks)))
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -⟩ := hs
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

/-- `signSecp256k1` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def signSecp256k1Erased : Prog isa := Code.erase signSecp256k1

materialize_shared signSecp256k1Erased

theorem sign_ct : ConstantTime isa signX86_64.pre signX86_64.pub signSecp256k1 :=
  VG.Taint.constantTime_mapBlocks (c' := signSecp256k1Erased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5⟩ => Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0) rfl (by taint_decide)

/-- The output is apart from the calls' return addresses. -/
theorem post_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64.post s b) :
    signX86_64.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 64) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem signS_inlineOk : signSecp256k1S.InlineOkN 3 = true := by lit_decide

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 24 bytes below `rsp`. -/
theorem sign_call_x86 (hL : Law Spec.Secp256k1.curve) (hI : InvSounds) (s : State) (hs : signX86_64.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signSecp256k1S s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) signS_inlineOk (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86 hL hI s hs;
      ⟨t, s', Proof.Secp256k1.X86_64.Shared.same signSecp256k1 (fun _ h => absurd h List.not_mem_nil) _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signSecp256k1` is. -/
theorem signS_ct (hL : Law Spec.Secp256k1.curve) (hI : InvSounds) :
    ConstantTime isa (signX86_64.clearN 3).pre signX86_64.pub signSecp256k1S :=
  ConstantTime.outlined sign_inlineOk signS_inlineOk (Proof.Secp256k1.X86_64.Shared.same signSecp256k1 (fun _ h => absurd h List.not_mem_nil)) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86 hL hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64.Secp256k1
