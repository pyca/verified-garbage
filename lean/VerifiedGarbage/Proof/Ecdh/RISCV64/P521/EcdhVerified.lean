module

public import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.Exchange
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.RISCV64.Scrub
public import VerifiedGarbage.Impl.Ecdh.P521.RISCV64
import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.EcdhLit
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.Exchange
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Spec.EcKey.P521
meta import VerifiedGarbage.Spec.Ecdh.Generic
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.EcdhLit
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.MulVerified
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.MulVerified
import VerifiedGarbage.Proof.Weierstrass.RISCV64.P521Field.Verified
public import VerifiedGarbage.Spec.Ecdh.P521
public import VerifiedGarbage.Proof.Ecdh.Widen
meta import VerifiedGarbage.Proof.Weierstrass.RISCV64.P521Field.Verified
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
meta import VerifiedGarbage.Proof.EcKey.RISCV64.Scrub
meta import VerifiedGarbage.Impl.Ecdh.P521.RISCV64
meta import VerifiedGarbage.Spec.Ecdh.P521

/-!
# ECDH over P-521 on RISC-V: `Verified`

`ecdh_rv` with the function's constant time, by taint tracking (only the
pointers, in `a0`–`a3`, public: every address is a pointer plus a constant,
and the only branches are the callees' loops, on their counters).
-/

@[expose] public section

-- `p`, below `2^521`, is evaluated.
set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdh.RISCV64.P521

open VG VG.RISCV64 VG.Impl.Ecdh.RISCV64 VG.Proof.Ecdsa.RISCV64.P521

theorem ecdh_ct : ConstantTime isa ecdhRV.pre ecdhRV.pub ecdhP521 :=
  VG.Taint.constantTime_of_exists (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
    (fun _ _ _ _ ⟨hsp, h0, h1, h2, h3⟩ => ⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3⟩)
    (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P521.mulSum, VG.Proof.Weierstrass.RISCV64.P521Field.mulASum,
      VG.Proof.Weierstrass.RISCV64.P521Field.addASum, VG.Proof.Weierstrass.RISCV64.P521Field.subASum])

/-- A state satisfying the precondition. -/
def ecdhSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x3000 | .a3 => 0x8000 | _ => 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x2000, 66⟩, ⟨0x3000, 133⟩]
  wr := [⟨0x1000, 66⟩, ⟨0x8000, 8192⟩]

theorem ecdh_verified8 (hL : VG.Proof.Weierstrass.Law W) :
    Verified RISCV64.target ecdhP521 (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi) :=
  Verified.of_correct (ecdh_rv hL) ecdh_ct
    { pre := by
        sig_implies_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs]
        show match ex s.mem (s.gpr .a1) (s.gpr .a2) with
          | some z => BitVec.setWidth 32 (s'.gpr .a0) = 1 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = z
          | none => BitVec.setWidth 32 (s'.gpr .a0) = 0 ∧
            Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = List.replicate 66 0
        have h' : match ex s.mem (s.gpr .a1) (s.gpr .a2) with
            | some z => s'.gpr .a0 = 1 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = z
            | none => s'.gpr .a0 = 0 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = List.replicate 66 0 := h
        revert h'
        generalize ex s.mem (s.gpr .a1) (s.gpr .a2) = q
        rcases q with _ | z <;> exact fun h => ⟨by rw [h.1]; rfl, h.2⟩
      pub := by
        sig_implies_pub [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs]
      sat := by
        sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs] [ecdhSat] using ecdhSat }

/-! ## With `vg_ecdh_p521`'s working space -/

/-- The calling convention keeps all but the writable regions of a state
that permits writing other regions. -/
theorem narrows : Proof.Ecdh.Narrows RISCV64.abi (fun s r w => s.withRegions r w) (·.rd) where
  rd _ _ := rfl
  wr _ _ _ := rfl
  mem _ _ _ := rfl
  ret _ _ _ := rfl
  args ws f h s r w := by
    simp only [RISCV64.abi] at h
    split at h
    · cases h; rfl
    split at h
    · cases h; rfl
    · cases h
  len ws f h s := by
    simp only [RISCV64.abi] at h
    split at h
    · cases h
      simp only [List.length_map, List.length_take, RISCV64.argRegs, List.length_cons, List.length_nil] at *
      omega
    split at h
    · cases h
      simp only [List.length_map, List.length_append, List.length_range, RISCV64.argRegs, List.length_cons,
        List.length_nil] at *
      omega
    · cases h
  argArea _ _ _ _ := rfl
  reserved _ _ _ _ := rfl
  wf _ _ _ _ _ h := h
  pub _ _ _ _ _ _ h := h
  sym f h s r w := by
    simp only [RISCV64.abi, Option.some.injEq] at h
    subst h
    rfl

/-- A state satisfying the precondition with `vg_ecdh_p521`'s working space. -/
def ecdhSatW : State := { ecdhSat with wr := [⟨0x1000, 66⟩, ⟨0x8000, 16384⟩] }

theorem satW : ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi 0
    Spec.Ecdh.P521.scratchWords).pre s := by
  sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, RISCV64.abi,
    RISCV64.argRegs, ecdhSatW, ecdhSat] [ecdhSatW, ecdhSat] using ecdhSatW

theorem ecdh_verified (hL : VG.Proof.Weierstrass.Law W) :
    Verified RISCV64.target ecdhP521 (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi 0
      Spec.Ecdh.P521.scratchWords) :=
  Verified.widen (ecdh_verified8 hL) (fun s => Proof.Ecdh.narrowWr Spec.EcKey.scratchWords s.wr)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).2)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).1)
    (fun _ _ _ h => Proof.Ecdh.post_narrow narrows h)
    (fun _ _ _ _ h => Proof.Ecdh.pub_narrow narrows h) satW

/-- `vg_ecdh_p521` as emitted, cleanup included (`Impl.Ecdh.RISCV64.Fn.exchangeP521`),
meets its contract in constant time and returns without secret residue. -/
theorem exchange_scrubbed (hL : VG.Proof.Weierstrass.Law W) :
    VerifiedScrubbed RISCV64.target Impl.Ecdh.RISCV64.Fn.exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi 0 Spec.Ecdh.P521.scratchWords) 32 :=
  RISCV64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P521.exchangeApi) (W := 0)
    { code := ecdhP521, verified := ecdh_verified hL }
    (EcKey.RISCV64.Scrub.exchangeOut _ _ [] Spec.Ecdh.P521.scratchWords) (by dsimp only; lit_decide)

end VG.Proof.Ecdh.RISCV64.P521
