module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignSha2
public import VerifiedGarbage.Proof.SlhDsa.X86.SignDet
public import VerifiedGarbage.Proof.SlhDsa.X86.Instances
public import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.MlKem.X86.Leaf
meta import VerifiedGarbage.Proof.SlhDsa.X86.SignSha2
meta import VerifiedGarbage.Proof.SlhDsa.X86.SignDet
meta import VerifiedGarbage.Proof.SlhDsa.X86.Instances
meta import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.MlKem.X86.Leaf

/-!
# SLH-DSA-SHA2-128s on x86 (32-bit): signing without secret residue

Signing (`Impl.SlhDsa.X86.FnSha2.signSha2`) and deterministic signing
(`signDeterministicSha2`) of SLH-DSA-SHA2-128s as emitted, over any
implementation `T` of SHA2's `thash4` and any backend `b` of SHA-256 (its
compression function, and its streaming functions for the hashes of the
message: `fnsOf`), meet their contracts in constant time and return without
secret residue (`signSha2_scrubbed`, `signDetSha2_scrubbed`). The checks the
kernel evaluates of signing's blocks for the parameter set (`checks`), a
state the precondition holds in, and what the cleanup needs of the code,
from a stub whose callees are empty frames of their stack (`FillB`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.SignSha2

open VG VG.X86 VG.X86.Scrub
open VG.Spec.SlhDsa
open VG.Proof.SlhDsa.X86.Sign
open VG.Impl.SlhDsa.X86.Fn (signDetBody)
open VG.Proof.MlKem.X86 (satState)
open VG.Proof.Sha256.X86.Variants (Backend hmacHash)
open VG.Proof.Pbkdf2.Stream.X86 (sha256H sha256OK)

/-- SHA2's functions of SLH-DSA-SHA2-128s named `set` over `T` and the
backend `b`. -/
abbrev fnsOf (T : Thash4Impl .sha2 16) (b : Backend) (set : String) : Impl.SlhDsa.X86.Sha2.Fns :=
  Impl.SlhDsa.X86.Sha2.Fns.ofVariant sha2_128s T.sfx T.code T.code1 set b.cmpN b.cmpC (sha256H b.stream)

/-! ## The blocks, and a state the precondition holds in -/

theorem checks : TT sha2_128s ∧ NB sha2_128s :=
  ⟨⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩,
    ⟨nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl), nospL (by kernel_rfl),
      nospL (by kernel_rfl)⟩⟩

theorem sign_sat : ∃ s, (signContract sha2_128s X86.abi 136).pre s := by
  refine ⟨signSat sha2_128s, ?_⟩
  sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, signSat, satState,
    signSatMem]

/-! ## Over any `thash4` and SHA-256 -/

theorem hyp (T : Thash4Impl .sha2 16) (b : Backend) (set : String) :
    Hyp2 sha2_128s (fnsOf T b set) (sha256H b.stream) (sha256OK b.stream) (T.stack + 72) (T.stack + 72) :=
  ⟨P2.sha2, checks.1, checks.2, InstSha2.fors_verified T set, InstSha2.fors_nosp T set,
    InstSha2.fors_stackUse T set, InstSha2.xmss_verified T set, InstSha2.xmss_nosp T set,
    InstSha2.xmss_stackUse T set, b.cmp, b.cmpSp, b.cmpStack, rfl, rfl, Nat.le_refl 160, rfl, rfl, fun _ => rfl,
    Proof.Pbkdf2.Stream.X86.sha256_initSp, b.stream.updSp, b.stream.finSp⟩

/-- `sign` over `T` and `b` meets `signContract` with 136 bytes of stack. -/
theorem sign_verified (T : Thash4Impl .sha2 16) (b : Backend) (set : String) :
    Verified X86.target (Impl.SlhDsa.X86.FnSha2.signCode sha2_128s (fnsOf T b set))
      (signContract sha2_128s X86.abi 136) := by
  have := InstSha2.stack_le T
  exact sign2_verified_of (hyp T b set) (by omega_arith) (by omega_arith) (by decide) (by decide) sign_sat

/-! ## What the cleanup needs of the code -/

/-- The functions signing calls, each an empty frame of the stack the
implementations may take: `thash4` (36), the compression function (0),
`update` and `finalize` (20). -/
def stubFns : Impl.SlhDsa.X86.Sha2.Fns :=
  Impl.SlhDsa.X86.Sha2.Fns.ofVariant sha2_128s "" (holeStub 36) (holeStub 36) "128s" "c" (holeStub 0)
    (hmacHash "" (holeStub 20) (holeStub 20))

def stubS : Prog isa := Impl.SlhDsa.X86.FnSha2.signCode sha2_128s stubFns

theorem sideS : scrubFSide stubS [] 136 = true := by lit_decide

/-- What the cleanup needs of signing's code over `T` and `b`, from the stub's. -/
theorem sign_side (T : Thash4Impl .sha2 16) (b : Backend) (set : String) :
    scrubFSide (Impl.SlhDsa.X86.FnSha2.signCode sha2_128s (fnsOf T b set)) [] 136 = true := by
  have hT : calleeSide T.code 36 = true := T.sideMax
  have hC : calleeSide b.cmpC 0 = true := calleeSide_of_eq b.cmpStack b.cmpScrub
  have hU : calleeSide b.stream.upd 20 = true := calleeSide_of_le b.stream.updSU b.updScrub
  have hF : calleeSide b.stream.fin 20 = true := calleeSide_of_le b.stream.finSU b.finScrub
  exact scrubFSide_of_fillB (a := stubS) (by unfold stubS stubFns; fillB_calls) sideS

/-! ## Signing as emitted -/

/-- The code as emitted never writes `esp` itself. -/
theorem signSha2_spSafe (T : Thash4Impl .sha2 16) (b : Backend) (set : String) :
    (Impl.SlhDsa.X86.FnSha2.signSha2 sha2_128s (fnsOf T b set)).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (writesSp_of_noSp (sign2_nosp (hyp T b set)))

/-- `vg_slhdsa_sha2_128s_sign` as emitted, over any implementation `T` of
`thash4` and any backend `b` of SHA-256, meets its contract in constant time
and returns without secret residue. -/
theorem signSha2_scrubbed (T : Thash4Impl .sha2 16) (b : Backend) (set : String) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.FnSha2.signSha2 sha2_128s (fnsOf T b set))
      (signSha2_128sApi.contract X86.abi 136) 32 :=
  verifiedScrubbedAll (api := signSha2_128sApi)
    { code := Impl.SlhDsa.X86.FnSha2.signCode sha2_128s (fnsOf T b set)
      verified := sign_verified T b set
      spSafe := writesSp_of_noSp (sign2_nosp (hyp T b set)) }
    (by exact signOut sha2_128s _) (sign_side T b set)

/-! ## Deterministic signing as emitted -/

/-- Signing as emitted uses at most 136 bytes of stack. -/
theorem fn_stackUse (T : Thash4Impl .sha2 16) (b : Backend) (set : String) :
    stackUse (Impl.SlhDsa.X86.FnSha2.signSha2 sha2_128s (fnsOf T b set)) ≤ 136 := by
  have h := (of_scrubFSide (sign_side T b set)).1
  have hw : stackUse (Impl.Scrub.X86.wipeBelow 136 : Prog isa) = 136 := by decide
  simp only [Impl.SlhDsa.X86.FnSha2.signSha2, Impl.Scrub.X86.scrubAll, stackUse, hw,
    Impl.SlhDsa.X86.FnSha2.stackSSha2, Nat.max_le]
  omega_arith

/-- What the cleanup of a function that calls signing's body needs of it. -/
theorem body_callee (T : Thash4Impl .sha2 16) (b : Backend) (set : String) :
    calleeSide (Impl.SlhDsa.X86.FnSha2.signCode sha2_128s (fnsOf T b set)) 136 = true := by
  obtain ⟨hs, ht, hm, -⟩ := of_scrubFSide (sign_side T b set)
  refine calleeSide_iff.mpr ⟨hs, (calleeOk_iff _).mpr ⟨?_, hm⟩⟩
  rw [← inames_nil_iff, inames_walk, List.eq_nil_iff_forall_not_mem]
  intro f hf
  have := List.all_eq_true.mp ht f hf
  simp [tableFns] at this

/-- The code of deterministic signing, with an empty body for signing's. -/
def stubD : Prog isa := signDetBody sha2_128s "f" (Impl.Scrub.X86.scrubAll 32 136 (holeStub 136))

theorem sideD : scrubFSide stubD [] 172 = true := by lit_decide

/-- What the cleanup needs of deterministic signing's code over `T` and `b`, from the stub's. -/
theorem det_side (T : Thash4Impl .sha2 16) (b : Backend) (set name : String) :
    scrubFSide (signDetBody sha2_128s name (Impl.SlhDsa.X86.FnSha2.signSha2 sha2_128s (fnsOf T b set))) [] 172 =
      true :=
  scrubFSide_of_fillB (FillB.frame _ _ (FillB.seq (FillB.refl _) (FillB.call _ _ (FillB.seq
    (FillB.hole (body_callee T b set)) (FillB.refl _))))) sideD

theorem det_sat : ∃ s, (signDeterministicContract sha2_128s X86.abi 172).pre s := by
  refine ⟨SignDet.detSat sha2_128s, ?_⟩
  sig_sat_check [signDeterministicContract, signDeterministicSig, X86.abi, X86.argSlots, X86.argVal,
    X86.argBytes, SignDet.detSat, satState, SignDet.detSatMem]

/-- The code as emitted never writes `esp` itself. -/
theorem signDetSha2_spSafe (T : Thash4Impl .sha2 16) (b : Backend) (set sfx : String) :
    (Impl.SlhDsa.X86.FnSha2.signDeterministicSha2 sha2_128s (fnsOf T b set) set sfx).all
      (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (writesSp_of_noSp (SignDet.body_noSp (noSp_of_all (signSha2_spSafe T b set))))

/-- `vg_slhdsa_sha2_128s_sign_deterministic` as emitted, calling
`vg_slhdsa_sha2_128s_sign{sfx}` as emitted, over any implementation `T` of
`thash4` and any backend `b` of SHA-256, meets its contract in constant time
and returns without secret residue. -/
theorem signDetSha2_scrubbed (T : Thash4Impl .sha2 16) (b : Backend) (set sfx : String) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.FnSha2.signDeterministicSha2 sha2_128s (fnsOf T b set) set sfx)
      (signDeterministicSha2_128sApi.contract X86.abi 172) 32 :=
  verifiedScrubbedAll (api := signDeterministicSha2_128sApi)
    { code := signDetBody sha2_128s s!"vg_slhdsa_sha2_{set}_sign{sfx}"
        (Impl.SlhDsa.X86.FnSha2.signSha2 sha2_128s (fnsOf T b set))
      verified := SignDet.signDet_verified_of (stack := 136) (signSha2_scrubbed T b set).verified
        (noSp_of_all (signSha2_spSafe T b set)) (fn_stackUse T b set) det_sat
      spSafe := writesSp_of_noSp (SignDet.body_noSp (noSp_of_all (signSha2_spSafe T b set))) }
    (by exact SignDet.signDetOut sha2_128s _) (det_side T b set _)

end VG.Proof.SlhDsa.X86.SignSha2
