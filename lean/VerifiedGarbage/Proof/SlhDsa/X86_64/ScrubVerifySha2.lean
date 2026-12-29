module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifySha2
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerify
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA (SHA2) on x86-64: what verification's cleanup needs

`verify` over a variant `V` (`Sha2Impl`) never writes `rsp` but in its frame
(`verify2_spSafe`); the entry that calls it as shared code
(`SharedSha2.lean`) uses this.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.VerifyTop

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Proof.SlhDsa.X86_64.KeyGen (spSafe_of_nosp)
open VG.Proof.SlhDsa.X86_64.SignTop (upd_side fin_side init_side)

/-- `Code.all` of SHA2's `verify`, from that of the code it calls and of its own code. -/
theorem verify2_codeAll {p : Params} {f : Impl.SlhDsa.X86_64.Sha2.Fns} {gv : Impl.SlhDsa.X86_64.Verify.VFns}
    (P : Instr → Bool) (hT : f.t4.all P = true) (hT1 : gv.t1.all P = true) (hV : gv.chains.all P = true)
    (hC : f.cCode.all P = true) (hI : f.hs.initC.all P = true)
    (hU : f.hs.updC.all P = true) (hF : f.hs.finC.all P = true)
    (hB : (Impl.SlhDsa.X86_64.Sha2.verify p (stub2 f) { gv with t1 := .block [], chains := .block [] }).all P = true) :
    (Impl.SlhDsa.X86_64.Sha2.verify p f gv).all P = true := by
  simp only [Impl.SlhDsa.X86_64.Sha2.verify, Impl.SlhDsa.X86_64.Verify.verifyWith,
    Impl.SlhDsa.X86_64.Sha2.verifyBody, Impl.SlhDsa.X86_64.Verify.verifyTail, Impl.SlhDsa.X86_64.Sha2.hashD,
    Impl.SlhDsa.X86_64.Sha2.hashM, Impl.SlhDsa.X86_64.Sha2.sPieces, Impl.SlhDsa.X86_64.Sha2.sInit,
    Impl.SlhDsa.X86_64.Sha2.sUpd, Impl.SlhDsa.X86_64.Sha2.sFin,
    Impl.SlhDsa.X86_64.Verify.layerBody, Impl.SlhDsa.X86_64.Verify.forsPk, Impl.SlhDsa.X86_64.Verify.forsGroup,
    Impl.SlhDsa.X86_64.Verify.forsLeaves, Impl.SlhDsa.X86_64.Verify.forsUp, Impl.SlhDsa.X86_64.Verify.forsUpLane, Impl.SlhDsa.X86_64.Verify.overLanes,
    Impl.SlhDsa.X86_64.Fors.pkFors, Impl.SlhDsa.X86_64.Verify.xmssPk, Impl.SlhDsa.X86_64.Verify.wotsPk, Impl.SlhDsa.X86_64.Verify.pathBody,
    Impl.SlhDsa.X86_64.thashCall, Code.all, List.all_nil, Bool.and_true, Bool.true_and,
    Bool.and_eq_true] at hB ⊢
  simp only [hT, hT1, hV, hC, hI, hU, hF, true_and, and_true]
  exact hB

theorem verify2_own_wsp {f : Impl.SlhDsa.X86_64.Sha2.Fns} {gv : Impl.SlhDsa.X86_64.Verify.VFns} :
    (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (stub2 f) { gv with t1 := .block [], chains := .block [] }).all (fun i => !isa.writesSp i) = true := by
  kernel_rfl

theorem init_nm : Impl.Sha256.X86_64.Stream.init.allInstrs (fun i => !loadsMxcsr i) = true := by
  rw [Code.allInstrs_eq]; kernel_rfl

/-- SHA2's `verify` over the variant `V` never writes `rsp` but in its frame's push and pop. -/
theorem verify2_spSafe (V : Sha2Impl) (set : String) :
    (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s set) (V.vfns sha2_128s set).toVFns).all
      (fun i => !isa.writesSp i) = true := by
  have hH := (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream
  exact verify2_codeAll _ (spSafe_of_nosp V.T.nosp) (spSafe_of_nosp V.T1.nosp)
    (spSafe_of_nosp (V.vfns_ok set (st := 40) (by decide) (by decide)).chains.nosp) V.C.spSafe (spSafe_of_nosp hH.initSp) (spSafe_of_nosp hH.updSp)
    (spSafe_of_nosp hH.finSp) verify2_own_wsp

end VG.Proof.SlhDsa.X86_64.VerifyTop
