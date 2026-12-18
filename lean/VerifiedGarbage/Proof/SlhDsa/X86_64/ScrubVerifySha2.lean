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
# SLH-DSA (SHA2) on x86-64: verification without secret residue

`verify` over a variant `V` (`Sha2Impl`) meets `verifyContract` in constant
time (`verify2_verified`); as emitted (`Impl.SlhDsa.X86_64.Fn.verifySha2`),
with the 112 bytes below its stack pointer wiped and the registers cleared
at its `thash4`'s level, it returns without secret residue: its code is its
code over the stub `KeyGenSha2.stubFns` (`ScrubSha2Lit.lean`), with the
variant's where it calls them (`Fill`).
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
    (P : Instr → Bool) (hT : f.t4.all P = true) (hC : f.cCode.all P = true) (hI : f.hs.initC.all P = true)
    (hU : f.hs.updC.all P = true) (hF : f.hs.finC.all P = true)
    (hB : (Impl.SlhDsa.X86_64.Sha2.verify p (stub2 f) gv).all P = true) :
    (Impl.SlhDsa.X86_64.Sha2.verify p f gv).all P = true := by
  simp only [Impl.SlhDsa.X86_64.Sha2.verify, Impl.SlhDsa.X86_64.Verify.verifyWith,
    Impl.SlhDsa.X86_64.Sha2.verifyBody, Impl.SlhDsa.X86_64.Verify.verifyTail, Impl.SlhDsa.X86_64.Sha2.hashD,
    Impl.SlhDsa.X86_64.Sha2.hashM, Impl.SlhDsa.X86_64.Sha2.sPieces, Impl.SlhDsa.X86_64.Sha2.sInit,
    Impl.SlhDsa.X86_64.Sha2.sUpd, Impl.SlhDsa.X86_64.Sha2.sFin,
    Impl.SlhDsa.X86_64.Verify.layerBody, Impl.SlhDsa.X86_64.Verify.forsPk, Impl.SlhDsa.X86_64.Verify.forsGroup,
    Impl.SlhDsa.X86_64.Verify.forsLeaves, Impl.SlhDsa.X86_64.Verify.forsUp, Impl.SlhDsa.X86_64.Verify.forsUpLane,
    Impl.SlhDsa.X86_64.Fors.pkFors, Impl.SlhDsa.X86_64.Verify.xmssPk, Impl.SlhDsa.X86_64.Verify.chainGroup,
    Impl.SlhDsa.X86_64.Verify.chainRest,
    Impl.SlhDsa.X86_64.Verify.stepBody, Impl.SlhDsa.X86_64.Verify.wotsPk, Impl.SlhDsa.X86_64.Verify.pathBody,
    Impl.SlhDsa.X86_64.thashCall, Code.all, List.all_nil, Bool.and_true, Bool.and_eq_true] at hB ⊢
  simp only [hT, hC, hI, hU, hF, and_true]
  exact hB

theorem verify2_own_wsp {f : Impl.SlhDsa.X86_64.Sha2.Fns} {gv : Impl.SlhDsa.X86_64.Verify.VFns} :
    (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (stub2 f) gv).all (fun i => !isa.writesSp i) = true := by
  kernel_rfl

theorem init_nm : Impl.Sha256.X86_64.Stream.init.allInstrs (fun i => !loadsMxcsr i) = true := by
  rw [Code.allInstrs_eq]; kernel_rfl

/-- SHA2's `verify` over the variant `V` never writes `rsp` but in its frame's push and pop. -/
theorem verify2_spSafe (V : Sha2Impl) (set : String) :
    (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s set) (Impl.SlhDsa.X86_64.Sha2.vfnsOf set V.T.sfx)).all
      (fun i => !isa.writesSp i) = true := by
  have hH := (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream
  exact verify2_codeAll _ (spSafe_of_nosp V.T.nosp) V.C.spSafe (spSafe_of_nosp hH.initSp) (spSafe_of_nosp hH.updSp)
    (spSafe_of_nosp hH.finSp) verify2_own_wsp

/-- `verify` over the variant `V`, verified. -/
theorem verify2_verifiedV (V : Sha2Impl) (set : String) :
    Verified X86_64.target
      (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s set) (Impl.SlhDsa.X86_64.Sha2.vfnsOf set V.T.sfx))
      (verifyContract sha2_128s X86_64.abi 112) :=
  verify2_verified (st := 32) V.T rfl V.hso V.C.okS V.C.mxcsr (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).stream rfl
    (by show V.C.callee.so + 48 ≤ 1024; have := V.hso; omega) rfl rfl (fun _ => rfl) init_nm
    (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).updMx (Proof.Pbkdf2.Md.X86_64.Sha256.ok V.C).finMx _
    (by have := V.T.stack_le; omega) (by decide)

/-- `vg_slhdsa_sha2_128s_verify` as emitted, over any variant `V`, meets its
contract in constant time and returns without secret residue. -/
theorem verify2_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Fn.verifySha2 V.T.level sha2_128s (V.fns sha2_128s "128s")
        (Impl.SlhDsa.X86_64.Sha2.vfnsOf "128s" V.T.sfx))
      (verifySha2_128sApi.contract X86_64.abi 144) 32 := by
  have := V.T.side
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have := upd_side V.C.hso (nm := V.C.callee.name) V.side
  have := fin_side V.C.hso (nm := V.C.callee.name) V.side
  have := init_side V.T.level.level
  have hf : Fill V.T.level.level (fun _ => 16) SignTop.stubV2_128s
      (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s "128s")
        (Impl.SlhDsa.X86_64.Sha2.vfnsOf "128s" V.T.sfx)) := by fill_calls
  exact verifiedScrubbedAllFillA (api := verifySha2_128sApi)
    { suffix := V.T.sfx
      code := Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (V.fns sha2_128s "128s")
        (Impl.SlhDsa.X86_64.Sha2.vfnsOf "128s" V.T.sfx)
      verified := verify2_verifiedV V "128s"
      spSafe := verify2_spSafe V "128s" }
    V.T.level (ks := VecLevel.sse.level) (fun n => verifyOut sha2_128s n) hf (by cases V.T.level <;> decide)
    (Nat.le_refl _) (by exact verify_saveFacts (p := sha2_128s) (by decide) _ _) (ha := by lit_decide)

theorem verify2_spSafeFn (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Fn.verifySha2 V.T.level sha2_128s (V.fns sha2_128s "128s")
      (Impl.SlhDsa.X86_64.Sha2.vfnsOf "128s" V.T.sfx)).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (verify2_spSafe V "128s"))

end VG.Proof.SlhDsa.X86_64.VerifyTop
