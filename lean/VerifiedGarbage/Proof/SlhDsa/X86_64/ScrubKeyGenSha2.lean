module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2CT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGen
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Variant
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha256
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA (SHA2) on x86-64: the variants, and key generation without secret residue

A variant of the SHA2 parameter sets' functions (`Sha2Impl`): an
implementation of SHA2's `thash4` and one of SHA-256's compression function,
whose code the cleanup of their callers can take at `thash4`'s level. Key
generation as emitted (`Impl.SlhDsa.X86_64.Fn.keyGenSha2`), over a variant,
with the 48 bytes below its stack pointer wiped, in a frame that saves `rbp`
(its contract's stack 56): its code is its code over
the stub `stubFns` (`ScrubKeyGenSha2Lit.lean`), with the variant's where it
calls them (`Fill`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64

/-- What the cleanup needs of code that uses no stack, with stack to spare. -/
theorem calleeSide_mono {c : Prog isa} {k n : Nat} (h : X86_64.Scrub.calleeSide c k 0 = true) :
    X86_64.Scrub.calleeSide c k n = true := by
  rw [X86_64.Scrub.calleeSide_eq] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨by omega, h.1.2⟩, h.2⟩

/-- A variant of SLH-DSA-SHA2-128s's functions: its `thash4` and the
compression function its hashes of the key and the message call. -/
structure Sha2Impl where
  T : Thash4Impl .sha2 16
  C : Proof.Sha256.X86_64.Compress
  hso : C.callee.so ≤ 560
  /-- What the cleanup of a function that calls it needs of the compression
  function's code, at `thash4`'s level. -/
  side : X86_64.Scrub.calleeSide C.callee.code T.level.level 0 = true

/-- The functions of the parameter set named `set` over the variant `V`. -/
abbrev Sha2Impl.fns (V : Sha2Impl) (p : Spec.SlhDsa.Params) (set : String) : Impl.SlhDsa.X86_64.Sha2.Fns :=
  Impl.SlhDsa.X86_64.Sha2.Fns.ofVariant p V.T.sfx V.T.code set V.C.callee.name V.C.callee.code
    (Proof.Pbkdf2.Md.X86_64.Sha256.hash V.C).stream

end VG.Proof.SlhDsa.X86_64

namespace VG.Proof.SlhDsa.X86_64.KeyGenSha2

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Proof.SlhDsa.X86_64.KeyGen (keyGenOut spSafe_of_nosp keyGen_saveFacts)

/-- Key generation never writes `rsp` itself. -/
theorem keyGen_nosp (V : Sha2Impl) (set : String) :
    NoSp (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s set)) := by
  have hcode : Impl.SlhDsa.X86_64.Shake.xmssCode sha2_128s (V.fns sha2_128s set).toFns =
      Impl.SlhDsa.X86_64.Xmss.xmssTree (Wots4.L sha2_128s) sha2_128s.hp (V.fns sha2_128s set).t4name
        (V.fns sha2_128s set).wotsName (V.fns sha2_128s set).levelsName V.T.code := rfl
  unfold Impl.SlhDsa.X86_64.Sha2.keyGen
  rw [hcode]
  refine Levels.nosp_seq (Levels.nosp_block ?_) (Levels.nosp_seq (fun i hi => V.C.okS.nosp i hi)
    (Levels.nosp_seq (Levels.nosp_block ?_) (Levels.nosp_seq (fun i hi => ?_) (Levels.nosp_block ?_))))
  · simp [Impl.SlhDsa.X86_64.Sha2.kgPro, Impl.SlhDsa.X86_64.Sha2.midPrep, Impl.SlhDsa.X86_64.Shake.kgSave,
      Impl.SlhDsa.X86_64.Shake.seedLanes, Impl.SlhDsa.X86_64.copyWords, List.all_flatMap, List.all_map,
      Taint.clobbers, Taint.dstOf]
  · simp [Impl.SlhDsa.X86_64.Sha2.kgTree, Impl.SlhDsa.X86_64.Shake.treeLanes, Impl.SlhDsa.X86_64.setField,
      Impl.SlhDsa.X86_64.setFieldR, List.all_flatMap, Taint.clobbers, Taint.dstOf]
  · exact XmssTree.xmss_nosp sz_128s _ _ _ V.T.nosp i hi
  · simp [Impl.SlhDsa.X86_64.Shake.writeKeys, Impl.SlhDsa.X86_64.Shake.kgRestore, Impl.SlhDsa.X86_64.copyWords,
      List.all_flatMap, List.all_map, Taint.clobbers, Taint.dstOf]
    decide

theorem keyGen_scrubbed_of (V : Sha2Impl) (module name set : String)
    {a : Prog isa} (ha : stubSide a VecLevel.sse.level (fun _ => 16) 48 [] = true)
    (hf : Fill V.T.level.level (fun _ => 16) a (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s set))) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.keyGenSha2 V.T.level sha2_128s (V.fns sha2_128s set))
      ((keyGenApi sha2_128s module name).contract X86_64.abi 56) 0 :=
  verifiedScrubbedAllFillS (api := keyGenApi sha2_128s module name)
    { suffix := V.T.sfx
      code := Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s set)
      verified := keyGen_verified V.T rfl V.hso V.C.okS V.C.mxcsr (by have := V.T.stack_le; omega) (by decide)
      spSafe := spSafe_of_nosp (keyGen_nosp V set) }
    V.T.level (keyGenOut sha2_128s 48) hf (by cases V.T.level <;> decide) (Nat.le_refl _) (ha := ha)
    (hsf := by exact keyGen_saveFacts sz_128s module name)

/-- `vg_slhdsa_sha2_128s_keygen` as emitted, over any variant `V`, meets its
contract in constant time and returns without secret residue. -/
theorem keyGen128s_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.keyGenSha2 V.T.level sha2_128s (V.fns sha2_128s "128s"))
      (keyGenSha2_128sApi.contract X86_64.abi 56) 0 := by
  have := V.T.side
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  exact keyGen_scrubbed_of V _ _ "128s" (a := stub128s) (by lit_decide) (by fill_calls)

theorem keyGen128s_spSafe (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Fn.keyGenSha2 V.T.level sha2_128s (V.fns sha2_128s "128s")).all
      (fun i => !isa.writesSp i) = true :=
  VG.X86_64.withSave_spSafe [.rbp] (scrubKs_spSafe (spSafe_of_nosp (keyGen_nosp V "128s")))

end VG.Proof.SlhDsa.X86_64.KeyGenSha2
