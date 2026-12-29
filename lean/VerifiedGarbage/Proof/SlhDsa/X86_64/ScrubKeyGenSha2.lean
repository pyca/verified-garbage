module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChains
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
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# SLH-DSA (SHA2) on x86-64: the variants, and what key generation's cleanup needs

A variant of the SHA2 parameter sets' functions (`Sha2Impl`): an
implementation of SHA2's `thash4`, one of `wotsLeaves4` and one of SHA-256's compression function,
whose code the cleanup of their callers can take at the variant's level. Key
generation over a variant never writes `rsp` (`keyGen_nosp`); the entry that
calls it as shared code (`SharedSha2.lean`) uses this.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64
open VG.Spec.SlhDsa (sha2_128s)

/-- What the cleanup needs of code that uses no stack, with stack to spare. -/
theorem calleeSide_mono {c : Prog isa} {k n : Nat} (h : X86_64.Scrub.calleeSide c k 0 = true) :
    X86_64.Scrub.calleeSide c k n = true := by
  rw [X86_64.Scrub.calleeSide_eq] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨by omega, h.1.2⟩, h.2⟩

/-- What the code that calls `thash4`, `wotsLeaves4` and the leaves of a
subtree of FORS may use of the stack
in each, by its name in a stub (`KeyGenSha2.stubFns`). -/
def Sha2Impl.room (f : String) : Nat := if f = "w" ∨ f = "v" then 24 else 16

/-- A variant of SLH-DSA-SHA2-128s's functions: the suffix of its functions'
names, the level of its vector instructions, its `thash4`, its `wotsLeaves4`
and leaves of a subtree of FORS over that `thash4` by a name, and the compression function its hashes of the
key and the message call. -/
structure Sha2Impl where
  sfx : String
  level : Impl.Scrub.X86_64.VecLevel
  T : Thash4Impl .sha2 16
  /-- What the cleanup of a function that calls it needs of each function's
  code, at `level`. -/
  t4side : X86_64.Scrub.calleeSide T.code level.level 16 = true
  /-- The suffix of the name of `wots`, which differs only where its code
  over the same `thash4` does. -/
  wsfx : String
  wots : String → Prog isa
  W : ∀ name, Wots4.WotsFn sha2_128s T (wots name)
  wside : ∀ name, X86_64.Scrub.calleeSide (wots name) level.level (Sha2Impl.room "w") = true
  /-- The suffix of the name of `leaves`, which differs only where its code
  over the same `thash4` does. -/
  lsfx : String
  leaves : String → Prog isa
  Lv : ∀ name, Fors.LeavesFn sha2_128s T (leaves name)
  lside : ∀ name, X86_64.Scrub.calleeSide (leaves name) level.level (Sha2Impl.room "v") = true
  C : Proof.Sha256.X86_64.Compress
  hso : C.callee.so ≤ 560
  side : X86_64.Scrub.calleeSide C.callee.code level.level 0 = true
  /-- `thash1`, whose name ends as `thash4`'s. -/
  T1 : Thash1Impl .sha2 16
  t1side : X86_64.Scrub.calleeSide T1.code level.level 16 = true
  /-- The suffix of the name of `chains`. -/
  chsfx : String
  /-- The chains of a WOTS⁺ signature, over the `thash4` of a name. -/
  chains : String → Prog isa
  chainsOk : ∀ name {st : Nat}, 32 ≤ st → st < 2 ^ 62 → XmssCT.ChainsOk sha2_128s st (chains name)
  chainsDepth : ∀ name, (chains name).depth ≤ 3
  chside : ∀ name, X86_64.Scrub.calleeSide (chains name) level.level (Sha2Impl.room "w") = true

/-- The functions of the parameter set named `set` over the variant `V`. -/
abbrev Sha2Impl.fns (V : Sha2Impl) (p : Spec.SlhDsa.Params) (set : String) : Impl.SlhDsa.X86_64.Sha2.Fns :=
  Impl.SlhDsa.X86_64.Sha2.Fns.ofVariant p V.sfx V.T.sfx V.wsfx V.lsfx V.T.code V.wots V.leaves set V.C.callee.name V.C.callee.code
    (Proof.Pbkdf2.Md.X86_64.Sha256.hash V.C).stream

/-- The functions its verification calls besides those. -/
abbrev Sha2Impl.vfns (V : Sha2Impl) (p : Spec.SlhDsa.Params) (set : String) : Impl.SlhDsa.X86_64.Sha2.VFns :=
  Impl.SlhDsa.X86_64.Sha2.vfnsOf p (V.fns p set) set V.sfx V.T.sfx V.chsfx V.T1.code V.chains

/-- They are what `xmssPk`'s proofs need. -/
def Sha2Impl.vfns_ok (V : Sha2Impl) (set : String) {st : Nat} (hst : 40 ≤ st) (hs : st < 2 ^ 62) :
    XmssCT.PkFns sha2_128s st (V.vfns sha2_128s set).toVFns where
  T := V.T1
  ht := rfl
  hst := by have := V.T1.stack_le; omega
  chains := by
    obtain ⟨k, rfl⟩ : ∃ k, st = k + 8 := ⟨st - 8, by omega⟩
    exact (V.chainsOk _ (by omega) (by omega)).call (by decide) (by decide) (by decide) (by omega) (V.chainsDepth _) _

end VG.Proof.SlhDsa.X86_64

namespace VG.Proof.SlhDsa.X86_64.KeyGenSha2

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Proof.SlhDsa.X86_64.KeyGen (spSafe_of_nosp)

/-- Key generation never writes `rsp` itself. -/
theorem keyGen_nosp (V : Sha2Impl) (set : String) :
    NoSp (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s (V.fns sha2_128s set)) := by
  have hcode : Impl.SlhDsa.X86_64.Shake.xmssCode sha2_128s (V.fns sha2_128s set).toFns =
      Impl.SlhDsa.X86_64.Xmss.xmssTree (Wots4.L sha2_128s) sha2_128s.hp (V.fns sha2_128s set).t4name
        (V.fns sha2_128s set).wotsName (V.fns sha2_128s set).levelsName (V.fns sha2_128s set).wots V.T.code := rfl
  unfold Impl.SlhDsa.X86_64.Sha2.keyGen
  rw [hcode]
  refine Levels.nosp_seq (Wots4.nospB ?_) (Levels.nosp_seq (fun i hi => V.C.okS.nosp i hi)
    (Levels.nosp_seq (Wots4.nospB ?_) (Levels.nosp_seq (fun i hi => ?_) (Levels.nosp_block ?_))))
  · simp [Code.allInstrs_eq, instrs, Impl.SlhDsa.X86_64.Shake.seedCall, Impl.SlhDsa.X86_64.Sha2.midCall,
      Impl.SlhDsa.X86_64.Sha2.kgPro, Impl.SlhDsa.X86_64.Sha2.midPrep, Impl.SlhDsa.X86_64.Shake.kgSave,
      Impl.SlhDsa.X86_64.Shake.seedLanes, Impl.SlhDsa.X86_64.copyWords, List.all_flatMap, List.all_map,
      reduceClobbers, reduceDstOf]
  · simp [Code.allInstrs_eq, instrs, Impl.SlhDsa.X86_64.Shake.treeCall, Impl.SlhDsa.X86_64.Sha2.kgTree, Impl.SlhDsa.X86_64.Shake.treeLanes, Impl.SlhDsa.X86_64.setField,
      Impl.SlhDsa.X86_64.setFieldR, List.all_flatMap, reduceClobbers, reduceDstOf]
  · exact XmssTree.xmss_nosp sz_128s _ _ _ (V.W _).nosp V.T.nosp i hi
  · simp [Impl.SlhDsa.X86_64.Shake.writeKeys, Impl.SlhDsa.X86_64.Shake.kgRestore, Impl.SlhDsa.X86_64.copyWords,
      List.all_flatMap, List.all_map, reduceClobbers, reduceDstOf]
    decide

end VG.Proof.SlhDsa.X86_64.KeyGenSha2
