module

-- separate module: SHA2's cleanups, over SHA2's sign and verify, which only the registration file imports

public import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifySha2
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubSign
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubVerify
public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignDet
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Shared
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.AArch64.ForsCTFin
import VerifiedGarbage.Proof.SlhDsa.AArch64.XmssCT
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA-SHA2-128s on AArch64: without secret residue

Key generation, signing and verification as emitted
(`Impl.SlhDsa.AArch64.Fn`), over a variant `V` (`Sha2Impl`: SHA2's
`thash4`, `wotsLeaves4` and the compression function of the hashes of the
message): as the SHAKE functions, entries that put the addresses of the variant's functions
in their frames and call code every variant shares (`Shared.lean`'s
`keyGen_gen`, `sign_gen`, `verify_gen` and `det_gen`, from the code with
direct calls). What the cleanups need of the code
(frames at most 48 bytes deep, no write of PSTATE.DIT) is evaluated by the
kernel of the code with `thash4`'s and `wotsLeaves4`'s calls holes and the
hashes of the message empty, whatever the names (`stubS_ok`, `stubV_ok`), and the hashes give it
of their own code, from the streaming functions' (`hashR_side`,
`hashD_side`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa

/-- An implementation of SLH-DSA-SHA2-128s: SHA2's `thash4`, `wotsLeaves4`
over it, and the compression function of SHA-256's streaming functions, which
hash the message. -/
structure Sha2Impl where
  T : Thash4Impl .sha2 16
  C : Proof.Sha256.AArch64.Compress
  /-- What frame records in the functions that call `C` need of its code. -/
  plain : Impl.Frame.AArch64.plain C.code .rust true = true
  /-- `wotsLeaves4`, over `T`. -/
  W : Wots4.WotsImpl sha2_128s
  /-- What the cleanup and the frame records of its callers need of its code. -/
  wSide : KeyGen.CalleeSide W.code

/-- The functions of the parameter set named `set` over the variant `V`. -/
abbrev Sha2Impl.fns (V : Sha2Impl) (set : String) : Impl.SlhDsa.AArch64.Sha2.Fns :=
  ⟨Impl.SlhDsa.AArch64.Shake.Fns.ofSha2 sha2_128s V.T.code V.T.t1 V.W.code
    (Impl.SlhDsa.AArch64.Thash4Sha2.prep Impl.SlhDsa.AArch64.Layout.oPkSeed V.C.name V.C.code) V.T.sfx set,
    Sign.hsOf V.C⟩

/-- `verify`'s functions besides `Fns`'s. -/
abbrev Sha2Impl.vfns (_V : Sha2Impl) (set : String) : Impl.SlhDsa.AArch64.Verify.VFns :=
  Impl.SlhDsa.AArch64.Sha2.vfnsOf set

/-- The functions key generation calls through the entry frame. -/
abbrev Sha2Impl.kgTargets (V : Sha2Impl) : List String :=
  Impl.SlhDsa.AArch64.Fn.keyGenTargetsSha2 (V.fns "128s") V.C.name

/-- The functions signing calls through the entry frame. -/
abbrev Sha2Impl.targets (V : Sha2Impl) : List String :=
  Impl.SlhDsa.AArch64.Fn.signTargetsSha2 (V.fns "128s") V.C.name

/-- The functions verification calls through the entry frame. -/
abbrev Sha2Impl.vTargets (V : Sha2Impl) : List String :=
  Impl.SlhDsa.AArch64.Fn.verifyTargetsSha2 (V.fns "128s") V.C.name

theorem Sha2Impl.t4Side (V : Sha2Impl) : KeyGen.CalleeSide V.T.code := ⟨V.T.side, V.T.depth, V.T.plain⟩

namespace Sha2Scrub

open VG.Proof.SlhDsa.AArch64.KeyGen (Set7 stubOf noPrep)

/-- What the cleanup needs of the code that computes `thash4`'s table: it
writes no PSTATE.DIT, and its frames are the compression function's, none. -/
theorem prep_side (C : Proof.Sha256.AArch64.Compress) :
    sideAll (fun i => !i.writesDit)
        (Impl.SlhDsa.AArch64.Thash4Sha2.prep Impl.SlhDsa.AArch64.Layout.oPkSeed C.name C.code) = true ∧
      (Impl.SlhDsa.AArch64.Thash4Sha2.prep Impl.SlhDsa.AArch64.Layout.oPkSeed C.name C.code).aarch64Depth ≤ 3 := by
  have hd := Proof.Sha3.AArch64.fdepth_of_noFrames C.noFrames
  simp only [Impl.SlhDsa.AArch64.Thash4Sha2.prep, Impl.SlhDsa.AArch64.Thash4Sha2.midPrep, sideAll,
    Code.aarch64Depth, C.side, hd, Bool.and_true]
  exact ⟨by decide, by decide⟩

/-- What frame records need of the code that computes `thash4`'s table. -/
theorem prep_plain (V : Sha2Impl) :
    Impl.Frame.AArch64.plain
      (Impl.SlhDsa.AArch64.Thash4Sha2.prep Impl.SlhDsa.AArch64.Layout.oPkSeed V.C.name V.C.code) .rust true = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide, Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by decide, plain_call_of V.plain⟩, by decide⟩⟩

theorem sz : Sz sha2_128s := ⟨by decide, by decide, by decide, .inr rfl⟩

/-! ## Key generation -/

theorem xmssV (V : Sha2Impl) (set : String) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode sha2_128s (V.fns set).toFns)
      (xmssContract sha2_128s) :=
  Xmss.xmss_verified sz (by decide) V.T V.W _ _ _

theorem forsV (V : Sha2Impl) (set : String) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.forsCode sha2_128s (V.fns set).toFns)
      (forsContract sha2_128s) :=
  Fors.fors_verified sz (by unfold Fors.As; decide) V.T _ _

theorem fors_depth (V : Sha2Impl) (set : String) :
    (Impl.SlhDsa.AArch64.Shake.forsCode sha2_128s (V.fns set).toFns).aarch64Depth ≤ 3 :=
  Fors.fors_depth _ _ _ _ _ V.T.depth (Levels.levels_depth _ _ V.T.depth)

theorem keyGen_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.keyGenSha2Shared sha2_128s (V.fns "128s") V.C.name "128s")
      (keyGenSha2_128sApi.contract (AArch64.abi.withFns V.kgTargets) 224) 0 := by
  have hv := KeyGen.keyGen_verified (.inr rfl) (xmssV V "128s") (KeyGen.xmss_depthF (.inr rfl) _ V.t4Side V.wSide)
    (Sha2Mid.prep_ok V.C rfl rfl) (Sha2Hash.prep_ct V.C)
  have hs := KeyGen.keyGen_sideF (.inr rfl) (V.fns "128s").toFns V.t4Side V.wSide (prep_side V.C)
  unfold Impl.SlhDsa.AArch64.Fn.keyGenSha2Shared
  refine Shared.keyGen_gen (F := 48) ?_ (by decide) (by decide) hv hs.1 (by omega) (KeyGen.keyGen_plainF (.inr rfl) _ V.t4Side V.wSide (prep_plain V)) ⟨KeyGen.kgSat sha2_128s, ?_⟩ _ _
  · change Impl.Sha3.AArch64.frameDS 3 0 = 48; decide
  · change (keyGenContract sha2_128s AArch64.abi 224).pre _
    sig_pre [keyGenContract, keyGenSig, AArch64.abi, VG.AArch64.argRegs, KeyGen.kgSat]
    sig_and_intros
    all_goals first | rfl | (apply Region.disjoint_of_sep; decide) | decide

/-! ## The hashes of the message -/

section
variable {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hI : sideAll (fun i => !i.writesDit) f.hs.initC = true)
  (hU : sideAll (fun i => !i.writesDit) f.hs.updC = true) (hF : sideAll (fun i => !i.writesDit) f.hs.finC = true)
  (dI : f.hs.initC.aarch64Depth ≤ 1) (dU : f.hs.updC.aarch64Depth ≤ 1) (dF : f.hs.finC.aarch64Depth ≤ 1)

include hI hU hF in
theorem hashR_side : sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Sha2.hashR sha2_128s f) = true := by
  simp only [Impl.SlhDsa.AArch64.Sha2.hashR, Impl.SlhDsa.AArch64.Sha2.hashM, Impl.SlhDsa.AArch64.Sha2.sPieces,
    Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin, sideAll, hI, hU, hF,
    Bool.and_true]
  decide

include dI dU dF in
theorem hashR_depth : (Impl.SlhDsa.AArch64.Sha2.hashR sha2_128s f).aarch64Depth ≤ 1 := by
  simp only [Impl.SlhDsa.AArch64.Sha2.hashR, Impl.SlhDsa.AArch64.Sha2.hashM, Impl.SlhDsa.AArch64.Sha2.sPieces,
    Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin, Code.aarch64Depth]
  omega

include hI hU hF in
theorem hashD_side (r : Reg) : sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Sha2.hashD sha2_128s f r) = true := by
  simp only [Impl.SlhDsa.AArch64.Sha2.hashD, Impl.SlhDsa.AArch64.Sha2.hashM, Impl.SlhDsa.AArch64.Sha2.sPieces,
    Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin, sideAll, hI, hU, hF,
    Bool.and_true]
  cases r <;> decide

include dI dU dF in
theorem hashD_depth (r : Reg) : (Impl.SlhDsa.AArch64.Sha2.hashD sha2_128s f r).aarch64Depth ≤ 1 := by
  simp only [Impl.SlhDsa.AArch64.Sha2.hashD, Impl.SlhDsa.AArch64.Sha2.hashM, Impl.SlhDsa.AArch64.Sha2.sPieces,
    Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin, Code.aarch64Depth]
  omega

end

section
open VG.Impl.Frame.AArch64 (plain)

theorem plain_seq {a b : Prog isa} : plain (.seq a b) .rust true = true ↔
    plain a .rust true = true ∧ plain b .rust true = true := Bool.and_eq_true_iff

/-- What frame records need of SHA-256's streaming functions, which save one themselves. -/
theorem stream_plain (V : Sha2Impl) :
    (∀ n, plain (.call n (Sign.hsOf V.C).initC) .rust true = true) ∧
      (∀ n, plain (.call n (Sign.hsOf V.C).updC) .rust true = true) ∧
      ∀ n, plain (.call n (Sign.hsOf V.C).finC) .rust true = true := by
  refine ⟨fun _ => plain_call_of (by kernel_rfl), fun _ => plain_call_framed ?_, fun _ => plain_call_framed ?_⟩
  · rw [show Impl.MdStream.AArch64.updateMain Impl.Sha256.AArch64.Stream.params V.C.name V.C.code =
      Code.fillCalls V.C.name V.C.code
        (Impl.MdStream.AArch64.updateMain Impl.Sha256.AArch64.Stream.params V.C.name (.block [])) by kernel_rfl]
    exact plain_fillCalls (plain_call_of V.plain) (by kernel_rfl)
  · rw [show Impl.MdStream.AArch64.finalizeMain Impl.Sha256.AArch64.Stream.params V.C.name V.C.code =
      Code.fillCalls V.C.name V.C.code
        (Impl.MdStream.AArch64.finalizeMain Impl.Sha256.AArch64.Stream.params V.C.name (.block [])) by kernel_rfl]
    exact plain_fillCalls (plain_call_of V.plain) (by kernel_rfl)

variable {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hI : ∀ n, plain (.call n f.hs.initC) .rust true = true)
  (hU : ∀ n, plain (.call n f.hs.updC) .rust true = true) (hF : ∀ n, plain (.call n f.hs.finC) .rust true = true)

include hI hU hF in
theorem hashR_plain : plain (Impl.SlhDsa.AArch64.Sha2.hashR sha2_128s f) .rust true = true := by
  simp only [Impl.SlhDsa.AArch64.Sha2.hashR, Impl.SlhDsa.AArch64.Sha2.hashM, Impl.SlhDsa.AArch64.Sha2.sPieces,
    Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin]
  repeat' first
    | exact hI _
    | exact hU _
    | exact hF _
    | refine plain_seq.mpr ⟨?_, ?_⟩
    | decide

include hI hU hF in
theorem hashD_plain (r : Reg) (hr : r = .x24 ∨ r = .x25) :
    plain (Impl.SlhDsa.AArch64.Sha2.hashD sha2_128s f r) .rust true = true := by
  simp only [Impl.SlhDsa.AArch64.Sha2.hashD, Impl.SlhDsa.AArch64.Sha2.hashM, Impl.SlhDsa.AArch64.Sha2.sPieces,
    Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin]
  repeat' first
    | exact hI _
    | exact hU _
    | exact hF _
    | refine plain_seq.mpr ⟨?_, ?_⟩
    | (rcases hr with rfl | rfl <;> decide)

end

/-! ## Signing -/

theorem fors_noPrep (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.SlhDsa.AArch64.Shake.forsCode p (noPrep f) = Impl.SlhDsa.AArch64.Shake.forsCode p f := rfl

theorem layer_noPrep (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.SlhDsa.AArch64.Shake.layerBody p (noPrep f) = Impl.SlhDsa.AArch64.Shake.layerBody p f := rfl

theorem forsPk_noPrep (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.SlhDsa.AArch64.Verify.forsPk p (noPrep f) = Impl.SlhDsa.AArch64.Verify.forsPk p f := rfl

theorem vlayer_noPrep (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) (g : Impl.SlhDsa.AArch64.Verify.VFns) :
    Impl.SlhDsa.AArch64.Verify.layerBody p (noPrep f) g = Impl.SlhDsa.AArch64.Verify.layerBody p f g := rfl

theorem sideAll_signWith {p : Params} {f : Impl.SlhDsa.AArch64.Shake.Fns} {hR hD : Prog isa} {q : Instr → Bool}
    (h0 : sideAll q (Impl.SlhDsa.AArch64.Shake.signWith
      (Impl.SlhDsa.AArch64.Shake.signBodyWith p (noPrep f) (.block []) (.block []))) = true)
    (h1 : sideAll q hR = true) (h2 : sideAll q hD = true) (h3 : sideAll q f.prep = true) :
    sideAll q (Impl.SlhDsa.AArch64.Shake.signWith (Impl.SlhDsa.AArch64.Shake.signBodyWith p f hR hD)) = true := by
  simp only [Impl.SlhDsa.AArch64.Shake.signWith, Impl.SlhDsa.AArch64.Shake.signBodyWith, sideAll,
    Bool.and_eq_true, fors_noPrep, layer_noPrep] at h0 ⊢
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h1, h2, h3, h0.2.2.2.2.2.2⟩

theorem depth_signWith (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) (hR hD : Prog isa) :
    (Impl.SlhDsa.AArch64.Shake.signWith (Impl.SlhDsa.AArch64.Shake.signBodyWith p f hR hD)).aarch64Depth ≤
      max (Impl.SlhDsa.AArch64.Shake.signWith
        (Impl.SlhDsa.AArch64.Shake.signBodyWith p (noPrep f) (.block []) (.block []))).aarch64Depth
        (max (max hR.aarch64Depth hD.aarch64Depth) f.prep.aarch64Depth) := by
  simp only [Impl.SlhDsa.AArch64.Shake.signWith, Impl.SlhDsa.AArch64.Shake.signBodyWith, Code.aarch64Depth,
    fors_noPrep, layer_noPrep]
  omega

theorem signS_fill (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.SlhDsa.AArch64.Shake.signWith (Impl.SlhDsa.AArch64.Shake.signBodyWith sha2_128s (noPrep f) (.block []) (.block [])) =
      Code.fill2 (.call f.t4name f.t4) (.call f.wotsName f.wots) (Impl.SlhDsa.AArch64.Shake.signWith
        (Impl.SlhDsa.AArch64.Shake.signBodyWith sha2_128s (stubOf f) (.block []) (.block []))) := by
  kernel_rfl

/-- What the kernel evaluates of signing, with `thash4` and `wotsLeaves4` holes of depth
3 and no hashes of the message: its frames are at most 64 bytes deep, and it
writes no PSTATE.DIT. -/
theorem stubS_ok (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.signWith
        (Impl.SlhDsa.AArch64.Shake.signBodyWith sha2_128s (stubOf f) (.block []) (.block []))) = true ∧
      Nat.ble (Code.aarch64Depth2 3 3 (Impl.SlhDsa.AArch64.Shake.signWith
        (Impl.SlhDsa.AArch64.Shake.signBodyWith sha2_128s (stubOf f) (.block []) (.block [])))) 4 = true :=
  ⟨by kernel_rfl, by kernel_rfl⟩

theorem stream_side (C : Proof.Sha256.AArch64.Compress) :
    sideAll (fun i => !i.writesDit) (Sign.hsOf C).initC = true ∧
      sideAll (fun i => !i.writesDit) (Sign.hsOf C).updC = true ∧
      sideAll (fun i => !i.writesDit) (Sign.hsOf C).finC = true ∧
      (Sign.hsOf C).initC.aarch64Depth ≤ 1 ∧ (Sign.hsOf C).updC.aarch64Depth ≤ 1 ∧
      (Sign.hsOf C).finC.aarch64Depth ≤ 1 :=
  ⟨(Proof.Pbkdf2.Md.AArch64.Sha256.calleeSide C).init, (Proof.Pbkdf2.Md.AArch64.Sha256.calleeSide C).upd,
    (Proof.Pbkdf2.Md.AArch64.Sha256.calleeSide C).fin, (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C).initDepth,
    (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C).updDepth, (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C).finDepth⟩

theorem sign_side (V : Sha2Impl) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Sha2.sign sha2_128s (V.fns set)) = true ∧
      (Impl.SlhDsa.AArch64.Sha2.sign sha2_128s (V.fns set)).aarch64Depth ≤ 4 := by
  obtain ⟨hI, hU, hF, dI, dU, dF⟩ := stream_side V.C
  have h := stubS_ok (V.fns set).toFns
  have h0 := V.t4Side.fill2 V.wSide (signS_fill (V.fns set).toFns) h.1 h.2
  have hp := prep_side V.C
  refine ⟨sideAll_signWith h0.1 (hashR_side hI hU hF) (hashD_side hI hU hF _) hp.1, ?_⟩
  exact Nat.le_trans (depth_signWith _ _ _ _) (Nat.max_le.mpr ⟨h0.2, Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (hashR_depth dI dU dF) (by decide), Nat.le_trans (hashD_depth dI dU dF _) (by decide)⟩,
      Nat.le_trans hp.2 (by decide)⟩⟩)

theorem sign_direct (V : Sha2Impl) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Sha2.sign sha2_128s (V.fns "128s")) (signContract sha2_128s AArch64.abi 64) :=
  Sign.sign2_verified V.C rfl rfl (xmssV V "128s") (KeyGen.xmss_depthF (.inr rfl) _ V.t4Side V.wSide)
    (forsV V "128s") (fors_depth V "128s")

/-- What frame records need of signing. -/
theorem sign_plain (V : Sha2Impl) (set : String) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Sha2.sign sha2_128s (V.fns set)) .rust true = true := by
  obtain ⟨hI, hU, hF⟩ := stream_plain V
  have h := plain_fill2 (plain_call_of (n := (V.fns set).t4name) V.T.plain)
    (plain_call_of (n := (V.fns set).wotsName) V.wSide.plain)
    (show Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Shake.signWith (Impl.SlhDsa.AArch64.Shake.signBodyWith
      sha2_128s (stubOf (V.fns set).toFns) (.block []) (.block []))) .rust true = true by kernel_rfl)
  have h := (congrArg (Impl.Frame.AArch64.plain · .rust true) (signS_fill (V.fns set).toFns)).trans h
  obtain ⟨h₁, h⟩ := plain_seq.mp h
  obtain ⟨h₂, h⟩ := plain_seq.mp h
  obtain ⟨h₃, h⟩ := plain_seq.mp h
  have h := (plain_seq.mp (plain_seq.mp (plain_seq.mp h).2).2).2
  exact plain_seq.mpr ⟨h₁, plain_seq.mpr ⟨h₂, plain_seq.mpr ⟨h₃, plain_seq.mpr ⟨hashR_plain hI hU hF,
    plain_seq.mpr ⟨hashD_plain hI hU hF _ (.inr rfl), plain_seq.mpr ⟨prep_plain V, h⟩⟩⟩⟩⟩⟩

/-- Signing with its frame records, and as emitted. -/
theorem sign_both (V : Sha2Impl) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Fn.recorded (Impl.SlhDsa.AArch64.Sha2.sign sha2_128s (V.fns "128s")))
        (signContract sha2_128s AArch64.abi 128) ∧
      VerifiedScrubbed AArch64.target
        (Impl.SlhDsa.AArch64.Fn.signSha2Shared sha2_128s (V.fns "128s") V.C.name "128s")
        (signSha2_128sApi.contract (AArch64.abi.withFns V.targets) 224) 32 := by
  have hs := sign_side V "128s"
  unfold Impl.SlhDsa.AArch64.Fn.signSha2Shared
  refine Shared.sign_gen (F := 64) ?_ (by decide) (by decide) (sign_direct V) hs.1 (by omega) (sign_plain V "128s") ⟨Sign.sgSat sha2_128s, ?_⟩ _ _
  · change Impl.Sha3.AArch64.frameDS 5 0 = 64; decide
  · change (signContract sha2_128s AArch64.abi 224).pre _
    sig_pre [signContract, signSig, AArch64.abi, VG.AArch64.argRegs, Sign.sgSat]
    sig_and_intros
    all_goals first | rfl | (apply Region.disjoint_of_sep; decide) | decide

theorem sign_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.signSha2Shared sha2_128s (V.fns "128s") V.C.name "128s")
      (signSha2_128sApi.contract (AArch64.abi.withFns V.targets) 224) 32 :=
  (sign_both V).2

/-! ## Verification -/

theorem sideAll_verifyWith {p : Params} {f : Impl.SlhDsa.AArch64.Shake.Fns} {g : Impl.SlhDsa.AArch64.Verify.VFns}
    {hD : Prog isa} {q : Instr → Bool}
    (h0 : sideAll q (Impl.SlhDsa.AArch64.Verify.verifyWith p
      (Impl.SlhDsa.AArch64.Verify.verifyBodyWith p (noPrep f) g (.block []))) = true)
    (h2 : sideAll q hD = true) (h3 : sideAll q f.prep = true) :
    sideAll q (Impl.SlhDsa.AArch64.Verify.verifyWith p (Impl.SlhDsa.AArch64.Verify.verifyBodyWith p f g hD)) =
      true := by
  simp only [Impl.SlhDsa.AArch64.Verify.verifyWith, Impl.SlhDsa.AArch64.Verify.verifyBodyWith, sideAll,
    Bool.and_eq_true, forsPk_noPrep, vlayer_noPrep] at h0 ⊢
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h2, h3, h0.2.2.2.2.2⟩

theorem depth_verifyWith (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) (g : Impl.SlhDsa.AArch64.Verify.VFns)
    (hD : Prog isa) :
    (Impl.SlhDsa.AArch64.Verify.verifyWith p (Impl.SlhDsa.AArch64.Verify.verifyBodyWith p f g hD)).aarch64Depth ≤
      max (Impl.SlhDsa.AArch64.Verify.verifyWith p
        (Impl.SlhDsa.AArch64.Verify.verifyBodyWith p (noPrep f) g (.block []))).aarch64Depth
        (max hD.aarch64Depth f.prep.aarch64Depth) := by
  simp only [Impl.SlhDsa.AArch64.Verify.verifyWith, Impl.SlhDsa.AArch64.Verify.verifyBodyWith, Code.aarch64Depth,
    forsPk_noPrep, vlayer_noPrep]
  omega

/-- The functions `f`, with `thash4`'s calls holes of the first kind, the
one-lane `thash`'s of the second, and nothing before the trees. -/
def stubV (f : Impl.SlhDsa.AArch64.Shake.Fns) : Impl.SlhDsa.AArch64.Shake.Fns :=
  { stubOf f with t1 := .seq (.block []) (.block []) }

theorem verifyS_fill (f : Impl.SlhDsa.AArch64.Shake.Fns) (g : Impl.SlhDsa.AArch64.Verify.VFns) :
    Impl.SlhDsa.AArch64.Verify.verifyWith sha2_128s
        (Impl.SlhDsa.AArch64.Verify.verifyBodyWith sha2_128s (noPrep f) g (.block [])) =
      Code.fill2 (.call f.t4name f.t4) (.call f.t1name f.t1) (Impl.SlhDsa.AArch64.Verify.verifyWith sha2_128s
        (Impl.SlhDsa.AArch64.Verify.verifyBodyWith sha2_128s (stubV f) g (.block []))) := by
  kernel_rfl

/-- What the kernel evaluates of verification, with `thash4` and the one-lane
`thash` holes of depth 3 and no hash of the message. -/
theorem stubV_ok (f : Impl.SlhDsa.AArch64.Shake.Fns) (g : Impl.SlhDsa.AArch64.Verify.VFns) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Verify.verifyWith sha2_128s
        (Impl.SlhDsa.AArch64.Verify.verifyBodyWith sha2_128s (stubV f) g (.block []))) = true ∧
      Nat.ble (Code.aarch64Depth2 3 3 (Impl.SlhDsa.AArch64.Verify.verifyWith sha2_128s
        (Impl.SlhDsa.AArch64.Verify.verifyBodyWith sha2_128s (stubV f) g (.block [])))) 4 = true :=
  ⟨by kernel_rfl, by kernel_rfl⟩

theorem verify_side (V : Sha2Impl) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Sha2.verify sha2_128s (V.fns set) (V.vfns set)) = true ∧
      (Impl.SlhDsa.AArch64.Sha2.verify sha2_128s (V.fns set) (V.vfns set)).aarch64Depth ≤ 4 := by
  obtain ⟨hI, hU, hF, dI, dU, dF⟩ := stream_side V.C
  have h := stubV_ok (V.fns set).toFns (V.vfns set)
  obtain ⟨hs, hd⟩ := side_depth_of_fill2 (verifyS_fill (V.fns set).toFns (V.vfns set))
    (a := .call _ V.T.code) (b := .call _ V.T.t1) (da := 3) (db := 3)
    (by simpa only [sideAll] using V.T.side) (by simpa only [Code.aarch64Depth] using V.T.depth)
    (by simpa only [sideAll] using V.T.t1_side) (by simpa only [Code.aarch64Depth] using V.T.t1_depth)
    h.1 (Nat.le_of_ble_eq_true h.2)
  have hp := prep_side V.C
  refine ⟨sideAll_verifyWith hs (hashD_side hI hU hF _) hp.1, ?_⟩
  exact Nat.le_trans (depth_verifyWith _ _ _ _) (Nat.max_le.mpr ⟨hd, Nat.max_le.mpr
      ⟨Nat.le_trans (hashD_depth dI dU dF _) (by decide), Nat.le_trans hp.2 (by decide)⟩⟩)

/-- What frame records need of verification. -/
theorem verify_plain (V : Sha2Impl) (set : String) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Sha2.verify sha2_128s (V.fns set) (V.vfns set)) .rust true = true := by
  obtain ⟨hI, hU, hF⟩ := stream_plain V
  have h := plain_fill2 (plain_call_of (n := (V.fns set).t4name) V.T.plain)
    (plain_call_of (n := (V.fns set).t1name) V.T.t1_plain)
    (show Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Verify.verifyWith sha2_128s
      (Impl.SlhDsa.AArch64.Verify.verifyBodyWith sha2_128s (stubV (V.fns set).toFns) (V.vfns set) (.block [])))
      .rust true = true by kernel_rfl)
  have h := (congrArg (Impl.Frame.AArch64.plain · .rust true) (verifyS_fill (V.fns set).toFns (V.vfns set))).trans h
  obtain ⟨h₁, h⟩ := plain_seq.mp h
  obtain ⟨h₂, h⟩ := plain_seq.mp h
  obtain ⟨h₃, h⟩ := plain_seq.mp h
  have h := (plain_seq.mp (plain_seq.mp h).2).2
  exact plain_seq.mpr ⟨h₁, plain_seq.mpr ⟨h₂, plain_seq.mpr ⟨h₃, plain_seq.mpr
    ⟨hashD_plain hI hU hF _ (.inl rfl), plain_seq.mpr ⟨prep_plain V, h⟩⟩⟩⟩⟩

theorem verify_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed AArch64.target
      (Impl.SlhDsa.AArch64.Fn.verifySha2Shared sha2_128s (V.fns "128s") (V.vfns "128s") V.C.name "128s")
      (verifySha2_128sApi.contract (AArch64.abi.withFns V.vTargets) 224) 32 := by
  have hv : Verified AArch64.target (Impl.SlhDsa.AArch64.Sha2.verify sha2_128s (V.fns "128s") (V.vfns "128s"))
      (Spec.SlhDsa.verifyContract sha2_128s AArch64.abi 64) :=
    Verified.of_correct (VerifyTop.verify2_correct V.C rfl V.T rfl rfl _ rfl)
      (VerifyTop.verify2_ct V.C rfl V.T rfl rfl _ rfl)
      (VerifyTop.vg_implies sz)
  have hs := verify_side V "128s"
  unfold Impl.SlhDsa.AArch64.Fn.verifySha2Shared
  refine Shared.verify_gen (F := 64) ?_ (by decide) (by simp only [Shared.extra]; decide) hv hs.1 (by omega)
    (verify_plain V "128s") ⟨VerifyTop.verifySat sha2_128s, ?_⟩ _
  · change Impl.Sha3.AArch64.frameDS 5 0 = 64; decide
  · change (verifyContract sha2_128s AArch64.abi 224).pre _
    sig_pre [verifyContract, verifySig, AArch64.abi, VG.AArch64.argRegs, VerifyTop.verifySat]
    sig_and_intros
    all_goals first | rfl | (apply Region.disjoint_of_sep; decide) | decide

/-! ## Deterministic signing -/

theorem signDet_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.detSha2Shared sha2_128s (V.fns "128s") V.C.name "128s")
      (signDeterministicSha2_128sApi.contract (AArch64.abi.withFns V.targets) 224) 32 := by
  obtain ⟨hs, hd⟩ := sign_side V "128s"
  unfold Impl.SlhDsa.AArch64.Fn.detSha2Shared
  refine Shared.det_body (F := 64) (.inr rfl) ?_ (by decide) (by decide) (sign_both V).1 hs hd ⟨SignDet.dgSat sha2_128s, ?_⟩ _ _
  · change Impl.Sha3.AArch64.frameDS 5 0 = 64; decide
  · change (signDeterministicContract sha2_128s AArch64.abi 224).pre _
    sig_pre [signDeterministicContract, signDeterministicSig, AArch64.abi, VG.AArch64.argRegs, SignDet.dgSat]
    sig_and_intros
    all_goals first | rfl | (apply Region.disjoint_of_sep; decide) | decide

end Sha2Scrub

end VG.Proof.SlhDsa.AArch64
