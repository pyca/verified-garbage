module

public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorSearch
import VerifiedGarbage.Proof.Dsa.AArch64.Generation.TapeIteration
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.RsaKeyGen.Hdr
import VerifiedGarbage.Proof.RsaOaep.AArch64.Hash
meta import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorSearch
meta import VerifiedGarbage.Proof.Dsa.AArch64.Generation.TapeIteration
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.Proof.RsaOaep.AArch64.Hash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Dsa.AArch64.Generation.GeneratorInvariant
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.GeneratorSearchPlan
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.TapeLoop
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.GeneratorSearchMemory
meta import VerifiedGarbage.Proof.Dsa.AArch64.Generation.GeneratorSearchPlan
import VerifiedGarbage.Proof.Dsa.Encoding
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorStep
import VerifiedGarbage.Proof.Rsa.AArch64.CTBase
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorStep
meta import VerifiedGarbage.Proof.Rsa.AArch64.CTBase
meta import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Dsa.AArch64.ChildCT
import VerifiedGarbage.Proof.Dsa.AArch64.BoundaryCT
import VerifiedGarbage.Proof.Dsa.AArch64.Parent
meta import VerifiedGarbage.Proof.Dsa.AArch64.ChildCT
meta import VerifiedGarbage.Proof.Dsa.AArch64.BoundaryCT
meta import VerifiedGarbage.Proof.Dsa.AArch64.Parent
public import VerifiedGarbage.Proof.Dsa.AArch64.PublicFinishCT
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorPower
import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Dsa.AArch64.PublicFinishCT
meta import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorPower
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Dsa.AArch64.Generation.Workspace
import VerifiedGarbage.Proof.Dsa.AArch64.Run
meta import VerifiedGarbage.Proof.Dsa.AArch64.Generation.Workspace
meta import VerifiedGarbage.Proof.Dsa.AArch64.Run
import VerifiedGarbage.Proof.Dsa.AArch64.RangeCT
meta import VerifiedGarbage.Proof.Dsa.AArch64.RangeCT
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.LoadCT
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorRange
import VerifiedGarbage.Proof.Dsa.AArch64.Generation.CandidateArithmetic
meta import VerifiedGarbage.Proof.Dsa.AArch64.Generation.LoadCT
meta import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorRange
meta import VerifiedGarbage.Proof.Dsa.AArch64.Generation.CandidateArithmetic
meta import VerifiedGarbage.Proof.Dsa.Encoding
meta import VerifiedGarbage.Proof.Dsa.AArch64.Generation.GeneratorInvariant
meta import VerifiedGarbage.Impl.Dsa.AArch64.Generation.TapeLoop
meta import VerifiedGarbage.Proof.Dsa.AArch64.Generation.GeneratorSearchMemory

/-! ### `Dsa.AArch64.Generation.GeneratorLoopCT`, which this module and modules that import it used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorIterationCT`, which this module and modules that import it used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorSearchTailCT`, which this module and modules that import it used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorDecisionCT`, which only this module used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorRangePlanCT`, which this module and modules that import it used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorWorkspaceCT`, which only this module used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorFrameCT`, which only this module used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorRangeCT`, which only this module used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorLoadsCT`, which this module and modules that import it used -/

section

/-! # Public-address loads for generator range checks -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.Rsa VG.Proof.Rsa.AArch64 VG.Impl.Bignum.AArch64 VG.Impl.Rsa.AArch64.Keys

structure GeneratorLoadPublic where
  modulus : LoadPublic
  candidate : Addr
  bytes : List Byte

def GeneratorLoadPublic.second (p : GeneratorLoadPublic) : LoadPublic :=
  ⟨p.modulus.B, p.modulus.Z, p.modulus.w, p.candidate, p.bytes⟩

def GeneratorLoadBefore (p : GeneratorLoadPublic) (s : State) : Prop :=
  LoadState 16 17 p.modulus s ∧ LoadState 18 19 p.second s

theorem generatorFirst_ready {p : GeneratorLoadPublic} {s : State}
    (h : GeneratorLoadBefore p s) :
    WP isa (seqs (loadA 0 16 17)) s (LoadState 18 19 p.second) := by
  refine WP.mono (loadCandidateArray_ok h.1.ws (by decide : 0 < 16) (by decide : 16 < 32)
    (by decide : 17 < 32) h.1.pointer h.1.length h.1.source h.1.positive h.1.fits)
    fun t ⟨ht, _, f, hk⟩ => ?_
  have hdr (d : Nat) (hd : d + 8 ≤ 256) :
      word t.mem p.modulus.B d = word s.mem p.modulus.B d := by
    apply f.word_eq
    · simp only [List.mem_singleton]; rintro r rfl
      left; simp only [slot, VG.Impl.Bignum.hdrBytes]; omega_using [hd]
    · have := h.1.ws.h256; have := h.1.ws.scr.nowrap; omega_using [hd]
  refine ⟨ht, (hdr 144 (by decide)).trans h.2.pointer,
    (hdr 152 (by decide)).trans h.2.length, h.2.source.congrK ?_ hk,
    h.2.positive, h.2.fits⟩
  intro a ha
  apply f a
  simp only [List.mem_singleton]; rintro r rfl
  right
  exact Nat.le_trans (h.1.ws.sl (by decide : 0 < 16)) ha

theorem generatorLoadPair_ct :
    RelCT isa (Two GeneratorLoadBefore) Impl.Dsa.AArch64.Generation.generatorLoadPair
      (fun _ _ => True) := by
  unfold Impl.Dsa.AArch64.Generation.generatorLoadPair
  refine RelCT.seq (two_post ?_ (fun _ _ h => generatorFirst_ready h)) ?_
  · exact two_map GeneratorLoadPublic.modulus (fun _ _ h => h.1)
      (loadCandidate_ct (by decide : 0 < 16) (by decide : 16 < 32)
        (by decide : 17 < 32) (by taint_decide) (by taint_decide) (by taint_decide))
  · exact two_map GeneratorLoadPublic.second (fun _ _ h => h)
      (loadCandidate_ct (by decide : 1 < 16) (by decide : 18 < 32)
        (by decide : 19 < 32) (by taint_decide) (by taint_decide) (by taint_decide))

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Timing of generator-input and generator-output range filtering -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.Rsa VG.Proof.Rsa.AArch64 VG.Impl.Bignum.AArch64 VG.Impl.Rsa.AArch64.Keys

def GeneratorRangeBefore (p : GeneratorLoadPublic) (s : State) : Prop :=
  GeneratorLoadBefore p s ∧ Spec.Rsa.os2ip p.modulus.bytes % 2 = 1

def GeneratorRangeLoaded (p : LoadPublic) (s : State) : Prop :=
  VG.Proof.Rsa.AArch64.Ws s p.B p.Z p.w ∧ wv s.mem p.B (slot p.w 0) p.w % 2 = 1

def GeneratorRangeWorkspace (p : LoadPublic) (s : State) : Prop :=
  VG.Proof.Rsa.AArch64.Ws s p.B p.Z p.w

theorem generatorRangeWorkspace_ct :
    RelCT isa (Two GeneratorRangeWorkspace) (Impl.Dsa.AArch64.Checks.rangeMask true)
      (fun _ _ => True) := by
  exact two_map (fun p : LoadPublic => (⟨p.B, p.Z, p.w⟩ : VG.Proof.Bignum.AArch64.Ws))
    (fun _ _ h => ⟨⟨_, h.good⟩, h.w1, by dsimp only; have := h.w2; omega_using [this]⟩)
    (VG.Proof.Dsa.AArch64.rangeMask_ct true)

theorem generatorLoadPair_ready {p : GeneratorLoadPublic} {s : State}
    (h : GeneratorLoadBefore p s) :
    WP isa Impl.Dsa.AArch64.Generation.generatorLoadPair s fun t =>
      VG.Proof.Rsa.AArch64.Ws t p.modulus.B p.modulus.Z p.modulus.w ∧
      wv t.mem p.modulus.B (slot p.modulus.w 0) p.modulus.w = Spec.Rsa.os2ip p.modulus.bytes :=
  WP.mono (generatorLoadPair_ok h.1.ws h.1.pointer h.1.length h.2.pointer h.2.length
    h.1.source h.2.source h.1.positive h.1.fits h.2.positive h.2.fits)
    (fun _ h => ⟨h.1, h.2.1⟩)

theorem generatorDecrement_ct :
    RelCT isa (Two GeneratorRangeLoaded) (.block (decA 0))
      (Two GeneratorRangeWorkspace) := by
  unfold decA
  simp only [List.append_assoc]
  exact ws_block_ct (fun p : LoadPublic => p.B) (fun p : LoadPublic => p.Z) (fun p : LoadPublic => p.w) (fun _ _ h => h.1)
    (by taint_decide) (fun _ _ h => WP.mono
      (decrementOdd_ok h.1 (by decide : 0 < 16) h.2) fun _ ht => ht.1)

theorem generatorRange_ct :
    RelCT isa (Two GeneratorRangeBefore) Impl.Dsa.AArch64.Generation.generatorRange
      (fun _ _ => True) := by
  unfold Impl.Dsa.AArch64.Generation.generatorRange
  refine RelCT.seq (two_post (generatorLoadPair_ct.mono
    (fun _ _ ⟨p, hs, ht, hsp⟩ => ⟨p, hs.1, ht.1, hsp⟩) (fun _ _ h => h))
    (fun p s h => WP.mono (generatorLoadPair_ready h.1) fun t ht =>
      show GeneratorRangeLoaded p.modulus t from ⟨ht.1, ht.2 ▸ h.2⟩)) ?_
  exact RelCT.seq (two_map GeneratorLoadPublic.modulus (fun _ _ h => h) generatorDecrement_ct)
    generatorRangeWorkspace_ct

theorem generatorResult_ct :
    RelCT isa (Two GeneratorLoadBefore) Impl.Dsa.AArch64.Generation.generatorResult
      (fun _ _ => True) := by
  unfold Impl.Dsa.AArch64.Generation.generatorResult
  refine RelCT.seq (two_post generatorLoadPair_ct
    (fun p s h => WP.mono (generatorLoadPair_ready h) fun _ ht =>
      show GeneratorRangeWorkspace p.modulus _ from ht.1)) ?_
  exact two_map GeneratorLoadPublic.modulus
    (fun _ _ h => h) generatorRangeWorkspace_ct

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Bind public generator inputs through the persistent frame -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.Rsa VG.Proof.Rsa.AArch64 VG.Impl.Bignum.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Impl.Dsa.Generation.Layout

structure GeneratorFramePublic where
  B : Addr
  F : Addr
  arena : Addr
  hp : Addr
  Z : Nat
  w : Nat
  width : w ≤ 48
  pb : List Byte
  xb : List Byte
  pLength : pb.length = 8 * w
  xLength : xb.length = pb.length
  separate : ∀ k < 34, ∀ j < 32, Mem.Sep (off F (8 * k)) 8 (off B (8 * j)) 8

def GeneratorFramePublic.loads (c : GeneratorFramePublic) (result : Bool) : GeneratorLoadPublic :=
  ⟨⟨c.B, c.Z, c.w, off c.arena p, c.pb⟩, if result then off c.arena g else c.hp, c.xb⟩

structure GeneratorFrameInputs (result : Bool) (c : GeneratorFramePublic) (s : State) : Prop where
  stack : s.sp = c.F
  read : ∀ k < 34, InRegions (s.rd ++ s.wr) (off c.F (8 * k)) 8
  arena : word s.mem c.F 40 = c.arena
  candidate : word s.mem c.F 168 = c.hp
  width : word s.mem c.F 112 = BitVec.ofNat 64 c.pb.length
  modulus : Src s c.B c.Z (off c.arena p) c.pb
  source : Src s c.B c.Z (if result then off c.arena g else c.hp) c.xb
  odd : result = false → Spec.Rsa.os2ip c.pb % 2 = 1

def GeneratorFrameBefore (result : Bool) (c : GeneratorFramePublic) (s : State) : Prop :=
  GeneratorFrameInputs result c s ∧ Ws s c.B c.Z c.w

def GeneratorFrameLoaded (result : Bool) (c : GeneratorFramePublic) (s : State) : Prop :=
  GeneratorLoadBefore (c.loads result) s ∧ (result = false → Spec.Rsa.os2ip c.pb % 2 = 1)

theorem generatorFrame_ready {result : Bool} {c : GeneratorFramePublic} {s : State}
    (h : GeneratorFrameBefore result c s) :
    WP isa (.block (headerArguments (generatorRangeArguments result))) s (GeneratorFrameLoaded result c) := by
  refine WP.mono (generatorArguments_ok (W := fun k => word s.mem c.F (8 * k)) h.2 h.1.width result h.1.stack h.1.read
    (fun _ _ => rfl) c.separate)
    fun t ⟨ht, hp, hpl, hx, hxl, hf, hk⟩ => ?_
  have frame : Frm c.B [(128, 128)] s.mem t.mem := Frm.of_outside hf (by simp)
  have bound : ∀ r ∈ [(128, 128)], r.1 + r.2 ≤ c.Z := by
    simp only [List.mem_singleton, forall_eq]; exact h.2.h256
  have sp := h.1.modulus.congrK (InScr.of_frm frame bound) hk
  have sx := h.1.source.congrK (InScr.of_frm frame bound) hk
  have pp : word t.mem c.B 128 = off c.arena p := by simpa only [h.1.arena] using hp
  have xp : word t.mem c.B 144 = if result then off c.arena g else c.hp := by
    simpa only [h.1.arena, h.1.candidate] using hx
  have pl : word t.mem c.B 136 = BitVec.ofNat 64 c.pb.length := hpl
  have xl : word t.mem c.B 152 = BitVec.ofNat 64 c.xb.length := by
    rw [c.xLength]; exact hxl
  have positive : 1 ≤ c.pb.length := by omega_using [c.pLength, h.2.w1]
  exact ⟨⟨⟨ht, pp, pl, sp, positive, Nat.le_of_eq c.pLength⟩,
    ⟨ht, xp, xl, sx, c.xLength ▸ positive, Nat.le_of_eq (c.xLength.trans c.pLength)⟩⟩, h.1.odd⟩

theorem generatorFrame_ct (result : Bool)
    {hc : VG.Taint.Hint VG.AArch64.Taint.T}
    (ht : (taint.check (Taint.ofRegs [.x0])
      (.block (headerArguments (generatorRangeArguments result))) hc).isSome = true) :
    RelCT isa (Two (GeneratorFrameBefore result))
      (.seq (.block (headerArguments (generatorRangeArguments result)))
        (if result then generatorResult else generatorRange)) (fun _ _ => True) := by
  refine RelCT.seq (two_post (two_taint [.x0] (fun _ _ _ hs ht r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact hs.2.x0.trans ht.2.x0.symm) ht)
    (fun _ _ h => generatorFrame_ready h)) ?_
  cases result
  · exact two_map (fun c : GeneratorFramePublic => c.loads false)
      (fun _ _ h => ⟨h.1, h.2 rfl⟩) generatorRange_ct
  · exact two_map (fun c : GeneratorFramePublic => c.loads true)
      (fun _ _ h => h.1) generatorResult_ct

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Initialize generator range-check scratch while retaining source bytes and frame arguments -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.Rsa VG.Proof.Rsa.AArch64 VG.Impl.Bignum.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Impl.Dsa.Generation.Layout

structure GeneratorWorkspacePublic where
  frame : GeneratorFramePublic
  base : frame.B = off frame.arena arithmetic
  room : slot frame.w 16 ≤ frame.Z
  lower : 2 ≤ frame.w
  upper : frame.w ≤ 48
  outside : ∀ k < 34, ∀ i < 8, frame.Z ≤ ofs frame.B (off (off frame.F (8 * k)) i)

def GeneratorWorkspaceBefore (result : Bool) (c : GeneratorWorkspacePublic) (s : State) : Prop :=
  GeneratorFrameInputs result c.frame s ∧ Scr s c.frame.B c.frame.Z

def GeneratorWorkspaceBase (result : Bool) (c : GeneratorWorkspacePublic) (s : State) : Prop :=
  GeneratorWorkspaceBefore result c s ∧ s.gpr .x0 = c.frame.B

theorem generatorWorkspace_base {result : Bool} {c : GeneratorWorkspacePublic} {s : State}
    (h : GeneratorWorkspaceBefore result c s) :
    WP isa (.block workspaceBase) s (GeneratorWorkspaceBase result c) := by
  have ld := h.1.read 5 (by decide)
  have hv : s.mem.readW (off c.frame.F 40) 64 = c.frame.arena := h.1.arena
  have step : WP isa (.block workspaceBase) s fun t => t.gpr .x0 = c.frame.B ∧ t.mem = s.mem := by
    brun [workspaceBase, exec_ldrSp (off := 40) (by decide), h.1.stack, ld, hv]
    change c.frame.arena + (BitVec.ofNat 16 arithmetic).setWidth 64 = _
    rw [show (BitVec.ofNat 16 arithmetic).setWidth 64 = BitVec.ofNat 64 arithmetic by decide]
    exact c.base.symm
  refine WP.mono (WP.keep [.x0, .x3] step rfl rfl rfl) fun t ⟨⟨hb, hm⟩, hk⟩ => ?_
  refine ⟨⟨?_, h.2.congr hk.wr⟩, hb⟩
  exact ⟨hk.sp.trans h.1.stack,
    (fun k hk' => by rw [hk.rd, hk.wr]; exact h.1.read k hk'),
    hm ▸ h.1.arena, hm ▸ h.1.candidate, hm ▸ h.1.width, h.1.modulus.congrK (fun _ _ => by rw [hm]) hk,
    h.1.source.congrK (fun _ _ => by rw [hm]) hk,
    h.1.odd⟩

theorem generatorWorkspace_ready {result : Bool} {c : GeneratorWorkspacePublic} {s : State}
    (h : GeneratorWorkspaceBase result c s) :
    WP isa frameWorkspace s (GeneratorFrameBefore result c.frame) := by
  refine WP.mono (frameWorkspace_ok h.1.2 h.2 c.room c.lower c.upper h.1.1.stack (h.1.1.read 14 (by decide))
    (h.1.1.width.trans (by rw [c.frame.pLength]))) fun t ⟨ht, ff, hk⟩ => ?_
  have hz : 256 ≤ c.frame.Z := Nat.le_trans (Nat.le_add_right 256 _) c.room
  have bound : ∀ r ∈ workspaceRanges, r.1 + r.2 ≤ c.frame.Z := by
    simp only [workspaceRanges, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> simp only <;> omega_using [hz]
  refine ⟨?_, ht⟩
  refine ⟨hk.sp.trans h.1.1.stack, ?_, ?_, ?_, ?_,
    h.1.1.modulus.congrK (InScr.of_frm ff bound) hk, h.1.1.source.congrK (InScr.of_frm ff bound) hk, h.1.1.odd⟩
  · intro k hk'; rw [hk.rd, hk.wr]; exact h.1.1.read k hk'
  · exact (frame_word_of_workspace ff bound (c.outside 5 (by decide))).trans h.1.1.arena
  · exact (frame_word_of_workspace ff bound (c.outside 21 (by decide))).trans h.1.1.candidate
  · exact (frame_word_of_workspace ff bound (c.outside 14 (by decide))).trans h.1.1.width

theorem generatorRangeFromFrame_ct (result : Bool) :
    RelCT isa (Two (GeneratorWorkspaceBefore result)) (generatorRangeFromFrame result) (fun _ _ => True) := by
  unfold generatorRangeFromFrame
  simp only [seqs]
  refine RelCT.seq (two_post (two_taint [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide))
    (fun _ _ h => generatorWorkspace_base h))
    (RelCT.seq (two_post (two_taint [.x0] ?_ (by taint_decide))
      (fun _ _ h => generatorWorkspace_ready h)) ?_)
  · intro c s t hs ht r hr
    simp only [List.mem_singleton] at hr; subst r
    exact hs.2.trans ht.2.symm
  · refine two_map GeneratorWorkspacePublic.frame (fun _ _ h => h) ?_
    cases result <;> exact generatorFrame_ct _ (by taint_decide)

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! ### `Dsa.AArch64.Generation.GeneratorEvaluateCT`, which this module and modules that import it used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorFreshCT`, which only this module used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorModulusCT`, which only this module used -/

section

/-! ### `Dsa.AArch64.Generation.GeneratorPowerCT`, which only this module used -/

section

/-! # Generator exponentiation reuses the verified public-power timing proof -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Bignum.AArch64 VG.Impl.Dsa.Layout VG.Impl.Dsa.AArch64

def GeneratorPlan.powerCall (p : GeneratorPlan) (mi : BitVec 64) : Call3Public where
  bytes := ⟨⟨p.B, activeBytes, pWorkspace, outerWords, p.len / 8⟩,
    off p.B VG.Impl.Dsa.Generation.Layout.exponent, p.len⟩
  minv := mi
  modulus := Spec.Dsa.decodeBE p.pb
  base := p.hp
  baseLen := p.len
  output := off p.B VG.Impl.Dsa.Generation.Layout.g
  outputLen := p.len
  parentInverse := 0
  greater := p.pPositive
  odd := p.pOdd
  lower := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  fits := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  upper := by dsimp only; decide
  width48 := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  basePositive := by rcases p.width with h | h | h <;> rw [h] <;> decide
  baseFits := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  expPositive := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  expLimit := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  extent := by dsimp only; decide
  childLow := by dsimp only; decide
  childHigh := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  offsetBound := by dsimp only; decide
  outputPositive := by rcases p.width with h | h | h <;> rw [h] <;> decide
  outputBound := by rcases p.width with h | h | h <;> rw [h] <;> decide
  outputWidth := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide

structure GeneratorPowerReady (p : GeneratorPlan) (mi : BitVec 64) (s : State) : Prop where
  parent : Good s p.B activeBytes outerWords 0
  child : ChildReady s.mem p.B pWorkspace (p.len / 8) (Spec.Dsa.decodeBE p.pb) mi
  base : word s.mem p.B 272 = p.hp
  exponent : word s.mem p.B 288 = off p.B VG.Impl.Dsa.Generation.Layout.exponent
  length : word s.mem p.B 328 = BitVec.ofNat 64 p.len
  hSource : Src s p.B activeBytes p.hp p.hb
  eSource : Src s p.B activeBytes (off p.B VG.Impl.Dsa.Generation.Layout.exponent) p.eb
  output : ∀ i < p.len, InRegions s.wr (off (off p.B VG.Impl.Dsa.Generation.Layout.g) i) 1

theorem generatorPower_call {p : GeneratorPlan} {mi : BitVec 64} {s : State}
    (h : GeneratorPowerReady p mi s) :
    PublicPower.CallPre ⟨.input .g, .pLen⟩ ⟨.input .x, .pLen⟩
      ⟨.local VG.Impl.Dsa.Generation.Layout.g, .pLen⟩ (p.powerCall mi, p.eb) s := by
  have hb : OperandBytes s p.B activeBytes ⟨.input .g, .pLen⟩ p.hb :=
    ⟨by change word s.mem p.B 328 = _; rw [p.hLength]; exact h.length,
      by change Src s p.B activeBytes (word s.mem p.B 272) p.hb; rw [h.base]; exact h.hSource⟩
  have he : OperandBytes s p.B activeBytes ⟨.input .x, .pLen⟩ p.eb :=
    ⟨by change word s.mem p.B 328 = _; rw [p.eLength]; exact h.length,
      by change Src s p.B activeBytes (word s.mem p.B 288) p.eb; rw [h.exponent]; exact h.eSource⟩
  exact ⟨⟨h.parent, h.child, ⟨p.hb, p.eb, hb, he, p.hLength, p.eLength⟩,
    h.base, h.exponent, rfl, h.length, h.output, p.gParentOutside⟩, h.eSource, p.eLength⟩

def GeneratorPowerBefore (p : GeneratorPlan) (s : State) : Prop := ∃ mi, GeneratorPowerReady p mi s

theorem generatorPower_inverse {p : GeneratorPlan} {s t : State} {mi mj : BitVec 64}
    (hs : GeneratorPowerReady p mi s) (ht : GeneratorPowerReady p mj t) : mi = mj := by
  have positive : 0 < p.len / 8 := by rcases p.width with h | h | h <;> omega_using [h]
  have ls : (word s.mem (off p.B pWorkspace) (slot (p.len / 8) VG.Impl.Bignum.Public.aN)).toNat =
      Spec.Dsa.decodeBE p.pb % 2 ^ 64 := by
    rw [← wv_mod64 (n := p.len / 8) _ _ _ positive, hs.child.modulus]
  have lt : (word t.mem (off p.B pWorkspace) (slot (p.len / 8) VG.Impl.Bignum.Public.aN)).toNat =
      Spec.Dsa.decodeBE p.pb % 2 ^ 64 := by
    rw [← wv_mod64 (n := p.len / 8) _ _ _ positive, ht.child.modulus]
  have hi := hs.child.inverse
  have hj := ht.child.inverse
  rw [ls] at hi
  rw [lt] at hj
  exact minv_unique (by rw [Nat.mod_mod_of_dvd _ (by decide)]; exact p.pOdd) hi hj

theorem generatorPower_ct (M : Mont)  :
    RelCT isa (Two GeneratorPowerBefore) (Impl.Dsa.AArch64.Generation.generatorPower M.mm)
      (fun _ _ => True) := by
  apply (PublicPower.corePublicPow_ct M (a := ⟨.input .g, .pLen⟩)
    (b := ⟨.input .x, .pLen⟩) (output := ⟨.local VG.Impl.Dsa.Generation.Layout.g, .pLen⟩)
    (o := pWorkspace) (by trivial) (by trivial) (by change VG.Impl.Dsa.Generation.Layout.g < 2 ^ 16; decide) (by taint_decide)).mono
  · intro s t ⟨p, ⟨mi, hs⟩, ⟨mj, ht⟩, hsp⟩
    have eq := generatorPower_inverse hs ht
    subst mj
    exact ⟨(p.powerCall mi, p.eb), ⟨generatorPower_call hs, rfl⟩, ⟨generatorPower_call ht, rfl⟩, hsp⟩
  · exact fun _ _ h => h

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Timing of fresh generator modulus setup -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Bignum.AArch64 VG.Impl.Dsa.Layout VG.Impl.Dsa.AArch64
open VG.Impl.Dsa.AArch64.Generation

def GeneratorModulusBefore (p : GeneratorPlan) (s : State) : Prop :=
  Scr s p.B activeBytes ∧ s.gpr .x0 = p.B ∧
  Src s p.B activeBytes (off p.B VG.Impl.Dsa.Generation.Layout.p) p.pb ∧ word s.mem p.B 328 = BitVec.ofNat 64 p.len

def GeneratorModulusParent (p : GeneratorPlan) (s : State) : Prop :=
  Good s p.B activeBytes outerWords 0 ∧
  Src s p.B activeBytes (off p.B VG.Impl.Dsa.Generation.Layout.p) p.pb ∧ word s.mem p.B 328 = BitVec.ofNat 64 p.len

def GeneratorPlan.childCall (p : GeneratorPlan) : ChildPublic where
  x := (p.powerCall 0).x
  ptr := off p.B VG.Impl.Dsa.Generation.Layout.p
  len := p.len
  extent := (p.powerCall 0).extent
  offset := (p.powerCall 0).offsetBound
  lo := (p.powerCall 0).childLow
  hi := (p.powerCall 0).childHigh
  widthPositive := (p.powerCall 0).lower
  widthParent := (p.powerCall 0).fits
  widthBound := (p.powerCall 0).upper
  positive := (p.powerCall 0).outputPositive
  lengthBound := (p.powerCall 0).outputBound
  width := (p.powerCall 0).outputWidth

theorem generatorModulus_parent {p : GeneratorPlan} {s : State}
    (h : GeneratorModulusBefore p s) :
    WP isa (.block SignVerify.parent) s (GeneratorModulusParent p) := by
  refine WP.mono (parent_ok h.1 h.2.1 (by decide)) fun t ⟨hg, hf, hk⟩ => ?_
  have ff : Frm p.B [(48, 80)] s.mem t.mem := Frm.of_outside hf (by simp)
  exact ⟨hg, h.2.2.1.congrK (InScr.of_frm ff (by
    intro r hr; rcases List.mem_singleton.mp hr with rfl; decide)) hk,
    (hf.word (d := 328) (Or.inr (by decide)) (by decide)).trans h.2.2.2⟩

theorem generatorModulus_fields {p : GeneratorPlan} {s : State}
    (h : GeneratorModulusParent p s) :
    WP isa (.block generatorFields) s
      (ChildPre ⟨.input .p, .pLen⟩ p.childCall) := by
  refine WP.mono (generatorFields_ok h.1 (by decide))
    fun t ⟨hg, hp, _, hlen, _, hf, hk⟩ => ?_
  have ff : Frm p.B [(256, 80)] s.mem t.mem := Frm.of_outside hf (by simp)
  have src := h.2.1.congrK (InScr.of_frm ff (by
    intro r hr; rcases List.mem_singleton.mp hr with rfl; decide)) hk
  refine ⟨⟨0, hg⟩, p.pb, hp, ?_, src, p.pLength⟩
  change word t.mem p.B 328 = BitVec.ofNat 64 p.pb.length
  rw [p.pLength]; exact hlen.trans h.2.2

theorem generatorModulus_ct :
    RelCT isa (Two (GeneratorModulusBefore)) (generatorModulus) (fun _ _ => True) := by
  unfold generatorModulus
  simp only [seqs]
  refine RelCT.seq (two_post (two_map (fun p : GeneratorPlan => p.B) (fun _ _ h => h.2.1) parent_ct)
    (fun _ _ h => generatorModulus_parent h)) ?_
  have fields : RelCT isa (Two (GeneratorModulusParent)) (.block generatorFields)
      (fun _ _ => True) := by
    apply two_map (Φ' := BasePublic) (fun p : GeneratorPlan => p.B) (fun _ _ h => h.1.x0)
    exact two_taint [.x0] pins_base (by taint_decide)
  refine RelCT.seq (two_post fields (fun _ _ h => generatorModulus_fields h)) ?_
  exact two_map GeneratorPlan.childCall (fun _ _ h => ⟨h, rfl⟩)
    (child_ct ⟨.input .p, .pLen⟩ (by trivial) pWorkspace (by taint_decide))

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Compose fresh workspace initialization with generator exponentiation -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Bignum.AArch64 VG.Impl.Dsa.Layout VG.Impl.Dsa.AArch64
open VG.Impl.Dsa.AArch64.Generation

structure GeneratorFreshBefore (p : GeneratorPlan) (s : State) : Prop where
  modulus : GeneratorModulusBefore p s
  base : word s.mem p.B 272 = p.hp
  hSource : Src s p.B activeBytes p.hp p.hb
  eSource : Src s p.B activeBytes (off p.B VG.Impl.Dsa.Generation.Layout.exponent) p.eb
  output : ∀ i < p.len, InRegions s.wr (off (off p.B VG.Impl.Dsa.Generation.Layout.g) i) 1

theorem generatorFresh_ready {p : GeneratorPlan} {s : State}
    (h : GeneratorFreshBefore p s) :
    WP isa (generatorModulus) s (GeneratorPowerBefore p) := by
  refine WP.mono (generatorModulus_ok h.modulus.1 h.modulus.2.1 h.modulus.2.2.2 p.width p.pLength
    h.modulus.2.2.1 p.pOdd) fun t ⟨mi, hg, child, _, ep, plen, gh, ff, hk⟩ => ?_
  have bounds : ∀ r ∈ [(48, 80), (256, 80)] ++ initRanges pWorkspace (p.len / 8),
      r.1 + r.2 ≤ activeBytes := by
    intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, initRanges] at hr
    rcases hr with (rfl | rfl) | (rfl | rfl)
    · decide
    · decide
    · decide
    · rcases p.width with hh | hh | hh <;> rw [hh] <;> decide
  exact ⟨mi, hg, child, gh.trans h.base, ep, plen,
    h.hSource.congrK (InScr.of_frm ff bounds) hk,
    h.eSource.congrK (InScr.of_frm ff bounds) hk,
    fun i hi => by rw [hk.wr]; exact h.output i hi⟩

theorem generatorPowerFresh_ct (M : Mont) :
    RelCT isa (Two (GeneratorFreshBefore)) (generatorPowerFresh M.mm)
      (fun _ _ => True) := by
  unfold generatorPowerFresh
  exact RelCT.seq (two_post
    (two_map (fun p : GeneratorPlan => p) (fun _ _ h => h.modulus) (generatorModulus_ct))
    (fun _ _ h => generatorFresh_ready h)) (generatorPower_ct M)

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Load the selected generator candidate from the persistent frame and evaluate it -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Bignum.AArch64 VG.Impl.Dsa.Layout VG.Impl.Dsa.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Proof.Rsa.AArch64

def GeneratorBefore (p : GeneratorPlan) (s : State) : Prop :=
  ∃ W, GeneratorMemory p W s

theorem generatorInput_ready {p : GeneratorPlan} {s : State}
    (h : GeneratorBefore p s) :
    WP isa (.block generatorInput) s (GeneratorFreshBefore p) := by
  obtain ⟨W, hm⟩ := h
  obtain ⟨V, R⟩ := hm.rep
  refine WP.mono (generatorInput_ok hm.layout R hm.base hm.input (hm.parent.st (d := 272) (by decide))
      (hm.parent.st (d := 328) (by decide)))
    fun t ⟨hd, hp, hl, hf, hk⟩ => ?_
  have ff : Frm p.B [(272, 64)] s.mem t.mem := Frm.of_outside hf (by simp)
  have bound : ∀ r ∈ [(272, 64)], r.1 + r.2 ≤ activeBytes := by
    intro r hr; rcases List.mem_singleton.mp hr with rfl; decide
  exact ⟨⟨hm.parent.congr hk.wr, hd,
      hm.pParent.congrK (InScr.of_frm ff bound) hk, hl.trans hm.length⟩, hp,
    hm.hParent.congrK (InScr.of_frm ff bound) hk,
    hm.eParent.congrK (InScr.of_frm ff bound) hk,
    fun i hi => by rw [hk.wr]; exact hm.gWrite i hi⟩

theorem generatorInput_ct :
    RelCT isa (Two (GeneratorBefore)) (.block generatorInput)
      (Two (GeneratorFreshBefore)) := by
  unfold generatorInput
  apply RelCT.block_append (M := isa) (l₁ := [.ldrSp .x0 40, .ldrSp .x3 168, .ldrSp .x4 112])
    (l₂ := [.str .x .x3 .x0 Field.g.offset, .str .x .x4 .x0 Field.pLen.offset])
  apply pin_ct [] [.x0] (fun p : GeneratorPlan => fun _ => p.B)
    (by intro _ _ _ _ _ _ h; cases h) (by taint_decide) ?_ (by taint_decide) ?_
  · intro p s h
    obtain ⟨W, hm⟩ := h
    obtain ⟨V, R⟩ := hm.rep
    have hv : s.mem.readW (p.F + BitVec.ofNat 64 40) 64 = p.B := (R.fr 5 (by decide)).trans hm.base
    have step : WP isa (.block [.ldrSp .x0 40, .ldrSp .x3 168, .ldrSp .x4 112]) s (fun t => t.gpr .x0 = p.B) := by
      brun [exec_ldrSp (off := 40) (by decide), exec_ldrSp (off := 168) (by decide),
        exec_ldrSp (off := 112) (by decide), hm.layout.ld (d := 112) (n := 8) (by decide),
        hm.layout.sp, hm.layout.ld (d := 40) (n := 8) (by decide),
        hm.layout.ld (d := 168) (n := 8) (by decide), hv]
    exact WP.mono step fun t ht r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact ht
  · intro p s h
    apply WP.seq_iff.mpr
    exact (WP.block_append_iff (M := isa)
      (l₁ := [.ldrSp .x0 40, .ldrSp .x3 168, .ldrSp .x4 112])
      (l₂ := [.str .x .x3 .x0 Field.g.offset, .str .x .x4 .x0 Field.pLen.offset])).mp (generatorInput_ready h)

theorem generatorEvaluate_ct (M : Mont) :
    RelCT isa (Two (GeneratorBefore)) (generatorEvaluate M.mm)
      (fun _ _ => True) := by
  unfold generatorEvaluate
  exact RelCT.seq (generatorInput_ct) (generatorPowerFresh_ct M)

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Instantiate range timing with the exact generator inputs and computed output -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.Generation.Layout VG.Impl.RsaOaep.AArch64

def GeneratorPlan.rangeWorkspace (p : GeneratorPlan) (xb : List Byte) (hx : xb.length = p.len) :
    GeneratorWorkspacePublic where
  frame := {
    B := p.A, F := p.F, arena := p.B, hp := p.hp, Z := p.Z, w := p.len / 8
    width := by rcases p.width with h | h | h <;> omega_using [h]
    pb := p.pb, xb := xb
    pLength := by rw [p.pLength]; rcases p.width with h | h | h <;> rw [h] <;> decide
    xLength := hx.trans p.pLength.symm
    separate := p.frameHeaders }
  base := p.arithmeticBase.symm
  room := p.workspaceRoom
  lower := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  upper := by dsimp only; rcases p.width with h | h | h <;> rw [h] <;> decide
  outside := p.frameOutside

theorem generatorRange_plan {p : GeneratorPlan} {W : Nat → BitVec 64} {s : State}
    {xb : List Byte} (hx : xb.length = p.len) (result : Bool)
    (h : GeneratorMemory p W s)
    (src : Src s p.A p.Z (if result then VG.Proof.Bignum.off p.B g else p.hp) xb) :
    GeneratorWorkspaceBefore result (p.rangeWorkspace xb hx) s := by
  obtain ⟨V, R⟩ := h.rep
  exact ⟨⟨h.layout.sp, fun k hk => h.layout.ld (d := 8 * k) (n := 8) (by unfold frameBytes; omega_using [hk]),
    (R.fr 5 (by decide)).trans h.base, (R.fr 21 (by decide)).trans h.input,
    (R.fr 14 (by decide)).trans (h.length.trans (by dsimp only [GeneratorPlan.rangeWorkspace]; rw [p.pLength])),
    h.pArithmetic, src, fun _ => p.pOdd⟩, h.arithmetic⟩

theorem generatorInputRange_ct :
    RelCT isa (Two (GeneratorBefore)) (Impl.Dsa.AArch64.Generation.generatorRangeFromFrame false)
      (fun _ _ => True) := by
  apply two_map (fun p : GeneratorPlan => p.rangeWorkspace p.hb p.hLength) ?_
    (generatorRangeFromFrame_ct false)
  intro p s ⟨W, h⟩
  exact generatorRange_plan p.hLength false h h.hArithmetic

def GeneratorOutputBefore (p : GeneratorPlan) (s : State) : Prop :=
  GeneratorBefore p s ∧ Spec.Rsa.bytesAt s.mem (VG.Proof.Bignum.off p.B g) p.len = Spec.Dsa.encodeBE p.len p.value

theorem generatorOutput_source {p : GeneratorPlan} {W : Nat → BitVec 64} {s : State}
    (h : GeneratorMemory p W s)
    (hg : Spec.Rsa.bytesAt s.mem (VG.Proof.Bignum.off p.B g) p.len = Spec.Dsa.encodeBE p.len p.value) :
    Src s p.A p.Z (VG.Proof.Bignum.off p.B g) (Spec.Dsa.encodeBE p.len p.value) := by
  have hlen := VG.Proof.Dsa.encodeBE_length p.len p.value
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => p.gArithmeticOutside i (hlen ▸ hi)⟩
  · obtain ⟨r, hr, hc⟩ := h.gWrite i (hlen ▸ hi)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · have eq := congrArg (fun bs : List Byte => bs[i]?) hg
    simpa only [Spec.Rsa.bytesAt, List.getElem?_map, List.getElem?_range,
      show i < p.len from hlen ▸ hi, ↓reduceIte, Option.map_some, List.getElem?_eq_getElem hi,
      Option.some.injEq] using eq

theorem generatorOutputRange_ct :
    RelCT isa (Two (GeneratorOutputBefore)) (Impl.Dsa.AArch64.Generation.generatorRangeFromFrame true)
      (fun _ _ => True) := by
  apply two_map (fun p : GeneratorPlan => p.rangeWorkspace (Spec.Dsa.encodeBE p.len p.value)
    (VG.Proof.Dsa.encodeBE_length p.len p.value)) ?_ (generatorRangeFromFrame_ct true)
  intro p s ⟨⟨W, h⟩, hg⟩
  exact generatorRange_plan (VG.Proof.Dsa.encodeBE_length p.len p.value) true h (generatorOutput_source h hg)

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Generator decisions branch on masks determined by public generation inputs -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64.Generation

def GeneratorMasked (valid : GeneratorPlan → Bool) (p : GeneratorPlan) (s : State) : Prop :=
  GeneratorBefore p s ∧ s.gpr .x3 = mask (valid p)

theorem generatorStatus_ct (status : Nat) (hs : status = 1 ∨ status = 3) :
    RelCT isa (Two (GeneratorBefore)) (.block (stackStatus status)) (fun _ _ => True) := by
  rcases hs with rfl | rfl <;>
    exact two_taint [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide)

def GeneratorPlan.inputValid (p : GeneratorPlan) : Bool :=
  decide (1 < Spec.Dsa.decodeBE p.hb ∧ Spec.Dsa.decodeBE p.hb < Spec.Dsa.decodeBE p.pb - 1)

def GeneratorPlan.outputValid (p : GeneratorPlan) : Bool := decide (1 < p.value)

theorem generatorInputRange_mask {p : GeneratorPlan} {s : State}
    (h : GeneratorBefore p s) :
    WP isa (generatorRangeFromFrame false) s (GeneratorMasked GeneratorPlan.inputValid p) := by
  obtain ⟨W, h⟩ := h
  exact WP.mono (generatorInputRange_ok h) fun t ⟨hr, ht, _, _⟩ => ⟨⟨W, ht⟩, hr⟩

theorem generatorOutputRange_mask {p : GeneratorPlan} {s : State}
    (h : GeneratorOutputBefore p s) :
    WP isa (generatorRangeFromFrame true) s (GeneratorMasked GeneratorPlan.outputValid p) := by
  obtain ⟨⟨W, h⟩, hg⟩ := h
  exact WP.mono (generatorOutputRange_ok h hg) fun t ⟨hr, ht, _, _, _⟩ => ⟨⟨W, ht⟩, hr⟩

theorem generatorEvaluate_ready (M : Mont) {p : GeneratorPlan} {s : State}
    (h : GeneratorBefore p s) :
    WP isa (generatorEvaluate M.mm) s (GeneratorOutputBefore p) := by
  obtain ⟨W, h⟩ := h
  exact WP.mono (generatorEvaluateStage_ok M h) fun t ⟨hg, ht, _, _⟩ => ⟨⟨W, ht⟩, hg⟩

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! ### `Dsa.AArch64.Generation.GeneratorSearchCTState`, which this module and modules that import it used -/

section

/-! # Public cursor and exact chunk state of the generator search -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Proof.RsaOaep.AArch64 VG.Impl.RsaOaep.AArch64

structure GeneratorSearchPublic where
  plan : GeneratorSearchPlan
  used : Nat
  bound : used ≤ plan.tape.length

def GeneratorSearchBefore (p : GeneratorSearchPublic) (s : State) : Prop :=
  ∃ W, GeneratorSearchMemory p.plan W s ∧ W 20 = BitVec.ofNat 64 p.used

def GeneratorSearchPublic.exhausted (p : GeneratorSearchPublic) : Bool :=
  decide (p.plan.tape.length - p.used < p.plan.core.len)

def GeneratorSearchChecked (p : GeneratorSearchPublic) (s : State) : Prop :=
  GeneratorSearchBefore p s ∧ isa.eval (.nonzero .x .x0) s = some p.exhausted

def GeneratorSearchAvailable (p : GeneratorSearchPublic) (s : State) : Prop :=
  GeneratorSearchBefore p s ∧ p.used + p.plan.core.len ≤ p.plan.tape.length

def GeneratorSearchTaken (p : GeneratorSearchPublic) (s : State) : Prop :=
  (∃ W, GeneratorSearchMemory p.plan W s ∧
    W 20 = BitVec.ofNat 64 (p.used + p.plan.core.len) ∧ W 21 = VG.Proof.Bignum.off p.plan.tapePtr p.used) ∧
    p.used + p.plan.core.len ≤ p.plan.tape.length

theorem generatorSearch_check {p : GeneratorSearchPublic} {s : State}
    (h : GeneratorSearchBefore p s) :
    WP isa (.block (chunkCheck generatorTape)) s (GeneratorSearchChecked p) := by
  obtain ⟨W, hm, hu⟩ := h
  obtain ⟨V, R⟩ := hm.rep
  have hl : p.plan.core.len < 65536 := by rcases p.plan.core.width with hh | hh | hh <;> omega
  refine WP.mono (chunkCheck_frame_ok hm.layout R generatorTape (by decide) (by decide) (by decide)
    hl hu hm.tapeLength ((hm.slots 14 (by simp [generatorSlots])).trans p.plan.savedLength) p.bound p.plan.tapeFits) fun t ⟨hc, hmem, hk⟩ => ?_
  exact ⟨⟨W, generatorMemory_congr hm hmem (hk.mono (by decide)), hu⟩,
    by
      simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hc, GeneratorSearchPublic.exhausted]
      by_cases room : p.plan.core.len ≤ p.plan.tape.length - p.used
      · simp only [ite_eq_left room, decide_eq_false (show ¬ p.plan.tape.length - p.used < p.plan.core.len by omega_using [room])]; rfl
      · simp only [ite_eq_right room, decide_eq_true (show p.plan.tape.length - p.used < p.plan.core.len by omega_using [room])]; rfl⟩

theorem generatorSearch_available {p : GeneratorSearchPublic} {s : State}
    (h : GeneratorSearchChecked p s) (hb : isa.eval (.nonzero .x .x0) s = some false) :
    GeneratorSearchAvailable p s := by
  have he : p.exhausted = false := Option.some.inj (h.2.symm.trans hb)
  have hn := of_decide_eq_false he
  exact ⟨h.1, by have hb := p.bound; omega_using [hn, hb]⟩

theorem generatorSearch_take {p : GeneratorSearchPublic} {s : State}
    (h : GeneratorSearchAvailable p s) :
    WP isa (.block (tapeTake generatorTape)) s (GeneratorSearchTaken p) := by
  obtain ⟨⟨W, hm, hu⟩, room⟩ := h
  obtain ⟨V, R⟩ := hm.rep
  refine WP.mono (chunkTake_ok hm.layout R generatorTape (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hu
    ((hm.slots 14 (by simp [generatorSlots])).trans p.plan.savedLength)) fun t ⟨Lt, Rt, ft, kt⟩ => ?_
  have ff : Frame p.plan.core.changed s.mem t.mem := ft.mono (by
    intro r hr; rcases List.mem_singleton.mp hr with rfl; simp [GeneratorPlan.changed])
  have ht := hm.frame Lt ⟨V, Rt⟩ (by
    intro k hk
    simp only [generatorSlots, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    ff kt.rd kt.wr
  refine ⟨⟨_, ht, ?_, ?_⟩, room⟩
  · simp only [generatorTape, upd, ↓reduceIte]
  · simp [generatorTape, upd, hm.tapeBase]

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! ### `Dsa.AArch64.Generation.GeneratorStepCT`, which only this module used -/

section

/-! # Timing of a complete generator attempt, including both retry decisions -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Impl.Bignum.AArch64

theorem generatorStep_ct (M : Mont) :
    RelCT isa (Two (GeneratorBefore)) (generatorStep M.mm) (fun _ _ => True) := by
  unfold generatorStep
  refine RelCT.seq (two_post (generatorInputRange_ct)
    (fun _ _ h => generatorInputRange_mask h))
    ?_
  refine two_ite (fun _ _ _ hs ht => (generatorTest_ok hs.2).trans (generatorTest_ok ht.2).symm) ?_ ?_
  · exact two_map (fun p : GeneratorPlan => p) (fun _ _ h => h.1.1)
      (generatorStatus_ct 3 (Or.inr rfl))
  · have body : RelCT isa (Two (GeneratorBefore))
        (seqs [generatorEvaluate M.mm, generatorRangeFromFrame true,
          .ite (.zero .x .x3) (.block (stackStatus 3)) (.block (stackStatus 1))]) (fun _ _ => True) := by
      simp only [seqs]
      refine RelCT.seq (two_post (generatorEvaluate_ct M)
        (fun _ _ h => generatorEvaluate_ready M h))
        (RelCT.seq (two_post (generatorOutputRange_ct)
          (fun _ _ h => generatorOutputRange_mask h))
          ?_)
      refine two_ite (fun _ _ _ hs ht => (generatorTest_ok hs.2).trans (generatorTest_ok ht.2).symm) ?_ ?_
      · exact two_map (fun p : GeneratorPlan => p) (fun _ _ h => h.1.1)
          (generatorStatus_ct 3 (Or.inr rfl))
      · exact two_map (fun p : GeneratorPlan => p) (fun _ _ h => h.1.1)
          (generatorStatus_ct 1 (Or.inl rfl))
    exact two_map (fun p : GeneratorPlan => p) (fun _ _ h => h.1.1) body

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Public retry condition and strictly advancing generator tape cursor -/

-- Formerly `VerifiedGarbage/Proof/Dsa/AArch64/Generation/GeneratorSearchBodyCT.lean`, which only this module imported.
section

/-! # A complete generator attempt preserves the tape and returns a public status -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Proof.RsaOaep.AArch64 VG.Impl.RsaOaep.AArch64

def GeneratorSearchPublic.accepted (p : GeneratorSearchPublic) : Bool :=
  if room : p.used + p.plan.core.len ≤ p.plan.tape.length then decide (p.plan.chunk p.used room).accepts else false

def GeneratorSearchBodyAfter (p : GeneratorSearchPublic) (s : State) : Prop :=
  (∃ W, GeneratorSearchMemory p.plan W s ∧
    W 20 = BitVec.ofNat 64 (p.used + p.plan.core.len) ∧ W 19 = if p.accepted then 1 else 3) ∧
    p.used + p.plan.core.len ≤ p.plan.tape.length

theorem generatorSearch_body_ct (M : Mont) :
    RelCT isa (Two (GeneratorSearchTaken)) (generatorStep M.mm) (fun _ _ => True) := by
  apply (generatorStep_ct M).mono
  · rintro s t ⟨p, ⟨⟨Ws, hs, _, ps⟩, room⟩, ⟨⟨Wt, ht, _, pt⟩, _⟩, hsp⟩
    exact ⟨p.plan.chunk p.used room, ⟨Ws, hs.chunk room ps⟩, ⟨Wt, ht.chunk room pt⟩, hsp⟩
  · exact fun _ _ h => h

theorem generatorSearch_body_ready (M : Mont)
    {p : GeneratorSearchPublic} {s : State} (h : GeneratorSearchTaken p s) :
    WP isa (generatorStep M.mm) s (GeneratorSearchBodyAfter p) := by
  obtain ⟨⟨W, hm, hu, hp⟩, room⟩ := h
  have hc := hm.chunk room hp
  have step := generatorStep_ok M hc
  refine WP.mono step fun t ⟨ht, _, ff, hk⟩ => ?_
  have memory := hm.frame ht.layout ht.rep (by
    intro k hk
    simp only [generatorSlots, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    ff hk.rd hk.wr
  refine ⟨⟨_, memory, ?_, ?_⟩, room⟩
  · simpa [upd] using hu
  · simp [upd, GeneratorSearchPublic.accepted, room]

end VG.Proof.Dsa.AArch64.Generation
end

end

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Proof.RsaOaep.AArch64 VG.Impl.RsaOaep.AArch64

def GeneratorSearchPublic.continues (p : GeneratorSearchPublic) : Bool := !p.exhausted && !p.accepted

def GeneratorSearchPublic.next (p : GeneratorSearchPublic) (hc : p.continues = true) : GeneratorSearchPublic where
  plan := p.plan
  used := p.used + p.plan.core.len
  bound := by
    have hn : p.exhausted = false := by
      cases he : p.exhausted <;> simp_all [continues]
    have hb := p.bound
    have h := of_decide_eq_false hn
    omega_using [hb, h]

def GeneratorSearchIterationAfter (p : GeneratorSearchPublic) (s : State) : Prop :=
  isa.eval (.zero .x .x0) s = some p.continues ∧
    ∀ hc : p.continues = true, GeneratorSearchBefore (p.next hc) s

theorem generatorSearch_status {p : GeneratorSearchPublic} {s : State}
    (h : GeneratorSearchBodyAfter p s) :
    WP isa (.block tapeStatus) s (GeneratorSearchIterationAfter p) := by
  obtain ⟨⟨W, hm, hu, hs⟩, room⟩ := h
  obtain ⟨V, R⟩ := hm.rep
  have exhausted : p.exhausted = false := by
    apply decide_eq_false
    omega_using [room]
  refine WP.mono (tapeStatus_ok hm.layout R) fun t ⟨hz, hmem, hk⟩ => ?_
  refine ⟨?_, fun hc => ⟨W, generatorMemory_congr hm hmem (hk.mono (by decide)), hu⟩⟩
  change eval (.zero .x .x0) t = some p.continues
  rw [hz]
  simp only [hs, GeneratorSearchPublic.continues, exhausted, Bool.not_false, Bool.true_and]
  cases p.accepted <;> rfl

theorem generatorSearch_exhausted {p : GeneratorSearchPublic} {s : State}
    (h : GeneratorSearchChecked p s) (hb : isa.eval (.nonzero .x .x0) s = some true) :
    WP isa (.block ([VG.Impl.Bignum.AArch64.movi .x0 3] ++ Impl.Dsa.AArch64.Random.store 152 .x0 ++ [VG.Impl.Bignum.AArch64.movi .x0 1])) s
      (GeneratorSearchIterationAfter p) := by
  obtain ⟨W, hm, _⟩ := h.1
  obtain ⟨V, R⟩ := hm.rep
  have exhausted : p.exhausted = true := Option.some.inj (h.2.symm.trans hb)
  have cont : p.continues = false := by simp [GeneratorSearchPublic.continues, exhausted]
  refine WP.mono (tapeExhausted_ok hm.layout R) fun t ⟨hz, _⟩ => ?_
  exact ⟨by simpa only [cont] using hz, fun hc => by rw [cont] at hc; contradiction⟩

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! A complete generator-tape iteration has a public trace. -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum.AArch64
open VG.Impl.Dsa.AArch64.Generation

theorem generatorIteration_ct (M : Mont) :
    RelCT isa (Two (GeneratorSearchBefore))
      (tapeIteration generatorTape (generatorStep M.mm))
      (Two (GeneratorSearchIterationAfter)) := by
  unfold tapeIteration
  refine RelCT.seq (two_post (two_taint [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide))
    (fun _ _ h => generatorSearch_check h)) ?_
  refine two_ite (fun _ _ _ hs ht => hs.2.trans ht.2.symm) ?_ ?_
  · exact two_post (two_taint [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide))
      (fun _ _ h => generatorSearch_exhausted h.1 h.2)
  · have tail : RelCT isa (Two (GeneratorSearchAvailable))
        (.seq (.block (tapeTake generatorTape))
          (.seq (generatorStep M.mm) (.block tapeStatus)))
        (Two (GeneratorSearchIterationAfter)) := by
      refine RelCT.seq (two_post (two_taint [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide))
        (fun _ _ h => generatorSearch_take h))
        (RelCT.seq (two_post (generatorSearch_body_ct M)
          (fun _ _ h => generatorSearch_body_ready M h)) ?_)
      exact two_post (two_taint [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide))
        (fun _ _ h => generatorSearch_status h)
    exact two_map (fun p : GeneratorSearchPublic => p)
      (fun _ _ h => generatorSearch_available h.1 h.2) tail

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Timing and termination of the complete generator tape search loop -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Impl.Dsa.AArch64.Generation

theorem generatorIteration_ready (M : Mont)
    {p : GeneratorSearchPublic} {s : State} (h : GeneratorSearchBefore p s) :
    WP isa (tapeIteration generatorTape (generatorStep M.mm)) s
      (GeneratorSearchIterationAfter p) := by
  unfold tapeIteration
  refine WP.seq (WP.mono (generatorSearch_check h) fun t ht => ?_)
  refine WP.ite p.exhausted ht.2 (fun he => generatorSearch_exhausted ht (ht.2.trans (congrArg some he))) ?_
  intro he
  have available := generatorSearch_available ht (ht.2.trans (congrArg some he))
  exact WP.seq (WP.mono (generatorSearch_take available) fun _ hv =>
    WP.seq (WP.mono (generatorSearch_body_ready M hv) fun _ hw => generatorSearch_status hw))

private def generatorLoopInv (remaining : Nat) : State → State → Prop :=
  Two fun p s => p.plan.tape.length - p.used + 1 = remaining ∧ GeneratorSearchBefore p s

private theorem generatorLoop_step (M : Mont) (remaining : Nat) :
    RelCT isa (generatorLoopInv remaining)
      (tapeIteration generatorTape (generatorStep M.mm))
      (fun s t => isa.eval (.zero .x .x0) s = isa.eval (.zero .x .x0) t ∧ (isa.eval (.zero .x .x0) s = some false → True) ∧
        (isa.eval (.zero .x .x0) s = some true → ∃ next < remaining, generatorLoopInv next s t)) := by
  have step : RelCT isa (generatorLoopInv remaining)
      (tapeIteration generatorTape (generatorStep M.mm))
      (Two fun p s => p.plan.tape.length - p.used + 1 = remaining ∧ GeneratorSearchIterationAfter p s) := by
    refine two_post ((generatorIteration_ct M).mono
      (fun _ _ => two_mono fun _ _ h => h.2) (fun _ _ _ => True.intro)) ?_
    intro p s h
    exact WP.mono (generatorIteration_ready M h.2) fun _ ht => ⟨h.1, ht⟩
  refine step.mono (fun _ _ h => h) ?_
  rintro s t ⟨p, ⟨hr, hs⟩, ⟨_, ht⟩, hsp⟩
  refine ⟨hs.1.trans ht.1.symm, fun _ => True.intro, fun he => ?_⟩
  have cont : p.continues = true := Option.some.inj (hs.1.symm.trans he)
  have room := (p.next cont).bound
  have positive : 0 < p.plan.core.len := by rcases p.plan.core.width with hh | hh | hh <;> omega_using [hh]
  refine ⟨p.plan.tape.length - (p.used + p.plan.core.len) + 1, ?_, p.next cont,
    ⟨rfl, hs.2 cont⟩, ⟨rfl, ht.2 cont⟩, hsp⟩
  change p.used + p.plan.core.len ≤ p.plan.tape.length at room
  omega_using [hr, positive, room]

theorem generatorLoop_ct (M : Mont) :
    RelCT isa (Two (GeneratorSearchBefore))
      (.loop (tapeIteration generatorTape (generatorStep M.mm)) (.zero .x .x0)) (fun _ _ => True) := by
  rintro s t a b s' t' ⟨p, hs, ht, hsp⟩ es et
  exact RelCT.loop generatorLoopInv (generatorLoop_step M)
    (p.plan.tape.length - p.used + 1) s t a b s' t' ⟨p, ⟨rfl, hs⟩, ⟨rfl, ht⟩, hsp⟩ es et

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # Timing of complete native generator selection from an input tape -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.Dsa.AArch64.Generation VG.Proof.RsaOaep.AArch64 VG.Impl.RsaOaep.AArch64

def GeneratorSearchStart (p : GeneratorSearchPlan) (s : State) : Prop :=
  ∃ W, GeneratorSearchMemory p W s

def GeneratorSearchPlan.start (p : GeneratorSearchPlan) : GeneratorSearchPublic := ⟨p, 0, Nat.zero_le _⟩

theorem generatorSearch_reset {p : GeneratorSearchPlan} {s : State}
    (h : GeneratorSearchStart p s) :
    WP isa (.block (tapeReset generatorTape)) s (GeneratorSearchBefore p.start) := by
  obtain ⟨W, hm⟩ := h
  obtain ⟨V, R⟩ := hm.rep
  refine WP.mono (tapeReset_frame_ok hm.layout R generatorTape (by decide) (by decide))
    fun t ⟨Lt, Rt, ft, kt⟩ => ?_
  have ff : Frame p.core.changed s.mem t.mem := by
    intro a ha
    apply ft a
    right
    have hn := ha ⟨p.core.F, frameBytes⟩ (by simp [GeneratorPlan.changed])
    change ¬ ofs p.core.F a < frameBytes at hn
    change 168 ≤ ofs p.core.F a
    unfold frameBytes at hn
    omega_using [hn]
  refine ⟨upd W 20 0, hm.frame Lt ⟨V, Rt⟩ ?_ ff kt.rd kt.wr, by simp [upd, GeneratorSearchPlan.start]⟩
  intro k hk
  simp only [generatorSlots, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nativeGenerator_ct (M : Mont) :
    RelCT isa (Two (GeneratorSearchStart)) (generatorSearch M.mm) (fun _ _ => True) := by
  unfold generatorSearch tapeLoop
  refine RelCT.seq (two_post (two_taint [] (by intro _ _ _ _ _ _ h; cases h) (by taint_decide))
    (fun _ _ h => generatorSearch_reset h)) ?_
  exact two_map GeneratorSearchPlan.start (fun _ _ h => h) (generatorLoop_ct M)

end VG.Proof.Dsa.AArch64.Generation
