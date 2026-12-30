module

public import Batteries.Tactic.Init
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import VerifiedGarbage.Impl.Ffdh.Arm.Fn
public import VerifiedGarbage.Impl.Ffdh.Arm.Init
public import VerifiedGarbage.Proof.Bignum.Arm.Workspace
public import VerifiedGarbage.Proof.Ffdh.Arm.Backend
public import VerifiedGarbage.Proof.Ffdh.Arm.CachedKeyInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.CombPrecomputeVerified
public import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.Verified
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Verified
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedCheckDomainInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedCheckPrivateInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedCheckPublicInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedDeriveInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedExchangeInstances
public import VerifiedGarbage.Proof.Ffdh.Local
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFill
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.SlotFrame
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.GetElem
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.X25519.Arm.Instr
public import VerifiedGarbage.Spec.Ffdh.Generation
public import VerifiedGarbage.Spec.Ffdh.KeyGeneration
public import VerifiedGarbage.Spec.Ffdh.KeyGenerationContract
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.EntropyRequest
import VerifiedGarbage.Proof.Ffdh.Arm.Block
import VerifiedGarbage.Proof.Ffdh.Arm.InitValues
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Align
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Impl.Ffdh.Arm.Init
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.TCB.Arm.Target

/-! ### `Ffdh.Arm.KeyInit`, which this module and modules that import it used -/

section

/-! ### `Ffdh.Arm.Bounds`, which this module and modules that import it used -/

section

/-! Unsigned public size guards for the native controller entry points. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Impl.Ffdh.Arm
open VG.Proof.X25519.Arm (Rest)

theorem boundTest_ok (s : State) (b : BitVec 16) :
    WP isa (.block (boundTest b)) s fun t =>
      (t.z = decide ((s.gpr .r1).toNat < b.toNat) ∧ t.mem = s.mem) ∧ Rest [.r3, .r12] s t := by
  refine withRest_all [.r3, .r12] ?_ (by rfl) (by rfl)
  have bw : b.toNat < 2 ^ 32 := by have := b.isLt; omega_using []
  have hto : (b.setWidth 32).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bw]
  unfold boundTest
  ffrun [BitVec.add_zero, BitVec.zero_add, hto]
  by_cases h : b.toNat ≤ (s.gpr .r1).toNat
  · simp [h, show ¬ (s.gpr .r1).toNat < b.toNat by omega_using [h]]
  · simp [h, show (s.gpr .r1).toNat < b.toNat by omega_using [h]]

end VG.Proof.Ffdh.Arm

end

end

/-! ARMv7 key-generation controller initialization, including invalid widths. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Impl.Ffdh.Arm VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest)

def keyInitPost (B : Addr) (k : BitVec 32) (t : State) : Prop :=
  if 64 ≤ k.toNat ∧ k.toNat ≤ 1024 then
    t.gpr .r0 = 1 ∧ Spec.Rsa.wordsAt t.mem B 4 = [128, 128, BitVec.ofNat 64 k.toNat, BitVec.ofNat 64 k.toNat]
  else t.gpr .r0 = 0 ∧ Spec.Rsa.wordsAt t.mem B 4 = List.replicate 4 0

theorem keyInit_ok (s : State) {base : BitVec 32}
    (h : Workspace s base 128) (ptr : s.gpr .r0 = base) :
    WP isa KeyGeneration.init s (keyInitPost (State.addr base) (s.gpr .r1)) := by
  have clear (u : State) (rest : Rest [.r3, .r12] s u)
      (invalid : ¬ (64 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 1024)) :
      WP isa clearController u (keyInitPost (State.addr base) (s.gpr .r1)) := by
    refine WP.mono (clearController_ok u (h.congr rest.wr)
      ((rest.gpr .r0 (by simp)).trans ptr)) ?_
    rintro t ⟨result, mem⟩
    simp only [keyInitPost, invalid, ite_false]
    refine ⟨result, ?_⟩
    rw [mem, controlMem_words]
    rfl
  rw [KeyGeneration.init, boundedController, WP.seq_iff]
  refine WP.mono (boundTest_ok s 64) ?_
  rintro u ⟨⟨low, _⟩, restU⟩
  by_cases lower : (s.gpr .r1).toNat < 64
  · refine WP.ite true (by simp only [eval, low, show (64 : BitVec 16).toNat = 64 from rfl,
      lower, decide_true]) (fun _ => clear u restU (by omega_using [lower])) (by intro h; cases h)
  · refine WP.ite false (by simp only [eval, low, show (64 : BitVec 16).toNat = 64 from rfl,
      lower, decide_false]) (by intro h; cases h) (fun _ => ?_)
    rw [WP.seq_iff]
    refine WP.mono (boundTest_ok u 1025) ?_
    rintro v ⟨⟨high, _⟩, restV⟩
    have rest := restU.trans restV
    have count : u.gpr .r1 = s.gpr .r1 := restU.gpr .r1 (by simp)
    rw [count] at high
    by_cases upper : (s.gpr .r1).toNat < 1025
    · refine WP.ite false (by simp only [eval, high, show (1025 : BitVec 16).toNat = 1025 from rfl,
        upper, decide_true, Bool.not_true]) (by intro h; cases h) (fun _ => ?_)
      refine WP.mono (keyInitializeState_ok v (h.congr rest.wr)
        ((rest.gpr .r0 (by simp)).trans ptr)) ?_
      rintro t ⟨result, mem⟩
      have valid : 64 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 1024 := by omega_using [lower, upper]
      simp only [keyInitPost, valid]
      refine ⟨result, ?_⟩
      rw [mem, keyInitValues_words, rest.gpr .r1 (by simp)]
    · refine WP.ite true (by simp only [eval, high, show (1025 : BitVec 16).toNat = 1025 from rfl,
        upper, decide_false, Bool.not_false]) (fun _ => clear v rest (by omega_using [upper])) (by intro h; cases h)

end VG.Proof.Ffdh.Arm

end

end

/-! ### `Ffdh.Arm.InitCT`, which this module and modules that import it used -/

section

/-! Controller initialization depends only on its public arguments. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Impl.Ffdh.Arm

theorem keyInit_ct : RelCT isa (fun s t => ∀ r ∈ [.r0, .r1], s.gpr r = t.gpr r)
    KeyGeneration.init (fun _ _ => True) := by
  apply RelCT.taint (A := taint) (Taint.ofRegs [.r0, .r1]) _ (by taint_decide)
  intro s t h
  exact Taint.agree_ofRegs h

theorem parameterInit_ct : RelCT isa (fun s t => ∀ r ∈ [.r0, .r1, .r2], s.gpr r = t.gpr r)
    Generation.init (fun _ _ => True) := by
  apply RelCT.taint (A := taint) (Taint.ofRegs [.r0, .r1, .r2]) _ (by taint_decide)
  intro s t h
  exact Taint.agree_ofRegs h

end VG.Proof.Ffdh.Arm

end

end

/-! The native key initializer implements the shared public FFDH ABI. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Impl.Ffdh.Arm VG.Proof.Bignum.Arm

def keyPre (s : State) : Prop := s.rd = [] ∧
  s.wr = [⟨State.addr (s.gpr .r0), 128⟩] ∧ (s.gpr .r0).toNat + 128 ≤ 2 ^ 32

def keyPost (s t : State) : Prop :=
  match Spec.Ffdh.keyInit (s.gpr .r1).toNat with
  | none => (t.gpr .r0).toNat = 0 ∧ Spec.Rsa.wordsAt t.mem (State.addr (s.gpr .r0)) 4 = List.replicate 4 0
  | some values => (t.gpr .r0).toNat = 1 ∧
      Spec.Rsa.wordsAt t.mem (State.addr (s.gpr .r0)) 4 = values.map (BitVec.ofNat 64)

def keyPub (s t : State) : Prop := s.sp = t.sp ∧ s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1

def keyContract : Contract isa where
  pre := keyPre
  post := keyPost
  pub := keyPub

theorem keyInit_correct (s : State) (h : keyPre s) :
    ∃ tr t, Exec isa KeyGeneration.init s tr t ∧ abiPreserved s t ∧ keyPost s t := by
  have ws : Workspace s (s.gpr .r0) 128 := ⟨h.2.2, by rw [h.2.1]; simp⟩
  have run := withRest_all [.r0, .r3, .r12] (keyInit_ok s ws rfl) (by rfl) (by rfl)
  obtain ⟨tr, t, exec, post, rest⟩ := run
  refine ⟨tr, t, exec, ⟨?_, rest.sp⟩, ?_⟩
  · intro r hr
    exact rest.gpr r (by revert r; decide)
  · by_cases valid : 64 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 1024
    · simp only [keyInitPost, valid] at post
      have accepted : Spec.Ffdh.keyInit (s.gpr .r1).toNat = some [128, 128, (s.gpr .r1).toNat, (s.gpr .r1).toNat] := by
        simp only [Spec.Ffdh.keyInit, valid.1, valid.2, decide_true, Bool.true_and, ite_true]
      simp only [keyPost, accepted, List.map_cons, List.map_nil]
      exact ⟨by rw [post.1]; rfl, post.2⟩
    · simp only [keyInitPost, valid, ite_false] at post
      have rejected : Spec.Ffdh.keyInit (s.gpr .r1).toNat = none := by
        simp only [Spec.Ffdh.keyInit]
        exact ite_eq_right (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using valid)
      simp only [keyPost, rejected]
      exact ⟨by rw [post.1]; rfl, post.2⟩

private def keySat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 64 | _ => 0
  sp := 0x3000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 128⟩]

theorem keyInit_verified : Verified target KeyGeneration.init (Spec.Ffdh.keyInitContract abi) := by
  refine Verified.of_correct (k := keyContract) keyInit_correct ?_ ?_
  · intro s t tr1 tr2 u v _ _ pub e1 e2
    exact (keyInit_ct s t tr1 tr2 u v (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [pub.2.1, pub.2.2]) e1 e2).1
  · refine {
      pre := by sig_implies_pre [Spec.Ffdh.keyInitContract, Spec.Ffdh.keyInitSig,
        keyContract, keyPre, abi, argRegs, reduceClassify, Loc.val, State.addr]
      post := ?_
      pub := by sig_implies_pub [Spec.Ffdh.keyInitContract, Spec.Ffdh.keyInitSig,
        keyContract, keyPub, abi, argRegs, reduceClassify, Loc.val, State.addr]
      sat := by sig_implies_sat [Spec.Ffdh.keyInitContract, Spec.Ffdh.keyInitSig,
        abi, argRegs, reduceClassify, Loc.val, State.addr] [keySat] using keySat }
    intro s t _ post
    sig_post [Spec.Ffdh.keyInitContract, Spec.Ffdh.keyInitSig, abi, argRegs, reduceClassify, Loc.val, State.addr]
    rw [BitVec.setWidth_append_eq_right]
    exact post

end VG.Proof.Ffdh.Arm

end

/-! ### `Ffdh.Arm.ParameterInit`, which only this module used -/

section

/-! Parameter-controller guards and initialization are native on ARMv7. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Impl.Ffdh.Arm VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest)

def parameterValues (bits : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (Spec.Ffdh.parameterAttempts bits), BitVec.ofNat 64 ((bits + 7) / 8),
    BitVec.ofNat 64 (Spec.Ffdh.parameterEntropy bits), BitVec.ofNat 64 (512 * ((bits + 7) / 8))]

def parameterInitPost (B : Addr) (bits gen : BitVec 32) (t : State) : Prop :=
  if 512 ≤ bits.toNat ∧ bits.toNat ≤ 8192 ∧ (gen = 2 ∨ gen = 5) then
    t.gpr .r0 = 1 ∧ Spec.Rsa.wordsAt t.mem B 4 = parameterValues bits.toNat
  else t.gpr .r0 = 0 ∧ Spec.Rsa.wordsAt t.mem B 4 = List.replicate 4 0

theorem generatorTest_ok (s : State) (g : BitVec 32) (enc : encodable g = true) :
    WP isa (.block [.cmp .r2 (.imm g)]) s fun t =>
      (t.z = decide (s.gpr .r2 = g) ∧ t.mem = s.mem) ∧ Rest [] s t := by
  refine withRest [] ?_ (by intro r _ i hi; simp only [instrs, List.mem_singleton] at hi; subst i; rfl) (by rfl)
  ffrun [enc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro hz
    calc
      s.gpr .r2 = (s.gpr .r2 - g) + g := (BitVec.sub_add_cancel _ _).symm
      _ = 0#32 + g := congrArg (fun x : BitVec 32 => x + g) hz
      _ = g := BitVec.zero_add _
  · intro hz
    rw [hz, BitVec.sub_self]
    rfl

theorem parameterGenerator_ok (s : State) {base : BitVec 32}
    (h : Workspace s base 128) (ptr : s.gpr .r0 = base)
    (lo : 512 ≤ (s.gpr .r1).toNat) (hi : (s.gpr .r1).toNat ≤ 8192) :
    WP isa Generation.generator s (parameterInitPost (State.addr base) (s.gpr .r1) (s.gpr .r2)) := by
  have accept (u : State) (rest : Rest [] s u) (valid : s.gpr .r2 = 2 ∨ s.gpr .r2 = 5) :
      WP isa Generation.initializeState u (parameterInitPost (State.addr base) (s.gpr .r1) (s.gpr .r2)) := by
    refine WP.mono (parameterInitializeState_ok u (h.congr rest.wr)
      ((rest.gpr .r0 (by simp)).trans ptr)) ?_
    rintro t ⟨result, mem⟩
    have good : 512 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 8192 ∧ (s.gpr .r2 = 2 ∨ s.gpr .r2 = 5) := ⟨lo, hi, valid⟩
    simp only [parameterInitPost, good]
    refine ⟨result, ?_⟩
    rw [mem, rest.gpr .r1 (by simp), parameterInitValues_words _ _ _ hi]
    rfl
  have clear (u : State) (rest : Rest [] s u) (invalid : ¬ (s.gpr .r2 = 2 ∨ s.gpr .r2 = 5)) :
      WP isa clearController u (parameterInitPost (State.addr base) (s.gpr .r1) (s.gpr .r2)) := by
    refine WP.mono (clearController_ok u (h.congr rest.wr)
      ((rest.gpr .r0 (by simp)).trans ptr)) ?_
    rintro t ⟨result, mem⟩
    simp only [parameterInitPost, show ¬ (512 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 8192 ∧
      (s.gpr .r2 = 2 ∨ s.gpr .r2 = 5)) by intro hh; exact invalid hh.2.2, ite_false]
    refine ⟨result, ?_⟩
    rw [mem, controlMem_words]
    rfl
  rw [Generation.generator, WP.seq_iff]
  refine WP.mono (generatorTest_ok s 2 (by decide)) ?_
  rintro u ⟨⟨two, _⟩, restU⟩
  by_cases g2 : s.gpr .r2 = 2
  · exact WP.ite true (by simp only [eval, two, g2, decide_true])
      (fun _ => accept u restU (.inl g2)) (by intro h; cases h)
  · refine WP.ite false (by simp only [eval, two, g2, decide_false])
      (by intro h; cases h) (fun _ => ?_)
    rw [WP.seq_iff]
    refine WP.mono (generatorTest_ok u 5 (by decide)) ?_
    rintro v ⟨⟨five, _⟩, restV⟩
    rw [restU.gpr .r2 (by simp)] at five
    by_cases g5 : s.gpr .r2 = 5
    · exact WP.ite true (by simp only [eval, five, g5, decide_true])
        (fun _ => accept v (restU.trans restV) (.inr g5)) (by intro h; cases h)
    · exact WP.ite false (by simp only [eval, five, g5, decide_false])
        (by intro h; cases h) (fun _ => clear v (restU.trans restV) (by simp only [not_or]; exact ⟨g2, g5⟩))

theorem parameterInit_ok (s : State) {base : BitVec 32}
    (h : Workspace s base 128) (ptr : s.gpr .r0 = base) :
    WP isa Generation.init s (parameterInitPost (State.addr base) (s.gpr .r1) (s.gpr .r2)) := by
  have clear (u : State) (rest : Rest [.r3, .r12] s u)
      (invalid : ¬ (512 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 8192)) :
      WP isa clearController u (parameterInitPost (State.addr base) (s.gpr .r1) (s.gpr .r2)) := by
    refine WP.mono (clearController_ok u (h.congr rest.wr)
      ((rest.gpr .r0 (by simp)).trans ptr)) ?_
    rintro t ⟨result, mem⟩
    have bad : ¬ (512 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 8192 ∧
        (s.gpr .r2 = 2 ∨ s.gpr .r2 = 5)) := by intro hh; exact invalid ⟨hh.1, hh.2.1⟩
    simp only [parameterInitPost, bad, ite_false]
    refine ⟨result, ?_⟩
    rw [mem, controlMem_words]
    rfl
  rw [Generation.init, boundedController, WP.seq_iff]
  refine WP.mono (boundTest_ok s 512) ?_
  rintro u ⟨⟨low, _⟩, restU⟩
  by_cases lower : (s.gpr .r1).toNat < 512
  · exact WP.ite true (by simp only [eval, low, show (512 : BitVec 16).toNat = 512 from rfl,
      lower, decide_true]) (fun _ => clear u restU (by omega_using [lower])) (by intro h; cases h)
  · refine WP.ite false (by simp only [eval, low, show (512 : BitVec 16).toNat = 512 from rfl,
      lower, decide_false]) (by intro h; cases h) (fun _ => ?_)
    rw [WP.seq_iff]
    refine WP.mono (boundTest_ok u 8193) ?_
    rintro v ⟨⟨high, _⟩, restV⟩
    have rest := restU.trans restV
    rw [restU.gpr .r1 (by simp)] at high
    by_cases upper : (s.gpr .r1).toNat < 8193
    · refine WP.ite false (by simp only [eval, high, show (8193 : BitVec 16).toNat = 8193 from rfl,
        upper, decide_true, Bool.not_true]) (by intro h; cases h) (fun _ => ?_)
      have lowV : 512 ≤ (v.gpr .r1).toNat := by rw [rest.gpr .r1 (by simp)]; omega_using [lower]
      have highV : (v.gpr .r1).toNat ≤ 8192 := by rw [rest.gpr .r1 (by simp)]; omega_using [upper]
      have done := parameterGenerator_ok v (h.congr rest.wr)
        ((rest.gpr .r0 (by simp)).trans ptr) lowV highV
      rw [rest.gpr .r1 (by simp), rest.gpr .r2 (by simp)] at done
      exact done
    · exact WP.ite true (by simp only [eval, high, show (8193 : BitVec 16).toNat = 8193 from rfl,
        upper, decide_false, Bool.not_false]) (fun _ => clear v rest (by omega_using [upper])) (by intro h; cases h)

end VG.Proof.Ffdh.Arm

end

end

/-! ### `Ffdh.Arm.ParameterInitSpec`, which only this module used -/

section

/-! Relate the ARMv7 guard to the shared initialization specification. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG

theorem generatorNat (g : BitVec 32) (n : Nat) (hn : n < 2 ^ 32) :
    g.toNat = n ↔ g = BitVec.ofNat 32 n := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, h]
  · intro h
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem parameterInit_spec (bits gen : BitVec 32) :
    Spec.Ffdh.parameterInit bits.toNat gen.toNat =
      if 512 ≤ bits.toNat ∧ bits.toNat ≤ 8192 ∧ (gen = 2 ∨ gen = 5) then
        some [Spec.Ffdh.parameterAttempts bits.toNat, (bits.toNat + 7) / 8,
          Spec.Ffdh.parameterEntropy bits.toNat]
      else none := by
  simp only [Spec.Ffdh.parameterInit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, generatorNat gen 2 (by decide), generatorNat gen 5 (by decide), and_assoc]
  rfl

end VG.Proof.Ffdh.Arm

end

end

/-! Native parameter initialization implements the shared FFDH ABI. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Impl.Ffdh.Arm VG.Proof.Bignum.Arm

def parameterPost (s t : State) : Prop :=
  match Spec.Ffdh.parameterInit (s.gpr .r1).toNat (s.gpr .r2).toNat with
  | none => (t.gpr .r0).toNat = 0 ∧ Spec.Rsa.wordsAt t.mem (State.addr (s.gpr .r0)) 4 = List.replicate 4 0
  | some values => (t.gpr .r0).toNat = 1 ∧ ∃ first,
      Spec.Rsa.wordsAt t.mem (State.addr (s.gpr .r0)) 4 = (values ++ [first]).map (BitVec.ofNat 64) ∧
      Proof.Ffdh.FirstAsked (s.gpr .r1).toNat first

def parameterPub (s t : State) : Prop :=
  s.sp = t.sp ∧ s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1 ∧ s.gpr .r2 = t.gpr .r2

def parameterContract : Contract isa where
  pre := keyPre
  post := parameterPost
  pub := parameterPub

theorem parameter_correct (s : State) (h : keyPre s) :
    ∃ tr t, Exec isa Generation.init s tr t ∧ abiPreserved s t ∧ parameterPost s t := by
  have ws : Workspace s (s.gpr .r0) 128 := ⟨h.2.2, by rw [h.2.1]; simp⟩
  have run := withRest_all [.r0, .r2, .r3, .r12] (parameterInit_ok s ws rfl) (by rfl) (by rfl)
  obtain ⟨tr, t, exec, post, rest⟩ := run
  refine ⟨tr, t, exec, ⟨?_, rest.sp⟩, ?_⟩
  · intro r hr
    exact rest.gpr r (by revert r; decide)
  · unfold parameterPost
    rw [parameterInit_spec]
    by_cases valid : 512 ≤ (s.gpr .r1).toNat ∧ (s.gpr .r1).toNat ≤ 8192 ∧ (s.gpr .r2 = 2 ∨ s.gpr .r2 = 5)
    · simp only [parameterInitPost, valid] at post
      simp only [valid]
      exact ⟨by rw [post.1]; rfl, _, post.2, Proof.Ffdh.firstAsked valid.1⟩
    · simp only [parameterInitPost, valid, ite_false] at post
      simp only [valid, ite_false]
      exact ⟨by rw [post.1]; rfl, post.2⟩

private def parameterSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 512 | .r2 => 2 | _ => 0
  sp := 0x3000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 128⟩]

theorem parameterInit_verified : Verified target Generation.init (Proof.Ffdh.parameterInitAskedContract abi) := by
  refine Verified.of_correct (k := parameterContract) parameter_correct ?_ ?_
  · intro s t tr1 tr2 u v _ _ pub e1 e2
    exact (parameterInit_ct s t tr1 tr2 u v (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [pub.2.1, pub.2.2.1, pub.2.2.2]) e1 e2).1
  · refine {
      pre := by sig_implies_pre [Proof.Ffdh.parameterInitAskedContract, Spec.Ffdh.parameterInitSig,
        parameterContract, keyPre, abi, argRegs, reduceClassify, Loc.val, State.addr]
      post := ?_
      pub := by sig_implies_pub [Proof.Ffdh.parameterInitAskedContract, Spec.Ffdh.parameterInitSig,
        parameterContract, parameterPub, abi, argRegs, reduceClassify, Loc.val, State.addr]
      sat := by sig_implies_sat [Proof.Ffdh.parameterInitAskedContract, Spec.Ffdh.parameterInitSig,
        abi, argRegs, reduceClassify, Loc.val, State.addr] [parameterSat] using parameterSat }
    intro s t _ post
    sig_post [Proof.Ffdh.parameterInitAskedContract, Spec.Ffdh.parameterInitSig, abi, argRegs, reduceClassify, Loc.val, State.addr]
    rw [BitVec.setWidth_append_eq_right]
    exact post

end VG.Proof.Ffdh.Arm

end

/-!
# FFDH's functions on ARMv7, without secret residue

Each function as emitted (`Impl.Ffdh.Arm.Fn`) returns with the registers a
callee may change set to constants, and the stack its contract reserves
zeroed if it has frames; `Fn` below has the theorem of each, which its
registration binds.

The initializations have no frames (`Arm.Scrub.verifiedScrubbed`). The others
are one body for every Montgomery product, which calls those of its functions
that differ by their addresses (`Arm.Rec.framedShared`): what that needs of
their code is `CodeOk` of it.

The functions generic over the RSA Montgomery product (`MontBackend`)
prove it once for any implementation: their code with a stub in place of
the product (`holeStub 40`) is evaluated once (`lit_decide`), `fill_holes`
proves that the code with any implementation fills its holes (`FillB`),
from the `CodeOk` the implementation states of its own code
(`MontBackend.mulOk`), and the implementation's rewriting of its callers
keeps it (`MontBackend.callerOk`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.ScrubFill VG.Arm.FrameStack

/-! ## `CodeOk` of the functions generic over the Montgomery product -/

open VG.Arm.FrameStack VG.Impl.Bignum.Arm VG.Proof.Bignum.Arm

theorem checkPublicStub : CodeOk (Impl.Ffdh.Arm.SharedCheckPublic.code (MontCall.op "" (holeStub 40)) (WindowCall.call "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem checkPublicOk (b : MontBackend) : CodeOk (SharedCheckPublic.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedCheckPublic.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk checkPublicStub)

theorem checkDomainStub :
    CodeOk (Impl.Ffdh.Arm.SharedCheckDomain.code (MontCall.op "" (holeStub 40)) (WindowCall.call "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem checkDomainOk (b : MontBackend) : CodeOk (SharedCheckDomain.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedCheckDomain.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk checkDomainStub)

theorem checkPrivateStub :
    CodeOk (Impl.Ffdh.Arm.SharedCheckPrivate.code (MontCall.op "" (holeStub 40)) (WindowCall.call "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem checkPrivateOk (b : MontBackend) : CodeOk (SharedCheckPrivate.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedCheckPrivate.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk checkPrivateStub)

theorem deriveStub : CodeOk (Impl.Ffdh.Arm.SharedDerive.code (MontCall.op "" (holeStub 40)) (WindowCall.call "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem deriveOk (b : MontBackend) : CodeOk (SharedDerive.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedDerive.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk deriveStub)

theorem exchangeStub : CodeOk (Impl.Ffdh.Arm.SharedExchange.code (MontCall.op "" (holeStub 40)) (WindowCall.call "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem exchangeOk (b : MontBackend) : CodeOk (SharedExchange.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedExchange.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk exchangeStub)

theorem precomputeStub :
    CodeOk (Impl.Ffdh.Arm.CombPrecompute.code (MontCall.op "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)
      VettedBound.code) 176 := by
  lit_decide

theorem precomputeOk (b : MontBackend) : CodeOk (combPrecomputeCalledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (Impl.Ffdh.Arm.CombPrecompute.code (MontCall.op b.name b.mul) b.dbl VettedBound.code)
    by have := b.mulOk; have := b.dblOk; fill_holes).codeOk precomputeStub)

theorem cachedAttemptStub : CodeOk (Impl.Ffdh.Arm.CachedKeyGenerate.code CachedKeyGenerate.prepare
    CachedKeyGenerate.sample
    (Impl.Ffdh.Arm.KeyGenerate.tail (Impl.Ffdh.Arm.CachedPower.code (MontCall.op "" (holeStub 40))))) 176 := by
  lit_decide

/-- The cached key-generation attempt, which `vg_ffdh_generate_key_search_cached` calls. -/
theorem cachedAttemptOk (b : MontBackend) : CodeOk (CachedKeyGenerate.native b) 176 :=
  b.callerOk _ _ ((show FillB _ (CachedKeyGenerate.code b) by have := b.mulOk; fill_holes).codeOk cachedAttemptStub)

theorem cachedSearchStub :
    CodeOk (Impl.Ffdh.Arm.KeySearch.codeFor GenerationPolicy.cached.cachedContext (.call "" (holeStub 176))) 240 := by
  lit_decide

theorem cachedSearchOk (b : MontBackend) : CodeOk (KeySearch.calledCode (CachedKeyGenerate.backend b)) 240 :=
  (show FillB _ (KeySearch.calledCode (CachedKeyGenerate.backend b)) by
    have : CodeOk (CachedKeyGenerate.backend b).generateKey 176 := cachedAttemptOk b
    fill_holes).codeOk cachedSearchStub

/-! ## `CodeOk` of the parameter search, generic over the Miller–Rabin round -/

open VG.Proof.MillerRabin.Arm in
/-- What the cleanup needs of a round: its `stack` and `icallFree`, which
each implementation states of its own code. -/
theorem roundOk (v : RoundImpl) : CodeOk v.code 104 := ⟨v.stack, v.icallFree⟩

theorem candidateStub :
    CodeOk (Impl.Ffdh.Arm.ParameterCandidate.code (MontCall.op "" (holeStub 40)) "" (holeStub 104)) 232 := by
  lit_decide

open VG.Proof.MillerRabin.Arm in
/-- The sieved candidate, which `vg_ffdh_generate_parameters` calls, with the
round `v` and the Montgomery product `b`. -/
theorem candidateOk (v : RoundImpl) (b : MontBackend) : CodeOk (parameterBackend v b).candidate 232 :=
  b.callerOk _ _ ((show FillB _ (Impl.Ffdh.Arm.ParameterCandidate.code (MontCall.op b.name b.mul) v.name v.code) by
    have := roundOk v; have := b.mulOk; fill_holes).codeOk candidateStub)

theorem parameterSearchStub : CodeOk (Impl.Ffdh.Arm.ParameterSearch.code (.call "" (holeStub 232))) 280 := by
  lit_decide

open VG.Proof.MillerRabin.Arm in
theorem parameterSearchOk (v : RoundImpl) (b : MontBackend) :
    CodeOk (Impl.Ffdh.Arm.ParameterSearch.code
      (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)) 280 :=
  (show FillB _ (Impl.Ffdh.Arm.ParameterSearch.code
      (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)) by
    have := candidateOk v b; fill_holes).codeOk parameterSearchStub

end VG.Proof.Ffdh.Arm.Scrub

namespace VG.Proof.Ffdh.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_ffdh_key_generation_init`. -/
theorem keyInit : VerifiedScrubbed target Impl.Ffdh.Arm.Fn.keyInit (Spec.Ffdh.keyInitContract abi) 32 :=
  verifiedScrubbed (api := Spec.Ffdh.keyInitApi)
    { code := Impl.Ffdh.Arm.KeyGeneration.init, verified := Proof.Ffdh.Arm.keyInit_verified } rfl

/-- `vg_ffdh_parameter_generation_init`. -/
theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Ffdh.Arm.Fn.parameterInit (Proof.Ffdh.parameterInitAskedContract abi) 32 :=
  verifiedScrubbed (api := Proof.Ffdh.parameterInitAskedApi)
    { code := Impl.Ffdh.Arm.Generation.init, verified := Proof.Ffdh.Arm.parameterInit_verified } rfl

theorem parameterInit :
    VerifiedScrubbed target Impl.Ffdh.Arm.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract abi) 32 :=
  Proof.Ffdh.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Ffdh.parameterInitOut.Of abi Impl.Ffdh.Arm.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract abi) :=
  Proof.Ffdh.parameterInit_public parameterInit_asked

open VG.Proof.Bignum.Arm in
/-- The functions of the Montgomery product `b` that precomputation calls by their addresses. -/
def precomputeFns (b : MontBackend) : List String := [b.name, b.dblName]

open VG.Proof.Bignum.Arm in
/-- The functions of the Montgomery product `b` that an exponentiation calls by their addresses. The windows are last,
since they call the product. -/
def powFns (b : MontBackend) : List String := [b.name, b.dblName, VG.Impl.Bignum.Arm.WindowCall.name b.name]

open VG.Proof.Bignum.Arm in
/-- The function of the Montgomery product `b` that the search for a cached key calls by its address. -/
def mulFns (b : MontBackend) : List String := [b.name]

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_domain`, with the Montgomery product `b`. -/
theorem checkDomain (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkDomain (powFns b) (SharedCheckDomain.calledCode b))
      (Spec.Ffdh.checkDomainContract ((abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts).withFns (powFns b))
        (176 + 24 + 16)) 32 :=
  framedShared (Proof.Ffdh.checkDomain_local _) (Verified.withFns _ _ (SharedCheckDomain.called_verified b)) (Scrub.checkDomainOk b)
    (by
      change ∃ s, (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) (176 + 24 + 16)).pre s
      exact sat_grow (.consts _) Proof.Ffdh.Arm.SharedCheckDomain.sat)
    (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_private`, with the Montgomery product `b`. -/
theorem checkPrivate (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkPrivate (powFns b) (SharedCheckPrivate.calledCode b))
      (Spec.Ffdh.checkPrivateContract (abi.withFns (powFns b))
        (176 + 40 + 32)) 32 :=
  framedShared (Proof.Ffdh.checkPrivate_local _) (Verified.withFns _ _ (SharedCheckPrivate.called_verified b)) (Scrub.checkPrivateOk b)
    (by
      change ∃ s, (Spec.Ffdh.checkPrivateContract abi (176 + 40 + 32)).pre s
      exact sat_grow .plain Proof.Ffdh.Arm.SharedCheckPrivate.sat)
    (FrameAbi.fns' (FrameAbi.plain _ (by decide)) _ _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_public`, with the Montgomery product `b`. -/
theorem checkPublic (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkPublic (powFns b) (SharedCheckPublic.calledCode b))
      (Spec.Ffdh.checkPublicContract (abi.withFns (powFns b))
        (176 + 32 + 24)) 32 :=
  framedShared (Proof.Ffdh.checkPublic_local _) (Verified.withFns _ _ (SharedCheckPublic.called_verified b)) (Scrub.checkPublicOk b)
    (by
      change ∃ s, (Spec.Ffdh.checkPublicContract abi (176 + 32 + 24)).pre s
      exact sat_grow .plain Proof.Ffdh.Arm.sharedCheckPublic_sat)
    (FrameAbi.fns' (FrameAbi.plain _ (by decide)) _ _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_derive_public`, with the Montgomery product `b`. -/
theorem derivePublic (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.derivePublic (powFns b) (SharedDerive.calledCode b))
      (Spec.Ffdh.derivePublicContract (abi.withFns (powFns b))
        (176 + 40 + 32)) 32 :=
  framedShared (Proof.Ffdh.derivePublic_local _) (Verified.withFns _ _ (SharedDerive.called_verified b)) (Scrub.deriveOk b)
    (by
      change ∃ s, (Spec.Ffdh.derivePublicContract abi (176 + 40 + 32)).pre s
      exact sat_grow .plain Proof.Ffdh.Arm.SharedDerive.sat)
    (FrameAbi.fns' (FrameAbi.plain _ (by decide)) _ _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_exchange`, with the Montgomery product `b`. -/
theorem exchange (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.exchange (powFns b) (SharedExchange.calledCode b))
      (Spec.Ffdh.exchangeContract (abi.withFns (powFns b))
        (176 + 48 + 40)) 32 :=
  framedShared (Proof.Ffdh.exchange_local _) (Verified.withFns _ _ (SharedExchange.called_verified b)) (Scrub.exchangeOk b)
    (by
      change ∃ s, (Spec.Ffdh.exchangeContract abi (176 + 48 + 40)).pre s
      exact sat_grow .plain Proof.Ffdh.Arm.SharedExchange.sat)
    (FrameAbi.fns' (FrameAbi.plain _ (by decide)) _ _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_key_precompute`, with the Montgomery product `b`. -/
theorem generationPrecompute (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.generationPrecompute (precomputeFns b) (combPrecomputeCalledCode b))
      (Spec.Ffdh.generationPrecomputeContract ((abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts).withFns (precomputeFns b))
        (176 + 24 + 24)) 32 :=
  framedShared (Proof.Ffdh.generationPrecompute_local _) (Verified.withFns _ _ (combPrecomputeCalled_verified b)) (Scrub.precomputeOk b)
    (by
      change ∃ s, (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) (176 + 24 + 24)).pre s
      exact sat_grow (.consts _) Proof.Ffdh.Arm.combPrecompute_sat)
    (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_key_search_cached`, with the Montgomery product `b`. -/
theorem cachedKeySearch (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.cachedKeySearch (mulFns b) (KeySearch.calledCode (CachedKeyGenerate.backend b)))
      (Spec.Ffdh.cachedKeySearchContract (abi.withFns (mulFns b))
        (240 + 56 + 56)) 32 :=
  framedShared (Proof.Ffdh.cachedKeySearch_local _) (Verified.withFns _ _ (KeySearch.verified (CachedKeyGenerate.backend b))) (Scrub.cachedSearchOk b)
    (by
      change ∃ s, (Spec.Ffdh.cachedKeySearchContract abi (240 + 56 + 56)).pre s
      exact sat_grow .plain Proof.Ffdh.Arm.KeySearch.cached_sat)
    (FrameAbi.fns' (FrameAbi.plain _ (by decide)) _ _)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
/-- The functions of the Montgomery product `b` and the Miller–Rabin round `v` that the parameter search calls by
their addresses. The round is last, since it calls a product. -/
def parameterFns (v : RoundImpl) (b : MontBackend) : List String := [b.name, v.name]

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
/-- The addresses that the parameter search calls are public. -/
abbrev parameterAbi (v : RoundImpl) (b : MontBackend) : Abi isa :=
  (abi.withConsts Impl.Ffdh.Arm.ParameterCandidate.trialConsts).withFns (parameterFns v b)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
/-- The code of `vg_ffdh_generate_parameters` before its cleanup and the choice of functions. -/
abbrev parameterCode (v : RoundImpl) (b : MontBackend) : Prog isa :=
  Impl.Ffdh.Arm.ParameterSearch.code (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_parameters`, with the Miller–Rabin round `v` and the
Montgomery product `b`. -/
theorem sievedParameterSearch_asked (v : RoundImpl) (b : MontBackend) :
    VerifiedScrubbed target
      (Impl.Ffdh.Arm.Fn.sievedParameterSearchBody (parameterFns v b) (parameterCode v b))
      (Proof.Ffdh.sievedParameterSearchAskedContract (parameterAbi v b) (280 + 40 + 32)) 32 :=
  framedShared (Proof.Ffdh.sievedParameterSearchAsked_local _)
    (Verified.withFns _ _ (ParameterSearch.verified (parameterBackend v b))) (Scrub.parameterSearchOk v b)
    (by
      change ∃ s, (Proof.Ffdh.sievedParameterSearchAskedContract ParameterSearch.searchAbi (280 + 40 + 32)).pre s
      exact sat_grow (.consts _) Proof.Ffdh.Arm.ParameterSearch.search_sat)
    (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
theorem sievedParameterSearch (v : RoundImpl) (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.sievedParameterSearch (parameterFns v b) (parameterCode v b))
      (Spec.Ffdh.sievedParameterSearchContract (parameterAbi v b) (280 + 40 + 32)) 32 :=
  VG.Arm.verifiedScrubbed_align 5 (Proof.Ffdh.sievedParameterSearch_imp (sievedParameterSearch_asked v b) id)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
theorem sievedParameterSearch_public (v : RoundImpl) (b : MontBackend) :
    Spec.Ffdh.sievedParameterSearchOut.Of ParameterSearch.searchAbi
      (Impl.Ffdh.Arm.Fn.sievedParameterSearch (parameterFns v b) (parameterCode v b))
      (Spec.Ffdh.sievedParameterSearchContract (parameterAbi v b) (280 + 40 + 32)) :=
  VG.Arm.publicOut_align 5 (Proof.Ffdh.sievedParameterSearch_public (sievedParameterSearch_asked v b))

end VG.Proof.Ffdh.Arm.Fn
