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

The initializations have no frames (`Arm.Scrub.verifiedScrubbed`). What the
cleanup of the others needs of their code (`Arm.Scrub.scrubSideF`) is
`CodeOk` of it, and their postconditions read the memory on return only
within their buffers (`Arm.Scrub.PostOut`; `postOut_of_local_pre` where the
length a postcondition reads is one the precondition equates with the
buffer's).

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

theorem checkDomainOut :
    PostOut (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) 176)
      (Spec.Ffdh.checkDomainSig.retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen _ h => by
    iterate 5
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact h

theorem checkPrivateOut :
    PostOut (Spec.Ffdh.checkPrivateContract abi 176) (Spec.Ffdh.checkPrivateSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    iterate 9
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact h

/-! ## What the postconditions read -/
/-- `postOut_of_local`, for a postcondition that reads the memory on return
only within the buffers given the precondition (a buffer's length that the
precondition equates with another argument). -/
theorem postOut_of_local_pre {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -, -, -, hpre⟩ := hs
    have hpre' : Curry.apply (sig.words A.ptrBits) pre (vals s) (A.mem s) := by
      cases hal : A.alignsBufs
      · simpa only [hal, Bool.cond_false] using hpre
      · simp only [hal, Bool.cond_true] at hpre; exact hpre.1
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hA.mem] at hpre'
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) hpre'
      (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

/-- The byte `k` of a region of more than `k` bytes at `o`. -/
theorem contains_of {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega_using [hk]

/-- The `n` octets at `o` read the memory only within `⟨o, N * 1⟩`, `n ≤ N`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N * 1⟩ a 1 → m₁ a = m₂ a) (hn : n ≤ N) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (contains_of (by omega_using [this, hn]))).symm

/-- A 64-bit argument word's value at a narrower width is at most the word's. -/
theorem toNat_sw_le {w : Nat} (x : BitVec 64) : (x.setWidth w).toNat ≤ x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

theorem written_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} {r : BitVec 32} {v : Option (List Byte)}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (h : Spec.Rsa.written m₁ o n r v) :
    Spec.Rsa.written m₂ o n r v := by
  cases v <;> simpa only [Spec.Rsa.written, e] using h

theorem checkPublicOut :
    PostOut (Spec.Ffdh.checkPublicContract abi 176) (Spec.Ffdh.checkPublicSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact h

theorem exchangeOut :
    PostOut (Spec.Ffdh.exchangeContract abi 176) (Spec.Ffdh.exchangeSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 10) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 9
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    have e := bytesAt_of hb.1 (toNat_sw_le (w := abi.ptrBits) outLen)
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.exchangeSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.exchangeSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    exact fun hd hp => written_of e (h hd hp)

theorem derivePublicOut :
    PostOut (Spec.Ffdh.derivePublicContract abi 176) (Spec.Ffdh.derivePublicSig.retBits 32) :=
  postOut_of_local_pre ScrubAbi.plain fun vs m m₁ m₂ r hlen hp hb h => by
    obtain ⟨y, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 8) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨yLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 2
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨pLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 4
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _] _ _ m at hp
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.derivePublicSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.derivePublicSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
    rw [bytesAt_of hb.1 (by rw [← hp.2.2.1]; exact toNat_sw_le yLen)]
    exact h

theorem generationPrecomputeOut :
    PostOut (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) 176)
      (Spec.Ffdh.generationPrecomputeSig.retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ctxLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 5
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.generationPrecomputeSig.retBits 32) → Prop) [_, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.generationPrecomputeSig.retBits 32) → Prop) [_, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    rw [wordsAt_of (n := (BitVec.setWidth _ ctxLen).toNat) hb.1 (Nat.mul_le_mul_right 8 (toNat_sw_le ctxLen))]
    exact h

theorem cachedKeySearchOut :
    PostOut (Spec.Ffdh.cachedKeySearchContract abi 240) (Spec.Ffdh.cachedKeySearchSig.retBits 32) :=
  postOut_of_local_pre ScrubAbi.plain fun vs m m₁ m₂ r hlen hp hb h => by
    obtain ⟨x, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 14) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨xLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨y, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨yLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨used, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨state, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 2
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, List.cons_append, List.nil_append,
      Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.cachedKeySearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.cachedKeySearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
    rw [bytesAt_of hb.1 (by rw [← hp.2.2.1]; exact toNat_sw_le xLen),
      bytesAt_of hb.2.1 (by rw [← hp.2.2.2.1]; exact toNat_sw_le yLen),
      wordsAt_of hb.2.2.2.2.2.2.1, wordsAt_of hb.2.2.1]
    exact h

theorem sievedParameterSearchOut :
    PostOut ParameterSearch.searchContract (Spec.Ffdh.parameterSearchSig.retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 9) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 8
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.parameterSearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.parameterSearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    rw [bytesAt_of hb.1 (toNat_sw_le (w := ParameterSearch.searchAbi.ptrBits) outLen), wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
    exact h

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

theorem frameOk_176 : FrameOk 176 := by decide

theorem frameOk_240 : FrameOk 240 := by decide

theorem frameOk_280 : FrameOk 280 := by decide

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
/-- `vg_ffdh_check_domain`, with the Montgomery product `b`. -/
theorem checkDomain (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkDomain (SharedCheckDomain.calledCode b))
      (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) (176 + 16)) 32 :=
  framedAll (api := Spec.Ffdh.checkDomainApi)
    { code := SharedCheckDomain.calledCode b, verified := SharedCheckDomain.called_verified b }
    Scrub.checkDomainOut (scrubSideF_of (Scrub.checkDomainOk b) Scrub.frameOk_176 _)
    (Proof.Ffdh.checkDomain_local _)
    (sat_grow (.consts _) Proof.Ffdh.Arm.SharedCheckDomain.sat)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_private`, with the Montgomery product `b`. -/
theorem checkPrivate (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkPrivate (SharedCheckPrivate.calledCode b))
      (Spec.Ffdh.checkPrivateContract abi (176 + 32)) 32 :=
  framedAll (api := Spec.Ffdh.checkPrivateApi)
    { code := SharedCheckPrivate.calledCode b, verified := SharedCheckPrivate.called_verified b }
    Scrub.checkPrivateOut (scrubSideF_of (Scrub.checkPrivateOk b) Scrub.frameOk_176 _)
    (Proof.Ffdh.checkPrivate_local _)
    (sat_grow .plain Proof.Ffdh.Arm.SharedCheckPrivate.sat)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_public`, with the Montgomery product `b`. -/
theorem checkPublic (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkPublic (SharedCheckPublic.calledCode b))
      (Spec.Ffdh.checkPublicContract abi (176 + 24)) 32 :=
  framedAll (api := Spec.Ffdh.checkPublicApi)
    { code := SharedCheckPublic.calledCode b, verified := SharedCheckPublic.called_verified b }
    Scrub.checkPublicOut (scrubSideF_of (Scrub.checkPublicOk b) Scrub.frameOk_176 _)
    (Proof.Ffdh.checkPublic_local _)
    (sat_grow .plain Proof.Ffdh.Arm.sharedCheckPublic_sat)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_derive_public`, with the Montgomery product `b`. -/
theorem derivePublic (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.derivePublic (SharedDerive.calledCode b))
      (Spec.Ffdh.derivePublicContract abi (176 + 32)) 32 :=
  framedAll (api := Spec.Ffdh.derivePublicApi)
    { code := SharedDerive.calledCode b, verified := SharedDerive.called_verified b }
    Scrub.derivePublicOut (scrubSideF_of (Scrub.deriveOk b) Scrub.frameOk_176 _)
    (Proof.Ffdh.derivePublic_local _)
    (sat_grow .plain Proof.Ffdh.Arm.SharedDerive.sat)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_exchange`, with the Montgomery product `b`. -/
theorem exchange (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.exchange (SharedExchange.calledCode b))
      (Spec.Ffdh.exchangeContract abi (176 + 40)) 32 :=
  framedAll (api := Spec.Ffdh.exchangeApi)
    { code := SharedExchange.calledCode b, verified := SharedExchange.called_verified b }
    Scrub.exchangeOut (scrubSideF_of (Scrub.exchangeOk b) Scrub.frameOk_176 _)
    (Proof.Ffdh.exchange_local _)
    (sat_grow .plain Proof.Ffdh.Arm.SharedExchange.sat)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_key_precompute`, with the Montgomery product `b`. -/
theorem generationPrecompute (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.generationPrecompute (combPrecomputeCalledCode b))
      (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) (176 + 24)) 32 :=
  framedAll (api := Spec.Ffdh.generationPrecomputeApi)
    { code := combPrecomputeCalledCode b, verified := combPrecomputeCalled_verified b }
    Scrub.generationPrecomputeOut (scrubSideF_of (Scrub.precomputeOk b) Scrub.frameOk_176 _)
    (Proof.Ffdh.generationPrecompute_local _)
    (sat_grow (.consts _) Proof.Ffdh.Arm.combPrecompute_sat)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_key_search_cached`, with the Montgomery product `b`. -/
theorem cachedKeySearch (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.cachedKeySearch (KeySearch.calledCode (CachedKeyGenerate.backend b)))
      (Spec.Ffdh.cachedKeySearchContract abi (240 + 56)) 32 :=
  framedAll (api := Spec.Ffdh.cachedKeySearchApi)
    { code := KeySearch.calledCode (CachedKeyGenerate.backend b)
      verified := KeySearch.verified (CachedKeyGenerate.backend b) }
    Scrub.cachedKeySearchOut (scrubSideF_of (Scrub.cachedSearchOk b) Scrub.frameOk_240 _)
    (Proof.Ffdh.cachedKeySearch_local _)
    (sat_grow .plain Proof.Ffdh.Arm.KeySearch.cached_sat)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_parameters`, with the Miller–Rabin round `v` and the
Montgomery product `b`. -/
theorem sievedParameterSearch_asked (v : RoundImpl) (b : MontBackend) :
    VerifiedScrubbed target
      (Impl.Ffdh.Arm.Fn.sievedParameterSearchBody (Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)))
      (Proof.Ffdh.sievedParameterSearchAskedContract ParameterSearch.searchAbi (280 + 32)) 32 :=
  framedAll (api := Proof.Ffdh.sievedParameterSearchAskedApi)
    { code := Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)
      consts := Impl.Ffdh.Arm.ParameterCandidate.trialConsts
      verified := ParameterSearch.verified (parameterBackend v b) }
    Scrub.sievedParameterSearchOut (scrubSideF_of (Scrub.parameterSearchOk v b) Scrub.frameOk_280 _)
    (Proof.Ffdh.sievedParameterSearchAsked_local _)
    (sat_grow (.consts _) Proof.Ffdh.Arm.ParameterSearch.search_sat)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
theorem sievedParameterSearch (v : RoundImpl) (b : MontBackend) :
    VerifiedScrubbed target
      (Impl.Ffdh.Arm.Fn.sievedParameterSearch (Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)))
      (Spec.Ffdh.sievedParameterSearchContract ParameterSearch.searchAbi (280 + 32)) 32 :=
  VG.Arm.verifiedScrubbed_align 5 (Proof.Ffdh.sievedParameterSearch_imp (sievedParameterSearch_asked v b) id)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
theorem sievedParameterSearch_public (v : RoundImpl) (b : MontBackend) :
    Spec.Ffdh.sievedParameterSearchOut.Of ParameterSearch.searchAbi
      (Impl.Ffdh.Arm.Fn.sievedParameterSearch (Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)))
      (Spec.Ffdh.sievedParameterSearchContract ParameterSearch.searchAbi (280 + 32)) :=
  VG.Arm.publicOut_align 5 (Proof.Ffdh.sievedParameterSearch_public (sievedParameterSearch_asked v b))

end VG.Proof.Ffdh.Arm.Fn
