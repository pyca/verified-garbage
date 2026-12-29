module

import VerifiedGarbage.Proof.Ffdh.VettedTableFacts
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.Fn
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.KeyGeneration.Init
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.Cached.PcCT
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.Cached.SearchProof.Verified
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.CheckPrivate.Verified
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.Derive.Front
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.Domain.CheckPublicCT
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.Domain.ExchangeCorrect
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.Generation.Init
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.Generation.Search.Verified
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.InitCommon
public import VerifiedGarbage.Proof.Ffdh.PPC64LE.VettedValidation.Verified
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Rsa.PPC64LE.Scrub
public import VerifiedGarbage.Proof.Variants.MillerRabin.PPC64LE
public import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Ffdh.DerivePublicContract
public import VerifiedGarbage.Spec.Ffdh.KeyGenerationContract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgsConsts
import VerifiedGarbage.Proof.Ffdh.Local
import VerifiedGarbage.Proof.Ffdh.PPC64LE.Cached.SearchProof.Implies
import Mathlib.Tactic.SplitIfs
import VerifiedGarbage.Proof.Ffdh.PPC64LE.Derive.CT
import VerifiedGarbage.Proof.Ffdh.PPC64LE.Derive.Correct
import VerifiedGarbage.Proof.Ffdh.PPC64LE.Domain.ExchangeCT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Residue
import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
meta import VerifiedGarbage.Impl.Ffdh.PPC64LE.KeyGeneration.Init
meta import VerifiedGarbage.Proof.Ffdh.PPC64LE.InitCommon
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Residue
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-! ### `Ffdh.PPC64LE.Derive.Implies`, which only this module used -/

section

/-!
# `vg_ffdh_derive_public` on PPC64LE: the shared contract

`dpContract` states the shared contract on the registers and the stack
(`dp_implies`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.PPC64LE.Derive

open VG VG.PPC64LE

theorem dpStackArgs_one (s : State) : List.map (stackArg s) (List.range 1) = [stackArg s 0] := rfl

/-- A state meeting `dpContract.pre`: a 512-bit p without q, `y` at `0x1000`,
the domain at `0x2000`, x at `0x3000`, the working space at `0x4000`, and
the stack argument at `0x9060`. -/
def dpSatState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 64 | .r5 => 0x2000 | .r6 => 128 | .r7 => 64 | .r8 => 0x3000 | .r9 => 1
    | .r10 => 0x4000 | _ => 0
  lr := 0
  sp := 0x9000
  mem a := bif Nat.beq a.toNat 0x9060 then 0x20 else bif Nat.beq a.toNat 0x9061 then 0x04 else 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x9060, 8⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x4000, 8448⟩]

theorem dp_implies : dpContract.Implies (Spec.Ffdh.derivePublicContract abi) where
  pre := by
    intro s h
    sig_pre [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, dpContract,
      dpStackArgs_one, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false] at h
    sig_split h
    sig_reduce [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, dpContract,
      dpStackArgs_one, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false]
    sig_simp [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, dpContract,
      dpStackArgs_one, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false] []
    sig_and_intros
    sig_close
    all_goals first
      | with_reducible assumption
      | sig_disjoint_symm
      | omega
      | (sig_simp_only [Nat.mul_comm] at *
         first | with_reducible assumption | sig_disjoint_symm)
      | (simp only [Sig.pairFacts, List.filterMap_cons, List.filterMap_nil, Bool.or_false, Bool.cond_true,
          Sig.conj_cons, List.nil_append, List.cons_append] at *
         simp_all only [dpStack])
  post := by
    sig_implies_post [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, dpContract,
      dpStackArgs_one, List.getD_cons_succ, List.getD_cons_zero]
  pub := by
    sig_implies_pub [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, dpContract,
      dpStackArgs_one, dpLeak, List.getD_cons_succ, List.getD_cons_zero]
  sat := by
    sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, dpContract,
      dpStackArgs_one, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
      Spec.Ffdh.domainLenValid] [dpSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using dpSatState

/-- A state that meets `vg_ffdh_derive_public`'s contract with the stack its frame record and the copies of its
stack arguments take (`framedArgs`). -/
theorem derivePublicArgsSat : ∃ s, (Spec.Ffdh.derivePublicContract abi 168).pre s := by
  sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, dpContract,
    dpStackArgs_one, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
    List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
    List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
    Spec.Ffdh.domainLenValid] [dpSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using dpSatState

end VG.Proof.Ffdh.PPC64LE.Derive

end

end

/-!
# `vg_ffdh_derive_public` on PPC64LE: verified against the shared contract

With correctness (`dp_correct`), constant time (`dp_ct`) and the shared
contract (`dp_implies`), `derivePublic` is verified (`dp_verified`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.PPC64LE.Derive

open VG VG.PPC64LE VG.Impl.Ffdh.PPC64LE.Derive

/-- `vg_ffdh_derive_public`. -/
theorem dp_verified : Verified target derivePublic (Spec.Ffdh.derivePublicContract abi) :=
  Verified.of_correct dp_correct dp_ct dp_implies

end VG.Proof.Ffdh.PPC64LE.Derive

end

/-!
# `vg_ffdh_check_public` on PPC64LE: verified against the shared contract

`cpContract` states the shared contract on the registers (`cp_implies`);
with correctness (`cp_correct`) and constant time (`cp_ct`), `checkPublic`
is verified (`cp_verified`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.PPC64LE.Domain

open VG VG.PPC64LE VG.Impl.Ffdh.PPC64LE.Domain

/-- A state meeting `cpContract.pre`: a 512-bit p without q, the domain at
`0x1000`, y at `0x2000` and the working space at `0x4000`. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 128 | .r5 => 64 | .r6 => 0x2000 | .r7 => 64 | .r8 => 0x4000 | .r9 => 1056
    | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 128⟩, ⟨0x2000, 64⟩]
  wr := [⟨0x4000, 8448⟩]

theorem cp_implies : cpContract.Implies (Spec.Ffdh.checkPublicContract abi) := by
  sig_implies [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, cpContract,
    Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid] [satState] using satState

/-- `vg_ffdh_check_public`. -/
theorem cp_verified : Verified target checkPublic (Spec.Ffdh.checkPublicContract abi) :=
  Verified.of_correct cp_correct cp_ct cp_implies

end VG.Proof.Ffdh.PPC64LE.Domain

end

/-!
# `vg_ffdh_exchange` on PPC64LE: verified against the shared contract

`exContract` states the shared contract on the registers and the stack
(`ex_implies`); with correctness (`ex_correct`) and constant time
(`ex_ct`), `exchange` is verified (`ex_verified`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.PPC64LE.Domain

open VG VG.PPC64LE VG.Impl.Ffdh.PPC64LE.Domain

theorem exStackArgs_three (s : State) :
    List.map (stackArg s) (List.range 3) = [stackArg s 0, stackArg s 1, stackArg s 2] := rfl

/-- A state meeting `exContract.pre`: a 512-bit p without q, `out` at
`0x1000`, the domain at `0x2000`, x at `0x3000`, the peer at `0x3100`, the
working space at `0x4000`, and the stack arguments at `0x9060`. -/
def exSatState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 64 | .r5 => 0x2000 | .r6 => 128 | .r7 => 64 | .r8 => 0x3000 | .r9 => 1
    | .r10 => 0x3100 | _ => 0
  lr := 0
  sp := 0x9000
  mem a := bif Nat.beq a.toNat 0x9060 then 64 else bif Nat.beq a.toNat 0x9069 then 0x40 else
    bif Nat.beq a.toNat 0x9070 then 0x20 else bif Nat.beq a.toNat 0x9071 then 0x04 else 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x3100, 64⟩, ⟨0x9060, 24⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x4000, 8448⟩]

theorem ex_implies : exContract.Implies (Spec.Ffdh.exchangeContract abi) where
  pre := by
    intro s h
    sig_pre [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, exContract,
      exStackArgs_three, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false] at h
    sig_split h
    sig_reduce [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, exContract,
      exStackArgs_three, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false]
    sig_simp [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, exContract,
      exStackArgs_three, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false] []
    sig_and_intros
    sig_close
    all_goals first
      | with_reducible assumption
      | sig_disjoint_symm
      | omega
      | (sig_simp_only [Nat.mul_comm] at *
         first | with_reducible assumption | sig_disjoint_symm)
      | (simp only [Sig.pairFacts, List.filterMap_cons, List.filterMap_nil, Bool.or_true, Bool.or_false,
          Bool.cond_true, Bool.cond_false, Sig.conj_cons, List.nil_append, List.cons_append] at *
         simp_all only [exStack])
  post := by
    sig_implies_post [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, exContract,
      exStackArgs_three, List.getD_cons_succ, List.getD_cons_zero]
  pub := by
    sig_implies_pub [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, exContract,
      exStackArgs_three, exLeak, List.getD_cons_succ, List.getD_cons_zero]
  sat := by
    sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, exContract,
      exStackArgs_three, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
      Spec.Ffdh.domainLenValid] [exSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using exSatState

/-- `vg_ffdh_exchange`. -/
theorem ex_verified : Verified target exchange (Spec.Ffdh.exchangeContract abi) :=
  Verified.of_correct ex_correct ex_ct ex_implies

/-- A state that meets `vg_ffdh_exchange`'s contract with the stack its frame record and the copies of its
stack arguments take (`framedArgs`). -/
theorem exchangeArgsSat : ∃ s, (Spec.Ffdh.exchangeContract abi 184).pre s := by
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, exContract,
    exStackArgs_three, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
    List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
    List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
    Spec.Ffdh.domainLenValid] [exSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using exSatState

end VG.Proof.Ffdh.PPC64LE.Domain

end

/-! # Native FFDH key-generation initialization on PPC64LE: correctness, constant time -/

@[expose] public section

namespace VG.Proof.Ffdh.PPC64LE.KeyGeneration

open VG VG.PPC64LE VG.Proof.Ffdh.PPC64LE VG.Impl.Ffdh.PPC64LE.KeyGeneration
open VG.Impl.Ffdh.PPC64LE.Generation (lt clear)

theorem high_ok (s : State) :
    WP isa (.block high) s fun t => t.gpr .r12 = s.gpr .r4 >>> 11 ∧ t.mem = s.mem := by
  unfold high
  crunr

/-- `validate`: with `p_len < 2^11`, `r12` is 1 exactly for a width in `64..=1024`. -/
theorem validate_ok (s : State) {n : Nat} (hx : s.gpr .r4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 11) :
    WP isa (.block validate) s fun t =>
      t.gpr .r12 = BitVec.ofNat 64 (if 64 ≤ n ∧ n ≤ 1024 then 1 else 0) ∧ t.mem = s.mem := by
  unfold validate lt
  crunr [hx, List.cons_append, List.nil_append]
  rw [lt_bit (by omega_using [hn]) (by decide), lt_bit (by omega_using [hn]) (by decide)]
  split_ifs <;> first | rfl | (exfalso; omega_arith)

theorem clear_ok {s : State} (h : StateWr s) :
    WP isa (.block clear) s fun t => t.gpr .r3 = 0 ∧ t.mem = initWritten s.mem (s.gpr .r3) 0 0 0 0 := by
  unfold clear initWritten
  crunr [st0 h, st h 8 (by decide), st h 16 (by decide), st h 24 (by decide)]
  rfl

theorem initialize_ok {s : State} (h : StateWr s) :
    WP isa (.block initializeState) s fun t => t.gpr .r3 = 1 ∧
      t.mem = initWritten s.mem (s.gpr .r3) 128 128 (s.gpr .r4) (s.gpr .r4) := by
  unfold initializeState initWritten
  crunr [st0 h, st h 8 (by decide), st h 16 (by decide), st h 24 (by decide)]
  rfl

def initPre (s : State) : Prop := s.rd = [] ∧ StateWr s

def initPost (s t : State) : Prop :=
  match Spec.Ffdh.keyInit (s.gpr .r4).toNat with
  | none => ((t.gpr .r3).setWidth 32).toNat = 0 ∧
      Spec.Rsa.wordsAt t.mem (s.gpr .r3) 4 = List.replicate 4 0
  | some values => ((t.gpr .r3).setWidth 32).toNat = 1 ∧
      Spec.Rsa.wordsAt t.mem (s.gpr .r3) 4 = values.map (BitVec.ofNat 64)

def initPub (s t : State) : Prop := s.sp = t.sp ∧ s.gpr .r3 = t.gpr .r3 ∧ s.gpr .r4 = t.gpr .r4

def initContract : Contract isa where
  pre := initPre
  post := initPost
  pub := initPub

theorem keyInit_none {n : Nat} (h : ¬(64 ≤ n ∧ n ≤ 1024)) : Spec.Ffdh.keyInit n = none := by
  simp only [Spec.Ffdh.keyInit]
  exact ite_eq_right (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h)

theorem clear_post {s u : State} {rs : List Reg} (h : StateWr s) (k : Keep rs s u) (hr : .r3 ∉ rs) (hn : ¬(64 ≤ (s.gpr .r4).toNat ∧
    (s.gpr .r4).toNat ≤ 1024)) (hm : u.mem = s.mem) :
    WP isa (.block clear) u (initPost s) := by
  have h3 : u.gpr .r3 = s.gpr .r3 := k.gpr hr
  have hu : StateWr u := by rw [StateWr, k.2.2, h3]; exact h
  refine WP.mono (clear_ok hu) fun t ⟨ht, hmt⟩ => ?_
  simp only [initPost, keyInit_none hn]
  refine ⟨by rw [ht]; rfl, ?_⟩
  rw [hmt, hm, h3, initWritten_words]
  rfl

theorem init_ok {s : State} (h : StateWr s) : WP isa init s (initPost s) := by
  obtain ⟨n, hl, hx⟩ : ∃ n, n < 2 ^ 64 ∧ s.gpr .r4 = BitVec.ofNat 64 n :=
    ⟨_, (s.gpr .r4).isLt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  have hxn : (s.gpr .r4).toNat = n := by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  unfold init
  refine WP.seq (WP.mono (WP.keep [.r12] (high_ok s) (by decide +kernel)) fun u ⟨⟨h12, hm⟩, k⟩ => ?_)
  by_cases hb : n < 2 ^ 11
  · refine WP.ite true (by simp only [VG.PPC64LE.eval, State.read, BitVec.setWidth_eq, h12, hx,
        shr_zero hl, decide_eq_true hb]) (fun _ => ?_) (by simp)
    have h4 : u.gpr .r4 = BitVec.ofNat 64 n := (k.gpr (by decide)).trans hx
    refine WP.seq (WP.mono (WP.keep [.r9, .r10, .r11, .r12] (validate_ok u h4 hb) (by decide +kernel))
      fun v ⟨⟨h12', hm'⟩, k'⟩ => ?_)
    have kv := k.trans k'
    by_cases hv : 64 ≤ n ∧ n ≤ 1024
    · rw [ite_eq_left hv] at h12'
      refine WP.ite false (by simp only [VG.PPC64LE.eval, State.read, BitVec.setWidth_eq, h12']; rfl)
        (by simp) (fun _ => ?_)
      have h3 : v.gpr .r3 = s.gpr .r3 := kv.gpr (by decide)
      have hv4 : v.gpr .r4 = s.gpr .r4 := kv.gpr (by decide)
      have hvw : StateWr v := by rw [StateWr, kv.2.2, h3]; exact h
      refine WP.mono (initialize_ok hvw) fun t ⟨ht, hmt⟩ => ?_
      have he : Spec.Ffdh.keyInit (s.gpr .r4).toNat = some [128, 128, n, n] := by
        simp [Spec.Ffdh.keyInit, hxn, hv.1, hv.2]
      simp only [initPost, he]
      refine ⟨by rw [ht]; rfl, ?_⟩
      rw [hmt, hm', hm, h3, hv4, initWritten_words, hx]
      rfl
    · rw [ite_eq_right hv] at h12'
      refine WP.ite true (by simp only [VG.PPC64LE.eval, State.read, BitVec.setWidth_eq, h12']; rfl)
        (fun _ => ?_) (by simp)
      exact clear_post h kv (by decide) (by rw [hxn]; exact hv) (hm'.trans hm)
  · refine WP.ite false (by simp only [VG.PPC64LE.eval, State.read, BitVec.setWidth_eq, h12, hx,
        shr_zero hl, decide_eq_false hb]) (by simp) (fun _ => ?_)
    exact clear_post h k (by decide) (by rw [hxn]; omega_using [hb]) hm

theorem init_correct (s : State) (h : initPre s) :
    ∃ tr t, Exec isa init s tr t ∧ abiPreserved s t ∧ initPost s t := by
  obtain ⟨tr, t, he, hp, k⟩ := WP.keep [.r3, .r9, .r10, .r11, .r12] (init_ok h.2) (by decide +kernel)
  exact ⟨tr, t, he, abiPreserved_of_keep he k (by decide) (by decide +kernel)
    (by rw [← Code.allInstrs_eq]; decide +kernel), hp⟩

private def initSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 64 | _ => 0
  lr := 0
  sp := 0x3000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 128⟩]

theorem init_verified : Verified target init (Spec.Ffdh.keyInitContract abi) := by
  refine Verified.of_correct (k := initContract) init_correct ?_ ?_
  · refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.r3, .r4]) ?_ (by taint_decide)
    intro s t _ _ h
    refine ⟨h.1, ?_⟩
    intro r hr
    simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  · sig_implies [Spec.Ffdh.keyInitContract, Spec.Ffdh.keyInitSig,
      initContract, initPre, initPost, initPub, StateWr, abi, argRegs] [initSat] using initSat

/-- `vg_ffdh_key_generation_init` returns without secret residue: it
reads no memory, so what it leaves is a function of its arguments (`Residue.noResidue_of_blind`). -/
theorem init_noResidue (k : Contract isa) (r : Nat) : NoResidue init k r :=
  Residue.noResidue_of_blind (by decide) k r

end VG.Proof.Ffdh.PPC64LE.KeyGeneration

end

/-!
# FFDH on PPC64LE, without secret residue

`vg_ffdh_check_domain`, `vg_ffdh_check_public`, `vg_ffdh_check_private`,
`vg_ffdh_derive_public`, `vg_ffdh_exchange`,
`vg_ffdh_generate_key_precompute`, `vg_ffdh_generate_key_search_cached` and
`vg_ffdh_generate_parameters`, each followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers they may write and the stack their frames used: they work
in the caller's `scratch` (or `ctx`) buffer, and the frames the searches'
calls push are not wiped by the code itself.

Their postconditions read the memory on return only within their outputs
(`PPC64LE.Scrub.PostOut`), by x86-64's proofs
(`Proof/Ffdh/X86_64/Scrub.lean`): the checks not at all, `vg_ffdh_exchange`
and `vg_ffdh_derive_public` the octets at `out` and `y` (`bytesAt_of`,
`written_of`), the precomputation the words at `ctx` (`wordsAt_of`), and the
searches their outputs and state.
-/

@[expose] public section

namespace VG.Proof.Ffdh.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Postconditions -/

/-- The byte `k` of a region of more than `k` bytes at `o`. -/
theorem contains_of {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega_using [hk]

/-- The `n` octets at `o` read the memory only within `⟨o, n * 1⟩`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 1⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (contains_of (by omega_using [this]))).symm

theorem toNat_sw (cs : List (String × List (BitVec 64))) (x : BitVec 64) :
    (x.setWidth (abi.withConsts cs).ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, (ScrubAbi.consts cs).ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

theorem written_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} {r : BitVec 32} {v : Option (List Byte)}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (h : Spec.Rsa.written m₁ o n r v) :
    Spec.Rsa.written m₂ o n r v := by
  cases v <;> simpa only [Spec.Rsa.written, e] using h

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

theorem checkDomainOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkDomainContract (abi.withConsts cs) stack) (Spec.Ffdh.checkDomainSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _], _, _, _, _, _, _, h => h

theorem checkPublicOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkPublicContract (abi.withConsts cs) stack) (Spec.Ffdh.checkPublicSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem checkPrivateOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkPrivateContract (abi.withConsts cs) stack) (Spec.Ffdh.checkPrivateSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem exchangeOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.exchangeContract (abi.withConsts cs) stack) (Spec.Ffdh.exchangeSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      have e := bytesAt_of hb.1
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      exact fun hd hp => written_of (by rw [toNat_sw]; exact e) (h hd hp)

theorem derivePublicOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.derivePublicContract (abi.withConsts cs) stack) (Spec.Ffdh.derivePublicSig.retBits 64) :=
  Proof.Rsa.PPC64LE.Scrub.postOut_of_local_pre (leak := some _) (ScrubAbi.consts cs) fun
    | [y, yLen, _, _, pLen, _, _, _, _], m, m₁, m₂, r, _, hp, hb, h => by
      simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e : ∀ X, X = yLen.toNat → Spec.Rsa.bytesAt m₂ y X = Spec.Rsa.bytesAt m₁ y X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ (by rw [← hp.2.2.1]; exact toNat_sw cs yLen)]
      exact h

theorem generationPrecomputeOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.generationPrecomputeContract (abi.withConsts cs) stack)
      (Spec.Ffdh.generationPrecomputeSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [ctx, ctxLen, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = ctxLen.toNat → Spec.Rsa.wordsAt m₂ ctx X = Spec.Rsa.wordsAt m₁ ctx X :=
        fun X hX => hX ▸ wordsAt_of hb.1
      rw [e _ (toNat_sw cs ctxLen)]
      exact h

theorem sievedParameterSearchOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Proof.Ffdh.sievedParameterSearchAskedContract (abi.withConsts cs) stack)
      (Spec.Ffdh.parameterSearchSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      · exact h
      · exact toNat_sw cs outLen

theorem cachedKeySearchOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.cachedKeySearchContract (abi.withConsts cs) stack)
      (Spec.Ffdh.cachedKeySearchSig.retBits 64) :=
  Proof.Rsa.PPC64LE.Scrub.postOut_of_local_pre (leak := some _) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hp hb h => by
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
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
    have ex : ∀ X, X = xLen.toNat → Spec.Rsa.bytesAt m₂ x X = Spec.Rsa.bytesAt m₁ x X :=
      fun X hX => hX ▸ bytesAt_of hb.1
    have ey : ∀ X, X = yLen.toNat → Spec.Rsa.bytesAt m₂ y X = Spec.Rsa.bytesAt m₁ y X :=
      fun X hX => hX ▸ bytesAt_of hb.2.1
    rw [ex _ (by rw [← hp.2.2.1]; exact toNat_sw cs xLen), ey _ (by rw [← hp.2.2.2.1]; exact toNat_sw cs yLen),
      wordsAt_of hb.2.2.2.2.2.2.1, wordsAt_of hb.2.2.1]
    exact h

/-! ## The functions as emitted -/

/-- What the cleanups need of the code, in one declaration, so that the kernel walks what the functions
share once. -/
theorem sides :
    scrubSide (Impl.Ffdh.PPC64LE.Domain.checkPublic) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Ffdh.PPC64LE.VettedValidation.code) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Ffdh.PPC64LE.Domain.exchange) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Ffdh.PPC64LE.Derive.derivePublic) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Ffdh.PPC64LE.CheckPrivate.checkPrivate) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Impl.Ffdh.PPC64LE.Cached.Precompute.code) 0 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true ∧
    scrubSide (Proof.Ffdh.PPC64LE.Cached.SearchProof.keyCode) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true := by
  lit_decide

/-- `vg_ffdh_check_public` as emitted (`Impl.Ffdh.PPC64LE.Fn.checkPublic`) meets
its contract in constant time and returns without secret residue. -/
theorem checkPublic_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Fn.checkPublic
      (Spec.Ffdh.checkPublicContract PPC64LE.abi 56) 32 :=
  framedScrubbedAll (api := Spec.Ffdh.checkPublicApi) {
      code := Impl.Ffdh.PPC64LE.Domain.checkPublic
      verified := Proof.Ffdh.PPC64LE.Domain.cp_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (checkPublicOut _)
    (by exact sides.1)
    (hsat := by ppc_frame_sat [0, 128, 64, 0, 64, 0, 2048] using
                  ⟨(by unfold Spec.Ffdh.pLenValid; decide), Or.inl rfl, rfl, (by unfold Spec.Rsa.scratchWords; decide)⟩)

/-- `vg_ffdh_check_domain` as emitted (`Impl.Ffdh.PPC64LE.Fn.checkDomain`) meets
its contract in constant time and returns without secret residue. -/
theorem checkDomain_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Fn.checkDomain
      (Spec.Ffdh.checkDomainContract (PPC64LE.abi.withConsts Impl.Ffdh.PPC64LE.VettedValidation.tableConsts) 56) 32 :=
  framedScrubbedAll (api := Spec.Ffdh.checkDomainApi) {
      code := Impl.Ffdh.PPC64LE.VettedValidation.code
      verified := Proof.Ffdh.PPC64LE.VettedValidation.verified
      consts := Impl.Ffdh.PPC64LE.VettedValidation.tableConsts }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (checkDomainOut 0 Impl.Ffdh.PPC64LE.VettedValidation.tableConsts)
    (by exact sides.2.1)
    (hsat := by ppc_frame_sat [0, 128, 64, 0, 2048]
                  tables (tablesOk_one VG.Proof.Ffdh.VettedTableFacts.tableWords_length (by decide)) using
                  ⟨(by unfold Spec.Ffdh.pLenValid; decide), Or.inl rfl, (by unfold Spec.Rsa.scratchWords; decide)⟩)

/-- `vg_ffdh_exchange` as emitted (`Impl.Ffdh.PPC64LE.Fn.exchange`) meets its
contract in constant time and returns without secret residue. -/
theorem exchange_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Fn.exchange
      (Spec.Ffdh.exchangeContract PPC64LE.abi 184) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.exchange_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.exchangeApi) {
        code := Impl.Ffdh.PPC64LE.Domain.exchange
        verified := Proof.Ffdh.PPC64LE.Domain.ex_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (exchangeOut _)
      (by exact sides.2.2.1))
    (by exact sides.2.2.1) Proof.Ffdh.PPC64LE.Domain.exchangeArgsSat

/-- `vg_ffdh_derive_public` as emitted (`Impl.Ffdh.PPC64LE.Fn.derivePublic`) meets
its contract in constant time and returns without secret residue. -/
theorem derivePublic_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Fn.derivePublic
      (Spec.Ffdh.derivePublicContract PPC64LE.abi 168) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.derivePublic_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.derivePublicApi) {
        code := Impl.Ffdh.PPC64LE.Derive.derivePublic
        verified := Proof.Ffdh.PPC64LE.Derive.dp_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (derivePublicOut _)
      (by exact sides.2.2.2.1))
    (by exact sides.2.2.2.1) Proof.Ffdh.PPC64LE.Derive.derivePublicArgsSat

/-- `vg_ffdh_check_private` as emitted (`Impl.Ffdh.PPC64LE.Fn.checkPrivate`) meets
its contract in constant time and returns without secret residue. -/
theorem checkPrivate_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Fn.checkPrivate
      (Spec.Ffdh.checkPrivateContract PPC64LE.abi 168) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.checkPrivate_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.checkPrivateApi) {
        code := Impl.Ffdh.PPC64LE.CheckPrivate.checkPrivate
        verified := Proof.Ffdh.PPC64LE.CheckPrivate.kp_verified }
      0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (checkPrivateOut _)
      (by exact sides.2.2.2.2.1))
    (by exact sides.2.2.2.2.1) Proof.Ffdh.PPC64LE.CheckPrivate.checkPrivateArgsSat

/-- `vg_ffdh_generate_key_precompute` as emitted
(`Impl.Ffdh.PPC64LE.Fn.precompute`) meets its contract in constant time and
returns without secret residue. -/
theorem precompute_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Fn.precompute
      (Spec.Ffdh.generationPrecomputeContract (PPC64LE.abi.withConsts Impl.Ffdh.PPC64LE.VettedValidation.tableConsts) 56) 32 :=
  framedScrubbedAll (api := Spec.Ffdh.generationPrecomputeApi) {
      code := Impl.Ffdh.PPC64LE.Cached.Precompute.code
      verified := Proof.Ffdh.PPC64LE.Cached.pc_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (generationPrecomputeOut 0 Impl.Ffdh.PPC64LE.VettedValidation.tableConsts)
    (by exact sides.2.2.2.2.2.1)
    (hsat := Proof.Ffdh.PPC64LE.Cached.precompute_sat56)

/-- `vg_ffdh_generate_key_search_cached` as emitted
(`Impl.Ffdh.PPC64LE.Fn.cachedKeySearch`) meets its contract in constant time
and returns without secret residue. -/
theorem cachedKeySearch_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Fn.cachedKeySearch
      (Spec.Ffdh.cachedKeySearchContract PPC64LE.abi 408) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.cachedKeySearch_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.cachedKeySearchApi) {
        code := Proof.Ffdh.PPC64LE.Cached.SearchProof.keyCode
        verified := Proof.Ffdh.PPC64LE.Cached.SearchProof.search_verified }
      192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (cachedKeySearchOut _)
      (by exact sides.2.2.2.2.2.2))
    (by exact sides.2.2.2.2.2.2) Proof.Ffdh.PPC64LE.Cached.SearchProof.key_sat_framed

/-- What `verifiedScrubbedAll` needs of the parameter search with each Miller–Rabin
round: evaluated here. -/
theorem searchSide (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    scrubSide (Proof.Ffdh.PPC64LE.Generation.searchCode v) 336
      (Spec.Ffdh.parameterSearchSig.retBits 64)
      ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩ = true := by
  have h : (Proof.Variants.MillerRabin.PPC64LE.variants.all fun v =>
      scrubSide (Proof.Ffdh.PPC64LE.Generation.searchCode v) 336
        (Spec.Ffdh.parameterSearchSig.retBits 64)
        ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
          [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩) = true := by lit_decide
  exact List.all_eq_true.mp h v hv

/-- A state satisfying the parameter search's precondition with the stack its frame record takes. -/
theorem search_sat_framed :
    (Proof.Ffdh.sievedParameterSearchAskedContract (PPC64LE.abi.withConsts Proof.Ffdh.PPC64LE.Generation.tables)
      (Proof.Ffdh.PPC64LE.Generation.stackUse + 168)).pre Proof.Ffdh.PPC64LE.Generation.satState := by
  have h := Proof.Ffdh.PPC64LE.Generation.sat
  unfold Proof.Ffdh.sievedParameterSearchAskedContract at h ⊢
  exact pre_stack_grow_consts h ⟨by decide, by decide⟩ (by decide) (by decide)

/-- `vg_ffdh_generate_parameters` as emitted
(`Impl.Ffdh.PPC64LE.Fn.sievedParameterSearch`), with the Miller–Rabin round
`v`, meets its contract in constant time and returns without secret residue. -/
theorem search_asked (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    VerifiedScrubbed PPC64LE.target (Impl.Ffdh.PPC64LE.Fn.sievedParameterSearch v.suffix v.code)
      (Proof.Ffdh.sievedParameterSearchAskedContract (PPC64LE.abi.withConsts Proof.Ffdh.PPC64LE.Generation.tables)
        (Proof.Ffdh.PPC64LE.Generation.stackUse + 168)) 32 :=
  framedArgsConstsScrubbedAll (Proof.Ffdh.sievedParameterSearchAsked_local _)
    (verifiedScrubbedAll (api := Proof.Ffdh.sievedParameterSearchAskedApi) {
        code := Proof.Ffdh.PPC64LE.Generation.searchCode v
        verified := Proof.Ffdh.PPC64LE.Generation.search_verified v }
      336 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true,
        [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
      (sievedParameterSearchOut Proof.Ffdh.PPC64LE.Generation.stackUse
        Proof.Ffdh.PPC64LE.Generation.tables)
      (searchSide v hv))
    (searchSide v hv) ⟨_, search_sat_framed⟩ (W := Proof.Ffdh.PPC64LE.Generation.stackUse)

theorem search_scrubbed (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    VerifiedScrubbed PPC64LE.target (Impl.Ffdh.PPC64LE.Fn.sievedParameterSearch v.suffix v.code)
      (Spec.Ffdh.sievedParameterSearchContract (PPC64LE.abi.withConsts Proof.Ffdh.PPC64LE.Generation.tables)
        (Proof.Ffdh.PPC64LE.Generation.stackUse + 168)) 32 :=
  Proof.Ffdh.sievedParameterSearch_imp (search_asked v hv) id

theorem search_public (v : Proof.MillerRabin.PPC64LE.RoundImpl)
    (hv : v ∈ Proof.Variants.MillerRabin.PPC64LE.variants) :
    Spec.Ffdh.sievedParameterSearchOut.Of PPC64LE.abi (Impl.Ffdh.PPC64LE.Fn.sievedParameterSearch v.suffix v.code)
      (Spec.Ffdh.sievedParameterSearchContract (PPC64LE.abi.withConsts Proof.Ffdh.PPC64LE.Generation.tables)
        (Proof.Ffdh.PPC64LE.Generation.stackUse + 168)) :=
  Proof.Ffdh.sievedParameterSearch_public (search_asked v hv)

/-- `vg_ffdh_parameter_init` needs no cleanup: it reads no memory, so what it leaves is a function of its
arguments. It meets its contract in constant time and returns without secret residue. -/
theorem parameterInit_asked :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Generation.init
      (Proof.Ffdh.parameterInitAskedContract PPC64LE.abi) 32 :=
  ⟨Proof.Ffdh.PPC64LE.Generation.init_verified, Proof.Ffdh.PPC64LE.Generation.init_noResidue _ _,
    PPC64LE.Scrub.retAbi_of_endsLi (by decide), Code.fpSafe_of_forall (fun _ => rfl) _⟩

theorem parameterInit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.Generation.init
      (Spec.Ffdh.parameterInitContract PPC64LE.abi) 32 :=
  Proof.Ffdh.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Ffdh.parameterInitOut.Of PPC64LE.abi Impl.Ffdh.PPC64LE.Generation.init
      (Spec.Ffdh.parameterInitContract PPC64LE.abi) :=
  Proof.Ffdh.parameterInit_public parameterInit_asked

/-- `vg_ffdh_key_init` needs no cleanup: it reads no memory, so what it leaves is a function of its
arguments. It meets its contract in constant time and returns without secret residue. -/
theorem keyInit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Ffdh.PPC64LE.KeyGeneration.init
      (Spec.Ffdh.keyInitContract PPC64LE.abi) 32 :=
  ⟨Proof.Ffdh.PPC64LE.KeyGeneration.init_verified, Proof.Ffdh.PPC64LE.KeyGeneration.init_noResidue _ _,
    PPC64LE.Scrub.retAbi_of_endsLi (by decide), Code.fpSafe_of_forall (fun _ => rfl) _⟩

end VG.Proof.Ffdh.PPC64LE.Scrub
