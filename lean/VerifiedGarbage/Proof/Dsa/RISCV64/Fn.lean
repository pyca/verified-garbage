module

public import VerifiedGarbage.Impl.Dsa.RISCV64.Derive
public import VerifiedGarbage.Impl.Dsa.RISCV64.Fn
public import VerifiedGarbage.Impl.Dsa.RISCV64.ParameterSearch
public import VerifiedGarbage.Impl.Dsa.RISCV64.Prevalidated
public import VerifiedGarbage.Impl.Dsa.RISCV64.PrevalidatedSign
public import VerifiedGarbage.Proof.Bignum.RISCV64.Run
public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Proof.Dsa.RISCV64.GKVerified
public import VerifiedGarbage.Proof.Dsa.RISCV64.PSearch.Instances
public import VerifiedGarbage.Proof.Dsa.RISCV64.RSVerified
public import VerifiedGarbage.Proof.Dsa.RISCV64.ValidateFn
public import VerifiedGarbage.Proof.Dsa.RISCV64.ValidatePrivateCT
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.Keep
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubCall
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.RsaKeyGen.InitWords
public import VerifiedGarbage.Proof.Variants.MillerRabin.RISCV64
public import VerifiedGarbage.Spec.Dsa.Derive
public import VerifiedGarbage.Spec.Dsa.Generate
public import VerifiedGarbage.Spec.Dsa.Prevalidated
public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveCTB
import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveFn
import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveImplies
import VerifiedGarbage.Proof.Dsa.RISCV64.PrevalidatedCT
import VerifiedGarbage.Proof.Dsa.RISCV64.PrevalidatedFn
import VerifiedGarbage.Proof.Dsa.RISCV64.PrevalidatedImplies
import VerifiedGarbage.Proof.Dsa.RISCV64.ValidateCT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.RISCV64.FramedArgs
import VerifiedGarbage.Proof.Dsa.Local
meta import VerifiedGarbage.Impl.Dsa.RISCV64.ParameterSearch
meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Framework.RISCV64.Keep
meta import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
meta import VerifiedGarbage.Proof.Framework.RISCV64.Steps
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RelCT

/-! # Starting the DSA parameter search on RISC-V: correctness, constant time

As on x86-64 (`Proof/Dsa/X86_64/ParameterSearchInit.lean`), with the RISC-V
idioms of the RSA prime search's initialization
(`Proof/RsaKeyGen/RISCV64/SearchInit.lean`): for a supported width the four
words of `Spec.Dsa.parameterInit` and 1 (`words_ok`), otherwise zeros and 0
(`zeros_ok`), by the three comparisons with `p_len` (`init_ok`). Every
argument is public: the code's taint is checked with `a0` and `a1` public. -/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.ParameterSearchInit

open VG VG.RISCV64 VG.Proof.Bignum VG.Proof.Bignum.RISCV64
open VG.Proof.RsaKeyGen.SearchInit (written written_words shl_ofNat add_ofNat)
open VG.Impl.Dsa.RISCV64.ParameterSearch

/-- The four words `parameterInit` gives for a supported width `L`. -/
def words (L : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 4096, BitVec.ofNat 64 L, BitVec.ofNat 64 (32769 * L), BitVec.ofNat 64 (512 * L)]

theorem lui1 : sext32 ((1 : BitVec 20) ++ (0 : BitVec 12)) = BitVec.ofNat 64 4096 := by decide

theorem words_ok {s : State} {B : Addr} {L : Nat} (scr : Scr s B 32) (h0 : s.gpr .a0 = B)
    (h1 : s.gpr .a1 = BitVec.ofNat 64 L) (hL : L ≤ 384) :
    WP isa (.block initWords) s fun t => t.gpr .a0 = 1 ∧ t.mem = written s.mem B (words L) := by
  have e15 := shl_ofNat L 15 (by omega)
  have e9 := shl_ofNat L 9 (by omega)
  have e1 : BitVec.ofNat 64 (L * 2 ^ 15) + BitVec.ofNat 64 L = BitVec.ofNat 64 (32769 * L) := by
    rw [add_ofNat]; congr 1; omega
  have e2 : BitVec.ofNat 64 (L * 2 ^ 9) = BitVec.ofNat 64 (512 * L) := by congr 1; omega
  unfold initWords written words
  brun [h0, h1, exec_li, exec_lui, lui1, e15, e9, e1, e2,
    scr.st (d := 0) (n := 8) (by decide), scr.st (d := 8) (n := 8) (by decide),
    scr.st (d := 16) (n := 8) (by decide), scr.st (d := 24) (n := 8) (by decide),
    scr.al8 (d := 0) (by decide) (by decide), scr.al8 (d := 8) (by decide) (by decide),
    scr.al8 (d := 16) (by decide) (by decide), scr.al8 (d := 24) (by decide) (by decide), off]
  simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.add_zero]
  refine ⟨?_, ?_⟩ <;> first | trivial | rfl

theorem zeros_ok {s : State} {B : Addr} (scr : Scr s B 32) (h0 : s.gpr .a0 = B) :
    WP isa (.block initZeros) s fun t => t.gpr .a0 = 0 ∧ t.mem = written s.mem B [0, 0, 0, 0] := by
  unfold initZeros written
  brun [h0, exec_li, scr.st (d := 0) (n := 8) (by decide), scr.st (d := 8) (n := 8) (by decide),
    scr.st (d := 16) (n := 8) (by decide), scr.st (d := 24) (n := 8) (by decide),
    scr.al8 (d := 0) (by decide) (by decide), scr.al8 (d := 8) (by decide) (by decide),
    scr.al8 (d := 16) (by decide) (by decide), scr.al8 (d := 24) (by decide) (by decide), off]
  simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.add_zero]
  exact ⟨rfl, rfl⟩

/-! ## The guards -/

theorem toNat_eq_ofNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofNat_beq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

/-- `li t3 n`, then `a1 = t3` is `L = n`. -/
theorem guard_ok (s : State) {L : Nat} (hL : L < 2 ^ 64) (h1 : s.gpr .a1 = BitVec.ofNat 64 L) {n : Nat}
    (hn : n < 2048) :
    WP isa (.block [.li .t3 n]) s fun t =>
      (isa.eval (.eq .a1 .t3) t = some (decide (L = n)) ∧ t.mem = s.mem) ∧ Keep [.t3] s t := by
  refine VG.RISCV64.Steps.wp_li hn fun t u => WP.block_nil ⟨⟨?_, u.mem⟩,
    fun r hr => u.other r (by simpa using hr), u.rd, u.wr⟩
  show some (t.gpr .a1 == t.gpr .t3) = _
  rw [u.other _ (by decide), u.gpr, h1, ofNat_beq hL (by omega)]

/-! ## The whole initialization -/

/-- The four words written, or zeros. -/
def InitPost (L : Nat) (m : Mem) (B : Addr) (t : State) : Prop :=
  if Spec.Dsa.generationPLenValid L then t.gpr .a0 = 1 ∧ t.mem = written m B (words L)
  else t.gpr .a0 = 0 ∧ t.mem = written m B [0, 0, 0, 0]

theorem words_post {t : State} {B : Addr} {L : Nat} {m : Mem} (scr : Scr t B 32)
    (h0 : t.gpr .a0 = B) (h1 : t.gpr .a1 = BitVec.ofNat 64 L) (hm : t.mem = m)
    (hv : L = 128 ∨ L = 256 ∨ L = 384) :
    WP isa (.block initWords) t (InitPost L m B) := by
  refine WP.mono (words_ok scr h0 h1 (by omega)) fun u ⟨ha, hu⟩ => ?_
  have hvalid : Spec.Dsa.generationPLenValid L = true := by
    rcases hv with rfl | rfl | rfl <;> rfl
  simp only [InitPost, hvalid, ↓reduceIte]
  exact ⟨ha, by rw [hu, hm]⟩

theorem init_ok {s : State} {B : Addr} (scr : Scr s B 32) (h0 : s.gpr .a0 = B) :
    WP isa init s (InitPost (s.gpr .a1).toNat s.mem B) := by
  generalize hLdef : (s.gpr .a1).toNat = L
  have hL : L < 2 ^ 64 := by rw [← hLdef]; exact (s.gpr .a1).isLt
  have h1 : s.gpr .a1 = BitVec.ofNat 64 L := by rw [← hLdef]; exact toNat_eq_ofNat _
  unfold init
  refine WP.seq (WP.mono (guard_ok s hL h1 (n := 128) (by decide)) fun u ⟨⟨he, hm⟩, k⟩ => ?_)
  have hu0 : u.gpr .a0 = B := (k.gpr (by decide)).trans h0
  have hu1 : u.gpr .a1 = BitVec.ofNat 64 L := (k.gpr (by decide)).trans h1
  have scu : Scr u B 32 := scr.congr k.2.2
  refine WP.ite _ he (fun h => words_post scu hu0 hu1 hm (.inl (of_decide_eq_true h))) fun hn1 => ?_
  have hn1 : L ≠ 128 := of_decide_eq_false hn1
  refine WP.seq (WP.mono (guard_ok u hL hu1 (n := 256) (by decide)) fun v ⟨⟨he, hmv⟩, kv⟩ => ?_)
  have hv0 : v.gpr .a0 = B := (kv.gpr (by decide)).trans hu0
  have hv1 : v.gpr .a1 = BitVec.ofNat 64 L := (kv.gpr (by decide)).trans hu1
  have scv : Scr v B 32 := scu.congr kv.2.2
  have hmv' : v.mem = s.mem := hmv.trans hm
  refine WP.ite _ he (fun h => words_post scv hv0 hv1 hmv' (.inr (.inl (of_decide_eq_true h)))) fun hn2 => ?_
  have hn2 : L ≠ 256 := of_decide_eq_false hn2
  refine WP.seq (WP.mono (guard_ok v hL hv1 (n := 384) (by decide)) fun w ⟨⟨he, hmw⟩, kw⟩ => ?_)
  have hw0 : w.gpr .a0 = B := (kw.gpr (by decide)).trans hv0
  have hw1 : w.gpr .a1 = BitVec.ofNat 64 L := (kw.gpr (by decide)).trans hv1
  have scw : Scr w B 32 := scv.congr kw.2.2
  have hmw' : w.mem = s.mem := hmw.trans hmv'
  refine WP.ite _ he (fun h => words_post scw hw0 hw1 hmw' (.inr (.inr (of_decide_eq_true h)))) fun hn3 => ?_
  have hn3 : L ≠ 384 := of_decide_eq_false hn3
  refine WP.mono (zeros_ok scw hw0) fun t ⟨ha, ht⟩ => ?_
  have hvalid : Spec.Dsa.generationPLenValid L = false := by
    simp only [Spec.Dsa.generationPLenValid, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hn1, hn2⟩, hn3⟩
  simp only [InitPost, hvalid, Bool.false_eq_true, ↓reduceIte]
  exact ⟨ha, by rw [ht, hmw']⟩

/-! ## The contract -/

def initPre (s : State) : Prop :=
  s.rd = [] ∧ s.wr = [⟨s.gpr .a0, 32⟩] ∧ (s.gpr .a0).toNat + 32 ≤ 2 ^ 64 ∧ (s.gpr .a0).toNat % 8 = 0

def initPost (s t : State) : Prop :=
  match Spec.Dsa.parameterInit (s.gpr .a1).toNat with
  | none => ((t.gpr .a0).setWidth 32).toNat = 0 ∧
      Spec.Rsa.wordsAt t.mem (s.gpr .a0) 4 = List.replicate 4 0
  | some values => ((t.gpr .a0).setWidth 32).toNat = 1 ∧ ∃ first,
      Spec.Rsa.wordsAt t.mem (s.gpr .a0) 4 = (values ++ [first]).map (BitVec.ofNat 64) ∧
      Proof.Dsa.Generation.FirstAsked (s.gpr .a1).toNat first

def initPub (s t : State) : Prop := s.sp = t.sp ∧ s.gpr .a0 = t.gpr .a0 ∧ s.gpr .a1 = t.gpr .a1

def initContract : Contract isa where
  pre := initPre
  post := initPost
  pub := initPub

private theorem result_post {s t : State} (h : InitPost (s.gpr .a1).toNat s.mem (s.gpr .a0) t) :
    initPost s t := by
  unfold InitPost at h
  unfold initPost Spec.Dsa.parameterInit
  split at h
  · rename_i hv
    rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
    have hp : 0 < (s.gpr .a1).toNat := by
      simp only [Spec.Dsa.generationPLenValid, Bool.or_eq_true, beq_iff_eq] at hv
      omega
    refine ⟨by rw [h.1]; rfl, 512 * (s.gpr .a1).toNat, ?_, ?_⟩
    · rw [h.2, words, written_words]
      rfl
    · exact Proof.Dsa.Generation.firstAsked hp
  · rename_i hv
    rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    exact ⟨by rw [h.1]; rfl, by rw [h.2, written_words]; rfl⟩

theorem init_correct (s : State) (h : initPre s) :
    ∃ tr t, Exec isa init s tr t ∧ abiPreserved s t ∧ initPost s t := by
  obtain ⟨_, hwr, hroom, hal⟩ := h
  have scr : Scr s (s.gpr .a0) 32 := Scr.of_mem (by rw [hwr]; simp) hroom hal
  obtain ⟨tr, t, he, hp, k⟩ := WP.keep [.a0, .t2, .t3] (init_ok scr rfl) (by decide +kernel)
  exact ⟨tr, t, he, abiPreserved_of_keep he k (by decide) (by decide), result_post hp⟩

theorem init_agree {s₁ s₂ : State} (h : initPub s₁ s₂) :
    taint.Agree (Taint.ofRegs [.a0, .a1]) s₁ s₂ := by
  obtain ⟨hsp, h0, h1⟩ := h
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> with_reducible assumption

theorem init_constantTime : ConstantTime isa (fun _ => True) initPub init :=
  RelCT.constantTime ((RelCT.taint (A := taint) (Taint.ofRegs [.a0, .a1])
    (fun _ _ h => init_agree h) (by taint_decide)).mono (fun _ _ h => h.2.2) fun _ _ h => h)

private def initSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 128 | _ => 0
  sp := 0x3000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 32⟩]

end VG.Proof.Dsa.RISCV64.ParameterSearchInit

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 ParameterSearchInit

/-- `vg_dsa_parameter_search_init`. -/
theorem init_verified :
    Verified RISCV64.target Impl.Dsa.RISCV64.ParameterSearch.init (Proof.Dsa.parameterInitAskedContract RISCV64.abi) := by
  refine Verified.of_correct (k := initContract) init_correct ?_ ?_
  · intro s₁ s₂ tr₁ tr₂ t₁ t₂ _ _ hp h₁ h₂
    exact init_constantTime s₁ s₂ tr₁ tr₂ t₁ t₂ trivial trivial hp h₁ h₂
  · sig_implies [Proof.Dsa.parameterInitAskedContract, Spec.Dsa.parameterInitSig,
      initContract, initPre, initPost, initPub, abi, argRegs] [initSat] using initSat

end VG.Proof.Dsa.RISCV64

end

/-!
# `vg_dsa_validate_private_key` on RISC-V: verified against the shared contract

`vpk_implies`: `vpkContract` implies the shared contract, with no stack of
its own; with correctness (`validatePriv_correct`) and constant time
(`validatePriv_ct`), `PrevalidatedSign.validate` is verified.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 VG.Impl.Dsa.RISCV64

/-- A state meeting `vpkContract.pre`: 1024-bit p and 160-bit q, the key at
`0x1000` and the working space at `0x10000`. -/
def validatePrivSatState : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 424 | .a2 => 128 | .a3 => 20 | .a4 => 0x10000 | .a5 => 2048 | _ => 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 424⟩]
  wr := [⟨0x10000, 16384⟩]

theorem vpk_implies : vpkContract.Implies (Spec.Dsa.validatePrivateKeyContract RISCV64.abi) := by
  sig_implies [Spec.Dsa.validatePrivateKeyContract, Spec.Dsa.validatePrivateKeySig, RISCV64.abi, RISCV64.argRegs,
    vpkContract, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts, List.filterMap_cons,
    List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false, List.cons_append,
    List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append]
    [validatePrivSatState] using validatePrivSatState

/-- `vg_dsa_validate_private_key`. -/
theorem validatePrivate_verified :
    Verified RISCV64.target PrevalidatedSign.validate (Spec.Dsa.validatePrivateKeyContract RISCV64.abi) :=
  Verified.of_correct validatePriv_correct CT.validatePriv_ct vpk_implies

end VG.Proof.Dsa.RISCV64

end

/-! ### `Dsa.RISCV64.ValidateImplies`, which only this module used -/

section

/-!
# `vg_dsa_validate_public_key` on RISC-V: the shared contract

`validate_implies`: `vkContract` implies the shared contract; `validate_wp`:
`vg_dsa_validate_public_key` meets it, with no stack of its own.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 VG.Impl.Dsa.RISCV64

/-- A state meeting `vkContract.pre`: 1024-bit p and 160-bit q, the key at
`0x1000` and the working space at `0x10000`. -/
def validateSatState : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 404 | .a2 => 128 | .a3 => 20 | .a4 => 0x10000 | .a5 => 2048 | _ => 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 404⟩]
  wr := [⟨0x10000, 16384⟩]

theorem validate_implies : vkContract.Implies (Spec.Dsa.validatePublicKeyContract RISCV64.abi) := by
  sig_implies [Spec.Dsa.validatePublicKeyContract, Spec.Dsa.validatePublicKeySig, RISCV64.abi, RISCV64.argRegs,
    vkContract, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts, List.filterMap_cons,
    List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false, List.cons_append,
    List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append]
    [validateSatState] using validateSatState

end VG.Proof.Dsa.RISCV64

end

end

/-!
# `vg_dsa_validate_public_key` on RISC-V: verified against the shared contract

`vkContract` states the shared contract on the registers
(`validate_implies`); with correctness (`validate_correct`) and constant time
(`validate_ct`), `Prevalidated.validate` is verified.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 VG.Impl.Dsa.RISCV64

/-- `vg_dsa_validate_public_key`. -/
theorem validate_verified :
    Verified RISCV64.target Prevalidated.validate (Spec.Dsa.validatePublicKeyContract RISCV64.abi) :=
  Verified.of_correct validate_correct CT.validate_ct validate_implies

end VG.Proof.Dsa.RISCV64

end

/-!
# `vg_dsa_derive_key` on RISC-V: verified against the shared contract

`dContract` states the shared contract on the registers and the stack
(`deriveKey_implies`, `DeriveImplies.lean`); with correctness
(`deriveKey_correct`, `DeriveFn.lean`) and constant time (`derive_ct`,
`DeriveCTB.lean`), `Derive.derive` is verified (`deriveKey_verified`).
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 VG.Impl.Dsa.RISCV64

/-- `vg_dsa_derive_key`. -/
theorem deriveKey_verified :
    Verified RISCV64.target Derive.derive (Spec.Dsa.deriveKeyContract RISCV64.abi) :=
  Verified.of_correct deriveKey_correct CT.derive_ct deriveKey_implies

end VG.Proof.Dsa.RISCV64

end

/-!
# `vg_dsa_verify_prevalidated` on RISC-V: verified against the shared contract

`vpContract` states the shared contract on the registers and the stack
(`prevalidated_implies`); with correctness (`prevalidated_correct`) and
constant time (`prevalidated_ct`), `Prevalidated.verify` is verified.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 VG.Impl.Dsa.RISCV64

/-- `vg_dsa_verify_prevalidated`. -/
theorem prevalidated_verified :
    Verified RISCV64.target Prevalidated.verify (Spec.Dsa.verifyPrevalidatedContract RISCV64.abi) :=
  Verified.of_correct prevalidated_correct CT.prevalidated_ct prevalidated_implies

end VG.Proof.Dsa.RISCV64

end

/-!
# DSA on RISC-V, without secret residue

The postconditions of `vg_dsa_validate_public_key`,
`vg_dsa_validate_private_key` and `vg_dsa_verify_prevalidated` do not read
the memory on return, and those of the other functions read it only within
their outputs (`bytesAt_of`, `wordsAt_of`; `RISCV64.Scrub.PostOut`), as
AArch64's `Proof/Dsa/AArch64/Scrub.lean` proves them: each implementation,
followed by `Impl.Scrub.RISCV64.scrubTail` (`Impl.Dsa.RISCV64.Fn`,
`Proof/Dsa/RISCV64/Fn.lean`), returns with the caller-saved registers cleared and the stack its frames used
zeroed. Each lemma takes the tables of constants `cs` the code reads, which
may be none.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub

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

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

variable (stack : Nat) (cs : List (String × List (BitVec 64)))

theorem toNat_sw (x : BitVec 64) : (x.setWidth (RISCV64.abi.withConsts cs).ptrBits).toNat = x.toNat := by
  rw [(ScrubAbi.consts cs).ptrBits]
  exact congrArg BitVec.toNat (BitVec.setWidth_eq x)

theorem validatePublicKeyOut :
    PostOut (Spec.Dsa.validatePublicKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.validatePublicKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem validatePrivateKeyOut :
    PostOut (Spec.Dsa.validatePrivateKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.validatePrivateKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem verifyPrevalidatedOut :
    PostOut (Spec.Dsa.verifyPrevalidatedContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.verifySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem parameterInitOut :
    PostOut (Proof.Dsa.parameterInitAskedContract (RISCV64.abi.withConsts cs))
      (Spec.Dsa.parameterInitSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [state, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.parameterInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterInitSig.retBits 64) → Prop) [_, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterInitSig.retBits 64) → Prop) [_, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [wordsAt_of hb]
      exact h

theorem parameterSearchOut :
    PostOut (Proof.Dsa.parameterSearchAskedContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.parameterSearchSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      · exact h
      · exact toNat_sw cs outLen

theorem deriveKeyOut :
    PostOut (Spec.Dsa.deriveKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.deriveKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.deriveKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX]
      · exact h
      · exact toNat_sw cs outLen

theorem generateKeyOut :
    PostOut (Spec.Dsa.generateKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.generateKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.generateKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw cs outLen

theorem randomSignPrevalidatedOut :
    PostOut (Spec.Dsa.randomSignPrevalidatedContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.randomSignSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.randomSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw cs outLen

end VG.Proof.Dsa.RISCV64.Scrub

end

/-!
# DSA on RISC-V, as emitted

Key derivation and generation, the validation of keys, signing and
verification, and the parameter search's start, with their cleanup
(`Impl.Dsa.RISCV64.Fn`): each meets its contract in constant time and
returns without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`), which is what its registration binds. What
the cleanup needs of each function's code (`Scrub.scrubSide`) is evaluated
here, by the kernel.

The parameter search, `vg_dsa_parameter_search`, is generic over the
Miller-Rabin round (`Proof.Variants.MillerRabin.RISCV64`): as emitted
(`Impl.Dsa.RISCV64.Fn.parameterSearch`), for every round, it meets its
contract and returns without secret residue (`parameterSearch`). What its
cleanup needs of its code (`Scrub.scrubSide`) is evaluated once, with a stub
of 96 bytes of stack in the place of the round (`parameterSearch_stub_side`);
the code with a round is that code filled (`Scrub.Fill`), from what each round
proves of its own code where it is defined (`RoundImpl.stack`,
`RoundImpl.icalls`).
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.Fn

open VG.RISCV64 VG.RISCV64.Scrub VG.Proof.Dsa.RISCV64.Scrub
open VG.Proof.MillerRabin.RISCV64 (RoundImpl)

/-- A state that meets `vg_dsa_derive_key`'s contract with the stack its frame record and the copy
of its stack argument take. -/
theorem deriveKeyArgsSat : ∃ s, (Spec.Dsa.deriveKeyContract abi 32).pre s := by
  sig_implies_sat [Spec.Dsa.deriveKeyContract, Spec.Dsa.deriveKeySig, RISCV64.abi, RISCV64.argRegs,
      stackArgs_one, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, pairFacts_two, List.range, List.range.loop]
    [deriveSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using deriveSatState

theorem deriveKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.deriveKey (Spec.Dsa.deriveKeyContract abi 32) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Dsa.deriveKey_local abi)
    (verifiedScrubbedAll (api := Spec.Dsa.deriveKeyApi) (W := 0)
      { code := Impl.Dsa.RISCV64.Derive.derive, verified := deriveKey_verified }
      (deriveKeyOut _ []) hs)
    hs deriveKeyArgsSat) (by lit_decide)

theorem validatePrivateKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.validatePrivateKey
      (Spec.Dsa.validatePrivateKeyContract abi 16) 32 :=
  framedScrubbedAll (api := Spec.Dsa.validatePrivateKeyApi) (W := 0)
    { code := Impl.Dsa.RISCV64.PrevalidatedSign.validate, verified := validatePrivate_verified }
    (validatePrivateKeyOut _ []) (by lit_decide)
    (hsat := by frame_sat [0, 424, 128, 20, 0, 2048])

/-- A state that meets `vg_dsa_sign_random_prevalidated`'s contract with the stack its frame record
and the copies of its stack arguments take. -/
theorem randomSignPrevalidatedArgsSat : ∃ s, (Spec.Dsa.randomSignPrevalidatedContract abi 256).pre s := by
  have ho : ∃ s, (randomSignCheckedContract RISCV64.abi RS.rsStack).pre s ∧ s = rspSatState := by
    sig_implies_sat [randomSignCheckedContract, Spec.Dsa.randomSignSig, RISCV64.abi, RISCV64.argRegs, rsContract,
      rsStackArgs_five, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, stackBelow]
      [rspSatState, rsSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using rspSatState
  obtain ⟨s, h, rfl⟩ := ho
  exact ⟨_, pre_stack_grow (prev_of_pre h rspSat_valid) (by decide) (by decide)⟩

theorem randomSignPrevalidated :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.randomSignPrevalidated
      (Spec.Dsa.randomSignPrevalidatedContract abi 256) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Dsa.randomSignPrevalidated_local abi)
    (verifiedScrubbedAll (api := Spec.Dsa.randomSignPrevalidatedApi) (W := 192)
      { code := Impl.Dsa.RISCV64.PrevalidatedSign.randomSign, verified := randomSignPre_verified }
      (randomSignPrevalidatedOut _ []) hs)
    hs randomSignPrevalidatedArgsSat) (by lit_decide)

/-- A state that meets `vg_dsa_generate_key`'s contract with the stack its frame record and the
copies of its stack arguments take. -/
theorem generateKeyArgsSat : ∃ s, (Spec.Dsa.generateKeyContract abi 240).pre s := by
  sig_implies_sat [Spec.Dsa.generateKeyContract, Spec.Dsa.generateKeySig, RISCV64.abi, RISCV64.argRegs,
      gkStackArgs_three, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, stackBelow]
    [gkSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using gkSatState

theorem generateKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.generateKey (Spec.Dsa.generateKeyContract abi 240) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Dsa.generateKey_local abi)
    (verifiedScrubbedAll (api := Spec.Dsa.generateKeyApi) (W := 192)
      { code := Impl.Dsa.RISCV64.Generate.code, verified := generateKey_verified }
      (generateKeyOut _ []) hs)
    hs generateKeyArgsSat) (by lit_decide)

theorem validatePublicKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.validatePublicKey
      (Spec.Dsa.validatePublicKeyContract abi 16) 32 :=
  framedScrubbedAll (api := Spec.Dsa.validatePublicKeyApi) (W := 0)
    { code := Impl.Dsa.RISCV64.Prevalidated.validate, verified := validate_verified }
    (validatePublicKeyOut _ []) (by lit_decide)
    (hsat := by frame_sat [0, 404, 128, 20, 0, 2048])

theorem verifyPrevalidated :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.verifyPrevalidated
      (Spec.Dsa.verifyPrevalidatedContract abi 32) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.Dsa.verifyPrevalidated_local abi)
    (verifiedScrubbedAll (api := Spec.Dsa.verifyPrevalidatedApi) (W := 0)
      { code := Impl.Dsa.RISCV64.Prevalidated.verify, verified := prevalidated_verified }
      (verifyPrevalidatedOut _ []) hs)
    hs prevalidatedArgsSat) (by lit_decide)

theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.parameterInit (Proof.Dsa.parameterInitAskedContract abi) 32 :=
  verifiedScrubbedAll (api := Proof.Dsa.parameterInitAskedApi) (W := 0)
    { code := Impl.Dsa.RISCV64.ParameterSearch.init, verified := init_verified }
    (parameterInitOut []) (by lit_decide)

theorem parameterInit :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.parameterInit
      (Spec.Dsa.parameterInitContract abi) 32 :=
  Proof.Dsa.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Dsa.parameterInitOut.Of abi Impl.Dsa.RISCV64.Fn.parameterInit
      (Spec.Dsa.parameterInitContract abi) :=
  Proof.Dsa.parameterInit_public parameterInit_asked

/-- What the cleanup needs of the parameter search, with a stub of 96 bytes
of stack in the place of the round. -/
theorem parameterSearch_stub_side :
    scrubSide (Impl.Dsa.RISCV64.Fn.parameterSearchBody "" (holeStub 96)) 512 32 [] = true := by
  lit_decide

open Impl.Dsa.RISCV64.ParameterSearch (Geo) in
/-- A width of the search, with its probable-prime tests filled: whatever
the width, so that the code it shares (its hash function's) is one term. -/
theorem generate_fill (g : Geo) {qn pn : String} {qc pc : Prog isa} (hq : Fill 0 [] g.qCode qc)
    (hp : Fill 0 [] g.pCode pc) :
    Fill 0 [] g.generate { g with qName := qn, qCode := qc, pName := pn, pCode := pc }.generate := by
  fill_calls

/-- A probable-prime test with the round `round` is its code with the stub,
filled. -/
theorem prime_fill {round : Prog isa} (bits : Nat) (suffix : String) (h : calleeSide round 96 = true) :
    Fill 0 [] (Impl.Dsa.RISCV64.ProbablePrime.code bits "vg_dsa_probable_prime" "vg_miller_rabin_round" (holeStub 96))
      (Impl.Dsa.RISCV64.ProbablePrime.code bits ("vg_dsa_probable_prime" ++ suffix) ("vg_miller_rabin_round" ++ suffix)
        round) := by
  fill_calls

/-- The parameter search with the round `round` is its code with the stub,
filled. -/
theorem parameterSearch_fill {round : Prog isa} (suffix : String) (h : calleeSide round 96 = true) :
    Fill 0 [] (Impl.Dsa.RISCV64.Fn.parameterSearchBody "" (holeStub 96))
      (Impl.Dsa.RISCV64.Fn.parameterSearchBody suffix round) := by
  have h1 := generate_fill (Impl.Dsa.RISCV64.Fn.geo 128 20 Impl.Dsa.RISCV64.ParameterSearch.sha1 "" (holeStub 96))
    (qn := s!"vg_dsa_probable_prime_{8 * 20}" ++ suffix) (pn := s!"vg_dsa_probable_prime_{8 * 128}" ++ suffix)
    (prime_fill _ suffix h) (prime_fill _ suffix h)
  have h2 := generate_fill (Impl.Dsa.RISCV64.Fn.geo 256 32 Impl.Dsa.RISCV64.ParameterSearch.sha256 "" (holeStub 96))
    (qn := s!"vg_dsa_probable_prime_{8 * 32}" ++ suffix) (pn := s!"vg_dsa_probable_prime_{8 * 256}" ++ suffix)
    (prime_fill _ suffix h) (prime_fill _ suffix h)
  have h3 := generate_fill (Impl.Dsa.RISCV64.Fn.geo 384 32 Impl.Dsa.RISCV64.ParameterSearch.sha256 "" (holeStub 96))
    (qn := s!"vg_dsa_probable_prime_{8 * 32}" ++ suffix) (pn := s!"vg_dsa_probable_prime_{8 * 384}" ++ suffix)
    (prime_fill _ suffix h) (prime_fill _ suffix h)
  exact .seq (.refl _) (.seq (.seq (.refl _) (.seq (.refl _) (.ite _ h1 (.seq (.refl _) (.ite _ h2 h3)))))
    (.refl _))

/-- `vg_dsa_parameter_search` as emitted, with the Miller-Rabin round `v`: it
meets its contract in constant time and returns without secret residue. -/
theorem parameterSearch_asked (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Dsa.RISCV64.Fn.parameterSearch v.suffix v.code)
      (Proof.Dsa.parameterSearchAskedContract (abi.withConsts PSearch.kT) (512 + 16)) 32 :=
  framedScrubbedAll (api := Proof.Dsa.parameterSearchAskedApi)
    { suffix := v.suffix
      code := Impl.Dsa.RISCV64.Fn.parameterSearchBody v.suffix v.code
      verified := PSearch.params_verified v }
    (parameterSearchOut 512 PSearch.kT)
    (scrubSide_of_fill (parameterSearch_fill v.suffix (calleeSide_of (depth_le_of_sdepth v.stack) v.icalls v.noFp))
      parameterSearch_stub_side (fun _ h => h) (fun _ h => absurd h List.not_mem_nil))
    (hsat := by exact ⟨_, PSearch.sat16⟩)

theorem parameterSearch (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Dsa.RISCV64.Fn.parameterSearch v.suffix v.code)
      (Spec.Dsa.parameterSearchContract (abi.withConsts PSearch.kT) (512 + 16)) 32 :=
  Proof.Dsa.parameterSearch_imp (parameterSearch_asked v) id

theorem parameterSearch_public (v : RoundImpl) :
    Spec.Dsa.parameterSearchOut.Of abi (Impl.Dsa.RISCV64.Fn.parameterSearch v.suffix v.code)
      (Spec.Dsa.parameterSearchContract (abi.withConsts PSearch.kT) (512 + 16)) :=
  Proof.Dsa.parameterSearch_public (parameterSearch_asked v)

end VG.Proof.Dsa.RISCV64.Fn
