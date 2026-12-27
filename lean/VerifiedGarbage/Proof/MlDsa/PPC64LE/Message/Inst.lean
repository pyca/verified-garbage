module

public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.SignCT
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.VerifyCT
public import VerifiedGarbage.TCB.Artifact
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Message
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.Inst
import VerifiedGarbage.Proof.Framework.Sig

/-! ### `MlDsa.PPC64LE.Message.Verified`, which only this module used -/

section

/-!
# ML-DSA on PPC64LE, `sign_message` and `verify_message_cached`: their contracts

`vg_mldsa*_sign_message` and `vg_mldsa*_verify_message_cached` meet their
contracts with `S` bytes of stack, for any verified function on `μ` with at
most `S` bytes of stack (at least the 48 the sponge functions' frames take):
by correctness (`signMessage_wp`, `verifyMessageCached_wp`) and constant time
(`signMessage_ct`, `verifyMessageCached_ct`). The contracts' satisfiability
(by `msSat`, `mcSat`) is evaluated once
`S` is known; `mcSat` holds `tr = H(pk, 64)` of its key (`mcSat_digest`),
which is not evaluated.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Message

open VG VG.PPC64LE
open VG.Impl.MlDsa.PPC64LE.Message
open VG.Proof.MlDsa.PPC64LE.KeyGen (Callee)
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- A state that satisfies `signMessageContract`'s precondition. -/
def msSat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x8000 | .r6 => 0x9000 | .r8 => 0xA000 | .r9 => 0xB000 | .r10 => 0x20000
    | _ => 0
  lr := 0
  sp := 0x100000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x8000, 0⟩, ⟨0x9000, 0⟩, ⟨0xA000, 32⟩]
  wr := [⟨0xB000, p.sigLen⟩, ⟨0x20000, messageScratchWords p * 8⟩]

/-- The memory of a state that satisfies `verifyMessageCachedContract`'s
precondition: zeros, but `tr = H(pk, 64)` of the zeros at `0x1000` at
`0xC000`. -/
def mcSatMem (p : Params) : Mem := fun a =>
  if 0xC000 ≤ a.toNat ∧ a.toNat < 0xC040 then
    (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).getD (a.toNat - 0xC000) 0
  else 0

/-- A state that satisfies `verifyMessageCachedContract`'s precondition. -/
def mcSat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x8000 | .r6 => 0x9000 | .r8 => 0xA000 | .r9 => 0x20000 | .r10 => 0xC000
    | _ => 0
  lr := 0
  sp := 0x100000
  mem := mcSatMem p
  rd := [⟨0x1000, p.pkLen⟩, ⟨0x8000, 0⟩, ⟨0x9000, 0⟩, ⟨0xA000, p.sigLen⟩, ⟨0xC000, 64⟩]
  wr := [⟨0x20000, verifyMessageScratchWords p * 8⟩]

theorem mcSat_key {p : Params} (hp : p.pkLen < 0xB000) :
    bytesAt (mcSatMem p) 0x1000 p.pkLen = bytesAt (fun _ => 0) 0x1000 p.pkLen := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x1000 : Addr) + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hp, hi]
  simp only [mcSatMem, he]
  split
  · omega
  · rfl

theorem mcSat_digest {p : Params} (hp : p.pkLen < 0xB000) :
    bytesAt (mcSat p).mem 0xC000 64 = pkTr (bytesAt (mcSat p).mem 0x1000 p.pkLen) := by
  show bytesAt (mcSatMem p) 0xC000 64 = pkTr (bytesAt (mcSatMem p) 0x1000 p.pkLen)
  rw [mcSat_key hp]
  have hl : (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).length = 64 := Proof.MlDsa.Verify.H_length _ _
  apply Proof.MlKem.bytesAt_eq hl
  intro i hi
  have he : ((0xC000 : Addr) + BitVec.ofNat 64 i).toNat = 0xC000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [mcSatMem, he, show 0xC000 ≤ 0xC000 + i ∧ 0xC000 + i < 0xC040 by omega_using [hi], true_and, ite_true,
    Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl, hi]), Option.getD_some]

/-- `vg_mldsa*_sign_message` (or `_sign_message_prepared_matrix`, for matrix keys) of the
parameter set `p`, calling the signing function on `μ` `f`, named `n`, meets
its contract with `S` bytes of stack. -/
theorem signMessage_verified {p : Params} {q : KeyForm} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {S : Nat}
    (h48 : 48 ≤ S) {f : Prog isa} (hf : Callee f (fun stk => signK p q PPC64LE.abi stk) S) (n : String)
    (hsat : ∃ s, (msgSK p q PPC64LE.abi S).pre s) :
    Verified PPC64LE.target (signMessage n f p q) (msgSK p q PPC64LE.abi S) := by
  have hF := mfacts hp3
  obtain ⟨k, rfl⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega_using [h48]⟩
  refine ⟨fun s hs => signMessage_wp hF h48 hf (Nat.le_refl _) (mspre_of hs),
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_, hsat⟩
  have hpub' : MSPub p q s₁ s₂ := by
    cases q <;> simp only [msgSK] at hpub
    all_goals
      sig_pub [signMessageContract, signMessageSig, matrixSignMessageContract, matrixSignMessageSig,
        PPC64LE.abi, PPC64LE.argRegs] at hpub
      obtain ⟨hsp, hl, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hpub
      refine ⟨hsp, by first | rfl | exact (matrixLeak_inj hl).1, by first | exact hl | exact (matrixLeak_inj hl).2, fun r hr => ?_⟩
      simp only [mArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h3, h4, h5, h6, h7, h8, h9, h10]
  exact signMessage_ct hF h48 hf (Nat.le_refl _) s₁ s₂ t₁ t₂ s₁' s₂' (mspre_of h₁) (mspre_of h₂)
    hpub' e₁ e₂

/-- `vg_mldsa*_verify_message_cached` (or `_verify_message_prepared_matrix`, for matrix keys) of
the parameter set `p`, calling the verification function on `μ` `f`, named
`n`, meets its contract with `S` bytes of stack. -/
theorem verifyMessageCached_verified {p : Params} {q : KeyForm} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    {S : Nat} (h48 : 48 ≤ S) {f : Prog isa} (hf : Callee f (fun stk => verifyK p q PPC64LE.abi stk) S) (n : String)
    (hsat : ∃ s, (msgVK p q PPC64LE.abi S).pre s) :
    Verified PPC64LE.target (verifyMessageCached n f p q) (msgVK p q PPC64LE.abi S) := by
  have hF := mfacts hp3
  obtain ⟨k, rfl⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega_using [h48]⟩
  refine ⟨fun s hs => verifyMessageCached_wp hF h48 hf (Nat.le_refl _) (mcpre_of hs),
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_, hsat⟩
  have hpub' : MCPub p q s₁ s₂ := by
    cases q <;> simp only [msgVK] at hpub
    all_goals
      sig_pub [verifyMessageCachedContract, verifyMessageCachedSig, matrixVerifyMessageContract,
        matrixVerifyMessageSig, PPC64LE.abi, PPC64LE.argRegs] at hpub
      obtain ⟨hsp, hl, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hpub
      refine ⟨hsp, by first | rfl | exact (matrixLeak_inj hl).1, by first | exact hl | exact (matrixLeak_inj hl).2, fun r hr => ?_⟩
      simp only [cArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h3, h4, h5, h6, h7, h8, h9, h10]
  exact verifyMessageCached_ct hF h48 hf (Nat.le_refl _) s₁ s₂ t₁ t₂ s₁' s₂' (mcpre_of h₁) (mcpre_of h₂)
    hpub' e₁ e₂

end VG.Proof.MlDsa.PPC64LE.Message

end

end


/-!
# ML-DSA on PPC64LE, `sign_message`, `verify_message_cached` and their versions for matrix keys, with this library's functions on `μ`

`vg_mldsa*_sign_message` and `vg_mldsa*_verify_message_cached` calling the
PPC64LE `vg_mldsa*_sign` and `vg_mldsa*_verify` (`Sign/Inst.lean`,
`Verify/Inst.lean`), and `vg_mldsa*_sign_message_prepared_matrix` and
`vg_mldsa*_verify_message_prepared_matrix` calling `vg_mldsa*_sign_prepared_matrix`
and `vg_mldsa*_verify_prepared_matrix`, verified with 240 bytes of stack, whose frames
use no more (`sign44Fn`, …): so the functions on messages are verified with
240 (`signMessage44_verified`, …). The preconditions with matrix keys hold
of a key of zeros, whose flag is 0 (`pmsSat`, `pmcSat`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Message

open VG VG.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Callee)
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## Satisfiability -/

section
variable {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include hp3

/-- `mcSat` satisfies `verifyMessageCachedContract`'s precondition with 240 bytes of stack. -/
theorem verifyMessageCached_sat : ∃ s, (msgVK p .encoded PPC64LE.abi 240).pre s := by
  refine ⟨mcSat p, ?_⟩
  simp only [msgVK]
  rcases hp3 with rfl | rfl | rfl <;>
    sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, PPC64LE.abi, PPC64LE.argRegs] <;> sig_and_intros
  all_goals first
    | exact mcSat_digest (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- `verifyMessageCached_sat` with the 56 more bytes of a frame record (`framedScrubbedAll`). -/
theorem verifyMessageCached_sat56 : ∃ s, (msgVK p .encoded PPC64LE.abi (240 + 56)).pre s := by
  refine ⟨mcSat p, ?_⟩
  simp only [msgVK]
  rcases hp3 with rfl | rfl | rfl <;>
    sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, PPC64LE.abi, PPC64LE.argRegs] <;> sig_and_intros
  all_goals first
    | exact mcSat_digest (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- `msSat` satisfies `signMessageContract`'s precondition with 240 bytes of stack. -/
theorem signMessage_pre : (msgSK p .encoded PPC64LE.abi 240).pre (msSat p) := by
  simp only [msgSK]
  rcases hp3 with rfl | rfl | rfl
  all_goals sig_sat_check [signMessageContract, signMessageSig, PPC64LE.abi, PPC64LE.argRegs, msSat]

theorem signMessage_sat : ∃ s, (msgSK p .encoded PPC64LE.abi 240).pre s := ⟨_, signMessage_pre hp3⟩

/-- A state that satisfies `matrixSignMessageContract`'s precondition, with a matrix key at
`0x200000`. -/
noncomputable def pmsSat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x200000 | .r4 => 0x8000 | .r6 => 0x9000 | .r8 => 0xA000 | .r9 => 0xB000 | .r10 => 0x20000
    | _ => 0
  lr := 0
  sp := 0x100000
  mem := Proof.MlDsa.secretMem p (fun _ => 0) 0x200000
  rd := [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x8000, 0⟩, ⟨0x9000, 0⟩, ⟨0xA000, 32⟩]
  wr := [⟨0xB000, p.sigLen⟩, ⟨0x20000, matrixMessageScratchWords p * 8⟩]

theorem matrixSignMessage_pre : (msgSK p .matrix PPC64LE.abi 240).pre (pmsSat p) := by
  simp only [msgSK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, PPC64LE.abi, PPC64LE.argRegs, pmsSat]
    sig_and_intros
    all_goals first
      | exact Proof.MlDsa.secretMem_holds (by decide)
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

theorem matrixSignMessage_sat : ∃ s, (msgSK p .matrix PPC64LE.abi 240).pre s := ⟨_, matrixSignMessage_pre hp3⟩

omit hp3 in
/-- `mcSatMem` is zero from `0x200000`. -/
theorem mcSatMem_key {L : Nat} (hL : L ≤ 0x100000) :
    bytesAt (mcSatMem p) 0x200000 L = bytesAt (fun _ => 0) 0x200000 L := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x200000 : Addr) + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hL, hi]
  simp only [mcSatMem, he]
  split
  · omega
  · rfl

/-- `mcSatMem`, with a matrix key at `0x200000`: it holds the `tr` of its encoding. -/
theorem pmcMem_holds : PublicHolds p .matrix (publicMem p (mcSatMem p) 0x200000) 0x200000 ∧
    bytesAt (publicMem p (mcSatMem p) 0x200000) 0xC000 64 =
      pkTr (bytesAt (publicMem p (mcSatMem p) 0x200000) 0x200000 p.pkLen) := by
  have hl : matrixKeyBytes p p.pkLen < 2 ^ 64 ∧ (0x200000 : Addr).toNat + matrixKeyBytes p p.pkLen ≤ 2 ^ 64 := by
    rcases hp3 with rfl | rfl | rfl <;> decide
  refine ⟨publicMem_holds hl.1, ?_⟩
  have h1 : p.pkLen < 0xB000 := by rcases hp3 with rfl | rfl | rfl <;> decide
  have h2 : bytesAt (fun _ => 0) 0x200000 p.pkLen = bytesAt (fun _ => 0) 0x1000 p.pkLen := rfl
  rw [publicMem_enc hl.1, mcSatMem_key (by omega_using [h1]), h2, ← mcSat_key h1]
  refine (Proof.MlKem.bytesAt_congr fun i hi => publicMem_low hl.2 ?_).trans (mcSat_digest h1)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega_using [hi]

/-- A state that satisfies `matrixVerifyMessageContract`'s precondition, where `m` holds a matrix key
at `0x200000` and its `tr` at `0xC000`. -/
def pmcSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .r3 => 0x200000 | .r4 => 0x8000 | .r6 => 0x9000 | .r8 => 0xA000 | .r9 => 0x20000 | .r10 => 0xC000
    | _ => 0
  lr := 0
  sp := 0x100000
  mem := m
  rd := [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x8000, 0⟩, ⟨0x9000, 0⟩, ⟨0xA000, p.sigLen⟩, ⟨0xC000, 64⟩]
  wr := [⟨0x20000, (Impl.MlDsa.verifyWords p .matrix + 128) * 8⟩]

theorem matrixVerifyMessage_sat : ∃ s, (msgVK p .matrix PPC64LE.abi 240).pre s := by
  obtain ⟨hk, ht⟩ := pmcMem_holds hp3
  refine ⟨pmcSat p (publicMem p (mcSatMem p) 0x200000), ?_⟩
  generalize publicMem p (mcSatMem p) 0x200000 = m at hk ht ⊢
  simp only [msgVK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixVerifyMessageContract, matrixVerifyMessageSig, PPC64LE.abi, PPC64LE.argRegs, pmcSat]
    sig_and_intros
    all_goals first
      | exact hk
      | exact ht
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

/-- `matrixVerifyMessage_sat` with the 56 more bytes of a frame record (`framedScrubbedAll`). -/
theorem matrixVerifyMessage_sat56 : ∃ s, (msgVK p .matrix PPC64LE.abi (240 + 56)).pre s := by
  obtain ⟨hk, ht⟩ := pmcMem_holds hp3
  refine ⟨pmcSat p (publicMem p (mcSatMem p) 0x200000), ?_⟩
  generalize publicMem p (mcSatMem p) 0x200000 = m at hk ht ⊢
  simp only [msgVK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixVerifyMessageContract, matrixVerifyMessageSig, PPC64LE.abi, PPC64LE.argRegs, pmcSat]
    sig_and_intros
    all_goals first
      | exact hk
      | exact ht
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

end

/-! ## ML-DSA-44 -/

theorem sign44Fn : Callee Impl.MlDsa.PPC64LE.Sign.sign44 (fun stk => signK mlDsa44 .encoded PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Sign.sign44_verified⟩, by decide +kernel⟩

theorem signPrepared44Fn :
    Callee (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) (fun stk => signK mlDsa44 .matrix PPC64LE.abi stk) 240 :=
  ⟨⟨192, by decide, Sign.signMatrix44_verified⟩, by decide +kernel⟩

theorem verify44Fn :
    Callee Impl.MlDsa.PPC64LE.Verify.verify44 (fun stk => verifyK mlDsa44 .encoded PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Verify.verify44_verified⟩, by decide +kernel⟩

theorem verifyPrepared44Fn :
    Callee (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) (fun stk => verifyK mlDsa44 .matrix PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Verify.verifyMatrix44_verified⟩, by decide +kernel⟩

theorem signMessage44_verified :
    Verified PPC64LE.target
      (Impl.MlDsa.PPC64LE.Message.signMessage sign44Api.name Impl.MlDsa.PPC64LE.Sign.sign44 mlDsa44)
      (signMessageContract mlDsa44 PPC64LE.abi 240) :=
  signMessage_verified (.inl rfl) (by decide) sign44Fn _ (signMessage_sat (.inl rfl))

/-! ## ML-DSA-65 -/

theorem sign65Fn : Callee Impl.MlDsa.PPC64LE.Sign.sign65 (fun stk => signK mlDsa65 .encoded PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Sign.sign65_verified⟩, by decide +kernel⟩

theorem signPrepared65Fn :
    Callee (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) (fun stk => signK mlDsa65 .matrix PPC64LE.abi stk) 240 :=
  ⟨⟨192, by decide, Sign.signMatrix65_verified⟩, by decide +kernel⟩

theorem verify65Fn :
    Callee Impl.MlDsa.PPC64LE.Verify.verify65 (fun stk => verifyK mlDsa65 .encoded PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Verify.verify65_verified⟩, by decide +kernel⟩

theorem verifyPrepared65Fn :
    Callee (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) (fun stk => verifyK mlDsa65 .matrix PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Verify.verifyMatrix65_verified⟩, by decide +kernel⟩

/-! ## ML-DSA-87 -/

theorem sign87Fn : Callee Impl.MlDsa.PPC64LE.Sign.sign87 (fun stk => signK mlDsa87 .encoded PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Sign.sign87_verified⟩, by decide +kernel⟩

theorem signPrepared87Fn :
    Callee (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) (fun stk => signK mlDsa87 .matrix PPC64LE.abi stk) 240 :=
  ⟨⟨192, by decide, Sign.signMatrix87_verified⟩, by decide +kernel⟩

theorem verify87Fn :
    Callee Impl.MlDsa.PPC64LE.Verify.verify87 (fun stk => verifyK mlDsa87 .encoded PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Verify.verify87_verified⟩, by decide +kernel⟩

theorem verifyPrepared87Fn :
    Callee (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) (fun stk => verifyK mlDsa87 .matrix PPC64LE.abi stk) 240 :=
  ⟨⟨240, Nat.le_refl _, Verify.verifyMatrix87_verified⟩, by decide +kernel⟩

end VG.Proof.MlDsa.PPC64LE.Message
