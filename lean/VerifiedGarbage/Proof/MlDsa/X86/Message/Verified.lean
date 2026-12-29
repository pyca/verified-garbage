module

import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
meta import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
import VerifiedGarbage.Impl.MlKem.X86.Basic
meta import VerifiedGarbage.Impl.MlKem.X86.Basic
import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.Proof.Framework.X86.Taint
public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.MlDsa.X86.Sign.Verified
public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Inst
public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Entry
public import VerifiedGarbage.Proof.MlDsa.X86.Message.Verify
public import VerifiedGarbage.Proof.MlDsa.X86.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.X86.Message.Sign
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.MlDsa.X86.Sign.Entry
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Entry
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Inst
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.TopKem
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.NoSp
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.Verified
meta import VerifiedGarbage.Impl.MlDsa.X86.Verify.Inst
meta import VerifiedGarbage.Impl.MlDsa.X86.Verify.Entry
meta import VerifiedGarbage.Impl.MlDsa.X86.Sign.Entry
meta import VerifiedGarbage.Proof.MlDsa.X86.Message.Verify
meta import VerifiedGarbage.Proof.MlDsa.X86.Sign.Entry
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Entry
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Inst
meta import VerifiedGarbage.Proof.MlDsa.X86.PreparedKey
meta import VerifiedGarbage.Proof.MlDsa.X86.Message.Sign
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ML-DSA on x86 (32-bit): the functions on `μ` and on messages, with encoded and matrix keys

Untrusted: everything here is checked by Lean. For each parameter set:

* `vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix` (`Sign/Entry.lean`), which
  call `vg_mldsa*_sign_core`, meet `signContract` and `matrixSignContract`
  (`sign44_verified`, `signPrepared44_verified`, …), and so `signKContract`
  of an encoded key and of a matrix key (`secretKey`); the same for
  verification (`Verify/Entry.lean`);
* `vg_mldsa*_sign_message` and `vg_mldsa*_sign_message_prepared_matrix` (the same
  code, calling the two functions on `μ`) meet `signMessageContract` and
  `matrixSignMessageContract`; `vg_mldsa*_verify_message_cached` and
  `vg_mldsa*_verify_message_prepared_matrix`, `verifyMessageCachedContract` and
  `matrixVerifyMessageContract`.

The preconditions with a matrix key hold of zeros, whose flag is 0
(`signPrepared_sat`, `verifyPrepared_sat`). The primitives also meet what the
preparation of keys needs (`prep_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Message

open VG VG.X86 VG.Impl.MlDsa.X86.Message
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.X86.Sign (signEntry signPrepared)
open VG.Impl.MlDsa.X86.Verify (verifyOf verifyPreparedOf)

section
open VG.Proof.MlDsa.Sample VG.Proof.MlDsa.X86.Sample

/-- Whether `vg_mldsa_rej_ntt_poly` succeeds on a seed. -/
def rejF (B : List Byte) : Bool := decide ((rnFold [] (G B 1008)).length = 256)

/-- What `vg_mldsa_rej_ntt_poly` returns, from its proof: 1 exactly when the loop over the 1008 bytes it squeezes
finishes. -/
theorem rej_ret (s : State) (h : (rejNTTContract X86.abi 56).pre s) (t : List Leak) (s' : State)
    (e : Exec isa Impl.MlDsa.X86.Sample.rejNTT s t s') :
    s'.gpr .eax = if rejF (bytesAt s.mem ((arg s 0).setWidth 64) 34) then 1 else 0 := by
  obtain ⟨t', s'', e', hq⟩ := RejNtt.piece.wp s s (RejNtt.Pre.of h) rfl
  obtain ⟨-, rfl⟩ := Exec.det e e'
  obtain ⟨-, -, -, sf, hfin, -, hax⟩ := hq
  have hl := hfin.len
  have eL : RejNtt.LA (RejNtt.L.Msg s) 336 = rnFold [] (G (RejNtt.L.Msg s) 1008) := by
    simp only [RejNtt.LA]; rw [List.take_of_length_le (by rw [RejNtt.X_length])]
  rw [hax, hfin.eax, eL]
  rw [eL] at hl
  show _ = if decide ((rnFold [] (G (RejNtt.L.Msg s) 1008)).length = 256) = true then 1 else 0
  by_cases e : (rnFold [] (G (RejNtt.L.Msg s) 1008)).length = 256
  · rw [e, decide_eq_true rfl]; rfl
  · rw [Nat.div_eq_of_lt (by omega_using [hl, e]), decide_eq_false e]; rfl

end

/-- The primitives satisfy what the preparation of keys needs of them. -/
theorem prep_ok : PreparedKey.PrepOk Impl.MlDsa.X86.Verify.prims where
  toPrimsOk := Verify.prims_ok
  rej := ⟨⟨55, by decide, by
      obtain ⟨h₁, h₂, h₃⟩ := Sample.RejNtt.verified
      refine ⟨fun s hs => ?_, h₂, h₃⟩
      obtain ⟨t, s', e, a, po⟩ := h₁ s hs
      refine ⟨t, s', e, a, po, (rej_ret s hs t s' e).trans ?_⟩
      simp only [rejF, decide_eq_true_eq, PreparedKey.bit, Prepare.Full]⟩,
    by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩

/-! ## Matrix keys as `KeyArg`s -/

/-- A private matrix key. -/
abbrev secretKey (p : Params) : KeyArg := ⟨.matrix, .u64, matrixSecretKeyWords p, MatrixSecretKey p, matrixKeyLeak p.skLen⟩
/-- A public matrix key. -/
abbrev publicKey (p : Params) : KeyArg := ⟨.matrix, .u64, matrixPublicKeyWords p, MatrixPublicKey p, matrixKeyLeak p.pkLen⟩

theorem secretKey_ok {p : Params} (hp : p ∈ params) : (secretKey p).Ok p.skLen := by
  refine ⟨(skLen_ge hp).1, VG.Proof.MlDsa.len_le_size p p.skLen .matrix, ?_,
    fun h k => VG.Proof.MlDsa.SecretHolds.congr (k := .matrix) h k,
    fun h => congrArg (fun f : BitVec 64 => [f.toNat]) (VG.Proof.MlDsa.keyFlag_congr (p := p) (k := .matrix) h), rfl⟩
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

theorem publicKey_ok {p : Params} (hp : p ∈ params) : (publicKey p).Ok p.pkLen := by
  refine ⟨(pkLen_ge hp).1, VG.Proof.MlDsa.len_le_size p p.pkLen .matrix, ?_,
    fun h k => VG.Proof.MlDsa.PublicHolds.congr (k := .matrix) h k,
    fun h => congrArg (fun f : BitVec 64 => [f.toNat]) (VG.Proof.MlDsa.keyFlag_congr (p := p) (k := .matrix) h), rfl⟩
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- What `matrixVerifyMessageContract` requires of `pk` and `tr`. -/
abbrev matrixTr (p : Params) (m : Mem) (pk tr : Addr) : Prop :=
  MatrixPublicKey p m pk ∧ bytesAt m tr 64 = pkTr (bytesAt m pk p.pkLen)

theorem matrixSignContract_eq (p : Params) {M : ISA} (A : Abi M) (stack : Nat) :
    matrixSignContract p A stack = signKContract p (secretKey p) A stack := rfl
theorem matrixVerifyContract_eq (p : Params) {M : ISA} (A : Abi M) (stack : Nat) :
    matrixVerifyContract p A stack = verifyKContract p (publicKey p) A stack := rfl
theorem matrixSignMessageContract_eq (p : Params) {M : ISA} (A : Abi M) (stack : Nat) :
    matrixSignMessageContract p A stack = signMessageKContract p (secretKey p) A stack := rfl
theorem matrixVerifyMessageContract_eq (p : Params) {M : ISA} (A : Abi M) (stack : Nat) :
    matrixVerifyMessageContract p A stack = verifyMessageKContract p (publicKey p) (matrixTr p) A stack := rfl

/-! ## The preconditions with matrix keys can hold -/

theorem keys_lt {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    matrixSecretKeyBytes p < 2 ^ 20 ∧ matrixPublicKeyBytes p < 2 ^ 20 ∧ p.pkLen < 2 ^ 20 := by
  rcases hp3 with rfl | rfl | rfl <;> decide

theorem keys_fit {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (0x200000 : Addr).toNat + matrixKeyBytes p p.skLen ≤ 2 ^ 64 ∧
      (0x200000 : Addr).toNat + matrixKeyBytes p p.pkLen ≤ 2 ^ 64 := by
  rcases hp3 with rfl | rfl | rfl <;> decide

/-- `satMemS`, with `sk` at `0x200000`. -/
def satMemSM0 : Mem := fun a => if a = 0x5006 then 0x20 else satMemS a

/-- `satMemSM0`, with a matrix key at `0x200000`. -/
noncomputable abbrev satMemSM (p : Params) : Mem := VG.Proof.MlDsa.secretMem p satMemSM0 0x200000

theorem satMemSM_holds {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    MatrixSecretKey p (satMemSM p) 0x200000 :=
  VG.Proof.MlDsa.secretMem_holds (Nat.lt_trans (keys_lt hp3).1 (by decide))

theorem signPrepared_sat {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (signMessageKContract p (secretKey p) X86.abi 176).pre s := by
  have hk := satMemSM_holds hp3
  refine ⟨Proof.MlKem.X86.satState (satMemSM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩,
    ⟨0x2000, 0⟩, ⟨0x3000, 32⟩] [⟨0x6000, p.sigLen⟩, ⟨0x10000, mScrLen p .matrix⟩, ⟨0x5004, 32⟩], ?_⟩
  have a0 : ∀ τ : State, τ.mem = (satMemSM p) → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0 ∧ arg τ 3 = 0x2000 ∧ arg τ 4 = 0 ∧ arg τ 5 = 0x3000 ∧
        arg τ 6 = 0x6000 ∧ arg τ 7 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [Mem.readW_congr (m' := satMemSM0) fun j hj => VG.Proof.MlDsa.secretMem_low (keys_fit hp3).1 ?_]
    all_goals first | kernel_rfl | (revert hj; revert j; decide)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := a0 (Proof.MlKem.X86.satState (satMemSM p)
    [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩, ⟨0x3000, 32⟩]
    [⟨0x6000, p.sigLen⟩, ⟨0x10000, mScrLen p .matrix⟩, ⟨0x5004, 32⟩]) rfl rfl
  have ag : argAddr (Proof.MlKem.X86.satState (satMemSM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩,
    ⟨0x2000, 0⟩, ⟨0x3000, 32⟩] [⟨0x6000, p.sigLen⟩, ⟨0x10000, mScrLen p .matrix⟩, ⟨0x5004, 32⟩]) 0 = 0x5004 := rfl
  sig_pre [signMessageKContract, signMessageKSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, ag]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-- `satMemC0`, with `pk` at `0x200000`. -/
def satMemVM0 : Mem := fun a => if a = 0x5006 then 0x20 else satMemC0 a

/-- `satMemVM0`, with `tr = H(pk, 64)` of the zeros at `0x200000` at `0x8000`. -/
def satMemVM1 (p : Params) : Mem := fun a =>
  if 0x8000 ≤ a.toNat ∧ a.toNat < 0x8040 then (pkTr (bytesAt (fun _ => 0) 0x200000 p.pkLen)).getD (a.toNat - 0x8000) 0
  else satMemVM0 a

theorem satMemVM_zero (p : Params) (a : Addr) (h : 0x200000 ≤ a.toNat) : satMemVM1 p a = 0 := by
  have hn : ∀ b : Addr, b.toNat < 0x200000 → a ≠ b := fun b hb e => by rw [e] at h; omega_using [h, hb]
  simp only [satMemVM1, show ¬(0x8000 ≤ a.toNat ∧ a.toNat < 0x8040) by omega_using [h], satMemVM0, satMemC0,
    hn 0x5006 (by decide), hn 0x5009 (by decide), hn 0x5011 (by decide), hn 0x5019 (by decide),
    hn 0x501e (by decide), hn 0x5021 (by decide), ↓reduceIte]

/-- `satMemVM1`, with a matrix key at `0x200000`. -/
noncomputable abbrev satMemVM (p : Params) : Mem := VG.Proof.MlDsa.publicMem p (satMemVM1 p) 0x200000

theorem satMemVM_low {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {x : Addr} (hx : x.toNat < 0x8000) :
    satMemVM p x = satMemVM0 x := by
  refine (VG.Proof.MlDsa.publicMem_low (keys_fit hp3).2 (by rw [show (0x200000 : Addr).toNat = 0x200000 from rfl]; omega_using [hx])).trans ?_
  simp only [satMemVM1, show ¬(0x8000 ≤ x.toNat ∧ x.toNat < 0x8040) by omega_using [hx], ↓reduceIte]

theorem verifyPrepared_sat {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (verifyMessageKContract p (publicKey p) (matrixTr p) X86.abi 172).pre s ∧ Room 1024 s := by
  have hk : MatrixPublicKey p (satMemVM p) 0x200000 :=
    VG.Proof.MlDsa.publicMem_holds (Nat.lt_trans (keys_lt hp3).2.1 (by decide))
  have htr : bytesAt (satMemVM p) 0x8000 64 = pkTr (bytesAt (satMemVM p) 0x200000 p.pkLen) := by
    have hz : bytesAt (satMemVM1 p) 0x200000 p.pkLen = bytesAt (fun _ => 0) 0x200000 p.pkLen :=
      Proof.MlKem.bytesAt_congr fun i hi => satMemVM_zero p _ (by
        have := (keys_lt hp3).2.2
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega_using [hi, this])
    rw [satMemVM, VG.Proof.MlDsa.publicMem_enc (Nat.lt_trans (keys_lt hp3).2.1 (by decide)), hz]
    apply Proof.MlKem.bytesAt_eq (H_length _ _)
    intro i hi
    have he : ((0x8000 : Addr) + BitVec.ofNat 64 i).toNat = 0x8000 + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega_using [hi]
    rw [VG.Proof.MlDsa.publicMem_low (keys_fit hp3).2 (by
      rw [he, show (0x200000 : Addr).toNat = 0x200000 from rfl]; omega_using [hi])]
    simp only [satMemVM1, he, show 0x8000 ≤ 0x8000 + i ∧ 0x8000 + i < 0x8040 by omega_using [hi], and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pkTr, H_length]; omega_using [hi]), Option.getD_some]
    rfl
  refine ⟨Proof.MlKem.X86.satState (satMemVM p) [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩,
    ⟨0x3000, p.sigLen⟩, ⟨0x8000, 64⟩] [⟨0x10000, vScrLen p .matrix⟩, ⟨0x5004, 32⟩], ?_, ?room⟩
  case room => rcases hp3 with rfl | rfl | rfl <;> decide
  have a0 : ∀ τ : State, τ.mem = satMemVM p → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0 ∧ arg τ 3 = 0x2000 ∧ arg τ 4 = 0 ∧ arg τ 5 = 0x3000 ∧
        arg τ 6 = 0x10000 ∧ arg τ 7 = 0x8000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [Mem.readW_congr (m' := satMemVM0) fun j hj => satMemVM_low hp3 ?_]
    all_goals first | kernel_rfl | (revert hj; revert j; decide)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := a0 (Proof.MlKem.X86.satState (satMemVM p)
    [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩, ⟨0x3000, p.sigLen⟩, ⟨0x8000, 64⟩]
    [⟨0x10000, vScrLen p .matrix⟩, ⟨0x5004, 32⟩]) rfl rfl
  have ag : argAddr (Proof.MlKem.X86.satState (satMemVM p) [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x2000, 0⟩,
    ⟨0x2000, 0⟩, ⟨0x3000, p.sigLen⟩, ⟨0x8000, 64⟩] [⟨0x10000, vScrLen p .matrix⟩, ⟨0x5004, 32⟩]) 0 = 0x5004 := rfl
  sig_pre [verifyMessageKContract, verifyMessageKSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, ag, show BitVec.setWidth 64 (0x200000 : BitVec 32) = 0x200000 from rfl,
    show BitVec.setWidth 64 (0x8000 : BitVec 32) = 0x8000 from rfl]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | with_reducible exact htr
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-! ## ML-DSA-44 -/

/-- The code that prepares the matrix key of `vg_mldsa*_sign`. -/
abbrev prep (p : Params) : Prog isa := Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .signing

private theorem core44_noSp : NoSp (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa44) := KeyGen.NoSp.leaf Sign.body44_nosp

theorem sign44_verified : Verified X86.target (signEntry mlDsa44 (Impl.MlDsa.X86.Sign.prepareName "mldsa44") (prep mlDsa44)
      (Impl.MlDsa.X86.Sign.coreName "mldsa44") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa44)) (signContract mlDsa44 X86.abi 136) :=
  SignEntry.entry_verified (.inl rfl) (PreparedKey.secret_verified prep_ok (.inl rfl)) (PreparedKey.prepare_nosp Verify.prims_ok _ _)
    (by lit_decide)
    (by lit_decide) Sign.signCore44_verified core44_noSp (by lit_decide) (by lit_decide) (by native_taint_decide) (by native_taint_decide)

theorem signPrepared44_verified :
    Verified X86.target (signPrepared mlDsa44 (Impl.MlDsa.X86.Sign.coreName "mldsa44") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa44)) (matrixSignContract mlDsa44 X86.abi 136) :=
  SignEntry.prepared_verified (.inl rfl) Sign.signCore44_verified core44_noSp (by lit_decide) (by lit_decide)
    (by native_taint_decide)

theorem verify44_verified : Verified X86.target Impl.MlDsa.X86.Verify.verify44 (verifyContract mlDsa44 X86.abi 136) :=
  VerifyEntry.entry_verified (.inl rfl) Verify.verifyCore44_ok (Verify.verify_nosp (by decide)) (by lit_decide)
    (by lit_decide) (by native_taint_decide)

theorem verifyPrepared44_verified :
    Verified X86.target (verifyPreparedOf mlDsa44 "mldsa44") (matrixVerifyContract mlDsa44 X86.abi 136) :=
  VerifyEntry.prepared_verified (.inl rfl) Verify.verifyCore44_ok (Verify.verify_nosp (by decide)) (by lit_decide)
    (by lit_decide) (by native_taint_decide)

theorem sign44Fn : SignFn mlDsa44 (plainKey mlDsa44.skLen) (signEntry mlDsa44 (Impl.MlDsa.X86.Sign.prepareName "mldsa44") (prep mlDsa44)
      (Impl.MlDsa.X86.Sign.coreName "mldsa44") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa44)) :=
  ⟨by rw [← signContract_eq]; exact sign44_verified, SignEntry.signEntry_nosp _ (PreparedKey.prepare_nosp Verify.prims_ok _ _) core44_noSp, by lit_decide, by lit_decide⟩
theorem signPrepared44Fn : SignFn mlDsa44 (secretKey mlDsa44) (signPrepared mlDsa44 (Impl.MlDsa.X86.Sign.coreName "mldsa44") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa44)) :=
  ⟨by rw [← matrixSignContract_eq]; exact signPrepared44_verified, SignEntry.signPrepared_nosp _ core44_noSp, by lit_decide, by lit_decide⟩
theorem verify44Fn : VerifyFn mlDsa44 (plainKey mlDsa44.pkLen) Impl.MlDsa.X86.Verify.verify44 :=
  ⟨by rw [← verifyContract_eq]; exact verify44_verified, VerifyEntry.verifyEntry_nosp _ (Verify.verify_nosp (by decide)), by lit_decide, by lit_decide⟩
theorem verifyPrepared44Fn : VerifyFn mlDsa44 (publicKey mlDsa44) (verifyPreparedOf mlDsa44 "mldsa44") :=
  ⟨by rw [← matrixVerifyContract_eq]; exact verifyPrepared44_verified, VerifyEntry.verifyPrepared_nosp _ (Verify.verify_nosp (by decide)), by lit_decide, by lit_decide⟩

theorem signMessage44_verified :
    Verified X86.target (signMessage (Impl.MlDsa.X86.Sign.entryName "mldsa44") (signEntry mlDsa44 (Impl.MlDsa.X86.Sign.prepareName "mldsa44") (prep mlDsa44)
      (Impl.MlDsa.X86.Sign.coreName "mldsa44") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa44)) mlDsa44) (signMessageContract mlDsa44 X86.abi 176) := by
  rw [signMessageContract_eq]
  exact signMessage_verified (plainKey_ok (skLen_ge (List.mem_cons_self ..))) sign44Fn (by native_taint_decide) (signMessage_sat (List.mem_cons_self ..))

theorem signMessagePrepared44_verified :
    Verified X86.target (signMessage (Impl.MlDsa.X86.Sign.preparedEntryName "mldsa44") (signPrepared mlDsa44 (Impl.MlDsa.X86.Sign.coreName "mldsa44") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa44)) mlDsa44 .matrix)
      (matrixSignMessageContract mlDsa44 X86.abi 176) := by
  rw [matrixSignMessageContract_eq]
  exact signMessage_verified (secretKey_ok (List.mem_cons_self ..)) signPrepared44Fn (by native_taint_decide) (signPrepared_sat (.inl rfl))

theorem verifyMessageCached44_verified :
    Verified X86.target (verifyMessageCached (Impl.MlDsa.X86.Verify.entryName "mldsa44") Impl.MlDsa.X86.Verify.verify44 mlDsa44)
      (verifyMessageCachedContract mlDsa44 X86.abi 172) := by
  rw [verifyMessageCachedContract_eq]
  exact verifyMessageCached_verified (plainKey_ok (pkLen_ge (List.mem_cons_self ..))) (fun h => ⟨trivial, h⟩) verify44Fn
    (by native_taint_decide) ((verifyMessageCached_sat (List.mem_cons_self ..)).imp fun _ h => h.1)

theorem verifyMessagePrepared44_verified :
    Verified X86.target (verifyMessageCached (Impl.MlDsa.X86.Verify.preparedEntryName "mldsa44") (verifyPreparedOf mlDsa44 "mldsa44") mlDsa44 .matrix)
      (matrixVerifyMessageContract mlDsa44 X86.abi 172) := by
  rw [matrixVerifyMessageContract_eq]
  exact verifyMessageCached_verified (publicKey_ok (List.mem_cons_self ..)) (fun h => h) verifyPrepared44Fn
    (by native_taint_decide) ((verifyPrepared_sat (.inl rfl)).imp fun _ h => h.1)

/-! ## ML-DSA-65 -/

private theorem core65_noSp : NoSp (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa65) := KeyGen.NoSp.leaf Sign.body65_nosp

theorem sign65_verified : Verified X86.target (signEntry mlDsa65 (Impl.MlDsa.X86.Sign.prepareName "mldsa65") (prep mlDsa65)
      (Impl.MlDsa.X86.Sign.coreName "mldsa65") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa65)) (signContract mlDsa65 X86.abi 136) :=
  SignEntry.entry_verified (.inr (.inl rfl)) (PreparedKey.secret_verified prep_ok (.inr (.inl rfl))) (PreparedKey.prepare_nosp Verify.prims_ok _ _)
    (by lit_decide)
    (by lit_decide) Sign.signCore65_verified core65_noSp (by lit_decide) (by lit_decide) (by native_taint_decide) (by native_taint_decide)

theorem signPrepared65_verified :
    Verified X86.target (signPrepared mlDsa65 (Impl.MlDsa.X86.Sign.coreName "mldsa65") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa65)) (matrixSignContract mlDsa65 X86.abi 136) :=
  SignEntry.prepared_verified (.inr (.inl rfl)) Sign.signCore65_verified core65_noSp (by lit_decide) (by lit_decide)
    (by native_taint_decide)

theorem verify65_verified : Verified X86.target Impl.MlDsa.X86.Verify.verify65 (verifyContract mlDsa65 X86.abi 136) :=
  VerifyEntry.entry_verified (.inr (.inl rfl)) Verify.verifyCore65_ok (Verify.verify_nosp (by decide)) (by lit_decide)
    (by lit_decide) (by native_taint_decide)

theorem verifyPrepared65_verified :
    Verified X86.target (verifyPreparedOf mlDsa65 "mldsa65") (matrixVerifyContract mlDsa65 X86.abi 136) :=
  VerifyEntry.prepared_verified (.inr (.inl rfl)) Verify.verifyCore65_ok (Verify.verify_nosp (by decide)) (by lit_decide)
    (by lit_decide) (by native_taint_decide)

theorem sign65Fn : SignFn mlDsa65 (plainKey mlDsa65.skLen) (signEntry mlDsa65 (Impl.MlDsa.X86.Sign.prepareName "mldsa65") (prep mlDsa65)
      (Impl.MlDsa.X86.Sign.coreName "mldsa65") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa65)) :=
  ⟨by rw [← signContract_eq]; exact sign65_verified, SignEntry.signEntry_nosp _ (PreparedKey.prepare_nosp Verify.prims_ok _ _) core65_noSp, by lit_decide, by lit_decide⟩
theorem signPrepared65Fn : SignFn mlDsa65 (secretKey mlDsa65) (signPrepared mlDsa65 (Impl.MlDsa.X86.Sign.coreName "mldsa65") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa65)) :=
  ⟨by rw [← matrixSignContract_eq]; exact signPrepared65_verified, SignEntry.signPrepared_nosp _ core65_noSp, by lit_decide, by lit_decide⟩
theorem verify65Fn : VerifyFn mlDsa65 (plainKey mlDsa65.pkLen) Impl.MlDsa.X86.Verify.verify65 :=
  ⟨by rw [← verifyContract_eq]; exact verify65_verified, VerifyEntry.verifyEntry_nosp _ (Verify.verify_nosp (by decide)), by lit_decide, by lit_decide⟩
theorem verifyPrepared65Fn : VerifyFn mlDsa65 (publicKey mlDsa65) (verifyPreparedOf mlDsa65 "mldsa65") :=
  ⟨by rw [← matrixVerifyContract_eq]; exact verifyPrepared65_verified, VerifyEntry.verifyPrepared_nosp _ (Verify.verify_nosp (by decide)), by lit_decide, by lit_decide⟩

theorem signMessage65_verified :
    Verified X86.target (signMessage (Impl.MlDsa.X86.Sign.entryName "mldsa65") (signEntry mlDsa65 (Impl.MlDsa.X86.Sign.prepareName "mldsa65") (prep mlDsa65)
      (Impl.MlDsa.X86.Sign.coreName "mldsa65") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa65)) mlDsa65) (signMessageContract mlDsa65 X86.abi 176) := by
  rw [signMessageContract_eq]
  exact signMessage_verified (plainKey_ok (skLen_ge (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) sign65Fn (by native_taint_decide) (signMessage_sat (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem signMessagePrepared65_verified :
    Verified X86.target (signMessage (Impl.MlDsa.X86.Sign.preparedEntryName "mldsa65") (signPrepared mlDsa65 (Impl.MlDsa.X86.Sign.coreName "mldsa65") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa65)) mlDsa65 .matrix)
      (matrixSignMessageContract mlDsa65 X86.abi 176) := by
  rw [matrixSignMessageContract_eq]
  exact signMessage_verified (secretKey_ok (List.mem_cons_of_mem _ (List.mem_cons_self ..))) signPrepared65Fn (by native_taint_decide) (signPrepared_sat (.inr (.inl rfl)))

theorem verifyMessageCached65_verified :
    Verified X86.target (verifyMessageCached (Impl.MlDsa.X86.Verify.entryName "mldsa65") Impl.MlDsa.X86.Verify.verify65 mlDsa65)
      (verifyMessageCachedContract mlDsa65 X86.abi 172) := by
  rw [verifyMessageCachedContract_eq]
  exact verifyMessageCached_verified (plainKey_ok (pkLen_ge (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (fun h => ⟨trivial, h⟩) verify65Fn
    (by native_taint_decide) ((verifyMessageCached_sat (List.mem_cons_of_mem _ (List.mem_cons_self ..))).imp fun _ h => h.1)

theorem verifyMessagePrepared65_verified :
    Verified X86.target (verifyMessageCached (Impl.MlDsa.X86.Verify.preparedEntryName "mldsa65") (verifyPreparedOf mlDsa65 "mldsa65") mlDsa65 .matrix)
      (matrixVerifyMessageContract mlDsa65 X86.abi 172) := by
  rw [matrixVerifyMessageContract_eq]
  exact verifyMessageCached_verified (publicKey_ok (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (fun h => h) verifyPrepared65Fn
    (by native_taint_decide) ((verifyPrepared_sat (.inr (.inl rfl))).imp fun _ h => h.1)

/-! ## ML-DSA-87 -/

private theorem core87_noSp : NoSp (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa87) := KeyGen.NoSp.leaf Sign.body87_nosp

theorem sign87_verified : Verified X86.target (signEntry mlDsa87 (Impl.MlDsa.X86.Sign.prepareName "mldsa87") (prep mlDsa87)
      (Impl.MlDsa.X86.Sign.coreName "mldsa87") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa87)) (signContract mlDsa87 X86.abi 136) :=
  SignEntry.entry_verified (.inr (.inr rfl)) (PreparedKey.secret_verified prep_ok (.inr (.inr rfl))) (PreparedKey.prepare_nosp Verify.prims_ok _ _)
    (by lit_decide)
    (by lit_decide) Sign.signCore87_verified core87_noSp (by lit_decide) (by lit_decide) (by native_taint_decide) (by native_taint_decide)

theorem signPrepared87_verified :
    Verified X86.target (signPrepared mlDsa87 (Impl.MlDsa.X86.Sign.coreName "mldsa87") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa87)) (matrixSignContract mlDsa87 X86.abi 136) :=
  SignEntry.prepared_verified (.inr (.inr rfl)) Sign.signCore87_verified core87_noSp (by lit_decide) (by lit_decide)
    (by native_taint_decide)

theorem verify87_verified : Verified X86.target Impl.MlDsa.X86.Verify.verify87 (verifyContract mlDsa87 X86.abi 136) :=
  VerifyEntry.entry_verified (.inr (.inr rfl)) Verify.verifyCore87_ok (Verify.verify_nosp (by decide)) (by lit_decide)
    (by lit_decide) (by native_taint_decide)

theorem verifyPrepared87_verified :
    Verified X86.target (verifyPreparedOf mlDsa87 "mldsa87") (matrixVerifyContract mlDsa87 X86.abi 136) :=
  VerifyEntry.prepared_verified (.inr (.inr rfl)) Verify.verifyCore87_ok (Verify.verify_nosp (by decide)) (by lit_decide)
    (by lit_decide) (by native_taint_decide)

theorem sign87Fn : SignFn mlDsa87 (plainKey mlDsa87.skLen) (signEntry mlDsa87 (Impl.MlDsa.X86.Sign.prepareName "mldsa87") (prep mlDsa87)
      (Impl.MlDsa.X86.Sign.coreName "mldsa87") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa87)) :=
  ⟨by rw [← signContract_eq]; exact sign87_verified, SignEntry.signEntry_nosp _ (PreparedKey.prepare_nosp Verify.prims_ok _ _) core87_noSp, by lit_decide, by lit_decide⟩
theorem signPrepared87Fn : SignFn mlDsa87 (secretKey mlDsa87) (signPrepared mlDsa87 (Impl.MlDsa.X86.Sign.coreName "mldsa87") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa87)) :=
  ⟨by rw [← matrixSignContract_eq]; exact signPrepared87_verified, SignEntry.signPrepared_nosp _ core87_noSp, by lit_decide, by lit_decide⟩
theorem verify87Fn : VerifyFn mlDsa87 (plainKey mlDsa87.pkLen) Impl.MlDsa.X86.Verify.verify87 :=
  ⟨by rw [← verifyContract_eq]; exact verify87_verified, VerifyEntry.verifyEntry_nosp _ (Verify.verify_nosp (by decide)), by lit_decide, by lit_decide⟩
theorem verifyPrepared87Fn : VerifyFn mlDsa87 (publicKey mlDsa87) (verifyPreparedOf mlDsa87 "mldsa87") :=
  ⟨by rw [← matrixVerifyContract_eq]; exact verifyPrepared87_verified, VerifyEntry.verifyPrepared_nosp _ (Verify.verify_nosp (by decide)), by lit_decide, by lit_decide⟩

theorem signMessage87_verified :
    Verified X86.target (signMessage (Impl.MlDsa.X86.Sign.entryName "mldsa87") (signEntry mlDsa87 (Impl.MlDsa.X86.Sign.prepareName "mldsa87") (prep mlDsa87)
      (Impl.MlDsa.X86.Sign.coreName "mldsa87") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa87)) mlDsa87) (signMessageContract mlDsa87 X86.abi 176) := by
  rw [signMessageContract_eq]
  exact signMessage_verified (plainKey_ok (skLen_ge (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) sign87Fn (by native_taint_decide) (signMessage_sat (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem signMessagePrepared87_verified :
    Verified X86.target (signMessage (Impl.MlDsa.X86.Sign.preparedEntryName "mldsa87") (signPrepared mlDsa87 (Impl.MlDsa.X86.Sign.coreName "mldsa87") (Impl.MlDsa.X86.Sign.sign Impl.MlDsa.X86.Sign.prims mlDsa87)) mlDsa87 .matrix)
      (matrixSignMessageContract mlDsa87 X86.abi 176) := by
  rw [matrixSignMessageContract_eq]
  exact signMessage_verified (secretKey_ok (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) signPrepared87Fn (by native_taint_decide) (signPrepared_sat (.inr (.inr rfl)))

theorem verifyMessageCached87_verified :
    Verified X86.target (verifyMessageCached (Impl.MlDsa.X86.Verify.entryName "mldsa87") Impl.MlDsa.X86.Verify.verify87 mlDsa87)
      (verifyMessageCachedContract mlDsa87 X86.abi 172) := by
  rw [verifyMessageCachedContract_eq]
  exact verifyMessageCached_verified (plainKey_ok (pkLen_ge (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) (fun h => ⟨trivial, h⟩) verify87Fn
    (by native_taint_decide) ((verifyMessageCached_sat (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).imp fun _ h => h.1)

theorem verifyMessagePrepared87_verified :
    Verified X86.target (verifyMessageCached (Impl.MlDsa.X86.Verify.preparedEntryName "mldsa87") (verifyPreparedOf mlDsa87 "mldsa87") mlDsa87 .matrix)
      (matrixVerifyMessageContract mlDsa87 X86.abi 172) := by
  rw [matrixVerifyMessageContract_eq]
  exact verifyMessageCached_verified (publicKey_ok (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (fun h => h) verifyPrepared87Fn
    (by native_taint_decide) ((verifyPrepared_sat (.inr (.inr rfl))).imp fun _ h => h.1)

end VG.Proof.MlDsa.X86.Message
