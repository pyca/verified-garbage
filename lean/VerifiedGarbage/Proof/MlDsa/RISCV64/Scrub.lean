module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.Fn
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.RISCV64.Message.Verified
public import VerifiedGarbage.Proof.MlDsa.RISCV64.PkTr
public import VerifiedGarbage.Proof.MlDsa.RISCV64.PreparedKey.Inst
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlKem.Mem

/-!
# ML-DSA on RISC-V, `sign_message` and `verify_message_cached`, with this library's functions on `μ`

`vg_mldsa*_sign_message` and `vg_mldsa*_verify_message_cached` calling the
code of the RISCV64 `vg_mldsa*_sign` and `vg_mldsa*_verify`
(`PreparedKey/Inst.lean`), without the clearing their registrations add
(`Scrub.lean`), as the internal `vg_mldsa*_sign_core`, … (an `_core` suffix
to each name, and so for the prepared keys'), verified with 1184
bytes of stack, whose frames use no more (`sign44Fn`, …): so the functions on
messages are verified with 1184 (`signMessage44_verified`,
`verifyMessageCached44_verified`, …).
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Message

open VG VG.RISCV64
open VG.Proof.MlDsa.RISCV64.KeyGen (Callee)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

theorem sign44Fn : Callee Impl.MlDsa.RISCV64.Sign.sign44 (fun stk => signContract mlDsa44 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.sign44_verified⟩, by decide +kernel⟩

theorem verify44Fn :
    Callee Impl.MlDsa.RISCV64.Verify.verify44 (fun stk => verifyContract mlDsa44 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verify44_verified⟩, by decide +kernel⟩

theorem signMessage44_sat : (signMessageContract mlDsa44 RISCV64.abi 1184).pre (msSat mlDsa44) := by
  sig_sat_check [signMessageContract, signMessageSig, RISCV64.abi, RISCV64.argRegs, msSat]

theorem signMessage44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (sign44Api.name ++ "_core") Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44)
      (signMessageContract mlDsa44 RISCV64.abi 1184) :=
  signMessage_verified (.inl rfl) (q := false) (by decide) sign44Fn _ ⟨_, signMessage44_sat⟩

/-- `tr` of `mvcSat` is `H` of its key by `mvcMem_tr`; the rest by evaluation. -/
theorem verifyMessageCached44_sat :
    (verifyMessageCachedContract mlDsa44 RISCV64.abi 1184).pre (mvcSat mlDsa44) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (verify44Api.name ++ "_core") Impl.MlDsa.RISCV64.Verify.verify44 mlDsa44)
      (verifyMessageCachedContract mlDsa44 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inl rfl) (q := false) (by decide) verify44Fn _ ⟨_, verifyMessageCached44_sat⟩

theorem sign65Fn : Callee Impl.MlDsa.RISCV64.Sign.sign65 (fun stk => signContract mlDsa65 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.sign65_verified⟩, by decide +kernel⟩

theorem verify65Fn :
    Callee Impl.MlDsa.RISCV64.Verify.verify65 (fun stk => verifyContract mlDsa65 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verify65_verified⟩, by decide +kernel⟩

theorem signMessage65_sat : (signMessageContract mlDsa65 RISCV64.abi 1184).pre (msSat mlDsa65) := by
  sig_sat_check [signMessageContract, signMessageSig, RISCV64.abi, RISCV64.argRegs, msSat]

theorem signMessage65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (sign65Api.name ++ "_core") Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65)
      (signMessageContract mlDsa65 RISCV64.abi 1184) :=
  signMessage_verified (.inr (.inl rfl)) (q := false) (by decide) sign65Fn _ ⟨_, signMessage65_sat⟩

/-- `tr` of `mvcSat` is `H` of its key by `mvcMem_tr`; the rest by evaluation. -/
theorem verifyMessageCached65_sat :
    (verifyMessageCachedContract mlDsa65 RISCV64.abi 1184).pre (mvcSat mlDsa65) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (verify65Api.name ++ "_core") Impl.MlDsa.RISCV64.Verify.verify65 mlDsa65)
      (verifyMessageCachedContract mlDsa65 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inl rfl)) (q := false) (by decide) verify65Fn _ ⟨_, verifyMessageCached65_sat⟩

theorem sign87Fn : Callee Impl.MlDsa.RISCV64.Sign.sign87 (fun stk => signContract mlDsa87 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.sign87_verified⟩, by decide +kernel⟩

theorem verify87Fn :
    Callee Impl.MlDsa.RISCV64.Verify.verify87 (fun stk => verifyContract mlDsa87 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verify87_verified⟩, by decide +kernel⟩

theorem signMessage87_sat : (signMessageContract mlDsa87 RISCV64.abi 1184).pre (msSat mlDsa87) := by
  sig_sat_check [signMessageContract, signMessageSig, RISCV64.abi, RISCV64.argRegs, msSat]

theorem signMessage87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (sign87Api.name ++ "_core") Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87)
      (signMessageContract mlDsa87 RISCV64.abi 1184) :=
  signMessage_verified (.inr (.inr rfl)) (q := false) (by decide) sign87Fn _ ⟨_, signMessage87_sat⟩

/-- `tr` of `mvcSat` is `H` of its key by `mvcMem_tr`; the rest by evaluation. -/
theorem verifyMessageCached87_sat :
    (verifyMessageCachedContract mlDsa87 RISCV64.abi 1184).pre (mvcSat mlDsa87) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (verify87Api.name ++ "_core") Impl.MlDsa.RISCV64.Verify.verify87 mlDsa87)
      (verifyMessageCachedContract mlDsa87 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inr rfl)) (q := false) (by decide) verify87Fn _ ⟨_, verifyMessageCached87_sat⟩

/-! ## With prepared keys -/

/-- A state that satisfies `preparedSignMessageContract`'s precondition, with the prepared key in `m`. -/
def mspSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .a0 => 0x4000 | .a1 => 0x10000 | .a3 => 0x10100 | .a5 => 0x10200 | .a6 => 0x11000 | .a7 => 0x20000
    | _ => 0
  sp := 0x100000
  mem := m
  rd := [⟨0x4000, preparedSecretKeyBytes p⟩, ⟨0x10000, 0⟩, ⟨0x10100, 0⟩, ⟨0x10200, 32⟩]
  wr := [⟨0x11000, p.sigLen⟩, ⟨0x20000, messageScratchWords p * 8⟩]

/-- `m`, with `H` of the encoded key at `0x4000` written to `tr`, at `0x12000`. -/
def trMem (p : Params) (m : Mem) : Mem := fun a =>
  if 0x12000 ≤ a.toNat ∧ a.toNat < 0x12040 then (pkTr (bytesAt m 0x4000 p.pkLen)).getD (a.toNat - 0x12000) 0
  else m a

/-- A state that satisfies `preparedVerifyMessageContract`'s precondition, with the prepared key in `m`. -/
def mvpSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .a0 => 0x4000 | .a1 => 0x10000 | .a3 => 0x10100 | .a5 => 0x11000 | .a6 => 0x20000 | .a7 => 0x12000
    | _ => 0
  sp := 0x100000
  mem := trMem p m
  rd := [⟨0x4000, preparedPublicKeyBytes p⟩, ⟨0x10000, 0⟩, ⟨0x10100, 0⟩, ⟨0x11000, p.sigLen⟩, ⟨0x12000, 64⟩]
  wr := [⟨0x20000, messageScratchWords p * 8⟩]

theorem trMem_key {p : Params} {m : Mem} {L : Nat} (hp : L ≤ 0xE000) :
    bytesAt (trMem p m) 0x4000 L = bytesAt m 0x4000 L := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x4000 : Addr) + BitVec.ofNat 64 i).toNat = 0x4000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hp, hi]
  simp only [trMem, he]
  split
  · rename_i h; omega
  · rfl

theorem trMem_tr {p : Params} {m : Mem} (hp : p.pkLen ≤ 0xE000) :
    bytesAt (trMem p m) 0x12000 64 = pkTr (bytesAt (trMem p m) 0x4000 p.pkLen) := by
  rw [trMem_key hp]
  have hl : (pkTr (bytesAt m 0x4000 p.pkLen)).length = 64 := Proof.MlDsa.Verify.H_length _ _
  apply Proof.MlKem.bytesAt_eq hl
  intro i hi
  have he : ((0x12000 : Addr) + BitVec.ofNat 64 i).toNat = 0x12000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [trMem, he, show 0x12000 ≤ 0x12000 + i ∧ 0x12000 + i < 0x12040 by omega_using [hi], and_self, ite_true,
    Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl, hi]), Option.getD_some]

theorem mspSat_pre {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hk : PreparedSecretKey p m 0x4000) : (signMessageEK p true 1184).pre (mspSat p m) := by
  simp only [signMessageEK, ↓reduceIte]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [preparedSignMessageContract, preparedSignMessageSig, RISCV64.abi, RISCV64.argRegs, mspSat]
    sig_and_intros
    all_goals first
      | exact hk
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

theorem mvpSat_pre {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hk : PreparedPublicKey p m 0x4000) : (verifyMessageEK p true 1184).pre (mvpSat p m) := by
  have hk' : PreparedPublicKey p (trMem p m) 0x4000 := by
    refine PreparedKey.preparedPublic_of_bytes (trMem_key ?_) hk
    rcases hp3 with rfl | rfl | rfl <;> decide
  have ht : p.pkLen ≤ 0xE000 := by rcases hp3 with rfl | rfl | rfl <;> decide
  simp only [verifyMessageEK, ↓reduceIte]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [preparedVerifyMessageContract, preparedVerifyMessageSig, RISCV64.abi, RISCV64.argRegs, mvpSat]
    sig_and_intros
    all_goals first
      | exact hk'
      | exact trMem_tr ht
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

theorem signPrepared44Fn :
    Callee (Impl.MlDsa.RISCV64.Sign.sign44E true) (fun stk => PreparedKey.signEK mlDsa44 true stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.signPrepared44_verified⟩, by decide +kernel⟩

theorem verifyPrepared44Fn :
    Callee (Impl.MlDsa.RISCV64.Verify.verify44E true) (fun stk => PreparedKey.verifyEK mlDsa44 true stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verifyPrepared44_verified⟩, by decide +kernel⟩

theorem signMessagePrepared44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa44" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign44E true) mlDsa44)
      (preparedSignMessageContract mlDsa44 RISCV64.abi 1184) :=
  signMessage_verified (.inl rfl) (q := true) (by decide) signPrepared44Fn _
    (by obtain ⟨m, hm⟩ := PreparedKey.secret44_mem; exact ⟨mspSat _ m, mspSat_pre (.inl rfl) hm⟩)

theorem verifyMessagePrepared44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa44" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify44E true) mlDsa44)
      (preparedVerifyMessageContract mlDsa44 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inl rfl) (q := true) (by decide) verifyPrepared44Fn _
    (by obtain ⟨m, hm⟩ := PreparedKey.public44_mem; exact ⟨mvpSat _ m, mvpSat_pre (.inl rfl) hm⟩)

theorem signPrepared65Fn :
    Callee (Impl.MlDsa.RISCV64.Sign.sign65E true) (fun stk => PreparedKey.signEK mlDsa65 true stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.signPrepared65_verified⟩, by decide +kernel⟩

theorem verifyPrepared65Fn :
    Callee (Impl.MlDsa.RISCV64.Verify.verify65E true) (fun stk => PreparedKey.verifyEK mlDsa65 true stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verifyPrepared65_verified⟩, by decide +kernel⟩

theorem signMessagePrepared65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa65" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign65E true) mlDsa65)
      (preparedSignMessageContract mlDsa65 RISCV64.abi 1184) :=
  signMessage_verified (.inr (.inl rfl)) (q := true) (by decide) signPrepared65Fn _
    (by obtain ⟨m, hm⟩ := PreparedKey.secret65_mem; exact ⟨mspSat _ m, mspSat_pre (.inr (.inl rfl)) hm⟩)

theorem verifyMessagePrepared65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa65" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify65E true) mlDsa65)
      (preparedVerifyMessageContract mlDsa65 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inl rfl)) (q := true) (by decide) verifyPrepared65Fn _
    (by obtain ⟨m, hm⟩ := PreparedKey.public65_mem; exact ⟨mvpSat _ m, mvpSat_pre (.inr (.inl rfl)) hm⟩)

theorem signPrepared87Fn :
    Callee (Impl.MlDsa.RISCV64.Sign.sign87E true) (fun stk => PreparedKey.signEK mlDsa87 true stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.signPrepared87_verified⟩, by decide +kernel⟩

theorem verifyPrepared87Fn :
    Callee (Impl.MlDsa.RISCV64.Verify.verify87E true) (fun stk => PreparedKey.verifyEK mlDsa87 true stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verifyPrepared87_verified⟩, by decide +kernel⟩

theorem signMessagePrepared87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa87" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign87E true) mlDsa87)
      (preparedSignMessageContract mlDsa87 RISCV64.abi 1184) :=
  signMessage_verified (.inr (.inr rfl)) (q := true) (by decide) signPrepared87Fn _
    (by obtain ⟨m, hm⟩ := PreparedKey.secret87_mem; exact ⟨mspSat _ m, mspSat_pre (.inr (.inr rfl)) hm⟩)

theorem verifyMessagePrepared87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa87" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify87E true) mlDsa87)
      (preparedVerifyMessageContract mlDsa87 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inr rfl)) (q := true) (by decide) verifyPrepared87Fn _
    (by obtain ⟨m, hm⟩ := PreparedKey.public87_mem; exact ⟨mvpSat _ m, mvpSat_pre (.inr (.inr rfl)) hm⟩)

end VG.Proof.MlDsa.RISCV64.Message

end

/-!
# ML-DSA on RISC-V, without secret residue

Key generation, `pk_tr`, the preparation of keys, signing and verification
(of a message representative or of a message, with a key or a prepared key),
each as emitted (`Impl.MlDsa.RISCV64.Fn`): followed by
`Impl.Scrub.RISCV64.scrubTail`, which clears the caller-saved registers and
the stack their frames used (1072 to 1184 bytes). Each theorem below states
that one meets its contract in constant time and returns without secret
residue (`VerifiedScrubbed`, by `RISCV64.Scrub.verifiedScrubbedAll`), which is
what its registration binds. The postconditions of all but verification read the memory on return
only within their outputs, and those of verification not at all
(`RISCV64.Scrub.PostOut`); the proofs are PPC64LE's (`Proof/MlDsa/PPC64LE/Scrub.lean`), for this target's
scrub.

Signing and verifying a message call the signing or verification of a
message representative as the internal `vg_mldsa*_sign_core`, … (an `_core`
suffix to each name), whose code is that of the exported functions without
the clearing (`Message/Inst.lean`), so that the stack is cleared once.
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub VG.Spec.MlDsa

theorem agreeBuf {m₁ m₂ : Mem} {q : Addr} {N : Nat} (hN : N < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i) := fun i hi =>
  (h _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hN, hi]))).symm

theorem bytesAt_congr {m₁ m₂ : Mem} {q : Addr} {n N : Nat} (hn : n ≤ N)
    (h : ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i)) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n :=
  List.map_congr_left fun i hi => h i (by have := List.mem_range.mp hi; omega_using [hn, this])

/-- A polynomial stored in the `1024` bytes at `q + d` of a buffer of `N`
bytes at `q`, in memories that agree on the buffer. -/
theorem polyStored_congr {m₁ m₂ : Mem} {q : Addr} {d N : Nat} {f : Poly} (hd : d + 4 * n ≤ N)
    (h : ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i))
    (hf : PolyStored m₁ (q + BitVec.ofNat 64 d) f) : PolyStored m₂ (q + BitVec.ofNat 64 d) f := by
  intro i hi
  rw [← hf i hi]
  congr 1
  apply Mem.readW_congr
  intro t ht
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact h _ (by simp only [n] at hi hd; omega_using [hd, hi, ht])

theorem pub_bytes : ∀ p, (p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) → preparedPublicKeyBytes p < 2 ^ 64 := by
  rintro p (rfl | rfl | rfl) <;> decide
theorem sec_bytes : ∀ p, (p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) → preparedSecretKeyBytes p < 2 ^ 64 := by
  rintro p (rfl | rfl | rfl) <;> decide

theorem pubOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (preparePublicKeyContract p RISCV64.abi stack) ((preparePublicKeySig p).retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have hw := agreeBuf (pub_bytes p hp) hb.2.1
      obtain ⟨h₁, h₂⟩ := h
      change Spec.Sha3.bytesAt m₁ prep p.pkLen = Spec.Sha3.bytesAt m pk p.pkLen at h₁
      change PreparedPublicKey p m₁ prep at h₂
      change Spec.Sha3.bytesAt m₂ prep p.pkLen = Spec.Sha3.bytesAt m pk p.pkLen ∧ PreparedPublicKey p m₂ prep
      have e := bytesAt_congr (n := p.pkLen) (by simp [preparedPublicKeyBytes]) hw
      refine ⟨e.trans h₁, fun i hi => ?_⟩
      rw [e]
      exact polyStored_congr (N := preparedPublicKeyBytes p)
        (by simp only [preparedPublicKeyBytes]; have := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ p.k by omega_using [hi])
            rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]) hw (h₂ i hi)

theorem secOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (prepareSecretKeyContract p RISCV64.abi stack) ((prepareSecretKeySig p).retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have hw := agreeBuf (sec_bytes p hp) hb.2.1
      obtain ⟨h₁, h₂⟩ := h
      change Spec.Sha3.bytesAt m₁ prep p.skLen = Spec.Sha3.bytesAt m sk p.skLen at h₁
      change PreparedSecretKey p m₁ prep at h₂
      change Spec.Sha3.bytesAt m₂ prep p.skLen = Spec.Sha3.bytesAt m sk p.skLen ∧ PreparedSecretKey p m₂ prep
      have e := bytesAt_congr (n := p.skLen) (by simp [preparedSecretKeyBytes]) hw
      refine ⟨e.trans h₁, fun i hi => ?_⟩
      rw [e]
      exact polyStored_congr (N := preparedSecretKeyBytes p)
        (by simp only [preparedSecretKeyBytes]
            have := Nat.mul_le_mul_left (4 * n) (show i + 1 ≤ p.ℓ + 2 * p.k by omega_using [hi])
            rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]) hw (h₂ i hi)

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

section
variable (p : Params) (stack : Nat)

theorem keyGenOut : PostOut (keyGenContract p RISCV64.abi stack) ((keyGenSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p RISCV64.abi stack) ((pkTrSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

end

section
variable (p : Params) (stack : Nat)

theorem signOut : PostOut (signContract p RISCV64.abi stack) ((signSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem preparedSignOut : PostOut (Spec.MlDsa.preparedSignContract p RISCV64.abi stack) ((Spec.MlDsa.preparedSignSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [Spec.MlDsa.preparedSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem signMessageOut : PostOut (signMessageContract p RISCV64.abi stack) ((signMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int RISCV64.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int RISCV64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem preparedSignMessageOut :
    PostOut (preparedSignMessageContract p RISCV64.abi stack) ((preparedSignMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [preparedSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int RISCV64.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int RISCV64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem verifyOut : PostOut (verifyContract p RISCV64.abi stack) ((verifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut : PostOut (Spec.MlDsa.preparedVerifyContract p RISCV64.abi stack) ((Spec.MlDsa.preparedVerifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p RISCV64.abi stack) ((verifyMessageCachedSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (preparedVerifyMessageContract p RISCV64.abi stack) ((preparedVerifyMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

/-! ## The functions as emitted -/

theorem keyGen44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.keyGen44
      (Spec.MlDsa.keyGenContract mlDsa44 abi 1168) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.keyGen44Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.KeyGen.keyGen44
      verified := Proof.MlDsa.RISCV64.KeyGen.keyGen44_verified }
    (by exact keyGenOut mlDsa44 _) (by lit_decide)

theorem keyGen65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.keyGen65
      (Spec.MlDsa.keyGenContract mlDsa65 abi 1168) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.keyGen65Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.KeyGen.keyGen65
      verified := Proof.MlDsa.RISCV64.KeyGen.keyGen65_verified }
    (by exact keyGenOut mlDsa65 _) (by lit_decide)

theorem keyGen87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.keyGen87
      (Spec.MlDsa.keyGenContract mlDsa87 abi 1168) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.keyGen87Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.KeyGen.keyGen87
      verified := Proof.MlDsa.RISCV64.KeyGen.keyGen87_verified }
    (by exact keyGenOut mlDsa87 _) (by lit_decide)

theorem pkTr44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.pkTr44
      (Spec.MlDsa.pkTrContract mlDsa44 abi 1168) 0 :=
  verifiedScrubbedAll (api := Spec.MlDsa.pkTr44Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa44
      verified := Proof.MlDsa.RISCV64.PkTr.pkTr44_verified }
    (by exact pkTrOut mlDsa44 _) (by lit_decide)

theorem pkTr65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.pkTr65
      (Spec.MlDsa.pkTrContract mlDsa65 abi 1168) 0 :=
  verifiedScrubbedAll (api := Spec.MlDsa.pkTr65Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa65
      verified := Proof.MlDsa.RISCV64.PkTr.pkTr65_verified }
    (by exact pkTrOut mlDsa65 _) (by lit_decide)

theorem pkTr87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.pkTr87
      (Spec.MlDsa.pkTrContract mlDsa87 abi 1168) 0 :=
  verifiedScrubbedAll (api := Spec.MlDsa.pkTr87Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa87
      verified := Proof.MlDsa.RISCV64.PkTr.pkTr87_verified }
    (by exact pkTrOut mlDsa87 _) (by lit_decide)

theorem preparePublic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic44
      (Spec.MlDsa.preparePublicKeyContract mlDsa44 abi 1072) 0 :=
  verifiedScrubbedAll (api := (preparePublicKeyApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1072)
    { code := Impl.MlDsa.RISCV64.PreparedKey.preparePublic mlDsa44
      verified := Proof.MlDsa.RISCV64.PreparedKey.preparePublic44_verified }
    (by exact pubOut _ (.inl rfl)) (by lit_decide)

theorem prepareSecret44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret44
      (Spec.MlDsa.prepareSecretKeyContract mlDsa44 abi 1072) 0 :=
  verifiedScrubbedAll (api := (prepareSecretKeyApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1072)
    { code := Impl.MlDsa.RISCV64.PreparedKey.prepareSecret mlDsa44
      verified := Proof.MlDsa.RISCV64.PreparedKey.prepareSecret44_verified }
    (by exact secOut _ (.inl rfl)) (by lit_decide)

theorem preparePublic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic65
      (Spec.MlDsa.preparePublicKeyContract mlDsa65 abi 1072) 0 :=
  verifiedScrubbedAll (api := (preparePublicKeyApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1072)
    { code := Impl.MlDsa.RISCV64.PreparedKey.preparePublic mlDsa65
      verified := Proof.MlDsa.RISCV64.PreparedKey.preparePublic65_verified }
    (by exact pubOut _ (.inr (.inl rfl))) (by lit_decide)

theorem prepareSecret65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret65
      (Spec.MlDsa.prepareSecretKeyContract mlDsa65 abi 1072) 0 :=
  verifiedScrubbedAll (api := (prepareSecretKeyApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1072)
    { code := Impl.MlDsa.RISCV64.PreparedKey.prepareSecret mlDsa65
      verified := Proof.MlDsa.RISCV64.PreparedKey.prepareSecret65_verified }
    (by exact secOut _ (.inr (.inl rfl))) (by lit_decide)

theorem preparePublic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic87
      (Spec.MlDsa.preparePublicKeyContract mlDsa87 abi 1072) 0 :=
  verifiedScrubbedAll (api := (preparePublicKeyApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1072)
    { code := Impl.MlDsa.RISCV64.PreparedKey.preparePublic mlDsa87
      verified := Proof.MlDsa.RISCV64.PreparedKey.preparePublic87_verified }
    (by exact pubOut _ (.inr (.inr rfl))) (by lit_decide)

theorem prepareSecret87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret87
      (Spec.MlDsa.prepareSecretKeyContract mlDsa87 abi 1072) 0 :=
  verifiedScrubbedAll (api := (prepareSecretKeyApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1072)
    { code := Impl.MlDsa.RISCV64.PreparedKey.prepareSecret mlDsa87
      verified := Proof.MlDsa.RISCV64.PreparedKey.prepareSecret87_verified }
    (by exact secOut _ (.inr (.inr rfl))) (by lit_decide)

theorem sign44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign44
      (Spec.MlDsa.signContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.sign44Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Sign.sign44
      verified := Proof.MlDsa.RISCV64.PreparedKey.sign44_verified }
    (by exact signOut mlDsa44 _) (by lit_decide)

theorem signPrepared44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared44
      (Spec.MlDsa.preparedSignContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedSignApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Sign.sign44E true
      verified := Proof.MlDsa.RISCV64.PreparedKey.signPrepared44_verified }
    (by exact preparedSignOut mlDsa44 _) (by lit_decide)

theorem verify44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verify44
      (Spec.MlDsa.verifyContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.verify44Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify44
      verified := Proof.MlDsa.RISCV64.PreparedKey.verify44_verified }
    (by exact verifyOut mlDsa44 _) (by lit_decide)

theorem verifyPrepared44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyPrepared44
      (Spec.MlDsa.preparedVerifyContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedVerifyApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify44E true
      verified := Proof.MlDsa.RISCV64.PreparedKey.verifyPrepared44_verified }
    (by exact preparedVerifyOut mlDsa44 _) (by lit_decide)

theorem signMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage44
      (Spec.MlDsa.signMessageContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessage44Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44
      verified := Proof.MlDsa.RISCV64.Message.signMessage44_verified }
    (by exact signMessageOut mlDsa44 _) (by lit_decide)

theorem preparedSignMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage44
      (Spec.MlDsa.preparedSignMessageContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedSignMessageApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa44" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign44E true) mlDsa44
      verified := Proof.MlDsa.RISCV64.Message.signMessagePrepared44_verified }
    (by exact preparedSignMessageOut mlDsa44 _) (by lit_decide)

theorem verifyMessageCached44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyMessageCached44
      (Spec.MlDsa.verifyMessageCachedContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := (verifyMessageCachedApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify44 mlDsa44
      verified := Proof.MlDsa.RISCV64.Message.verifyMessageCached44_verified }
    (by exact verifyMessageCachedOut mlDsa44 _) (by lit_decide)

theorem preparedVerifyMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedVerifyMessage44
      (Spec.MlDsa.preparedVerifyMessageContract mlDsa44 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedVerifyMessageApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa44" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify44E true) mlDsa44
      verified := Proof.MlDsa.RISCV64.Message.verifyMessagePrepared44_verified }
    (by exact preparedVerifyMessageOut mlDsa44 _) (by lit_decide)

theorem sign65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign65
      (Spec.MlDsa.signContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.sign65Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Sign.sign65
      verified := Proof.MlDsa.RISCV64.PreparedKey.sign65_verified }
    (by exact signOut mlDsa65 _) (by lit_decide)

theorem signPrepared65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared65
      (Spec.MlDsa.preparedSignContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedSignApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Sign.sign65E true
      verified := Proof.MlDsa.RISCV64.PreparedKey.signPrepared65_verified }
    (by exact preparedSignOut mlDsa65 _) (by lit_decide)

theorem verify65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verify65
      (Spec.MlDsa.verifyContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.verify65Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify65
      verified := Proof.MlDsa.RISCV64.PreparedKey.verify65_verified }
    (by exact verifyOut mlDsa65 _) (by lit_decide)

theorem verifyPrepared65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyPrepared65
      (Spec.MlDsa.preparedVerifyContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedVerifyApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify65E true
      verified := Proof.MlDsa.RISCV64.PreparedKey.verifyPrepared65_verified }
    (by exact preparedVerifyOut mlDsa65 _) (by lit_decide)

theorem signMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage65
      (Spec.MlDsa.signMessageContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessage65Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65
      verified := Proof.MlDsa.RISCV64.Message.signMessage65_verified }
    (by exact signMessageOut mlDsa65 _) (by lit_decide)

theorem preparedSignMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage65
      (Spec.MlDsa.preparedSignMessageContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedSignMessageApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa65" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign65E true) mlDsa65
      verified := Proof.MlDsa.RISCV64.Message.signMessagePrepared65_verified }
    (by exact preparedSignMessageOut mlDsa65 _) (by lit_decide)

theorem verifyMessageCached65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyMessageCached65
      (Spec.MlDsa.verifyMessageCachedContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := (verifyMessageCachedApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify65 mlDsa65
      verified := Proof.MlDsa.RISCV64.Message.verifyMessageCached65_verified }
    (by exact verifyMessageCachedOut mlDsa65 _) (by lit_decide)

theorem preparedVerifyMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedVerifyMessage65
      (Spec.MlDsa.preparedVerifyMessageContract mlDsa65 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedVerifyMessageApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa65" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify65E true) mlDsa65
      verified := Proof.MlDsa.RISCV64.Message.verifyMessagePrepared65_verified }
    (by exact preparedVerifyMessageOut mlDsa65 _) (by lit_decide)

theorem sign87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign87
      (Spec.MlDsa.signContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.sign87Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Sign.sign87
      verified := Proof.MlDsa.RISCV64.PreparedKey.sign87_verified }
    (by exact signOut mlDsa87 _) (by lit_decide)

theorem signPrepared87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared87
      (Spec.MlDsa.preparedSignContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedSignApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Sign.sign87E true
      verified := Proof.MlDsa.RISCV64.PreparedKey.signPrepared87_verified }
    (by exact preparedSignOut mlDsa87 _) (by lit_decide)

theorem verify87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verify87
      (Spec.MlDsa.verifyContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.verify87Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify87
      verified := Proof.MlDsa.RISCV64.PreparedKey.verify87_verified }
    (by exact verifyOut mlDsa87 _) (by lit_decide)

theorem verifyPrepared87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyPrepared87
      (Spec.MlDsa.preparedVerifyContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedVerifyApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify87E true
      verified := Proof.MlDsa.RISCV64.PreparedKey.verifyPrepared87_verified }
    (by exact preparedVerifyOut mlDsa87 _) (by lit_decide)

theorem signMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage87
      (Spec.MlDsa.signMessageContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := Spec.MlDsa.signMessage87Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87
      verified := Proof.MlDsa.RISCV64.Message.signMessage87_verified }
    (by exact signMessageOut mlDsa87 _) (by lit_decide)

theorem preparedSignMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage87
      (Spec.MlDsa.preparedSignMessageContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedSignMessageApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.signMessage (Proof.MlDsa.preparedSignName "mldsa87" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign87E true) mlDsa87
      verified := Proof.MlDsa.RISCV64.Message.signMessagePrepared87_verified }
    (by exact preparedSignMessageOut mlDsa87 _) (by lit_decide)

theorem verifyMessageCached87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyMessageCached87
      (Spec.MlDsa.verifyMessageCachedContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := (verifyMessageCachedApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify87 mlDsa87
      verified := Proof.MlDsa.RISCV64.Message.verifyMessageCached87_verified }
    (by exact verifyMessageCachedOut mlDsa87 _) (by lit_decide)

theorem preparedVerifyMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedVerifyMessage87
      (Spec.MlDsa.preparedVerifyMessageContract mlDsa87 abi 1184) 32 :=
  verifiedScrubbedAll (api := (preparedVerifyMessageApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Proof.MlDsa.preparedVerifyName "mldsa87" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify87E true) mlDsa87
      verified := Proof.MlDsa.RISCV64.Message.verifyMessagePrepared87_verified }
    (by exact preparedVerifyMessageOut mlDsa87 _) (by lit_decide)

end VG.Proof.MlDsa.RISCV64.Scrub
