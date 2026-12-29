module

public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.Arm.Verify.Inst
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.MlDsa.Arm.Message.VerifyCorrect
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Verified
public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Lay
public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Verified
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Proof.Framework.Arm.Scrub
import VerifiedGarbage.Proof.MlDsa.Arm.Message.SignCT
import VerifiedGarbage.Proof.MlDsa.Arm.Message.SignCorrect
import VerifiedGarbage.Proof.MlDsa.Arm.Message.VerifyCT
import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Entry
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlKem.Mem

/-!
# ML-DSA on ARMv7, `sign_message` and `verify_message_cached`: verified

Untrusted: everything here is checked by Lean. `signMessage n c p` and
`verifyMessageCached n c p`, for any functions on `μ` `c` they can call
(`SignFn`, `VerifyFn`), are verified against `signMessageContract p Arm.abi
52` and `verifyMessageCachedContract p Arm.abi 52`; `vg_mldsa*_sign` and
`vg_mldsa*_verify` are such functions (`sign44Fn`, …). The preconditions
are satisfiable with 56 bytes of stack (48 for `sign_prepared`), the frame
sizes of the model the functions are registered with
(`Proof/MlDsa/Arm/Scrub.lean`), so with less (`Arm.Scrub.sat_stack_le`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Message

open VG VG.Arm VG.Impl.MlDsa.Arm.Message
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Spec.Sha3 (bytesAt)

/-- A state satisfying the precondition of signing: `ctx_len = 0`, `rnd`,
`sig` and `scratch` on the stack. -/
def signSat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x3000 | .r3 => 0x3100
    | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x80005 then 0x32 else if a = 0x80009 then 0x40 else if a = 0x8000E then 1 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, 32⟩, ⟨0x80000, 16⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, mScrLen p .encoded⟩]

theorem signMessage_sat {p : Params} (hp : p ∈ params) : ∃ s, (signMessageContract p Arm.abi 56).pre s := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [signSat] using signSat mlDsa44
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [signSat] using signSat mlDsa65
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [signSat] using signSat mlDsa87

theorem signMessage_verified {p : Params} {n : String} {c : Prog isa} (hS : SignFn p .encoded c) (hp : p ∈ params) :
    Verified Arm.target (signMessage n c p) (signMessageContract p Arm.abi 52) :=
  ⟨fun _ h => let ⟨t, s', he, ha, hq⟩ := signMessage_wp hS hp (sPre_of h); ⟨t, s', he, ha, hq⟩,
    fun _ _ _ _ _ _ h₁ h₂ hp' e₁ e₂ => signMessage_ct hS hp _ _ _ _ _ _ (sPre_of h₁) (sPre_of h₂) (sPub_of hp') e₁ e₂,
    Arm.Scrub.sat_stack_le (by decide) (signMessage_sat hp)⟩

/-- The memory of a state satisfying the precondition of verification with a
cached `tr`: `ctx_len = 0`, `sig`, `scratch` and `tr` on the stack, and `tr`
the digest of the key. -/
def cachedSatMem (p : Params) : Mem := fun a =>
  if 0x8000 ≤ a.toNat ∧ a.toNat < 0x8040 then
    (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).getD (a.toNat - 0x8000) 0
  else if a = 0x80005 then 0x32 else if a = 0x8000A then 1 else if a = 0x8000D then 0x80 else 0

theorem cachedSatMem_key {p : Params} (hp : p.pkLen < 0x7000) :
    bytesAt (cachedSatMem p) 0x1000 p.pkLen = bytesAt (fun _ => 0) 0x1000 p.pkLen := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x1000 : Addr) + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hp, hi]
  have ne : ∀ b : Addr, 0x8000 ≤ b.toNat → (0x1000 : Addr) + BitVec.ofNat 64 i ≠ b := fun b hb e => by
    have := congrArg BitVec.toNat e; rw [he] at this; omega_using [hp, hi, hb, this]
  simp only [cachedSatMem, he]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_using [hp, hi])), ite_eq_right_of_eq_false _ _ (eq_false (ne _ (by decide))),
    ite_eq_right_of_eq_false _ _ (eq_false (ne _ (by decide))), ite_eq_right_of_eq_false _ _ (eq_false (ne _ (by decide)))]

theorem cachedSatMem_digest {p : Params} (hp : p.pkLen < 0x7000) :
    bytesAt (cachedSatMem p) 0x8000 64 = pkTr (bytesAt (cachedSatMem p) 0x1000 p.pkLen) := by
  rw [cachedSatMem_key hp]
  have hl : (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).length = 64 := Proof.MlDsa.Verify.H_length _ _
  apply Proof.MlKem.bytesAt_eq hl
  intro i hi
  have he : ((0x8000 : Addr) + BitVec.ofNat 64 i).toNat = 0x8000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [cachedSatMem, he, show 0x8000 ≤ 0x8000 + i ∧ 0x8000 + i < 0x8040 by omega_using [hi], true_and, ite_true,
    Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl, hi]), Option.getD_some]

/-- A state satisfying the precondition of verification with a cached `tr`. -/
def cachedSat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x3000 | .r3 => 0x3100
    | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem := cachedSatMem p
  rd := [⟨0x1000, p.pkLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, p.sigLen⟩, ⟨0x8000, 64⟩, ⟨0x80000, 16⟩]
  wr := [⟨0x10000, vScrLen p .encoded⟩]

theorem cachedSat_tr {p : Params} (hp : p.pkLen < 0x7000)
    (h3 : BitVec.setWidth 64 (stackArg (cachedSat p) 3) = 0x8000) :
    bytesAt (cachedSat p).mem (BitVec.setWidth 64 (stackArg (cachedSat p) 3)) 64 =
      pkTr (bytesAt (cachedSat p).mem (BitVec.setWidth 64 ((cachedSat p).gpr .r0)) p.pkLen) := by
  rw [h3, show BitVec.setWidth 64 ((cachedSat p).gpr .r0) = 0x1000 from rfl]
  exact cachedSatMem_digest hp

theorem verifyMessageCached_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (verifyMessageCachedContract p Arm.abi 56).pre s ∧ Rec.Room 1024 s := by
  refine ⟨cachedSat p, ?_, ?room⟩
  case room =>
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] <;> sig_and_intros
  all_goals first
    | exact cachedSat_tr (by decide) (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached_verified {p : Params} {n : String} {c : Prog isa} (hV : VerifyFn p .encoded c)
    (hp : p ∈ params) :
    Verified Arm.target (verifyMessageCached n c p) (verifyMessageCachedContract p Arm.abi 52) :=
  ⟨fun _ h => let ⟨t, s', he, ha, hq⟩ := verifyMessageCached_wp hV hp (cPre_of h); ⟨t, s', he, ha, hq⟩,
    fun _ _ _ _ _ _ h₁ h₂ hp' e₁ e₂ =>
      verifyMessageCached_ct hV hp _ _ _ _ _ _ (cPre_of h₁) (cPre_of h₂) (cPub_of hp') e₁ e₂,
    Arm.Scrub.sat_stack_le (by decide) ((verifyMessageCached_sat hp).imp fun _ h => h.1)⟩

/-! ## The functions on `μ` -/

theorem sign44Fn : SignFn mlDsa44 .encoded (Impl.MlDsa.Arm.Sign.sign Sign.prims mlDsa44) :=
  ⟨(Sign.signE_verified (.inl rfl)).1, (Sign.signE_verified (.inl rfl)).2.1, by decide +kernel⟩
theorem sign65Fn : SignFn mlDsa65 .encoded (Impl.MlDsa.Arm.Sign.sign Sign.prims mlDsa65) :=
  ⟨(Sign.signE_verified (.inr (.inl rfl))).1, (Sign.signE_verified (.inr (.inl rfl))).2.1, by decide +kernel⟩
theorem sign87Fn : SignFn mlDsa87 .encoded (Impl.MlDsa.Arm.Sign.sign Sign.prims mlDsa87) :=
  ⟨(Sign.signE_verified (.inr (.inr rfl))).1, (Sign.signE_verified (.inr (.inr rfl))).2.1, by decide +kernel⟩

theorem verify44Fn : VerifyFn mlDsa44 .encoded Impl.MlDsa.Arm.Verify.verify44 :=
  ⟨(Verify.verifyE_verified (.inl rfl)).1, (Verify.verifyE_verified (.inl rfl)).2.1, by decide +kernel⟩
theorem verify65Fn : VerifyFn mlDsa65 .encoded Impl.MlDsa.Arm.Verify.verify65 :=
  ⟨(Verify.verifyE_verified (.inr (.inl rfl))).1, (Verify.verifyE_verified (.inr (.inl rfl))).2.1, by decide +kernel⟩
theorem verify87Fn : VerifyFn mlDsa87 .encoded Impl.MlDsa.Arm.Verify.verify87 :=
  ⟨(Verify.verifyE_verified (.inr (.inr rfl))).1, (Verify.verifyE_verified (.inr (.inr rfl))).2.1, by decide +kernel⟩

/-! ## Matrix keys -/

theorem sizes_lt {p : Params} (hp : p ∈ params) :
    matrixKeyBytes p p.skLen < 2 ^ 64 ∧ matrixKeyBytes p p.pkLen < 2 ^ 64 := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- Zeroed memory, but for a matrix key at `0x200000`. -/
noncomputable abbrev secretM (p : Params) : Mem := secretMem p (fun _ => 0) 0x200000
noncomputable abbrev publicM (p : Params) : Mem := publicMem p (fun _ => 0) 0x200000

theorem zero_secret {p : Params} (hp : p ∈ params) : SecretHolds p .matrix (secretM p) 0x200000 :=
  secretMem_holds (sizes_lt hp).1

theorem zero_public {p : Params} (hp : p ∈ params) : PublicHolds p .matrix (publicM p) 0x200000 :=
  publicMem_holds (sizes_lt hp).2

/-- The bytes of the arguments on the stack of `signSat`. -/
def satArgBytes (a : Addr) : BitVec 8 :=
  if a = 0x80005 then 0x32 else if a = 0x80009 then 0x40 else if a = 0x8000E then 1 else 0

/-- `signSat`, with a matrix private key at `0x200000` in the memory `m`. -/
def preparedSignSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .r0 => 0x200000 | .r1 => 0x3000 | .r3 => 0x3100
    | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := if 0x80000 ≤ a.toNat ∧ a.toNat < 0x80010 then satArgBytes a else m a
  rd := [⟨0x200000, matrixKeyBytes p p.skLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, 32⟩, ⟨0x80000, 16⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, mScrLen p .matrix⟩]

/-- The bytes at `0x200000` of a memory but for the arguments on the stack. -/
theorem key_bytes {m : Mem} {f : Addr → BitVec 8} {len : Nat} (hl : len < 0x100000) :
    bytesAt (fun a => if 0x80000 ≤ a.toNat ∧ a.toNat < 0x80010 then f a else m a) 0x200000 len =
      bytesAt m 0x200000 len := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x200000 : Addr) + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hl, hi]
  simp only [he]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_using []))]

/-- The arguments on the stack at `0x80000` depend only on the 16 bytes there. -/
theorem stackArg_eq_of {s s' : State} (hsp : s.sp = 0x80000) (hsp' : s'.sp = 0x80000) {i : Nat} (hi : i < 4)
    (h : ∀ a : Addr, 0x80000 ≤ a.toNat → a.toNat < 0x80010 → s.mem a = s'.mem a) : stackArg s i = stackArg s' i := by
  unfold stackArg stackArgAddr
  rw [hsp, hsp']
  apply Mem.readW_congr
  intro j hj
  have e : (State.addr ((0x80000 : BitVec 32) + BitVec.ofNat 32 (4 * i)) + BitVec.ofNat 64 j).toNat =
      0x80000 + 4 * i + j := by
    simp only [State.addr, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi, hj]
  exact h _ (by rw [e]; omega_using []) (by rw [e]; omega_using [hi, hj])

theorem preparedSignSat_arg {p : Params} {m : Mem} {i : Nat} (hi : i < 4) :
    stackArg (preparedSignSat p m) i = stackArg (preparedSignSat p (fun _ => 0)) i :=
  stackArg_eq_of rfl rfl hi fun a h₁ h₂ => by simp only [preparedSignSat, h₁, h₂, and_self, ite_true]

theorem preparedSignSat_pre {p : Params} (hp : p ∈ params) {m : Mem} (hk : SecretHolds p .matrix m 0x200000) :
    (matrixSignMessageContract p Arm.abi 56).pre (preparedSignSat p m) := by
  have hk' : SecretHolds p .matrix (preparedSignSat p m).mem 0x200000 :=
    SecretHolds.congr (key_bytes (by
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide)) hk
  have a0 := preparedSignSat_arg (p := p) (m := m) (i := 0) (by decide)
  have a1 := preparedSignSat_arg (p := p) (m := m) (i := 1) (by decide)
  have a2 := preparedSignSat_arg (p := p) (m := m) (i := 2) (by decide)
  have a3 := preparedSignSat_arg (p := p) (m := m) (i := 3) (by decide)
  have sa : stackArgAddr (preparedSignSat p m) 0 = stackArgAddr (preparedSignSat p (fun _ => 0)) 0 := rfl
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] <;> simp only [a0, a1, a2, a3, sa] <;> sig_and_intros
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem preparedSignMessage_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (matrixSignMessageContract p Arm.abi 56).pre s := by
  exact ⟨_, preparedSignSat_pre hp (zero_secret hp)⟩

theorem preparedSignMessage_verified {p : Params} {n : String} {c : Prog isa} (hS : SignFn p .matrix c)
    (hp : p ∈ params) :
    Verified Arm.target (signMessage n c p .matrix) (matrixSignMessageContract p Arm.abi 52) := by
  refine ⟨fun s h => ?_, fun _ _ _ _ _ _ h₁ h₂ hp' e₁ e₂ =>
    signMessage_ct hS hp _ _ _ _ _ _ (sPre_of_matrix h₁) (sPre_of_matrix h₂) (sPub_of_matrix hp') e₁ e₂,
    Arm.Scrub.sat_stack_le (by decide) (preparedSignMessage_sat hp)⟩
  obtain ⟨t, s', he, ha, hq⟩ := signMessage_wp hS hp (sPre_of_matrix h)
  refine ⟨t, s', he, ha, ?_⟩
  sig_post [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hq
  sig_post [matrixSignMessageContract, matrixSignMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val]
  exact hq

/-- The bytes of the arguments on the stack of `cachedSat`. -/
def cachedArgBytes (a : Addr) : BitVec 8 :=
  if a = 0x80005 then 0x32 else if a = 0x8000A then 1 else if a = 0x8000D then 0x80 else 0

/-- `cachedSatMem`, with a matrix public key at `0x200000` in the memory `m`. -/
def preparedCachedMem (p : Params) (m : Mem) : Mem := fun a =>
  if 0x8000 ≤ a.toNat ∧ a.toNat < 0x8040 then
    (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).getD (a.toNat - 0x8000) 0
  else if 0x80000 ≤ a.toNat ∧ a.toNat < 0x80010 then cachedArgBytes a else m a

/-- `cachedSat`, with a matrix public key at `0x200000` in the memory `m`. -/
def preparedCachedSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .r0 => 0x200000 | .r1 => 0x3000 | .r3 => 0x3100
    | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem := preparedCachedMem p m
  rd := [⟨0x200000, matrixKeyBytes p p.pkLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, p.sigLen⟩, ⟨0x8000, 64⟩,
    ⟨0x80000, 16⟩]
  wr := [⟨0x10000, vScrLen p .matrix⟩]

theorem preparedCachedMem_key {p : Params} {m : Mem} {len : Nat} (hl : len < 0x100000) :
    bytesAt (preparedCachedMem p m) 0x200000 len = bytesAt m 0x200000 len := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x200000 : Addr) + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hl, hi]
  simp only [preparedCachedMem, he]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_using [])), ite_eq_right_of_eq_false _ _ (eq_false (by omega_using []))]

theorem preparedCachedMem_digest {p : Params} (hp : p.pkLen < 0x7000) {m : Mem}
    (hm : bytesAt m 0x200000 p.pkLen = bytesAt (fun _ => 0) 0x1000 p.pkLen) :
    bytesAt (preparedCachedMem p m) 0x8000 64 = pkTr (bytesAt (preparedCachedMem p m) 0x200000 p.pkLen) := by
  rw [preparedCachedMem_key (by omega_using [hp]), hm]
  have hl : (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).length = 64 := Proof.MlDsa.Verify.H_length _ _
  apply Proof.MlKem.bytesAt_eq hl
  intro i hi
  have he : ((0x8000 : Addr) + BitVec.ofNat 64 i).toNat = 0x8000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [preparedCachedMem, he, show 0x8000 ≤ 0x8000 + i ∧ 0x8000 + i < 0x8040 by omega_using [hi], true_and, ite_true,
    Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl, hi]), Option.getD_some]

theorem preparedCachedSat_arg {p : Params} {m : Mem} {i : Nat} (hi : i < 4) :
    stackArg (preparedCachedSat p m) i = stackArg (preparedCachedSat p (fun _ => 0)) i :=
  stackArg_eq_of rfl rfl hi fun a h₁ h₂ => by
    simp only [preparedCachedSat, preparedCachedMem, h₁, h₂, and_self, ite_true]

theorem preparedCachedSat_pre {p : Params} (hp : p ∈ params) {m : Mem}
    (hm : bytesAt m 0x200000 p.pkLen = bytesAt (fun _ => 0) 0x1000 p.pkLen) (hk : PublicHolds p .matrix m 0x200000) :
    (matrixVerifyMessageContract p Arm.abi 56).pre (preparedCachedSat p m) := by
  have hl : matrixKeyBytes p p.pkLen < 0x100000 ∧ p.pkLen < 0x7000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hk' : PublicHolds p .matrix (preparedCachedSat p m).mem 0x200000 :=
    PublicHolds.congr (preparedCachedMem_key hl.1) hk
  have htr := preparedCachedMem_digest hl.2 hm
  have a0 := preparedCachedSat_arg (p := p) (m := m) (i := 0) (by decide)
  have a1 := preparedCachedSat_arg (p := p) (m := m) (i := 1) (by decide)
  have a2 := preparedCachedSat_arg (p := p) (m := m) (i := 2) (by decide)
  have a3 := preparedCachedSat_arg (p := p) (m := m) (i := 3) (by decide)
  have sa : stackArgAddr (preparedCachedSat p m) 0 = stackArgAddr (preparedCachedSat p (fun _ => 0)) 0 := rfl
  have e3 : BitVec.setWidth 64 (stackArg (preparedCachedSat p (fun _ => 0)) 3) = 0x8000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [matrixVerifyMessageContract, matrixVerifyMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] <;> simp only [a0, a1, a2, a3, sa] <;> sig_and_intros
  all_goals first
    | exact Region.disjoint_of_sep (by decide)
    | decide
    | exact hk'
    | exact (congrArg (fun a => bytesAt (preparedCachedMem _ m) a 64) e3).trans htr
    | rfl

theorem preparedVerifyMessage_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (matrixVerifyMessageContract p Arm.abi 56).pre s ∧ Rec.Room 1024 s := by
  refine ⟨_, preparedCachedSat_pre hp ((publicMem_enc (sizes_lt hp).2).trans (Proof.MlKem.bytesAt_congr fun _ _ => rfl)) (zero_public hp), ?_⟩
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

theorem preparedVerifyMessage_verified {p : Params} {n : String} {c : Prog isa} (hV : VerifyFn p .matrix c)
    (hp : p ∈ params) :
    Verified Arm.target (verifyMessageCached n c p .matrix) (matrixVerifyMessageContract p Arm.abi 52) := by
  refine ⟨fun s h => ?_, fun _ _ _ _ _ _ h₁ h₂ hp' e₁ e₂ =>
    verifyMessageCached_ct hV hp _ _ _ _ _ _ (cPre_of_matrix h₁) (cPre_of_matrix h₂) (cPub_of_matrix hp') e₁ e₂,
    Arm.Scrub.sat_stack_le (by decide) ((preparedVerifyMessage_sat hp).imp fun _ h => h.1)⟩
  obtain ⟨t, s', he, ha, hq⟩ := verifyMessageCached_wp hV hp (cPre_of_matrix h)
  refine ⟨t, s', he, ha, ?_⟩
  sig_post [verifyMessageCachedContract, verifyMessageCachedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val] at hq
  sig_post [matrixVerifyMessageContract, matrixVerifyMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val]
  exact hq

/-! ## The functions on `μ` with matrix keys -/

theorem signPreparedFn {p : Params} (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    SignFn p .matrix (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) :=
  ⟨Sign.signPrepared_correct h3, Sign.signPrepared_ct h3, by rcases h3 with rfl | rfl | rfl <;> decide +kernel⟩

theorem verifyPreparedFn {p : Params} (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifyFn p .matrix (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p) :=
  ⟨Verify.entry_correct h3 .matrix, Verify.entry_ct h3 .matrix, by rcases h3 with rfl | rfl | rfl <;> decide +kernel⟩

/-! ## Public external-μ contracts -/

def externalSignSat (p : Params) (m : Mem) : State :=
  { Sign.signSat p with
    gpr := fun r => if r = .r0 then 0x200000 else (Sign.signSat p).gpr r
    mem := fun a => if 0x80000 ≤ a.toNat ∧ a.toNat < 0x80010 then (Sign.signSat p).mem a else m a
    rd := [⟨0x200000, matrixKeyBytes p p.skLen⟩, ⟨0x3000, 64⟩, ⟨0x3100, 32⟩, ⟨0x80000, 4⟩]
    wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, 8 * matrixScratchWords p⟩] }

theorem externalSign_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (matrixSignContract p Arm.abi 48).pre s := by
  have h3 : Sign.Ok3 p := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp
  let m : Mem := secretM p
  have hk := zero_secret hp
  have hb : bytesAt (externalSignSat p m).mem 0x200000 (matrixKeyBytes p p.skLen) =
      bytesAt m 0x200000 (matrixKeyBytes p p.skLen) :=
    key_bytes (by rcases h3 with rfl | rfl | rfl <;> decide)
  have hk' := SecretHolds.congr hb hk
  have ha : stackArg (externalSignSat p m) 0 = 0x10000 := by
    have e := stackArg_eq_of (s := externalSignSat p m) (s' := Sign.signSat p) rfl rfl (by decide : 0 < 4)
      (fun a h₁ h₂ => by simp only [externalSignSat, h₁, h₂, and_self, ite_true])
    exact e.trans (show stackArg (Sign.signSat mlDsa44) 0 = 0x10000 by decide)
  refine ⟨externalSignSat p m, ?_⟩
  rcases h3 with rfl | rfl | rfl <;>
    sig_pre [matrixSignContract, matrixSignSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] <;>
    simp only [ha] <;> sig_and_intros <;> (try dsimp only [externalSignSat, Sign.signSat, stackArgAddr])
  all_goals first | exact hk' | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem externalSign_verified {p : Params} (hp : p ∈ params) :
    Verified Arm.target (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p)
      (matrixSignContract p Arm.abi 44) := by
  have h3 : Sign.Ok3 p := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp
  refine Verified.of_correct (Sign.signPrepared_correct h3) (Sign.signPrepared_ct h3) ?_
  refine { pre := ?_, post := ?_, pub := ?_, sat := Arm.Scrub.sat_stack_le (by decide) (externalSign_sat hp) }
  · intro s h
    sig_pre [matrixSignContract, matrixSignSig, Sign.signE, Sign.signC, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    obtain ⟨hsp, hsp4, hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, -, n1, n2, n3, n4, n5, hk⟩ := h
    simp only [Nat.mul_comm (matrixScratchWords p) 8] at hwr d2 d4 d6 d7 d9 k5 n5
    exact ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4, hk⟩
  · intro s s' _ h
    sig_post [matrixSignContract, matrixSignSig, Sign.signE, Sign.signC, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    rw [VG.Proof.MlKem.Arm.setWidth_append32]
    exact h
  · intro s₁ s₂ _ _ h
    sig_pub [matrixSignContract, matrixSignSig, Sign.signE, Sign.signC, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    obtain ⟨hsp, hb, h0, h1, h2, h3, h4⟩ := h
    obtain ⟨hf, hb⟩ := matrixLeak_inj hb
    exact ⟨h0, h1, h2, h3, h4, hsp, hb, hf⟩

def externalVerifySat (p : Params) (m : Mem) : State :=
  { Verify.verifySat p with
    gpr := fun r => if r = .r0 then 0x200000 else (Verify.verifySat p).gpr r
    mem := m
    rd := [⟨0x200000, matrixKeyBytes p p.pkLen⟩, ⟨0x2000, 64⟩, ⟨0x3000, p.sigLen⟩]
    wr := [⟨0x10000, Verify.scrLen p .matrix⟩] }

theorem externalVerify_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (matrixVerifyContract p Arm.abi 56).pre s ∧ Rec.Room 1024 s := by
  have h3 : Sign.Ok3 p := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp
  let m : Mem := publicM p
  have hk := zero_public hp
  refine ⟨externalVerifySat p m, ?_, ?room⟩
  case room => rcases h3 with rfl | rfl | rfl <;> decide
  rcases h3 with rfl | rfl | rfl <;>
    sig_pre [matrixVerifyContract, matrixVerifySig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] <;>
    sig_and_intros
  all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem externalVerify_verified {p : Params} (hp : p ∈ params) :
    Verified Arm.target (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p)
      (matrixVerifyContract p Arm.abi 52) := by
  have h3 : Verify.Ok3 p := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp
  refine Verified.of_correct (Verify.entry_correct h3 .matrix) (Verify.entry_ct h3 .matrix) ?_
  refine { pre := ?_, post := ?_, pub := ?_, sat := Arm.Scrub.sat_stack_le (by decide) ((externalVerify_sat hp).imp fun _ h => h.1) }
  · intro s h
    sig_pre [matrixVerifyContract, matrixVerifySig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    obtain ⟨h0, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hk⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hk⟩
  · intro s s' _ h
    sig_post [matrixVerifyContract, matrixVerifySig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    rw [VG.Proof.MlKem.Arm.setWidth_append32]
    exact h
  · intro s₁ s₂ _ _ hpub
    sig_pub [matrixVerifyContract, matrixVerifySig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hpub
    obtain ⟨hsp, hl, h0, h1, h2, h3⟩ := hpub
    obtain ⟨hf, hl⟩ := matrixLeak_inj hl
    obtain ⟨e12, e3⟩ := List.append_inj (Proof.MlDsa.KeyGen.leakBytes_inj hl)
      (by simp only [List.length_append, Proof.MlKem.bytesAt_length])
    obtain ⟨e1, e2⟩ := List.append_inj e12 (by simp only [Proof.MlKem.bytesAt_length])
    exact ⟨hsp, h0, h1, h2, h3, e1, e2, e3, hf⟩

end VG.Proof.MlDsa.Arm.Message
