module

-- separate module: the deterministic functions' scrub theorems, which only their registration imports
public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.MlDsa.X86.Scrub
public import VerifiedGarbage.Proof.MlDsa.Sign.Wiped
public import VerifiedGarbage.Impl.MlDsa.X86.Deterministic
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.X86.StackScratchConsts
import VerifiedGarbage.Proof.MlDsa.X86.Deterministic
import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Impl.MlDsa.X86.Fn
meta import VerifiedGarbage.Impl.MlDsa.X86.PkTr
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Inst
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
meta import VerifiedGarbage.Proof.MlDsa.X86.Message.Verified
meta import VerifiedGarbage.Proof.MlDsa.X86.PreparedKey
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Inst
meta import VerifiedGarbage.Proof.MlKem.X86.TopKeep
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal
meta import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Spec.MlDsa.PkTr
meta import VerifiedGarbage.Impl.MlDsa.X86.Deterministic

/-!
# ML-DSA on x86 (32-bit): deterministic message signing, without secret residue

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic_matrix` (`Impl/MlDsa/X86/Deterministic.lean`):
a call of the hedged `sign_message`'s code, which wipes `scratch`, as the
internal function `vg_<module>_sign_message_wiped`, with the address of the
table of 32 zero bytes as `rnd` (`Det.verified`,
`Proof/MlDsa/X86/Deterministic.lean`), which meets the deterministic contract
with `scratch` left zero, under the calling convention with the table, with
272 bytes of stack (`detVerified`, `detPreparedVerified`); with the cleanup,
without secret residue (`signMessageDeterministic_scrubbed`,
`preparedSignMessageDeterministic_scrubbed`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Scrub

open VG VG.X86 VG.X86.Scrub VG.Spec.MlDsa VG.Proof.MlDsa.FnLocal
open VG.Proof.MlDsa.Det (hedSig detSig ins bytesAt_zero)
open VG.Proof.MlDsa.X86.KeyGen (NoSp.spSafe)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPostD (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

section
variable (p : Params) (stack : Nat)

open VG.Proof.MlDsa.Sign.Wiped in
theorem detOutK :
    PostOut (Proof.MlDsa.Sign.signMessageDetContractK p (messageZeros p) (X86.abi.withConsts [Proof.MlDsa.Det.zeroRnd])
      stack) ((signMessageDeterministicSig p).retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) (signMessageDet_readsK p 32).onExit

open VG.Proof.MlDsa.Sign.Wiped in
theorem detPreparedOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (matrixMessageZeros p)
      (X86.abi.withConsts [Proof.MlDsa.Det.zeroRnd]) stack) ((matrixSignMessageDeterministicSig p).retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) (matrixSignMessageDet_readsK p 32).onExit

end

/-! ## The deterministic contracts can be met -/

/-- The table of zero bytes. -/
abbrev K0 : List (String × List (BitVec 64)) := [Proof.MlDsa.Det.zeroRnd]

/-- What the table of zero bytes adds to a precondition, in a state that
holds it at `0x4000`, which the stack and the writable regions are apart
from. -/
theorem constsOk_zero {st : Nat} {s : State} (hrd : s.rd.drop (s.rd.length - 1) = [⟨0x4000, 8 * 4⟩])
    (hsy : s.syms "VG_MLDSA_ZERO_RND" = 0x4000) (hm : ∀ i < 32, s.mem (0x4000 + BitVec.ofNat 64 i) = 0)
    (hw : ∀ r ∈ s.wr, Region.Disjoint ⟨0x4000, 8 * 4⟩ r)
    (hr : ∀ r ∈ X86.abi.reserved st s, Region.Disjoint ⟨0x4000, 8 * 4⟩ r) :
    ConstsOk K0 st s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show s.rd.drop (s.rd.length - 1) = [⟨(s.syms "VG_MLDSA_ZERO_RND").setWidth 64, 8 * 4⟩]
    rw [hrd, hsy]; rfl
  · intro c hc i hi
    simp only [K0, List.mem_singleton] at hc; subst hc
    show s.mem.readW ((s.syms "VG_MLDSA_ZERO_RND").setWidth 64 + _) 64 = _
    rw [hsy, show (BitVec.setWidth 64 (0x4000 : BitVec 32)) = 0x4000 from rfl]
    have hi4 : i < 4 := hi
    rw [Mem.readW_congr (m' := fun _ => 0) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega_using [hi4, hj])]
    rcases i with _ | _ | _ | _ | i
    all_goals first | omega_using [hi4] | rfl
  · intro t ht
    simp only [constRegs, Abi.constRegions, K0, List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
    have hsy' : symAddr s Proof.MlDsa.Det.zeroRnd.1 = 0x4000 := by
      show (s.syms "VG_MLDSA_ZERO_RND").setWidth 64 = _
      rw [hsy]; rfl
    simp only [hsy', show 8 * Proof.MlDsa.Det.zeroRnd.2.length = 8 * 4 from rfl]
    exact ⟨by decide, hw, hr⟩
  · intro t ht
    simp only [constRegs, Abi.constRegions, K0, List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
    have hsy' : symAddr s Proof.MlDsa.Det.zeroRnd.1 = 0x4000 := by
      show (s.syms "VG_MLDSA_ZERO_RND").setWidth 64 = _
      rw [hsy]; rfl
    simp only [hsy']; rfl

/-- The memory of `detSatSt`: the arguments at `0x5004` (`msg` and `ctx` at
`0x2000`, `sig` at `0x6000`, `scratch` at `0x10000`). -/
def detMemS : Mem := fun a =>
  if a = 0x5009 then 0x20 else if a = 0x5011 then 0x20 else if a = 0x5019 then 0x60 else
  if a = 0x501e then 1 else 0

/-- A state satisfying the deterministic contract: the table at `0x4000`. -/
def detSatSt (p : Params) : State :=
  { Proof.MlKem.X86.satState detMemS [⟨0, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩, ⟨0x4000, 8 * 4⟩]
    [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p .encoded⟩, ⟨0x5004, 28⟩] with syms := fun _ => 0x4000 }

theorem detSat_strip (p : Params) : stripConsts K0 (detSatSt p) =
    { Proof.MlKem.X86.satState detMemS [⟨0, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩]
      [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p .encoded⟩, ⟨0x5004, 28⟩] with syms := fun _ => 0x4000 } := rfl

theorem detMemS_zero (i : Nat) (hi : i < 32) : detMemS (0x4000 + BitVec.ofNat 64 i) = 0 := by
  have e : ∀ c : Addr, 0x4020 ≤ c.toNat → ¬ ((0x4000 : Addr) + BitVec.ofNat 64 i = c) := fun c hc h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]),
      show (0x4000 : Addr).toNat = 0x4000 from rfl] at this
    omega_using [hi, this, hc]
  simp only [detMemS, e 0x5009 (by decide), e 0x5011 (by decide), e 0x5019 (by decide), e 0x501e (by decide),
    ↓reduceIte]

theorem detSat {p : Params} (hp : p ∈ Message.params) :
    ∃ s, (signMessageDeterministicContract p (X86.abi.withConsts K0) 272).pre s ∧ Room 1024 s := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  refine ⟨detSatSt p, pre_consts.mpr ⟨?_, constsOk_zero (s := detSatSt p) rfl rfl detMemS_zero ?_ ?_⟩, ?room⟩
  case room => rcases hp with rfl | rfl | rfl <;> decide
  · rw [detSat_strip]
    rcases hp with rfl | rfl | rfl
    all_goals sig_sat_check [signMessageDeterministicContract, signMessageDeterministicSig,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes, Proof.MlKem.X86.satState, detMemS]
  all_goals intro r hr
  all_goals simp only [X86.abi, detSatSt, Proof.MlKem.X86.satState, stackBelow, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  all_goals rcases hp with rfl | rfl | rfl
  all_goals first
    | (rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))
    | (rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

/-- `detMemS`, with `sk` at `0x200000`. -/
def detMemSM0 : Mem := fun a => if a = 0x5006 then 0x20 else detMemS a

/-- `detMemSM0`, with a matrix key at `0x200000`. -/
noncomputable abbrev detMemSM (p : Params) : Mem := secretMem p detMemSM0 0x200000

theorem detPreparedSat {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (matrixSignMessageDeterministicContract p (X86.abi.withConsts K0) 272).pre s ∧ Room 1024 s := by
  have hk : MatrixSecretKey p (detMemSM p) 0x200000 :=
    secretMem_holds (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide)) (Message.keys_fit hp3).1)
  let S : State := { Proof.MlKem.X86.satState (detMemSM p)
    [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩, ⟨0x4000, 8 * 4⟩]
    [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p .matrix⟩, ⟨0x5004, 28⟩] with syms := fun _ => 0x4000 }
  have hz : ∀ i < 32, S.mem (0x4000 + BitVec.ofNat 64 i) = 0 := fun i hi => by
    have hne : ¬ ((0x4000 : Addr) + BitVec.ofNat 64 i = 0x5006) := fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]),
        show (0x4000 : Addr).toNat = 0x4000 from rfl, show (0x5006 : Addr).toNat = 0x5006 from rfl] at this
      omega_using [hi, this]
    refine (secretMem_low (Message.keys_fit hp3).1 ?_).trans ?_
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]),
        show (0x4000 : Addr).toNat = 0x4000 from rfl, show (0x200000 : Addr).toNat = 0x200000 from rfl]
      omega_using [hi]
    simp only [detMemSM0, hne, ↓reduceIte]
    exact detMemS_zero i hi
  refine ⟨S, pre_consts.mpr ⟨?_, constsOk_zero (s := S) rfl rfl hz ?_ ?_⟩, ?room⟩
  case room => rcases hp3 with rfl | rfl | rfl <;> decide
  · have a0 : ∀ τ : State, τ.mem = detMemSM p → τ.gpr .esp = 0x5000 →
        arg τ 0 = 0x200000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0 ∧ arg τ 3 = 0x2000 ∧ arg τ 4 = 0 ∧ arg τ 5 = 0x6000 ∧
          arg τ 6 = 0x10000 := by
      intro τ e he
      simp only [arg, argAddr, e, he]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [Mem.readW_congr (m' := detMemSM0) fun j hj => secretMem_low (Message.keys_fit hp3).1 ?_]
      all_goals first | kernel_rfl | (revert hj; revert j; decide)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := a0 (stripConsts K0 S) rfl rfl
    have ag : argAddr (stripConsts K0 S) 0 = 0x5004 := rfl
    sig_pre [matrixSignMessageDeterministicContract, matrixSignMessageDeterministicSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes]
    simp only [b0, b1, b2, b3, b4, b5, b6, ag]
    rcases hp3 with rfl | rfl | rfl
    all_goals
      and_intros
      all_goals first
        | exact hk
        | exact Region.disjoint_of_sep (by decide +kernel)
        | decide +kernel
  all_goals intro r hr
  all_goals simp only [X86.abi, S, Proof.MlKem.X86.satState, stackBelow, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  all_goals rcases hp3 with rfl | rfl | rfl
  all_goals first
    | (rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))
    | (rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

/-! ## The deterministic functions are verified -/

/-- What `verifiedScrubbedAll` needs of `wrap`'s code, from its body's. -/
theorem wrap_side {c : Prog isa} {name : String} (h : scrubFSide c [] 224 = true) :
    scrubFSide (Impl.MlDsa.X86.Deterministic.wrap name c) [] 272 = true := by
  obtain ⟨hs, ht, hm, -, hfp⟩ := of_scrubFSide h
  refine scrubFSide_iff.mpr ⟨?_, ?_, ?_, by decide, ?_⟩
  · exact Det.stackUse_wrap hs
  · simpa [tablesCall, Impl.MlDsa.X86.Deterministic.wrap, Impl.MlDsa.X86.Deterministic.zeroAddr, inames] using ht
  · simp only [Impl.MlDsa.X86.Deterministic.wrap, Impl.MlDsa.X86.Deterministic.zeroAddr, Code.allInstrs, hm,
      Bool.and_true]
    decide
  · exact fpOk_frame (by rw [fpOk_seq, fpOk_seq, fpOk_seq, fpOk_call, hfp]; rfl)

/-- The deterministic `sign_message`, of code verified against the hedged one. -/
theorem detVerified {p : Params} {c : Prog isa} (hp : p ∈ Message.params)
    (hv : Verified X86.target c (Proof.MlDsa.Sign.signMessageContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p) X86.abi 224))
    (hc : NoSp c) (hd : stackUse c ≤ 224)
    (name : String) :
    Verified X86.target (Impl.MlDsa.X86.Deterministic.wrap name c)
      (Proof.MlDsa.Sign.signMessageDetContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p) (X86.abi.withConsts K0) 272) := by
  refine Det.verified (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) (stack := 224) hv hc hd ?_ ?_ ?_ ?_ ?_
  · exact fun vs _ _ _ hl _ _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial
  · exact fun vs z m m' m₁ r hl hb' hz hq => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
            (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq.1
        rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact ⟨h', hq.2⟩
  · exact fun vs m m₁ m₂ r hl hb' hq => (Proof.MlDsa.Sign.Wiped.signMessageDet_readsK p 32).onExit vs m m₁ m₂ r hl hb' hq
  · exact fun vs z m m' hl hb' hz => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1]
  · exact (detSat hp).imp fun _ h => h.1

/-- The deterministic `sign_message_prepared_matrix`, of code verified against the hedged one. -/
theorem detPreparedVerified {p : Params} {c : Prog isa} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (hv : Verified X86.target c (Proof.MlDsa.Sign.matrixSignMessageContractK p
      (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p) X86.abi 224)) (hc : NoSp c) (hd : stackUse c ≤ 224)
    (name : String) :
    Verified X86.target (Impl.MlDsa.X86.Deterministic.wrap name c)
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p)
        (X86.abi.withConsts K0) 272) := by
  refine Det.verified (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen) (W := matrixMessageScratchWords p) (stack := 224) hv hc hd ?_ ?_ ?_ ?_ ?_
  · exact fun vs _ m m' hl hb' _ h => by
      match_len vs, hl with
      | [sk, _, _, _, _, _, _], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        exact SecretHolds.congr (p := p) (k := .matrix) (m := m) (m' := m') (key := sk) (bytesAt_of (Nat.le_refl _) hb'.1) h
  · exact fun vs z m m' m₁ r hl hb' hz hq => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
            (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq.1
        rw [bytesAt_zero hz, bytesAt_of (len_le_size p p.skLen .matrix) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact ⟨h', hq.2⟩
  · exact fun vs m m₁ m₂ r hl hb' hq => (Proof.MlDsa.Sign.Wiped.matrixSignMessageDet_readsK p 32).onExit vs m m₁ m₂ r hl hb' hq
  · exact fun vs z m m' hl hb' hz => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        refine matrixLeak_congr (p := p) (len := p.skLen) (m := m') (m' := m) (bytesAt_of (Nat.le_refl _) hb'.1).symm ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz, bytesAt_of (len_le_size p p.skLen .matrix) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1]
  · exact (detPreparedSat hp3).imp fun _ h => h.1

/-! ## Without secret residue -/

section
variable {p : Params} {module : String} (h : Inst p module)
include h

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_message_deterministic`, which leaves `scratch` zero. -/
theorem signMessageDeterministicV (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Deterministic.signMessage p module)
      (Proof.MlDsa.Sign.signMessageDetContractK p (messageZeros p) (X86.abi.withConsts K0) (272 + 48)) 32 :=
  framedWipedOf (K := fun n => Proof.MlDsa.Sign.signMessageDetContractK p (messageZeros p) (X86.abi.withConsts K0) n) (reads_local (signMessageDet_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.signMessageDetContractK p (messageZeros p) (X86.abi.withConsts K0) n) (.consts K0) (detSat (Inst.mem h)))
    (hc := (Frameable.of_scrub (wrap_side (messageWiped_side h)) (NoSp.spSafe (Det.wrap_noSp (messageWiped_noSp h)))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := Proof.MlDsa.Sign.signMessageDetApiK (signMessageDeterministicApi p module name) p
        (messageZeros p))
      { code := Impl.MlDsa.X86.Deterministic.wrap (Impl.MlDsa.X86.Fn.messageWipedName module)
          (Impl.MlDsa.X86.Fn.messageWiped p module)
        verified := detVerified (Inst.mem h) (messageWiped_verified h) (messageWiped_noSp h)
          (of_scrubFSide (messageWiped_side h)).1 _
        spSafe := NoSp.spSafe (Det.wrap_noSp (messageWiped_noSp h)) }
      (by exact detOutK p _) (wrap_side (messageWiped_side h))

/-- `vg_<module>_sign_message_deterministic`. -/
theorem signMessageDeterministic_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Deterministic.signMessage p module)
      (signMessageDeterministicContract p (X86.abi.withConsts K0) (272 + 48)) 32 :=
  VerifiedScrubbed.post_mono (signMessageDeterministicV h name) id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_message_deterministic` leaves in `scratch` is public. -/
theorem signMessageDeterministic_public (name : String) :
    (signMessageDeterministicScratchOut p).Of (X86.abi.withConsts K0)
      (Impl.MlDsa.X86.Deterministic.signMessage p module)
      (signMessageDeterministicContract p (X86.abi.withConsts K0) (272 + 48)) :=
  Proof.MlDsa.Sign.signMessageDet_public (signMessageDeterministicV h name).verified

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_message_prepared_deterministic_matrix`, which leaves `scratch` zero. -/
theorem preparedSignMessageDeterministicV (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Deterministic.preparedSignMessage p module)
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (matrixMessageZeros p) (X86.abi.withConsts K0) (272 + 48)) 32 :=
  framedWipedOf (K := fun n => Proof.MlDsa.Sign.matrixSignMessageDetContractK p (matrixMessageZeros p) (X86.abi.withConsts K0) n) (reads_local (matrixSignMessageDet_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.matrixSignMessageDetContractK p (matrixMessageZeros p) (X86.abi.withConsts K0) n) (.consts K0) (detPreparedSat h.params))
    (hc := (Frameable.of_scrub (wrap_side (preparedMessageWiped_side h)) (NoSp.spSafe (Det.wrap_noSp (preparedMessageWiped_noSp h)))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageDetApiK
        (matrixSignMessageDeterministicApi p module name) p (matrixMessageZeros p))
      { code := Impl.MlDsa.X86.Deterministic.wrap (Impl.MlDsa.X86.Fn.preparedMessageWipedName module)
          (Impl.MlDsa.X86.Fn.preparedMessageWiped p module)
        verified := detPreparedVerified h.params (preparedMessageWiped_verified h) (preparedMessageWiped_noSp h)
          (of_scrubFSide (preparedMessageWiped_side h)).1 _
        spSafe := NoSp.spSafe (Det.wrap_noSp (preparedMessageWiped_noSp h)) }
      (by exact detPreparedOutK p _) (wrap_side (preparedMessageWiped_side h))

/-- `vg_<module>_sign_message_prepared_deterministic_matrix`. -/
theorem preparedSignMessageDeterministic_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Deterministic.preparedSignMessage p module)
      (matrixSignMessageDeterministicContract p (X86.abi.withConsts K0) (272 + 48)) 32 :=
  VerifiedScrubbed.post_mono (preparedSignMessageDeterministicV h name) id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_message_prepared_deterministic_matrix` leaves in `scratch` is public. -/
theorem preparedSignMessageDeterministic_public (name : String) :
    (matrixSignMessageDeterministicScratchOut p).Of (X86.abi.withConsts K0)
      (Impl.MlDsa.X86.Deterministic.preparedSignMessage p module)
      (matrixSignMessageDeterministicContract p (X86.abi.withConsts K0) (272 + 48)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public (preparedSignMessageDeterministicV h name).verified

theorem signMessageDeterministic_spSafe :
    (Impl.MlDsa.X86.Deterministic.signMessage p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (Det.wrap_noSp (messageWiped_noSp h)))

theorem preparedSignMessageDeterministic_spSafe :
    (Impl.MlDsa.X86.Deterministic.preparedSignMessage p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (Det.wrap_noSp (preparedMessageWiped_noSp h)))

end

end VG.Proof.MlDsa.X86.Scrub
