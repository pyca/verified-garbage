module

-- separate module: the deterministic functions' scrub theorems, which only their registration imports
public import VerifiedGarbage.Proof.MlDsa.Arm.Scrub
public import VerifiedGarbage.Impl.MlDsa.Arm.Deterministic
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
import VerifiedGarbage.Proof.MlDsa.Arm.Deterministic
import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.MlDsa.Arm.Message.Verified
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Impl.MlDsa.Arm.Deterministic

/-!
# ML-DSA on ARMv7: deterministic message signing, without secret residue

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic_matrix` (`Impl/MlDsa/Arm/Deterministic.lean`):
a call of the hedged `sign_message`'s code, the internal function
`vg_<module>_sign_message_core`, with the address of the table of 32 zero
bytes as `rnd` (`Det.verified`, `Proof/MlDsa/Arm/Deterministic.lean`), which
meets the deterministic contract, under the calling convention with the
table, with 88 bytes of stack (`detVerified`, `detPreparedVerified`); with
the cleanup, without secret residue (`Fn.signMessageDeterministic`,
`Fn.preparedSignMessageDeterministic`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Spec.MlDsa
open VG.Proof.MlDsa.Det (hedSig detSig ins bytesAt_zero)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPostD (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

section
variable (p : Params) (stack : Nat)

theorem detOut :
    PostOut (signMessageDeterministicContract p (Arm.abi.withConsts [Proof.MlDsa.Det.zeroRnd]) stack) ((signMessageDeterministicSig p).retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

theorem detPreparedOut :
    PostOut (matrixSignMessageDeterministicContract p (Arm.abi.withConsts [Proof.MlDsa.Det.zeroRnd]) stack)
      ((matrixSignMessageDeterministicSig p).retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [matrixSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

end

/-! ## The deterministic contracts can be met -/

/-- The table of zero bytes. -/
abbrev K0 : List (String × List (BitVec 64)) := [Proof.MlDsa.Det.zeroRnd]

/-- What the table of zero bytes adds to a precondition, in a state that
holds it at `0x3200`, which the stack and the writable regions are apart
from. -/
theorem constsOk_zero {st : Nat} {s : State} (hrd : s.rd.drop (s.rd.length - 1) = [⟨0x3200, 8 * 4⟩])
    (hsy : s.syms "VG_MLDSA_ZERO_RND" = 0x3200) (hm : ∀ i < 32, s.mem (0x3200 + BitVec.ofNat 64 i) = 0)
    (hw : ∀ r ∈ s.wr, Region.Disjoint ⟨0x3200, 8 * 4⟩ r)
    (hr : ∀ r ∈ Arm.abi.reserved st s, Region.Disjoint ⟨0x3200, 8 * 4⟩ r) :
    ConstsOk K0 st s := by
  have hsy' : symAddr s Proof.MlDsa.Det.zeroRnd.1 = 0x3200 := by
    show (s.syms "VG_MLDSA_ZERO_RND").setWidth 64 = _
    rw [hsy]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show s.rd.drop (s.rd.length - 1) = [⟨(s.syms "VG_MLDSA_ZERO_RND").setWidth 64, 8 * 4⟩]
    rw [hrd, hsy]; rfl
  · intro c hc i hi
    simp only [K0, List.mem_singleton] at hc; subst hc
    show s.mem.readW ((s.syms "VG_MLDSA_ZERO_RND").setWidth 64 + _) 64 = _
    rw [hsy, show (BitVec.setWidth 64 (0x3200 : BitVec 32)) = 0x3200 from rfl]
    have hi4 : i < 4 := hi
    rw [Mem.readW_congr (m' := fun _ => 0) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega_using [hi4, hj])]
    rcases i with _ | _ | _ | _ | i
    all_goals first | omega_using [hi4] | rfl
  · intro t ht
    simp only [constRegs, Abi.constRegions, K0, List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
    simp only [hsy', show 8 * Proof.MlDsa.Det.zeroRnd.2.length = 8 * 4 from rfl]
    exact ⟨by decide, hw, hr⟩
  · intro t ht
    simp only [constRegs, Abi.constRegions, K0, List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
    simp only [hsy']; rfl

/-- The bytes of the arguments on the stack of `detSatA`: `ctx_len` 0, `sig`
at `0x4000`, `scratch` at `0x10000`. -/
def detArgBytes (a : Addr) : BitVec 8 := if a = 0x80005 then 0x40 else if a = 0x8000A then 1 else 0

/-- The memory `m` with 32 zero bytes at `0x3200`. -/
def zeroAt (m : Mem) : Mem := fun a => if 0x3200 ≤ a.toNat ∧ a.toNat < 0x3220 then 0 else m a

/-- A state satisfying the deterministic contract under the plain calling
convention, with the memory `m` but for the stack arguments, and the table's
symbol at `0x3200`. -/
def detSatA (p : Params) (kf : Impl.MlDsa.KeyForm) (k : Nat) (key : BitVec 32) (m : Mem) : State where
  gpr r := match r with
    | .r0 => key | .r1 => 0x3000 | .r3 => 0x3100
    | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := if 0x80000 ≤ a.toNat ∧ a.toNat < 0x80010 then detArgBytes a else m a
  rd := [⟨key.setWidth 64, k⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80000, 12⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p kf⟩]
  syms _ := 0x3200

/-- `detSatA`, with the table readable. -/
def detSatC (p : Params) (kf : Impl.MlDsa.KeyForm) (k : Nat) (key : BitVec 32) (m : Mem) : State :=
  { detSatA p kf k key m with rd := (detSatA p kf k key m).rd ++ [⟨0x3200, 8 * 4⟩] }

theorem detSatC_strip (p : Params) (kf : Impl.MlDsa.KeyForm) (k : Nat) (key : BitVec 32) (m : Mem) :
    stripConsts K0 (detSatC p kf k key m) = detSatA p kf k key m := rfl

theorem detSatA_arg {p : Params} {kf : Impl.MlDsa.KeyForm} {k : Nat} {key : BitVec 32} {m : Mem} {i : Nat} (hi : i < 4) :
    stackArg (detSatA p kf k key m) i = stackArg (detSatA p kf k key (fun _ => 0)) i :=
  Message.stackArg_eq_of rfl rfl hi fun a h₁ h₂ => by simp only [detSatA, h₁, h₂, and_self, ite_true]

theorem zeroAt_zero (m : Mem) (i : Nat) (hi : i < 32) : zeroAt m (0x3200 + BitVec.ofNat 64 i) = 0 := by
  have he : ((0x3200 : Addr) + BitVec.ofNat 64 i).toNat = 0x3200 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [zeroAt, he]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega_using [], by omega_using [hi]⟩)

theorem detSatC_zero {p : Params} {kf : Impl.MlDsa.KeyForm} {k : Nat} {key : BitVec 32} {m : Mem} :
    ∀ i < 32, (detSatC p kf k key (zeroAt m)).mem (0x3200 + BitVec.ofNat 64 i) = 0 := fun i hi => by
  have he : ((0x3200 : Addr) + BitVec.ofNat 64 i).toNat = 0x3200 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  show (if 0x80000 ≤ ((0x3200 : Addr) + BitVec.ofNat 64 i).toNat ∧ _ then _ else _) = _
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [he]; omega_using [hi]))]
  exact zeroAt_zero m i hi

/-- The table lies apart from the writable regions and the reserved stack. -/
theorem detSatC_apart {p : Params} (hp : p ∈ Message.params) {kf : Impl.MlDsa.KeyForm} {k : Nat} {key : BitVec 32} {m : Mem} :
    (∀ r ∈ (detSatC p kf k key m).wr, Region.Disjoint ⟨0x3200, 8 * 4⟩ r) ∧
      ∀ r ∈ Arm.abi.reserved 88 (detSatC p kf k key m), Region.Disjoint ⟨0x3200, 8 * 4⟩ r := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · simp only [detSatC, detSatA, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> cases kf <;> exact Region.disjoint_of_sep (by decide)
  · simp only [Arm.abi, detSatC, detSatA, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact Region.disjoint_of_sep (by decide)

theorem detSat {p : Params} (hp : p ∈ Message.params) :
    ∃ s, (signMessageDeterministicContract p (Arm.abi.withConsts K0) 88).pre s := by
  obtain ⟨hw, hr⟩ := detSatC_apart (kf := .encoded) (k := p.skLen) (key := 0x1000) (m := zeroAt fun _ => 0) hp
  refine ⟨detSatC p .encoded p.skLen 0x1000 (zeroAt fun _ => 0), pre_consts.mpr ⟨?_, constsOk_zero rfl rfl detSatC_zero hw hr⟩⟩
  rw [detSatC_strip]
  have a0 := detSatA_arg (p := p) (kf := .encoded) (k := p.skLen) (key := 0x1000) (m := zeroAt fun _ => 0) (i := 0) (by decide)
  have a1 := detSatA_arg (p := p) (kf := .encoded) (k := p.skLen) (key := 0x1000) (m := zeroAt fun _ => 0) (i := 1) (by decide)
  have a2 := detSatA_arg (p := p) (kf := .encoded) (k := p.skLen) (key := 0x1000) (m := zeroAt fun _ => 0) (i := 2) (by decide)
  have sa : stackArgAddr (detSatA p .encoded p.skLen 0x1000 (zeroAt fun _ => 0)) 0 =
    stackArgAddr (detSatA p .encoded p.skLen 0x1000 (fun _ => 0)) 0 := rfl
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [signMessageDeterministicContract, signMessageDeterministicSig, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] <;> simp only [a0, a1, a2, sa] <;> sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- The bytes at `0x200000` of `zeroAt m`: `m`'s. -/
theorem zeroAt_key {m : Mem} {len : Nat} (hl : len < 0x100000) :
    Spec.Sha3.bytesAt (zeroAt m) 0x200000 len = Spec.Sha3.bytesAt m 0x200000 len := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x200000 : Addr) + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hl, hi]
  simp only [zeroAt, he]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_using []))]

theorem detPreparedSat {p : Params} (hp : p ∈ Message.params) :
    ∃ s, (matrixSignMessageDeterministicContract p (Arm.abi.withConsts K0) 88).pre s := by
  have hl : matrixKeyBytes p p.skLen < 0x100000 := by
    simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  let m : Mem := Message.secretM p
  have hk' : SecretHolds p .matrix (detSatA p .matrix (matrixKeyBytes p p.skLen) 0x200000 (zeroAt m)).mem 0x200000 :=
    SecretHolds.congr ((Message.key_bytes hl).trans (zeroAt_key hl)) (Message.zero_secret hp)
  obtain ⟨hw, hr⟩ := detSatC_apart (kf := .matrix) (k := matrixKeyBytes p p.skLen) (key := 0x200000) (m := zeroAt m) hp
  refine ⟨detSatC p .matrix (matrixKeyBytes p p.skLen) 0x200000 (zeroAt m),
    pre_consts.mpr ⟨?_, constsOk_zero rfl rfl detSatC_zero hw hr⟩⟩
  rw [detSatC_strip]
  have a0 := detSatA_arg (p := p) (kf := .matrix) (k := matrixKeyBytes p p.skLen) (key := 0x200000) (m := zeroAt m) (i := 0) (by decide)
  have a1 := detSatA_arg (p := p) (kf := .matrix) (k := matrixKeyBytes p p.skLen) (key := 0x200000) (m := zeroAt m) (i := 1) (by decide)
  have a2 := detSatA_arg (p := p) (kf := .matrix) (k := matrixKeyBytes p p.skLen) (key := 0x200000) (m := zeroAt m) (i := 2) (by decide)
  have sa : stackArgAddr (detSatA p .matrix (matrixKeyBytes p p.skLen) 0x200000 (zeroAt m)) 0 =
    stackArgAddr (detSatA p .matrix (matrixKeyBytes p p.skLen) 0x200000 (fun _ => 0)) 0 := rfl
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [matrixSignMessageDeterministicContract, matrixSignMessageDeterministicSig, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] <;> simp only [a0, a1, a2, sa] <;> sig_and_intros
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-! ## The deterministic functions are verified -/

/-- The deterministic `sign_message`, of code verified against the hedged one. -/
theorem detVerified {p : Params} {c : Prog isa} (hp : p ∈ Message.params)
    (hv : Verified Arm.target c (signMessageContract p Arm.abi 56)) (hd : armStack c ≤ 56) (name : String) :
    Verified Arm.target (Impl.MlDsa.Arm.Deterministic.wrap name c)
      (signMessageDeterministicContract p (Arm.abi.withConsts K0) 88) := by
  refine Proof.MlDsa.Arm.Det.verified (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) (stack := 56)
    hv hd ?_ ?_ ?_ ?_ ?_
  · exact fun vs _ _ _ hl _ _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial
  · exact fun vs z m m' m₁ r hl hb' hz hq => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
            (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
  · exact fun vs m m₁ m₂ r hl hb' hq => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
            (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [← bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
  · exact fun vs z m m' hl hb' hz => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1]
  · exact detSat hp

/-- The deterministic `sign_message_prepared`, of code verified against the hedged one. -/
theorem detPreparedVerified {p : Params} {c : Prog isa} (hp : p ∈ Message.params)
    (hv : Verified Arm.target c (matrixSignMessageContract p Arm.abi 56)) (hd : armStack c ≤ 56) (name : String) :
    Verified Arm.target (Impl.MlDsa.Arm.Deterministic.wrap name c)
      (matrixSignMessageDeterministicContract p (Arm.abi.withConsts K0) 88) := by
  have hkl : p.skLen ≤ matrixKeyBytes p p.skLen := len_le_size p p.skLen .matrix
  refine Proof.MlDsa.Arm.Det.verified (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen) (W := matrixMessageScratchWords p)
    (stack := 56) hv hd ?_ ?_ ?_ ?_ ?_
  · exact fun vs _ m m' hl hb' _ h => by
      match vs, hl with
      | [sk, _, _, _, _, _, _], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        exact SecretHolds.congr (p := p) (k := .matrix) (m := m) (m' := m') (key := sk) (bytesAt_of (Nat.le_refl _) hb'.1) h
  · exact fun vs z m m' m₁ r hl hb' hz hq => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
            (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [bytesAt_zero hz, bytesAt_of hkl hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
  · exact fun vs m m₁ m₂ r hl hb' hq => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
            (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [← bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
  · exact fun vs z m m' hl hb' hz => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        refine matrixLeak_congr (p := p) (len := p.skLen) (m := m') (m' := m) (bytesAt_of (Nat.le_refl _) hb'.1).symm ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz, bytesAt_of hkl hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1]
  · exact detPreparedSat hp

/-- `wrap`'s frames and its callee's: what the cleanup needs of its code. -/
theorem wrap_code {name : String} {c : Prog isa} (h : CodeOk c 56) :
    CodeOk (Impl.MlDsa.Arm.Deterministic.wrap name c) 88 :=
  ⟨by rw [Proof.MlDsa.Arm.Det.armStack_wrap]; exact Nat.add_le_add_right (Nat.add_le_add_right h.1 _) _,
    by simp only [Impl.MlDsa.Arm.Deterministic.wrap, noIcall, h.2, Bool.and_self]⟩

end VG.Proof.MlDsa.Arm.Scrub

namespace VG.Proof.MlDsa.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Spec.MlDsa VG.Proof.MlDsa.Arm.Scrub

variable {p : Params} (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include module name h3

/-- `vg_<module>_sign_message_deterministic`. -/
theorem signMessageDeterministic :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Deterministic.signMessage p module)
      (signMessageDeterministicContract p (Arm.abi.withConsts K0) 88) 32 :=
  verifiedScrubbedAll (api := signMessageDeterministicApi p module name)
    { code := Impl.MlDsa.Arm.Deterministic.wrap (Impl.MlDsa.Arm.Fn.messageCoreName module)
        (Impl.MlDsa.Arm.Message.signMessage (Impl.MlDsa.Arm.Fn.signEntryName module)
          (Impl.MlDsa.Arm.Sign.sign Sign.prims p) p)
      verified := detVerified (mem_params h3) (signMessage_verified h3 _)
        (signMessage_code p (signEntry_code h3)).1 _ }
    (by exact detOut p _) (scrubSideF_of (wrap_code (signMessage_code p (signEntry_code h3))) (by decide) _)

/-- `vg_<module>_sign_message_prepared_deterministic_matrix`. -/
theorem preparedSignMessageDeterministic :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Deterministic.preparedSignMessage p module)
      (matrixSignMessageDeterministicContract p (Arm.abi.withConsts K0) 88) 32 :=
  verifiedScrubbedAll (api := matrixSignMessageDeterministicApi p module name)
    { code := Impl.MlDsa.Arm.Deterministic.wrap (Impl.MlDsa.Arm.Fn.preparedMessageCoreName module)
        (Impl.MlDsa.Arm.Message.signMessage (Impl.MlDsa.Arm.Fn.signPreparedEntryName module)
          (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) p .matrix)
      verified := detPreparedVerified (mem_params h3) (preparedSignMessage_verified h3 _)
        (signMessage_code p (signPreparedEntry_code h3)).1 _ }
    (by exact detPreparedOut p _) (scrubSideF_of (wrap_code (signMessage_code p (signPreparedEntry_code h3))) (by decide) _)

end VG.Proof.MlDsa.Arm.Fn
