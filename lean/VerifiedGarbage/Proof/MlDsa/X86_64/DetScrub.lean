module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Deterministic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignVerified
public import VerifiedGarbage.Proof.MlDsa.X86_64.SignScrub
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.ExternalMu
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignPre
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.X86_64.GoForwardConsts
public import VerifiedGarbage.Proof.Framework.EntryLocal

/-!
# ML-DSA's deterministic message signing on x86-64

`Impl.MlDsa.X86_64.Deterministic.signMessage`: the hedged code
(`Message.signMessage`) called by `wrap` with 32 zero bytes as `rnd`,
verified against `signMessageDeterministicContract` from the hedged code's
proof (`Det.verified`), and with its cleanup.
-/

-- separate module: the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.DetScrub

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message VG.Proof.MlDsa.X86_64.Message VG.Spec.MlDsa
open VG.Proof.MlDsa.X86_64.Det
open VG.Proof.MlDsa.Det (KeyArr)
open VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.MlDsa.X86_64 (ArithImpl)
open VG.Proof.MlDsa.X86_64.Sign (primsWith)
open VG.Proof.MlDsa.X86_64.FnScrub (vlevel)
open VG.Proof.Sha3.X86_64.Scrub (Variant)
open VG.Proof.MlDsa.X86_64.SignScrub

/-- The 32 zero bytes are `deterministicRnd`. -/
theorem zero_rnd {m : Mem} {z : Addr} (h : ∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) :
    Spec.Sha3.bytesAt m z 32 = deterministicRnd := by
  simp only [Spec.Sha3.bytesAt, deterministicRnd]
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]
  rfl

theorem hed_apply {k : KeyArr} {L W : Nat} {α : Type} (f : Curry ((hedSig k L W).words abi.ptrBits) α)
    (a b c d e g h i : BitVec 64) :
    Curry.apply _ f [a, b, c, d, e, g, h, i] = f a b (c.setWidth 64) d (e.setWidth 64) g h i := rfl

theorem det_apply {k : KeyArr} {L W : Nat} {α : Type} (f : Curry ((detSig k L W).words abi.ptrBits) α)
    (a b c d e g h : BitVec 64) :
    Curry.apply _ f [a, b, c, d, e, g, h] = f a b (c.setWidth 64) d (e.setWidth 64) g h := rfl

/-- A state satisfying the deterministic contract's precondition: the table
of zero bytes at `0x90000`. -/
def detSat (p : Params) (key : Impl.MlDsa.KeyForm := .encoded) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x3000 | .rcx => 0x3100 | .r9 => 0x4000 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x8000A then 0x01 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80008, 8⟩, ⟨0x90000, 8 * 4⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, mScrLen p key⟩]
  syms _ := 0x90000

/-- What the table of zero bytes adds to a precondition, in a state that
holds it at `0x90000`, which the stack and the writable regions are apart
from. -/
theorem constsOk_zero {st : Nat} {s : State} (hrd : s.rd.drop (s.rd.length - 1) = [⟨0x90000, 8 * 4⟩])
    (hsy : s.syms "VG_MLDSA_ZERO_RND" = 0x90000) (hm : ∀ i < 32, s.mem (0x90000 + BitVec.ofNat 64 i) = 0)
    (hw : ∀ r ∈ s.wr, Region.Disjoint ⟨0x90000, 8 * 4⟩ r)
    (hr : ∀ r ∈ X86_64.abi.reserved st s, Region.Disjoint ⟨0x90000, 8 * 4⟩ r) :
    ConstsOk K0 st s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show s.rd.drop (s.rd.length - 1) = [⟨s.syms "VG_MLDSA_ZERO_RND", 8 * 4⟩]
    rw [hrd, hsy]
  · intro c hc i hi
    simp only [K0, List.mem_singleton] at hc; subst hc
    show s.mem.readW (s.syms "VG_MLDSA_ZERO_RND" + _) 64 = _
    rw [hsy]
    have hi4 : i < 4 := hi
    rw [Mem.readW_congr (m' := fun _ => 0) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega_using [hi4, hj])]
    rcases i with _ | _ | _ | _ | i
    all_goals first | omega_using [hi4] | rfl
  · intro t ht
    simp only [constRegs, Abi.constRegions, K0, List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
    have hsy' : s.syms Proof.MlDsa.Det.zeroRnd.1 = 0x90000 := hsy
    simp only [hsy', show 8 * Proof.MlDsa.Det.zeroRnd.2.length = 8 * 4 from rfl]
    exact ⟨by decide, hw, hr⟩
  · intro t ht
    simp only [constRegs, Abi.constRegions, K0, List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
    have hsy' : s.syms Proof.MlDsa.Det.zeroRnd.1 = 0x90000 := hsy
    simp only [hsy']; rfl

theorem detSat_strip (p : Params) : stripConsts K0 (detSat p) =
    { detSat p with rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80008, 8⟩] } := rfl

theorem zero_ne (i : Nat) (hi : i < 32) : ¬ ((0x90000 : Addr) + BitVec.ofNat 64 i = 0x8000A) := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]),
    show (0x90000 : Addr).toNat = 0x90000 from rfl, show (0x8000A : Addr).toNat = 0x8000A from rfl] at this
  omega_using [hi, this]

theorem det_sat {p : Params} (hp : p ∈ params) {st : Nat} (hst : st = 304 ∨ st = 336) :
    ∃ s, (signMessageDeterministicContract p (X86_64.abi.withConsts K0) st).pre s := by
  rcases hst with rfl | rfl <;>
  ( simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    refine ⟨detSat p, pre_consts.mpr ⟨?_, constsOk_zero rfl rfl (fun i hi => ?_) ?_ ?_⟩⟩
    · rw [detSat_strip]
      rcases hp with rfl | rfl | rfl
      · first
          | sig_sat_check [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
              List.range, List.range.loop]
          | (sig_pre [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
              List.range, List.range.loop]
             sig_and_intros
             all_goals first
               | rfl
               | decide
               | exact Region.disjoint_of_sep (by decide)
               | (intro a h₁ h₂
                  sig_simp_only [Region.Contains, detSat, stackArg, stackArgAddr, Mem.readW, Mem.read] at h₁ h₂
                  bv_omega))
      · first
          | sig_sat_check [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
              List.range, List.range.loop]
          | (sig_pre [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
              List.range, List.range.loop]
             sig_and_intros
             all_goals first
               | rfl
               | decide
               | exact Region.disjoint_of_sep (by decide)
               | (intro a h₁ h₂
                  sig_simp_only [Region.Contains, detSat, stackArg, stackArgAddr, Mem.readW, Mem.read] at h₁ h₂
                  bv_omega))
      · first
          | sig_sat_check [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
              List.range, List.range.loop]
          | (sig_pre [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
              List.range, List.range.loop]
             sig_and_intros
             all_goals first
               | rfl
               | decide
               | exact Region.disjoint_of_sep (by decide)
               | (intro a h₁ h₂
                  sig_simp_only [Region.Contains, detSat, stackArg, stackArgAddr, Mem.readW, Mem.read] at h₁ h₂
                  bv_omega))
    · show (if (0x90000 : Addr) + BitVec.ofNat 64 i = 0x8000A then (1 : Byte) else 0) = 0
      exact ite_eq_right_iff.mpr fun h => absurd h (zero_ne i hi)
    all_goals intro r hr
    all_goals rcases hp with rfl | rfl | rfl
    all_goals simp only [X86_64.abi, detSat, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr
    all_goals rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

/-! ## Verified -/

/-- The deterministic `sign_message`, calling a signing function on `μ` that
calls the functions `x :: xs` by their addresses. -/
theorem signMessageDet_verifiedF {S : Impl.MlDsa.X86_64.Message.Sponge} (hK : SpOk S) {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage S n c p .encoded).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage S n c p .encoded).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage S n c p .encoded))
      (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) := by
  refine Det.verified (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) (stack := 272)
    (signMessage_verifiedF hK hS hp) (SpSafe.of_all hsp) hd (by decide) ?_ ?_ ?_ ?_
  · intro vs z m m' hl _ _ _
    match_len vs, hl with
    | [_, _, _, _, _, _, _], _ => trivial
  · intro vs z m m' m₁ m₂ r hl hb hz hb' hq
    match_len vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb hb'
      have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb'.2.2.2.1
      simp only [ins, List.take, List.drop, List.cons_append, List.nil_append] at hq
      erw [hed_apply] at hq
      erw [det_apply]
      simp only [BitVec.setWidth_eq] at hq ⊢
      simp only [e1, zero_rnd hz] at hq
      rw [e5]
      dsimp only [Abi.withFns, Abi.withConsts, X86_64.abi] at hq ⊢
      rcases hM : formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with _ | M'
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = none := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact ⟨hq.1, hq.2.trans e4⟩
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = some M' := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact hq
  · intro vs z m m' hl hb hz
    match_len vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen) (Spec.Sha3.bytesAt m' msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m' ctx (cl.setWidth 64).toNat) (Spec.Sha3.bytesAt m' z 32) =
        signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m ctx (cl.setWidth 64).toNat) deterministicRnd
      simp only [BitVec.setWidth_eq, e1, e2, e3, zero_rnd hz]
  · obtain ⟨s, hs⟩ := det_sat hp (.inl rfl)
    exact ⟨s, hs⟩

/-- `signMessageDet_verifiedF`, with what it leaves in `scratch`. -/
theorem signMessageDet_verifiedK {S : Impl.MlDsa.X86_64.Message.Sponge} (hK : SpOk S) {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage S n c p .encoded).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage S n c p .encoded).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage S n c p .encoded))
      (VG.Proof.MlDsa.Sign.signMessageDetContractK p (Message.keepMsg p .encoded 0) ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) := by
  refine Det.verified (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) (stack := 272)
    (signMessage_verifiedK hK hS hp) (SpSafe.of_all hsp) hd (by decide) ?_ ?_ ?_ ?_
  · intro vs z m m' hl _ _ _
    match_len vs, hl with
    | [_, _, _, _, _, _, _], _ => trivial
  · intro vs z m m' m₁ m₂ r hl hb hz hb' hq
    match_len vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb hb'
      have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb'.2.2.2.1
      simp only [ins, List.take, List.drop, List.cons_append, List.nil_append] at hq
      erw [hed_apply] at hq
      erw [det_apply]
      unfold VG.Proof.MlDsa.Sign.signMessagePostK at hq
      unfold VG.Proof.MlDsa.Sign.signMessageDetPostK
      simp only [BitVec.setWidth_eq] at hq ⊢
      simp only [e1, zero_rnd hz] at hq
      rw [e5]
      dsimp only [Abi.withFns, Abi.withConsts, X86_64.abi] at hq ⊢
      obtain ⟨hq, hk⟩ := hq
      refine ⟨?_, ?_⟩
      swap
      · rw [← VG.Proof.MlDsa.Sign.msgRho_congr hb.1 hb.2.1 hb.2.2.1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)]
        simp only [Spec.Zeroize.left, Sign.zb_eq] at hk ⊢
        rw [Scrub.bytesAt_of (Nat.le_of_eq (Nat.mul_comm _ _)) hb'.2.2.2.2,
          ← Scrub.bytesAt_of (n := 8 * messageScratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2]
        exact hk
      rcases hM : formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with _ | M'
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = none := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact ⟨hq.1, hq.2.trans e4⟩
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = some M' := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact hq
  · intro vs z m m' hl hb hz
    match_len vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen) (Spec.Sha3.bytesAt m' msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m' ctx (cl.setWidth 64).toNat) (Spec.Sha3.bytesAt m' z 32) =
        signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m ctx (cl.setWidth 64).toNat) deterministicRnd
      simp only [BitVec.setWidth_eq, e1, e2, e3, zero_rnd hz]
  · obtain ⟨s, hs⟩ := det_sat hp (.inl rfl)
    exact ⟨s, hs⟩

/-! ## Satisfiable with a matrix key -/

/-- With a matrix key, the deterministic contract can be met. -/
theorem detMatrix_sat {p : Params} (hp : p ∈ params) {st : Nat} (hst : st = 304 ∨ st = 336) :
    ∃ s, (matrixSignMessageDeterministicContract p (X86_64.abi.withConsts K0) st).pre s := by
  rcases hst with rfl | rfl <;>
  ( have hsz : matrixSecretKeyBytes p < 0x100000 := by
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    have hf : (0x100000 : Addr).toNat + matrixKeyBytes p p.skLen ≤ 2 ^ 64 := by
      have : matrixKeyBytes p p.skLen < 0x100000 := hsz
      simp only [BitVec.reduceToNat]; omega_using [this]
    let st : State := { detSat p .matrix with
      mem := secretMem p (detSat p .matrix).mem 0x100000
      gpr := fun r => match r with
        | .rdi => 0x100000 | .rsi => 0x3000 | .rcx => 0x3100 | .r9 => 0x4000 | .rsp => 0x80000
        | _ => 0
      rd := [⟨0x100000, matrixSecretKeyBytes p⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80008, 8⟩, ⟨0x90000, 8 * 4⟩] }
    let st0 : State := { st with rd := [⟨0x100000, matrixSecretKeyBytes p⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80008, 8⟩] }
    have hst0 : stripConsts K0 st = st0 := rfl
    have hk : MatrixSecretKey p st0.mem 0x100000 := secretMem_holds (Nat.lt_trans hsz (by decide))
    refine ⟨st, pre_consts.mpr ⟨?_, constsOk_zero rfl rfl (fun i hi => ?_) ?_ ?_⟩⟩
    rotate_left
    · refine (secretMem_low hf ?_).trans (ite_eq_right_iff.mpr fun h => absurd h (zero_ne i hi))
      have hi32 : i < 32 := hi
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega_using [hi32]
    · intro r hr
      change r ∈ ([⟨0x4000, p.sigLen⟩, ⟨0x10000, mScrLen p .matrix⟩] : List Region) at hr
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp hr
      rcases hp with rfl | rfl | rfl
      all_goals rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
    · intro r hr
      change r ∈ ([⟨0x80000, 8⟩, ⟨0x80000 - BitVec.ofNat 64 _, _⟩] : List Region) at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
    rw [hst0]
    have a0 : stackArg st0 0 = 0x10000 := by
      rw [stackArg, show stackArgAddr st0 0 = 0x80008 from rfl]
      exact (Mem.readW_congr fun j hj => secretMem_low hf (by revert hj; revert j; decide)).trans
        (by simp only [detSat, Mem.readW, Mem.read]; decide)
    have b0 : stackArgAddr st0 0 = 0x80008 := rfl
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      sig_pre [matrixSignMessageDeterministicContract, matrixSignMessageDeterministicSig, X86_64.abi,
        X86_64.argRegs, List.range, List.range.loop] <;> sig_and_intros <;> (try simp only [a0, b0])
    all_goals first
      | with_reducible exact hk
      | with_reducible rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
      | rfl
      | exact hk)

/-- The deterministic `sign_message_prepared_matrix`, calling a signing function on
`μ` that calls the functions `x :: xs` by their addresses. -/
theorem signMessageDetMatrix_verifiedF {S : Impl.MlDsa.X86_64.Message.Sponge} (hK : SpOk S) {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage S n c p .matrix).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage S n c p .matrix).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage S n c p .matrix))
      (matrixSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) := by
  have hl : p.skLen ≤ matrixSecretKeyBytes p := len_le_size p p.skLen .matrix
  refine Det.verified (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen) (W := matrixMessageScratchWords p) (stack := 272)
    (signMessageMatrix_verifiedF hK hS hp) (SpSafe.of_all hsp) hd (by decide) ?_ ?_ ?_ ?_
  · intro vs z m m' hl' hb _ hq
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) hq
  · intro vs z m m' m₁ m₂ r hl' hb hz hb' hq
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb hb'
      have e1 := Scrub.bytesAt_of (n := p.skLen) hl hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb'.2.2.2.1
      simp only [ins, List.take, List.drop, List.cons_append, List.nil_append] at hq
      erw [hed_apply] at hq
      erw [det_apply]
      simp only [BitVec.setWidth_eq] at hq ⊢
      simp only [e1, zero_rnd hz] at hq
      rw [e5]
      dsimp only [Abi.withFns, Abi.withConsts, X86_64.abi] at hq ⊢
      rcases hM : formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with _ | M'
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = none := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact ⟨hq.1, hq.2.trans e4⟩
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = some M' := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact hq
  · intro vs z m m' hl' hb hz
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e1 := Scrub.bytesAt_of (n := p.skLen) hl hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      refine (matrixLeak_congr (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_).symm
      symm
      show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen) (Spec.Sha3.bytesAt m' msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m' ctx (cl.setWidth 64).toNat) (Spec.Sha3.bytesAt m' z 32) =
        signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m ctx (cl.setWidth 64).toNat) deterministicRnd
      simp only [BitVec.setWidth_eq, e1, e2, e3, zero_rnd hz]
  · obtain ⟨s, hs⟩ := detMatrix_sat hp (.inl rfl)
    exact ⟨s, hs⟩

/-- `signMessageDetMatrix_verifiedF`, with what it leaves in `scratch`. -/
theorem signMessageDetMatrix_verifiedK {S : Impl.MlDsa.X86_64.Message.Sponge} (hK : SpOk S) {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage S n c p .matrix).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage S n c p .matrix).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage S n c p .matrix))
      (VG.Proof.MlDsa.Sign.matrixSignMessageDetContractK p (Message.keepMsg p .matrix) ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) := by
  have hl : p.skLen ≤ matrixSecretKeyBytes p := len_le_size p p.skLen .matrix
  refine Det.verified (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen) (W := matrixMessageScratchWords p) (stack := 272)
    (signMessageMatrix_verifiedK hK hS hp) (SpSafe.of_all hsp) hd (by decide) ?_ ?_ ?_ ?_
  · intro vs z m m' hl' hb _ hq
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) hq
  · intro vs z m m' m₁ m₂ r hl' hb hz hb' hq
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb hb'
      have e1 := Scrub.bytesAt_of (n := p.skLen) hl hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb'.2.2.2.1
      simp only [ins, List.take, List.drop, List.cons_append, List.nil_append] at hq
      erw [hed_apply] at hq
      erw [det_apply]
      unfold VG.Proof.MlDsa.Sign.matrixSignMessagePostK at hq
      unfold VG.Proof.MlDsa.Sign.matrixSignMessageDetPostK
      simp only [BitVec.setWidth_eq] at hq ⊢
      simp only [e1, zero_rnd hz] at hq
      rw [e5]
      dsimp only [Abi.withFns, Abi.withConsts, X86_64.abi] at hq ⊢
      obtain ⟨hq, hk⟩ := hq
      refine ⟨?_, ?_⟩
      swap
      · rw [← VG.Proof.MlDsa.Sign.msgRho_congr hb.1 hb.2.1 hb.2.2.1 hl (Nat.le_refl _) (Nat.le_refl _),
          show matrixKeyFlag p.skLen m sk = matrixKeyFlag p.skLen m' sk from
            (keyFlag_congr (p := p) (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1)).symm]
        simp only [Spec.Zeroize.left, Sign.zb_eq] at hk ⊢
        rw [Scrub.bytesAt_of (Nat.le_of_eq (Nat.mul_comm _ _)) hb'.2.2.2.2,
          ← Scrub.bytesAt_of (n := 8 * matrixMessageScratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2]
        exact hk
      rcases hM : formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with _ | M'
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = none := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact ⟨hq.1, hq.2.trans e4⟩
      · have hM' : formatMessage (Spec.Sha3.bytesAt m' ctx cl.toNat) (Spec.Sha3.bytesAt m' msg ml.toNat) = some M' := by
          rw [e2, e3]; exact hM
        simp only [hM'] at hq
        exact hq
  · intro vs z m m' hl' hb hz
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e1 := Scrub.bytesAt_of (n := p.skLen) hl hb.1
      have e2 := Scrub.bytesAt_of (n := ml.toNat) (Nat.le_refl _) hb.2.1
      have e3 := Scrub.bytesAt_of (n := cl.toNat) (Nat.le_refl _) hb.2.2.1
      refine (matrixLeak_congr (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_).symm
      symm
      show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen) (Spec.Sha3.bytesAt m' msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m' ctx (cl.setWidth 64).toNat) (Spec.Sha3.bytesAt m' z 32) =
        signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m ctx (cl.setWidth 64).toNat) deterministicRnd
      simp only [BitVec.setWidth_eq, e1, e2, e3, zero_rnd hz]
  · obtain ⟨s, hs⟩ := detMatrix_sat hp (.inl rfl)
    exact ⟨s, hs⟩

/-! ## The cleanup -/

theorem wrap_ins {k : Nat} {d : String} {c : Prog isa} (hc : c.allInstrs (Ins k) = true) :
    (Impl.MlDsa.X86_64.Deterministic.wrap d c).allInstrs (Ins k) = true := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, Impl.MlDsa.X86_64.Deterministic.setup, Code.allInstrs, hc,
    Bool.and_true]
  rfl

theorem wrap_inames {d : String} {c : Prog isa} :
    UpperLock.inames (Impl.MlDsa.X86_64.Deterministic.wrap d c) = UpperLock.inames c := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, UpperLock.inames, List.nil_append]

theorem wrap_depth {d : String} {c : Prog isa} (hc : c.x86_64Depth ≤ 272) :
    (Impl.MlDsa.X86_64.Deterministic.wrap d c).x86_64Depth ≤ 304 := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, Code.x86_64Depth, Instr.frameBytes, Nat.zero_max]
  exact Nat.add_le_add_right (Nat.add_le_add_right hc 8) 24

theorem wrap_spSafe {d : String} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (Impl.MlDsa.X86_64.Deterministic.wrap d c).all (fun i => !isa.writesSp i) = true := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, Impl.MlDsa.X86_64.Deterministic.setup, Code.all, h,
    Bool.and_true]
  rfl

/-! ## In a frame record -/

theorem signMessageDet_local (p : Params) {M : ISA} (A : Abi M) :
    LocalContract A (signMessageDeterministicSig p) fun n => signMessageDeterministicContract p A n := by
  entry_local [signMessageDeterministicSig]

theorem matrixSignMessageDet_local (p : Params) {M : ISA} (A : Abi M) :
    LocalContract A (matrixSignMessageDeterministicSig p) fun n => matrixSignMessageDeterministicContract p A n := by
  entry_local [matrixSignMessageDeterministicSig]
  all_goals
    have := VG.Proof.MlDsa.MatrixKey.len_le p p.skLen
    have he : matrixSecretKeyWords p * 8 = matrixKeyBytes p p.skLen := rfl
    have hn : Spec.MlDsa.n = 256 := rfl
    first
    | omega
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.skLen (i := 0) ‹_ < p.k› (Nat.succ_pos _); omega)
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.skLen ‹_ < p.k› (Nat.succ_lt_succ ‹_ < p.ℓ›); omega)

theorem signMessageDetK_local (p : Params) (keep : Option (List Byte) → List Nat → List Nat) {M : ISA} (A : Abi M) :
    LocalContract A (signMessageDeterministicSig p) fun n => VG.Proof.MlDsa.Sign.signMessageDetContractK p keep A n := by
  entry_local [signMessageDeterministicSig]

theorem matrixSignMessageDetK_local (p : Params) (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat)
    {M : ISA} (A : Abi M) :
    LocalContract A (matrixSignMessageDeterministicSig p) fun n =>
      VG.Proof.MlDsa.Sign.matrixSignMessageDetContractK p keep A n := by
  entry_local [matrixSignMessageDeterministicSig]
  all_goals
    have := VG.Proof.MlDsa.MatrixKey.len_le p p.skLen
    have he : matrixSecretKeyWords p * 8 = matrixKeyBytes p p.skLen := rfl
    have hn : Spec.MlDsa.n = 256 := rfl
    first
    | omega
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.skLen (i := 0) ‹_ < p.k› (Nat.succ_pos _); omega)
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.skLen ‹_ < p.k› (Nat.succ_lt_succ ‹_ < p.ℓ›); omega)

theorem forwardIns {k : Nat} {name : String} {c : Prog isa} (hc : c.allInstrs (Ins k) = true) :
    (Impl.ForwardCall.X86_64.forwardG 8 16 1 name c).allInstrs (Ins k) = true :=
  forwardG_allInstrs
    (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, Taint.clobbers,
      Taint.dstOf])
    (by simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, Taint.clobbers])
    (by simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, Taint.clobbers]) hc

/-- The deterministic `sign_message` as emitted: `wrap` of the signing `c`,
called through a forwarding call inside a frame record in Go's shape, then
its cleanup (`goVerifiedScrubbedForwardConstsFnsFacts`), with 304 bytes of
stack for `wrap`, 16 for the call and its frame and 16 for the record. -/
theorem detFramed {lm : Nat} {p : Params} (hp : p ∈ params) {x : String} {xs : List String} {d name : String}
    {c : Prog isa} (lv : VecLevel)
    (hV : Verified target (Impl.MlDsa.X86_64.Deterministic.wrap d c)
      (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304))
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 272)
    (hI : c.allInstrs (Ins lv.level) = true) (hin : ∀ f ∈ UpperLock.inames c, f ∈ x :: xs) :
    VerifiedScrubbed target
      (Impl.Frame.X86_64.goFramed (scrubAll lv 32 (304 + 8 + 8)
        (Impl.ForwardCall.X86_64.forwardG 8 16 1 name (Impl.MlDsa.X86_64.Deterministic.wrap d c)) (lm := lm)))
      (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 336) 32 := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ := signMessageDet_local p ((X86_64.abi.withConsts K0).withFns (x :: xs))
  dsimp only at hK
  have hsat : ∃ s, (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs))
      (304 + 8 + 8 + 16)).pre s :=
    let ⟨s, h⟩ := det_sat hp (st := 336) (.inr rfl)
    ⟨s, h⟩
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forwardIns (name := name) (wrap_ins (d := d) hI))
  show VerifiedScrubbed target _
    (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) (304 + 8 + 8 + 16)) 32
  rw [hK] at hV hsat ⊢
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
  exact goVerifiedScrubbedForwardConstsFnsFacts (lm := lm) (stack := 304) (bytes := 8) (name := name) lv hV
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (wrap_spSafe hsp) (wrap_depth hd) hlv
    (mxSame_of_noLoad hmx) (by rw [wrap_inames]; exact hin) hfp hL hsat rfl (by decide) (by decide)

/-- `detFramed`, with what it leaves in `scratch`. -/
theorem detFramedK (keep : Option (List Byte) → List Nat → List Nat) {lm : Nat} {p : Params} (hp : p ∈ params) {x : String} {xs : List String} {d name : String}
    {c : Prog isa} (lv : VecLevel)
    (hV : Verified target (Impl.MlDsa.X86_64.Deterministic.wrap d c)
      (VG.Proof.MlDsa.Sign.signMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304))
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 272)
    (hI : c.allInstrs (Ins lv.level) = true) (hin : ∀ f ∈ UpperLock.inames c, f ∈ x :: xs) :
    VerifiedScrubbed target
      (Impl.Frame.X86_64.goFramed (scrubAll lv 32 (304 + 8 + 8)
        (Impl.ForwardCall.X86_64.forwardG 8 16 1 name (Impl.MlDsa.X86_64.Deterministic.wrap d c)) (lm := lm)))
      (VG.Proof.MlDsa.Sign.signMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs)) 336) 32 := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ := signMessageDetK_local p keep ((X86_64.abi.withConsts K0).withFns (x :: xs))
  dsimp only at hK
  have hsat : ∃ s, (VG.Proof.MlDsa.Sign.signMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs))
      (304 + 8 + 8 + 16)).pre s :=
    let ⟨s, h⟩ := det_sat hp (st := 336) (.inr rfl)
    ⟨s, h⟩
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forwardIns (name := name) (wrap_ins (d := d) hI))
  show VerifiedScrubbed target _
    (VG.Proof.MlDsa.Sign.signMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs)) (304 + 8 + 8 + 16)) 32
  rw [hK] at hV hsat ⊢
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
  exact goVerifiedScrubbedForwardConstsFnsFacts (lm := lm) (stack := 304) (bytes := 8) (name := name) lv hV
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (wrap_spSafe hsp) (wrap_depth hd) hlv
    (mxSame_of_noLoad hmx) (by rw [wrap_inames]; exact hin) hfp hL hsat rfl (by decide) (by decide)

/-- `detFramed`, with a matrix key. -/
theorem detMatrixFramed {lm : Nat} {p : Params} (hp : p ∈ params) {x : String} {xs : List String}
    {d name : String} {c : Prog isa} (lv : VecLevel)
    (hV : Verified target (Impl.MlDsa.X86_64.Deterministic.wrap d c)
      (matrixSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304))
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 272)
    (hI : c.allInstrs (Ins lv.level) = true) (hin : ∀ f ∈ UpperLock.inames c, f ∈ x :: xs) :
    VerifiedScrubbed target
      (Impl.Frame.X86_64.goFramed (scrubAll lv 32 (304 + 8 + 8)
        (Impl.ForwardCall.X86_64.forwardG 8 16 1 name (Impl.MlDsa.X86_64.Deterministic.wrap d c)) (lm := lm)))
      (matrixSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 336) 32 := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ :=
    matrixSignMessageDet_local p ((X86_64.abi.withConsts K0).withFns (x :: xs))
  dsimp only at hK
  have hsat : ∃ s, (matrixSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs))
      (304 + 8 + 8 + 16)).pre s :=
    let ⟨s, h⟩ := detMatrix_sat hp (st := 336) (.inr rfl)
    ⟨s, h⟩
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forwardIns (name := name) (wrap_ins (d := d) hI))
  show VerifiedScrubbed target _
    (matrixSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) (304 + 8 + 8 + 16)) 32
  rw [hK] at hV hsat ⊢
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
  exact goVerifiedScrubbedForwardConstsFnsFacts (lm := lm) (stack := 304) (bytes := 8) (name := name) lv hV
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (wrap_spSafe hsp) (wrap_depth hd) hlv
    (mxSame_of_noLoad hmx) (by rw [wrap_inames]; exact hin) hfp hL hsat rfl (by decide) (by decide)

/-- `detMatrixFramed`, with what it leaves in `scratch`. -/
theorem detMatrixFramedK (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat) {lm : Nat} {p : Params} (hp : p ∈ params) {x : String} {xs : List String}
    {d name : String} {c : Prog isa} (lv : VecLevel)
    (hV : Verified target (Impl.MlDsa.X86_64.Deterministic.wrap d c)
      (VG.Proof.MlDsa.Sign.matrixSignMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304))
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 272)
    (hI : c.allInstrs (Ins lv.level) = true) (hin : ∀ f ∈ UpperLock.inames c, f ∈ x :: xs) :
    VerifiedScrubbed target
      (Impl.Frame.X86_64.goFramed (scrubAll lv 32 (304 + 8 + 8)
        (Impl.ForwardCall.X86_64.forwardG 8 16 1 name (Impl.MlDsa.X86_64.Deterministic.wrap d c)) (lm := lm)))
      (VG.Proof.MlDsa.Sign.matrixSignMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs)) 336) 32 := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ :=
    matrixSignMessageDetK_local p keep ((X86_64.abi.withConsts K0).withFns (x :: xs))
  dsimp only at hK
  have hsat : ∃ s, (VG.Proof.MlDsa.Sign.matrixSignMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs))
      (304 + 8 + 8 + 16)).pre s :=
    let ⟨s, h⟩ := detMatrix_sat hp (st := 336) (.inr rfl)
    ⟨s, h⟩
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forwardIns (name := name) (wrap_ins (d := d) hI))
  show VerifiedScrubbed target _
    (VG.Proof.MlDsa.Sign.matrixSignMessageDetContractK p keep ((X86_64.abi.withConsts K0).withFns (x :: xs)) (304 + 8 + 8 + 16)) 32
  rw [hK] at hV hsat ⊢
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
  exact goVerifiedScrubbedForwardConstsFnsFacts (lm := lm) (stack := 304) (bytes := 8) (name := name) lv hV
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (wrap_spSafe hsp) (wrap_depth hd) hlv
    (mxSame_of_noLoad hmx) (by rw [wrap_inames]; exact hin) hfp hL hsat rfl (by decide) (by decide)

/-- `signMessageDeterministic44_scrubbed`, with what it leaves in `scratch`. -/
theorem signMessageDeterministic44_scrubbedK (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded name)
      (Proof.MlDsa.Sign.signMessageDetContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .encoded 0) ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .encoded (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (key := .encoded) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  exact detFramedK (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .encoded 0) (List.mem_cons_self ..) (vlevel v V) (signMessageDet_verifiedK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..) hsp hd) hsp hd
    (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) .encoded hs.1) (by rw [signMessage_inames (spongeOf_side v V)]; exact hs.2)

/-- `Spec.MlDsa.signMessageDeterministic44Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic44_scrubbed (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded name)
      ((Spec.MlDsa.signMessageDeterministic44Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 :=
  (signMessageDeterministic44_scrubbedK v V d name).post_mono id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.signMessageDeterministic44Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem signMessageDeterministic44_public (v : ArithImpl) (V : Variant) (d name : String) :
    (Spec.MlDsa.signMessageDeterministicScratchOut Spec.MlDsa.mlDsa44).Of ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44))
      (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded name)
      ((Spec.MlDsa.signMessageDeterministic44Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) :=
  Proof.MlDsa.Sign.signMessageDet_public (signMessageDeterministic44_scrubbedK v V d name).verified

theorem signMessageDeterministic44_spSafe (v : ArithImpl) (V : Variant) (d name : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .encoded name).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .encoded))))

/-- `matrixSignMessageDeterministic44_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSignMessageDeterministic44_scrubbedK (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix name)
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK Spec.MlDsa.mlDsa44 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .matrix) ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .matrix (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (key := .matrix) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  exact detMatrixFramedK (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa44 .matrix) (List.mem_cons_self ..) (vlevel v V) (signMessageDetMatrix_verifiedK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..) hsp hd) hsp hd
    (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) .matrix hs.1) (by rw [signMessage_inames (spongeOf_side v V)]; exact hs.2)

/-- `Spec.MlDsa.matrixSignMessageDeterministic44Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem matrixSignMessageDeterministic44_scrubbed (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix name)
      ((Spec.MlDsa.matrixSignMessageDeterministic44Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 :=
  (matrixSignMessageDeterministic44_scrubbedK v V d name).post_mono id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSignMessageDeterministic44Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSignMessageDeterministic44_public (v : ArithImpl) (V : Variant) (d name : String) :
    (Spec.MlDsa.matrixSignMessageDeterministicScratchOut Spec.MlDsa.mlDsa44).Of ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44))
      (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix name)
      ((Spec.MlDsa.matrixSignMessageDeterministic44Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public (matrixSignMessageDeterministic44_scrubbedK v V d name).verified

theorem matrixSignMessageDeterministic44_spSafe (v : ArithImpl) (V : Variant) (d name : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 .matrix name).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) .matrix))))

/-- `signMessageDeterministic65_scrubbed`, with what it leaves in `scratch`. -/
theorem signMessageDeterministic65_scrubbedK (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded name)
      (Proof.MlDsa.Sign.signMessageDetContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .encoded 0) ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .encoded (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (key := .encoded) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  exact detFramedK (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .encoded 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (vlevel v V) (signMessageDet_verifiedK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hsp hd) hsp hd
    (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) .encoded hs.1) (by rw [signMessage_inames (spongeOf_side v V)]; exact hs.2)

/-- `Spec.MlDsa.signMessageDeterministic65Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic65_scrubbed (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded name)
      ((Spec.MlDsa.signMessageDeterministic65Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 :=
  (signMessageDeterministic65_scrubbedK v V d name).post_mono id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.signMessageDeterministic65Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem signMessageDeterministic65_public (v : ArithImpl) (V : Variant) (d name : String) :
    (Spec.MlDsa.signMessageDeterministicScratchOut Spec.MlDsa.mlDsa65).Of ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65))
      (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded name)
      ((Spec.MlDsa.signMessageDeterministic65Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) :=
  Proof.MlDsa.Sign.signMessageDet_public (signMessageDeterministic65_scrubbedK v V d name).verified

theorem signMessageDeterministic65_spSafe (v : ArithImpl) (V : Variant) (d name : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .encoded name).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .encoded))))

/-- `matrixSignMessageDeterministic65_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSignMessageDeterministic65_scrubbedK (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix name)
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK Spec.MlDsa.mlDsa65 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .matrix) ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .matrix (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (key := .matrix) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  exact detMatrixFramedK (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa65 .matrix) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (vlevel v V) (signMessageDetMatrix_verifiedK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hsp hd) hsp hd
    (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) .matrix hs.1) (by rw [signMessage_inames (spongeOf_side v V)]; exact hs.2)

/-- `Spec.MlDsa.matrixSignMessageDeterministic65Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem matrixSignMessageDeterministic65_scrubbed (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix name)
      ((Spec.MlDsa.matrixSignMessageDeterministic65Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 :=
  (matrixSignMessageDeterministic65_scrubbedK v V d name).post_mono id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSignMessageDeterministic65Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSignMessageDeterministic65_public (v : ArithImpl) (V : Variant) (d name : String) :
    (Spec.MlDsa.matrixSignMessageDeterministicScratchOut Spec.MlDsa.mlDsa65).Of ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65))
      (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix name)
      ((Spec.MlDsa.matrixSignMessageDeterministic65Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public (matrixSignMessageDeterministic65_scrubbedK v V d name).verified

theorem matrixSignMessageDeterministic65_spSafe (v : ArithImpl) (V : Variant) (d name : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 .matrix name).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) .matrix))))

/-- `signMessageDeterministic87_scrubbed`, with what it leaves in `scratch`. -/
theorem signMessageDeterministic87_scrubbedK (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded name)
      (Proof.MlDsa.Sign.signMessageDetContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .encoded 0) ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .encoded (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (key := .encoded) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  exact detFramedK (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .encoded 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (vlevel v V) (signMessageDet_verifiedK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd) hsp hd
    (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) .encoded hs.1) (by rw [signMessage_inames (spongeOf_side v V)]; exact hs.2)

/-- `Spec.MlDsa.signMessageDeterministic87Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic87_scrubbed (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded name)
      ((Spec.MlDsa.signMessageDeterministic87Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 :=
  (signMessageDeterministic87_scrubbedK v V d name).post_mono id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.signMessageDeterministic87Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem signMessageDeterministic87_public (v : ArithImpl) (V : Variant) (d name : String) :
    (Spec.MlDsa.signMessageDeterministicScratchOut Spec.MlDsa.mlDsa87).Of ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87))
      (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded name)
      ((Spec.MlDsa.signMessageDeterministic87Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) :=
  Proof.MlDsa.Sign.signMessageDet_public (signMessageDeterministic87_scrubbedK v V d name).verified

theorem signMessageDeterministic87_spSafe (v : ArithImpl) (V : Variant) (d name : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .encoded name).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .encoded))))

/-- `matrixSignMessageDeterministic87_scrubbed`, with what it leaves in `scratch`. -/
theorem matrixSignMessageDeterministic87_scrubbedK (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix name)
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK Spec.MlDsa.mlDsa87 (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .matrix) ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .matrix (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (key := .matrix) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  exact detMatrixFramedK (Proof.MlDsa.X86_64.Message.keepMsg Spec.MlDsa.mlDsa87 .matrix) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (vlevel v V) (signMessageDetMatrix_verifiedK (spongeOf_ok v V) (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd) hsp hd
    (signMessage_ins (spongeOf_side v V) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) .matrix hs.1) (by rw [signMessage_inames (spongeOf_side v V)]; exact hs.2)

/-- `Spec.MlDsa.matrixSignMessageDeterministic87Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem matrixSignMessageDeterministic87_scrubbed (v : ArithImpl) (V : Variant) (d name : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix name)
      ((Spec.MlDsa.matrixSignMessageDeterministic87Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 :=
  (matrixSignMessageDeterministic87_scrubbedK v V d name).post_mono id fun _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `Spec.MlDsa.matrixSignMessageDeterministic87Api`'s function as emitted over `v` leaves in `scratch` is public. -/
theorem matrixSignMessageDeterministic87_public (v : ArithImpl) (V : Variant) (d name : String) :
    (Spec.MlDsa.matrixSignMessageDeterministicScratchOut Spec.MlDsa.mlDsa87).Of ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87))
      (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix name)
      ((Spec.MlDsa.matrixSignMessageDeterministic87Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public (matrixSignMessageDeterministic87_scrubbedK v V d name).verified

theorem matrixSignMessageDeterministic87_spSafe (v : ArithImpl) (V : Variant) (d name : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 .matrix name).all
      (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (spongeOf_ok v V) (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) .matrix))))

end VG.Proof.MlDsa.X86_64.DetScrub
