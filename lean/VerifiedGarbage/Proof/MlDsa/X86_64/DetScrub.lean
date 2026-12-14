module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Deterministic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignVerified
public import VerifiedGarbage.Proof.MlDsa.X86_64.SignScrub
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.ExternalMu
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignPre
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.X86_64.Scrub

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

theorem hed_apply {k L W : Nat} {α : Type} (f : Curry ((hedSig k L W).words abi.ptrBits) α)
    (a b c d e g h i : BitVec 64) :
    Curry.apply _ f [a, b, c, d, e, g, h, i] = f a b (c.setWidth 64) d (e.setWidth 64) g h i := rfl

theorem det_apply {k L W : Nat} {α : Type} (f : Curry ((detSig k L W).words abi.ptrBits) α)
    (a b c d e g h : BitVec 64) :
    Curry.apply _ f [a, b, c, d, e, g, h] = f a b (c.setWidth 64) d (e.setWidth 64) g h := rfl

/-- A state satisfying the deterministic contract's precondition. -/
def detSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x3000 | .rcx => 0x3100 | .r9 => 0x4000 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x8000A then 0x01 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80008, 8⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩]

theorem det_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (signMessageDeterministicContract p X86_64.abi 336).pre s := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
      List.range, List.range.loop] [detSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using detSat mlDsa44
  · sig_implies_sat [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
      List.range, List.range.loop] [detSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using detSat mlDsa65
  · sig_implies_sat [signMessageDeterministicContract, signMessageDeterministicSig, X86_64.abi, X86_64.argRegs,
      List.range, List.range.loop] [detSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using detSat mlDsa87

/-! ## Verified -/

/-- The deterministic `sign_message`, calling a signing function on `μ` that
calls the functions `x :: xs` by their addresses. -/
theorem signMessageDet_verifiedF {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage n c p 0).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage n c p 0).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage n c p 0))
      (signMessageDeterministicContract p (X86_64.abi.withFns (x :: xs)) 336) := by
  refine Det.verified (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) (stack := 272)
    (signMessage_verifiedF hS hp) hsp hd (by decide) ?_ ?_ ?_ ?_
  · intro vs z m m' hl _ _ _
    match vs, hl with
    | [_, _, _, _, _, _, _], _ => trivial
  · intro vs z m m' m₁ m₂ r hl hb hz hb' hq
    match vs, hl with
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
      dsimp only [Abi.withFns, X86_64.abi] at hq ⊢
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
    match vs, hl with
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
  · obtain ⟨s, hs⟩ := det_sat hp
    exact ⟨s, hs⟩

/-- The deterministic `sign_message_prepared`, calling a signing function on
`μ` that calls the functions `x :: xs` by their addresses. -/
theorem signMessageDetPrepared_verifiedF {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsat8 : ∃ s, (preparedSignMessageContract p X86_64.abi 272).pre s)
    (hsat : ∃ s, (preparedSignMessageDeterministicContract p X86_64.abi 336).pre s)
    (hsp : (signMessage n c p 1).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage n c p 1).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage n c p 1))
      (preparedSignMessageDeterministicContract p (X86_64.abi.withFns (x :: xs)) 336) := by
  have hl : p.skLen ≤ preparedSecretKeyBytes p := by
    simp only [preparedSecretKeyBytes]; omega_using []
  refine Det.verified (k := preparedSecretKeyBytes p) (L := p.sigLen) (W := messageScratchWords p) (stack := 272)
    (signMessagePrepared_verifiedF hS hp hsat8) hsp hd (by decide) ?_ ?_ ?_ ?_
  · intro vs z m m' hl' hb _ hq
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact Sign.prepared_congr (Scrub.bytesAt_of (Nat.le_refl _) hb.1) hq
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
      dsimp only [Abi.withFns, X86_64.abi] at hq ⊢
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
      show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen) (Spec.Sha3.bytesAt m' msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m' ctx (cl.setWidth 64).toNat) (Spec.Sha3.bytesAt m' z 32) =
        signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 64).toNat)
          (Spec.Sha3.bytesAt m ctx (cl.setWidth 64).toNat) deterministicRnd
      simp only [BitVec.setWidth_eq, e1, e2, e3, zero_rnd hz]
  · obtain ⟨s, hs⟩ := hsat
    exact ⟨s, hs⟩

/-! ## Satisfiable with a prepared key -/

open VG.Proof.MlDsa.X86_64.Message (runSat_pre patch patch_bytes patch_readW) in
open VG.Proof.MlDsa.X86_64.Verify (PrimsOk) in
open VG.Proof.MlDsa.X86_64.Verify.Prepare (prepareSecret_correct) in
open VG.Impl.MlDsa.X86_64.Verify (Prims) in
/-- With a prepared key, the deterministic contract can be met. -/
theorem detPrepared_sat {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ∃ s, (preparedSignMessageDeterministicContract p X86_64.abi 336).pre s := by
  have hsz : p.skLen < 0x10000 ∧ preparedSecretKeyBytes p < 0x7000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨_, s', _, _, _, hk⟩ := prepareSecret_correct C hp _ (runSat_pre hsz.1 (by omega_using [hsz]))
  let st : State :=
    { gpr := fun r => match r with
        | .rdi => 0x1000 | .rsi => 0xA000 | .rcx => 0xA100 | .r9 => 0xB000 | .rsp => 0x80000
        | _ => 0
      cf := none, zf := none, sf := none, of := none
      mem := patch s'.mem 0x80008 0x80010 fun a => if a = 0x8000A then 0x01 else 0
      rd := [⟨0x1000, preparedSecretKeyBytes p⟩, ⟨0xA000, 0⟩, ⟨0xA100, 0⟩, ⟨0x80008, 8⟩]
      wr := [⟨0xB000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩] }
  have hk' : PreparedSecretKey p st.mem 0x1000 :=
    Sign.prepared_congr (patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hsz]) (by decide)) hk
  refine ⟨st, ?_⟩
  have a0 : stackArg st 0 = 0x10000 := by
    rw [stackArg, show stackArgAddr st 0 = 0x80008 from rfl]
    exact (patch_readW (by decide) (by decide) (by decide)).trans (by decide)
  have b0 : stackArgAddr st 0 = 0x80008 := rfl
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [preparedSignMessageDeterministicContract, preparedSignMessageDeterministicSig, X86_64.abi,
      X86_64.argRegs, List.range, List.range.loop] <;> sig_and_intros <;> (try simp only [a0, b0])
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-! ## The cleanup -/

theorem detOut (p : Params) (stack : Nat) :
    PostOut (signMessageDeterministicContract p X86_64.abi stack) 32 :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have e := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86_64.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86_64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            deterministicRnd) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem detPreparedOut (p : Params) (stack : Nat) :
    PostOut (preparedSignMessageDeterministicContract p X86_64.abi stack) 32 :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have e := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86_64.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86_64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            deterministicRnd) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem wrap_ins {k : Nat} {d : String} {c : Prog isa} (hc : c.allInstrs (Ins k) = true) :
    (Impl.MlDsa.X86_64.Deterministic.wrap d c).allInstrs (Ins k) = true := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, Impl.MlDsa.X86_64.Deterministic.setup, Code.allInstrs, hc,
    Bool.and_true]
  rfl

theorem wrap_inames {d : String} {c : Prog isa} :
    UpperLock.inames (Impl.MlDsa.X86_64.Deterministic.wrap d c) = UpperLock.inames c := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, UpperLock.inames, List.nil_append]

theorem wrap_depth {d : String} {c : Prog isa} (hc : c.x86_64Depth ≤ 272) :
    (Impl.MlDsa.X86_64.Deterministic.wrap d c).x86_64Depth ≤ 336 := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, Code.x86_64Depth, Instr.frameBytes, Nat.zero_max]
  exact Nat.add_le_add_right (Nat.add_le_add_right hc 8) 56

theorem wrap_spSafe {d : String} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (Impl.MlDsa.X86_64.Deterministic.wrap d c).all (fun i => !isa.writesSp i) = true := by
  simp only [Impl.MlDsa.X86_64.Deterministic.wrap, Impl.MlDsa.X86_64.Deterministic.setup, Code.all, h,
    Bool.and_true]
  rfl

/-- `Spec.MlDsa.signMessageDeterministic44Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic44_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 0)
      ((Spec.MlDsa.signMessageDeterministic44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) 0 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 0 (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (flag := 0) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  exact verifiedScrubbedAllFns (vlevel v V) (signMessageDet_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..) hsp hd)
    (PostOut.withFns (detOut Spec.MlDsa.mlDsa44 _)) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2)

theorem signMessageDeterministic44_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 0).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 0))

/-- `Spec.MlDsa.preparedSignMessageDeterministic44Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic44_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 1)
      ((Spec.MlDsa.preparedSignMessageDeterministic44Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) 1 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 1 (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (flag := 1) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  exact verifiedScrubbedAllFns (vlevel v V) (signMessageDetPrepared_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..)
      (Proof.MlDsa.X86_64.Message.signPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_self ..))
      (detPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_self ..)) hsp hd)
    (PostOut.withFns (detPreparedOut Spec.MlDsa.mlDsa44 _)) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2)

theorem preparedSignMessageDeterministic44_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 1).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 1))

/-- `Spec.MlDsa.signMessageDeterministic65Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic65_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 0)
      ((Spec.MlDsa.signMessageDeterministic65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) 0 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 0 (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (flag := 0) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  exact verifiedScrubbedAllFns (vlevel v V) (signMessageDet_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hsp hd)
    (PostOut.withFns (detOut Spec.MlDsa.mlDsa65 _)) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2)

theorem signMessageDeterministic65_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 0).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 0))

/-- `Spec.MlDsa.preparedSignMessageDeterministic65Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic65_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 1)
      ((Spec.MlDsa.preparedSignMessageDeterministic65Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) 1 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 1 (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (flag := 1) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  exact verifiedScrubbedAllFns (vlevel v V) (signMessageDetPrepared_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (Proof.MlDsa.X86_64.Message.signPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (detPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd)
    (PostOut.withFns (detPreparedOut Spec.MlDsa.mlDsa65 _)) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2)

theorem preparedSignMessageDeterministic65_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 1).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 1))

/-- `Spec.MlDsa.signMessageDeterministic87Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic87_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 0)
      ((Spec.MlDsa.signMessageDeterministic87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) 0 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 0 (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (flag := 0) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  exact verifiedScrubbedAllFns (vlevel v V) (signMessageDet_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd)
    (PostOut.withFns (detOut Spec.MlDsa.mlDsa87 _)) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2)

theorem signMessageDeterministic87_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 0).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 0))

/-- `Spec.MlDsa.preparedSignMessageDeterministic87Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic87_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 1)
      ((Spec.MlDsa.preparedSignMessageDeterministic87Api).contract (X86_64.abi.withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) 1 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 1 (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (flag := 1) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  exact verifiedScrubbedAllFns (vlevel v V) (signMessageDetPrepared_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (Proof.MlDsa.X86_64.Message.signPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (detPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hsp hd)
    (PostOut.withFns (detPreparedOut Spec.MlDsa.mlDsa87 _)) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2)

theorem preparedSignMessageDeterministic87_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 1).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 1))

end VG.Proof.MlDsa.X86_64.DetScrub
