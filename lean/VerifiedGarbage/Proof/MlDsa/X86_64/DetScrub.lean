module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Deterministic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignVerified
public import VerifiedGarbage.Proof.MlDsa.X86_64.SignScrub
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.ExternalMu
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignPre
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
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

/-- A state satisfying the deterministic contract's precondition: the table
of zero bytes at `0x90000`. -/
def detSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x3000 | .rcx => 0x3100 | .r9 => 0x4000 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x8000A then 0x01 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80008, 8⟩, ⟨0x90000, 8 * 4⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩]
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

theorem det_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (signMessageDeterministicContract p (X86_64.abi.withConsts K0) 304).pre s := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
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
  all_goals rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-- `det_sat`, with the stack of the frame that saves `rbp`. -/
theorem det_sat336 {p : Params} (hp : p ∈ params) :
    ∃ s, (signMessageDeterministicContract p (X86_64.abi.withConsts K0) 336).pre s := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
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
  all_goals rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-! ## The calling convention with the table of zero bytes -/

/-- The calling convention with the table of zero bytes and the functions
`x :: xs` of public address is one the cleanup takes, as `scrubAbi_fns`. -/
theorem scrubAbi_fnsC (x : String) (xs : List String) :
    ScrubAbi ((abi.withConsts K0).withFns (x :: xs)) :=
  let h := ScrubAbi.consts K0
  ⟨h.ptrBits, h.reserved, h.wr, h.wf, fun _ _ hp => h.pub _ _ hp.1, h.mem, h.ret, h.rdSub, h.argsLen, h.args,
    h.argRo, h.argArea, h.wfAbi⟩

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {x : String} {xs : List String}

/-- `verifiedScrubbedAllFns`, under the calling convention with the table of zero bytes. -/
theorem verifiedScrubbedAllFnsC {lm : Nat} {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract ((abi.withConsts K0).withFns (x :: xs)) pre post wa stack leak))
    (hpost : PostOut (sig.contract ((abi.withConsts K0).withFns (x :: xs)) pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs)
    (hb : sig.retBits 64 = rb := by rfl) (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (scrubAll v rb stack c (lm := lm)) (sig.contract ((abi.withConsts K0).withFns (x :: xs)) pre post wa stack leak)
      rb := by
  subst hb
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  simp only [litSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hl
  have hcv' : ∀ b ∈ chunksA stack, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  have hlv' : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hlv) i hi
  let ks := wipeKs (chunksA stack)
  have hres : ResOk c (sig.contract ((abi.withConsts K0).withFns (x :: xs)) pre post wa stack leak) stack ks (chunksA stack) := by
    show ResOk c _ stack (wipeKs (chunksA stack)) (chunksA stack)
    rw [wipeKs_eq]
    exact RScrub.resOk_allC _ _ (fun b hb => (of_decide_eq_true (List.all_eq_true.mp hl'.1.2 b hb)).2.2)
      hl'.1.1.2
  have ht : TailOk (sig.retBits 64) xregs (psOf ks) (gsAll ks) ks :=
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs]
      gsOk := fun q hq => by
        unfold gsAll at hq; split at hq
        · exact hq
        · exact List.mem_of_mem_erase hq
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll ks → q ∉ psOf ks → ∀ i ∈ instrs c,
      Taint.clobbers i q = false := fun q hq hg hp =>
    ((gsAll_cover ks q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have key := Verified.scrubM (f := .avx) (lm := lm) (scrubAbi_fnsC x xs) h (SpSafe.of_all hsp) hd
    hcs hst hcv' hlv' (fun _ => hmx) hrb hpost hres ht (.inl mem_xregs)
    (fun _ => mem_xregs) (fun _ _ e => absurd e (by decide)) hgk
  exact VerifiedScrubbed.kSeq key.1 (key.2 fun s₁ s₂ hp n hn => (contract_pub hp).2 n (hin n hn))
    (fun ty _ h => by cases ty <;> cases h) hpost

end

/-! ## Verified -/

/-- The deterministic `sign_message`, calling a signing function on `μ` that
calls the functions `x :: xs` by their addresses. -/
theorem signMessageDet_verifiedF {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage n c p 0).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage n c p 0).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage n c p 0))
      (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) := by
  refine Det.verified (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) (stack := 272)
    (signMessage_verifiedF hS hp) (SpSafe.of_all hsp) hd (by decide) ?_ ?_ ?_ ?_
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
    (hsat : ∃ s, (preparedSignMessageDeterministicContract p (X86_64.abi.withConsts K0) 304).pre s)
    (hsp : (signMessage n c p 1).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage n c p 1).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Deterministic.wrap d (signMessage n c p 1))
      (preparedSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) := by
  have hl : p.skLen ≤ preparedSecretKeyBytes p := by
    simp only [preparedSecretKeyBytes]; omega_using []
  refine Det.verified (k := preparedSecretKeyBytes p) (L := p.sigLen) (W := messageScratchWords p) (stack := 272)
    (signMessagePrepared_verifiedF hS hp hsat8) (SpSafe.of_all hsp) hd (by decide) ?_ ?_ ?_ ?_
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
    ∃ s, (preparedSignMessageDeterministicContract p (X86_64.abi.withConsts K0) 304).pre s := by
  have hsz : p.skLen < 0x10000 ∧ preparedSecretKeyBytes p < 0x7000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨_, s', _, _, _, hk⟩ := prepareSecret_correct C hp _ (runSat_pre hsz.1 (by omega_using [hsz]))
  let st : State :=
    { gpr := fun r => match r with
        | .rdi => 0x1000 | .rsi => 0xA000 | .rcx => 0xA100 | .r9 => 0xB000 | .rsp => 0x80000
        | _ => 0
      cf := none, zf := none, sf := none, of := none
      mem := patch s'.mem 0x80008 0x90040 fun a => if a = 0x8000A then 0x01 else 0
      rd := [⟨0x1000, preparedSecretKeyBytes p⟩, ⟨0xA000, 0⟩, ⟨0xA100, 0⟩, ⟨0x80008, 8⟩, ⟨0x90000, 8 * 4⟩]
      wr := [⟨0xB000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩]
      syms := fun _ => 0x90000 }
  let st0 : State := { st with rd := [⟨0x1000, preparedSecretKeyBytes p⟩, ⟨0xA000, 0⟩, ⟨0xA100, 0⟩, ⟨0x80008, 8⟩] }
  have hst0 : stripConsts K0 st = st0 := rfl
  have hk' : PreparedSecretKey p st0.mem 0x1000 :=
    Sign.prepared_congr (patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hsz]) (by decide)) hk
  refine ⟨st, pre_consts.mpr ⟨?_, constsOk_zero rfl rfl (fun i hi => ?_) ?_ ?_⟩⟩
  rotate_left
  · show patch s'.mem 0x80008 0x90040 (fun a => if a = 0x8000A then 0x01 else 0) (0x90000 + BitVec.ofNat 64 i) = 0
    have he : ((0x90000 : Addr) + BitVec.ofNat 64 i).toNat = 0x90000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]),
        show (0x90000 : Addr).toNat = 0x90000 from rfl]
      omega_using [hi]
    simp only [patch, he, show 0x80008 ≤ 0x90000 + i by omega_using [], show 0x90000 + i < 0x90040 by omega_using [hi],
      and_self, ite_true]
    exact ite_eq_right_iff.mpr fun h => absurd h (zero_ne i hi)
  · intro r hr
    change r ∈ ([⟨0xB000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩] : List Region) at hr
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp hr
    rcases hp with rfl | rfl | rfl
    all_goals rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · intro r hr
    change r ∈ ([⟨0x80000, 8⟩, ⟨0x80000 - BitVec.ofNat 64 304, 304⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  rw [hst0]
  have a0 : stackArg st0 0 = 0x10000 := by
    rw [stackArg, show stackArgAddr st0 0 = 0x80008 from rfl]
    exact (patch_readW (by decide) (by decide) (by decide)).trans (by decide)
  have b0 : stackArgAddr st0 0 = 0x80008 := rfl
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [preparedSignMessageDeterministicContract, preparedSignMessageDeterministicSig, X86_64.abi,
      X86_64.argRegs, List.range, List.range.loop] <;> sig_and_intros <;> (try simp only [a0, b0])
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

open VG.Proof.MlDsa.X86_64.Message (runSat_pre patch patch_bytes patch_readW) in
open VG.Proof.MlDsa.X86_64.Verify (PrimsOk) in
open VG.Proof.MlDsa.X86_64.Verify.Prepare (prepareSecret_correct) in
open VG.Impl.MlDsa.X86_64.Verify (Prims) in
/-- `detPrepared_sat`, with the stack of the frame that saves `rbp`. -/
theorem detPrepared_sat336 {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ∃ s, (preparedSignMessageDeterministicContract p (X86_64.abi.withConsts K0) 336).pre s := by
  have hsz : p.skLen < 0x10000 ∧ preparedSecretKeyBytes p < 0x7000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨_, s', _, _, _, hk⟩ := prepareSecret_correct C hp _ (runSat_pre hsz.1 (by omega_using [hsz]))
  let st : State :=
    { gpr := fun r => match r with
        | .rdi => 0x1000 | .rsi => 0xA000 | .rcx => 0xA100 | .r9 => 0xB000 | .rsp => 0x80000
        | _ => 0
      cf := none, zf := none, sf := none, of := none
      mem := patch s'.mem 0x80008 0x90040 fun a => if a = 0x8000A then 0x01 else 0
      rd := [⟨0x1000, preparedSecretKeyBytes p⟩, ⟨0xA000, 0⟩, ⟨0xA100, 0⟩, ⟨0x80008, 8⟩, ⟨0x90000, 8 * 4⟩]
      wr := [⟨0xB000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩]
      syms := fun _ => 0x90000 }
  let st0 : State := { st with rd := [⟨0x1000, preparedSecretKeyBytes p⟩, ⟨0xA000, 0⟩, ⟨0xA100, 0⟩, ⟨0x80008, 8⟩] }
  have hst0 : stripConsts K0 st = st0 := rfl
  have hk' : PreparedSecretKey p st0.mem 0x1000 :=
    Sign.prepared_congr (patch_bytes (by simp only [BitVec.reduceToNat]; omega_using [hsz]) (by decide)) hk
  refine ⟨st, pre_consts.mpr ⟨?_, constsOk_zero rfl rfl (fun i hi => ?_) ?_ ?_⟩⟩
  rotate_left
  · show patch s'.mem 0x80008 0x90040 (fun a => if a = 0x8000A then 0x01 else 0) (0x90000 + BitVec.ofNat 64 i) = 0
    have he : ((0x90000 : Addr) + BitVec.ofNat 64 i).toNat = 0x90000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]),
        show (0x90000 : Addr).toNat = 0x90000 from rfl]
      omega_using [hi]
    simp only [patch, he, show 0x80008 ≤ 0x90000 + i by omega_using [], show 0x90000 + i < 0x90040 by omega_using [hi],
      and_self, ite_true]
    exact ite_eq_right_iff.mpr fun h => absurd h (zero_ne i hi)
  · intro r hr
    change r ∈ ([⟨0xB000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩] : List Region) at hr
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp hr
    rcases hp with rfl | rfl | rfl
    all_goals rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · intro r hr
    change r ∈ ([⟨0x80000, 8⟩, ⟨0x80000 - BitVec.ofNat 64 336, 336⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  rw [hst0]
  have a0 : stackArg st0 0 = 0x10000 := by
    rw [stackArg, show stackArgAddr st0 0 = 0x80008 from rfl]
    exact (patch_readW (by decide) (by decide) (by decide)).trans (by decide)
  have b0 : stackArgAddr st0 0 = 0x80008 := rfl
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

theorem detOut (p : Params) (stack : Nat) {x : String} {xs : List String} :
    PostOut (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) stack) 32 :=
  postOut_of_local (scrubAbi_fnsC x xs) fun vs m m₁ m₂ r hlen hb h => by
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

theorem detPreparedOut (p : Params) (stack : Nat) {x : String} {xs : List String} :
    PostOut (preparedSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) stack) 32 :=
  postOut_of_local (scrubAbi_fnsC x xs) fun vs m m₁ m₂ r hlen hb h => by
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

/-! ## In the frame that saves `rbp`

Each deterministic function as emitted saves `rbp` and copies its stack
argument (`Impl.Save.X86_64.withSaveArgs`), so that a stack walk from inside
it, or from inside the functions it calls, goes on to its caller. Its
contract has the frame's 32 bytes more stack. -/

section
variable {cs : List (String × List (BitVec 64))} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
  {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- `contract_withFns` under the calling convention with the tables of
constants `cs`. -/
theorem contract_withFnsC {x : String} {xs : List String} {n : Nat} :
    sig.contract ((abiC cs).withFns (x :: xs)) pre post wa n leak =
      (sig.contract (abiC cs) pre post wa n leak).andPub (fnsAgree (x :: xs)) := by
  have ha : ((abiC cs).withFns (x :: xs)).args = (abiC cs).args := rfl
  have e : ∀ k₁ k₂ : Contract isa, k₁.pre = k₂.pre → k₁.post = k₂.post → k₁.pub = k₂.pub →
      k₁.retExt = k₂.retExt → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂ h₃ h₄; cases k₁; cases k₂; cases h₁; cases h₂; cases h₃; cases h₄; rfl
  refine e _ _ rfl rfl ?_ rfl
  funext s₁ s₂
  dsimp only [Sig.contract, Contract.andPub]
  rw [ha, show List.map (fun w => ArgWord.bits ((abiC cs).withFns (x :: xs)).ptrBits w)
      (sig.words ((abiC cs).withFns (x :: xs)).ptrBits) = List.map (fun w => ArgWord.bits (abiC cs).ptrBits w)
      (sig.words (abiC cs).ptrBits) from rfl]
  split
  · exact propext ⟨False.elim, fun h => h.1⟩
  · cases leak
    · exact propext ⟨fun ⟨⟨a, q⟩, c⟩ => ⟨⟨a, c⟩, q⟩, fun ⟨⟨a, c⟩, q⟩ => ⟨⟨a, q⟩, c⟩⟩
    · exact propext ⟨fun ⟨⟨⟨a, q⟩, l⟩, c⟩ => ⟨⟨⟨a, l⟩, c⟩, q⟩, fun ⟨⟨⟨a, l⟩, c⟩, q⟩ => ⟨⟨⟨a, q⟩, l⟩, c⟩⟩

/-- `VerifiedScrubbed.saveArgsFns` under the calling convention with the
tables of constants `cs` (`VerifiedScrubbed.saveArgsPQC`). -/
theorem saveArgsFnsC {x : String} {xs : List String} {stack b : Nat} {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract ((abiC cs).withFns (x :: xs)) pre post wa stack leak) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : PreLocalA sig pre) (hpost : PostLocalP sig pre post)
    {rb' : Nat} (hpostOut : PostOut (sig.contract (abiC cs) pre post wa (stack + b + 8) leak) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs)
    (hsat : ∃ s, (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s)
    (hst : stack + b + 16 ≤ 2 ^ 64) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack sig) c)
      (sig.contract ((abiC cs).withFns (x :: xs)) pre post wa (stack + b + 8) leak) rb := by
  rw [contract_withFnsC] at h ⊢
  rw [← Contract.andPQ_true] at h ⊢
  exact VerifiedScrubbed.saveArgsPQC ((symsOnly_fnsAgree _).argsOnly sig) h hk hm hb hsp hd hpre hpost
    (postOut_andPQ hpostOut) hleak (fun _ _ _ _ hp n hn => hp.2 n (hin n hn))
    (let ⟨s, hs⟩ := hsat; ⟨s, hs, trivial⟩) hst

end

theorem detOutC (p : Params) (stack : Nat) :
    PostOut (signMessageDeterministicContract p (X86_64.abi.withConsts K0) stack) 32 :=
  postOut_of_local (ScrubAbi.consts K0) fun vs m m₁ m₂ r hlen hb h => by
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

theorem detPreparedOutC (p : Params) (stack : Nat) :
    PostOut (preparedSignMessageDeterministicContract p (X86_64.abi.withConsts K0) stack) 32 :=
  postOut_of_local (ScrubAbi.consts K0) fun vs m m₁ m₂ r hlen hb h => by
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

/-- The deterministic `sign_message` in the frame that saves `rbp` and copies its stack argument. -/
theorem det_saved {p : Params} {x : String} {xs : List String} {v : VecLevel} {c : Prog isa} {lm : Nat}
    (h : VerifiedScrubbed target (scrubAll v 32 304 c lm)
      (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) 32)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 304)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs)
    (hsat : ∃ s, (signMessageDeterministicContract p (X86_64.abi.withConsts K0) 336).pre s) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs 24 1 (scrubAll v 32 304 c lm))
      (signMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 336) 32 := by
  refine saveArgsFnsC (cs := K0) (sig := signMessageDeterministicSig p) (b := 24) (stack := 304) h
    (by show 6 ≤ 7; decide) (by show 0 < 1; decide) (by show 8 * 1 + 8 ≤ 24 ∧ _; decide)
    (scrubKs_spSafe hsp) (scrubKs_depth_of hd (by decide))
    (PreLocalA.const fun vs _ m₂ _ => (congrFun (Curry.apply_const (fun _ => True) _ vs) m₂).mpr trivial)
    (fun vs m₁ m₂ m' r hl _ hb _ h => ?_) (detOutC p 336) (fun vs m₁ m₂ hl _ hb _ => ?_)
    (fun n hn => by unfold scrubAll at hn; rw [scrubKs_inames_eq] at hn; exact hin n hn) hsat (by decide)
  · match vs, hl with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : (match formatMessage (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ msg ml.toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₁ sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m₁ sk p.skLen) M' deterministicRnd) r
            (Spec.Sha3.bytesAt m' sig p.sigLen)) := h
      show (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m₂ sk p.skLen) M' deterministicRnd) r
            (Spec.Sha3.bytesAt m' sig p.sigLen))
      rw [Scrub.bytesAt_of (Nat.le_refl _) hb.1, Scrub.bytesAt_of (Nat.le_refl _) hb.2.1,
        Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1, Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h'
  · match vs, hl with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
          (Spec.Sha3.bytesAt m₁ ctx cl.toNat) deterministicRnd =
        signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
          (Spec.Sha3.bytesAt m₂ ctx cl.toNat) deterministicRnd
      rw [Scrub.bytesAt_of (Nat.le_refl _) hb.1, Scrub.bytesAt_of (Nat.le_refl _) hb.2.1,
        Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1]

/-- The deterministic `sign_message_prepared` in the frame that saves `rbp` and copies its stack
argument. -/
theorem detPrepared_saved {p : Params} {x : String} {xs : List String} {v : VecLevel} {c : Prog isa} {lm : Nat}
    (h : VerifiedScrubbed target (scrubAll v 32 304 c lm)
      (preparedSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 304) 32)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ 304)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs)
    (hsat : ∃ s, (preparedSignMessageDeterministicContract p (X86_64.abi.withConsts K0) 336).pre s) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs 24 1 (scrubAll v 32 304 c lm))
      (preparedSignMessageDeterministicContract p ((X86_64.abi.withConsts K0).withFns (x :: xs)) 336) 32 := by
  have hsk : p.skLen ≤ preparedSecretKeyBytes p := by unfold preparedSecretKeyBytes; omega
  refine saveArgsFnsC (cs := K0) (sig := preparedSignMessageDeterministicSig p) (b := 24) (stack := 304) h
    (by show 6 ≤ 7; decide) (by show 0 < 1; decide) (by show 8 * 1 + 8 ≤ 24 ∧ _; decide)
    (scrubKs_spSafe hsp) (scrubKs_depth_of hd (by decide)) (fun vs m₁ m₂ hl hb _ h => ?_)
    (fun vs m₁ m₂ m' r hl _ hb _ h => ?_) (detPreparedOutC p 336) (fun vs m₁ m₂ hl _ hb _ => ?_)
    (fun n hn => by unfold scrubAll at hn; rw [scrubKs_inames_eq] at hn; exact hin n hn) hsat (by decide)
  · match vs, hl with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      exact Proof.MlDsa.X86_64.Sign.prepared_congr (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
  · match vs, hl with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : (match formatMessage (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ msg ml.toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₁ sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m₁ sk p.skLen) M' deterministicRnd) r
            (Spec.Sha3.bytesAt m' sig p.sigLen)) := h
      show (match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ msg ml.toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m₂ sk p.skLen) M' deterministicRnd) r
            (Spec.Sha3.bytesAt m' sig p.sigLen))
      rw [Scrub.bytesAt_of hsk hb.1, Scrub.bytesAt_of (Nat.le_refl _) hb.2.1,
        Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1, Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h'
  · match vs, hl with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ml.toNat)
          (Spec.Sha3.bytesAt m₁ ctx cl.toNat) deterministicRnd =
        signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ml.toNat)
          (Spec.Sha3.bytesAt m₂ ctx cl.toNat) deterministicRnd
      rw [Scrub.bytesAt_of hsk hb.1, Scrub.bytesAt_of (Nat.le_refl _) hb.2.1,
        Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1]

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

/-- `Spec.MlDsa.signMessageDeterministic44Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic44_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 0)
      ((Spec.MlDsa.signMessageDeterministic44Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) 0 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 0 (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (flag := 0) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  exact det_saved (verifiedScrubbedAllFnsC (vlevel v V) (signMessageDet_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..) hsp hd)
    (detOut Spec.MlDsa.mlDsa44 _) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2))
    (wrap_spSafe hsp) (wrap_depth hd) (by rw [wrap_inames, signMessage_inames]; exact hs.2)
    (det_sat336 (List.mem_cons_self ..))

theorem signMessageDeterministic44_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 0).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 0)))

/-- `Spec.MlDsa.preparedSignMessageDeterministic44Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic44_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 1)
      ((Spec.MlDsa.preparedSignMessageDeterministic44Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa44)) 336) 32 := by
  have hs := shared44 v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) 1 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 1 (p := Spec.MlDsa.mlDsa44) (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa44) (flag := 1) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")).depth
  exact detPrepared_saved (verifiedScrubbedAllFnsC (vlevel v V) (signMessageDetPrepared_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_self ..) _) (List.mem_cons_self ..)
      (Proof.MlDsa.X86_64.Message.signPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_self ..))
      (detPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_self ..)) hsp hd)
    (detPreparedOut Spec.MlDsa.mlDsa44 _) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2))
    (wrap_spSafe hsp) (wrap_depth hd) (by rw [wrap_inames, signMessage_inames]; exact hs.2)
    (detPrepared_sat336 (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_self ..))

theorem preparedSignMessageDeterministic44_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa44 1).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared44_sp v V (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body")) 1)))

/-- `Spec.MlDsa.signMessageDeterministic65Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic65_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 0)
      ((Spec.MlDsa.signMessageDeterministic65Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) 0 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 0 (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (flag := 0) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  exact det_saved (verifiedScrubbedAllFnsC (vlevel v V) (signMessageDet_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hsp hd)
    (detOut Spec.MlDsa.mlDsa65 _) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2))
    (wrap_spSafe hsp) (wrap_depth hd) (by rw [wrap_inames, signMessage_inames]; exact hs.2)
    (det_sat336 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem signMessageDeterministic65_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 0).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 0)))

/-- `Spec.MlDsa.preparedSignMessageDeterministic65Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic65_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 1)
      ((Spec.MlDsa.preparedSignMessageDeterministic65Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa65)) 336) 32 := by
  have hs := shared65 v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) 1 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 1 (p := Spec.MlDsa.mlDsa65) (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa65) (flag := 1) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")).depth
  exact detPrepared_saved (verifiedScrubbedAllFnsC (vlevel v V) (signMessageDetPrepared_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (Proof.MlDsa.X86_64.Message.signPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (detPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd)
    (detPreparedOut Spec.MlDsa.mlDsa65 _) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2))
    (wrap_spSafe hsp) (wrap_depth hd) (by rw [wrap_inames, signMessage_inames]; exact hs.2)
    (detPrepared_sat336 (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem preparedSignMessageDeterministic65_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa65 1).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared65_sp v V (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body")) 1)))

/-- `Spec.MlDsa.signMessageDeterministic87Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem signMessageDeterministic87_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 0)
      ((Spec.MlDsa.signMessageDeterministic87Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) 0 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 0 (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (flag := 0) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  exact det_saved (verifiedScrubbedAllFnsC (vlevel v V) (signMessageDet_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hsp hd)
    (detOut Spec.MlDsa.mlDsa87 _) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2))
    (wrap_spSafe hsp) (wrap_depth hd) (by rw [wrap_inames, signMessage_inames]; exact hs.2)
    (det_sat336 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem signMessageDeterministic87_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 0).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 0)))

/-- `Spec.MlDsa.preparedSignMessageDeterministic87Api`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem preparedSignMessageDeterministic87_scrubbed (v : ArithImpl) (V : Variant) (d : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 1)
      ((Spec.MlDsa.preparedSignMessageDeterministic87Api).contract ((X86_64.abi.withConsts K0).withFns (Proof.MlDsa.X86_64.Message.viaNames v V.toPermutation Spec.MlDsa.mlDsa87)) 336) 32 := by
  have hs := shared87 v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (wrap_ins (d := d) (signMessage_ins (Nat.zero_le _) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) 1 hs.1))
  have hsp := Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 1 (p := Spec.MlDsa.mlDsa87) (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx))
  have hd := signMessage_depth (n := (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx)) (p := Spec.MlDsa.mlDsa87) (flag := 1) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")).depth
  exact detPrepared_saved (verifiedScrubbedAllFnsC (vlevel v V) (signMessageDetPrepared_verifiedF (d := d) (Proof.MlDsa.X86_64.Message.signViaFn v V.toPermutation (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (Proof.MlDsa.X86_64.Message.signPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (detPrepared_sat (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hsp hd)
    (detPreparedOut Spec.MlDsa.mlDsa87 _) (wrap_spSafe hsp) (wrap_depth hd) hlv (mxSame_of_noLoad hmx)
    (by rw [wrap_inames, signMessage_inames]; exact hs.2))
    (wrap_spSafe hsp) (wrap_depth hd) (by rw [wrap_inames, signMessage_inames]; exact hs.2)
    (detPrepared_sat336 (Proof.MlDsa.X86_64.Verify.prims_okWith v) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem preparedSignMessageDeterministic87_spSafe (v : ArithImpl) (V : Variant) (d : String) :
    (Impl.MlDsa.X86_64.Deterministic.signMessage (vlevel v V) d (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (primsWith v.code true V.callee) Spec.MlDsa.mlDsa87 1).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (wrap_spSafe (Proof.MlDsa.X86_64.Message.signMessage_spSafe (shared87_sp v V (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body")) 1)))

end VG.Proof.MlDsa.X86_64.DetScrub
