module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Hash
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCall
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inst
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Lit
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Verified
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseOCT
import VerifiedGarbage.Proof.Sha3.X86_64.Instances
import VerifiedGarbage.Proof.MlKem.X86_64.KCall
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Wipe
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Entry

/-!
# ML-DSA on x86-64, `sign_message`: the signing functions on `μ` it calls

Untrusted: everything here is checked by Lean. `vg_mldsa*_sign`, with any
implementation `v` of the polynomial arithmetic, is a function
`sign_message` can call (`signFn`): its proofs give its contract, it never
writes `rsp`, and its calls nest at most four deep, which, as whether it
writes `rsp`, is checked on the code with the arithmetic's functions empty
(`Same`), given that theirs nest at most three deep.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.X86_64 (Comp Same Same.ok ArithImpl Code.allInstrs_of_all)
open VG.Proof.MlDsa.X86_64.Sign (primsWith primsE sign_correct sign_ct sign_ctl sign_same Ok3)
open VG.Proof.Sha3.X86_64 (Permutation)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.X86_64 (flagAt callFlag)

/-- Calls nesting at most `n + 1` deep, from functions whose calls nest at most `n` deep. -/
theorem depthCompN (n : Nat) : Comp (fun c => decide (c.depth ≤ n + 1)) (fun c => decide (c.depth ≤ n)) := by
  refine ⟨fun a b => ?_, fun _ t e => ?_, fun _ _ => rfl, fun _ b => ?_, rfl, fun _ _ _ b nx h => ?_⟩
  · simp only [Code.depth, Nat.max_le, Bool.decide_and]
  · simp only [Code.depth, Nat.max_le, Bool.decide_and]
  · simp only [Code.depth]
    exact decide_eq_decide.mpr (by omega_using [])
  · have := of_decide_eq_true h
    simp only [Code.depth]
    exact decide_eq_decide.mpr (by omega_using [this])

/-- `NoSp` from evaluating the code. -/
noncomputable abbrev noSpB (c : Prog isa) : Bool := c.allInstrs fun i => !Taint.clobbers i .rsp

theorem noSp_of {c : Prog isa} (h : noSpB c = true) : NoSp c := Proof.MlKem.X86_64.nosp_of h

theorem noSpB_of {c : Prog isa} (h : NoSp c) : noSpB c = true := by
  rw [noSpB, Code.allInstrs_eq, List.all_eq_true]
  intro i hi; simp [h i hi]

theorem ok3_of {p : Params} (hp : p ∈ params) : Ok3 p := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  exact hp

theorem sign0_noSp {p : Params} (h3 : Ok3 p) :
    noSpB (Impl.MlDsa.X86_64.Sign.sign (primsE true) p) = true := by
  rcases h3 with rfl | rfl | rfl
  · exact (by lit_decide : noSpB Sign.sign44V = true)
  · exact (by lit_decide : noSpB Sign.sign65V = true)
  · exact (by lit_decide : noSpB Sign.sign87V = true)

theorem sign0_depth {p : Params} (h3 : Ok3 p) :
    decide ((Impl.MlDsa.X86_64.Sign.sign (primsE true) p).depth ≤ 4) = true := by
  rcases h3 with rfl | rfl | rfl
  · exact (by lit_decide : decide (Sign.sign44V.depth ≤ 4) = true)
  · exact (by lit_decide : decide (Sign.sign65V.depth ≤ 4) = true)
  · exact (by lit_decide : decide (Sign.sign87V.depth ≤ 4) = true)

/-- `vg_mldsa*_sign`'s code, with the polynomial arithmetic of `v`, called by
its addresses, and the sponge functions of `Q`, never writes `rsp`
and calls at most four deep. -/
theorem sign_noSp_depth (v : ArithImpl) (Q : Permutation) {p : Params} (hp : p ∈ params) :
    NoSp (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p) ∧
      (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p).depth ≤ 4 := by
  have h3 := ok3_of hp
  have dep : ∀ {c : Prog isa}, c.depth ≤ 3 → decide (c.depth ≤ 3) = true := fun h => decide_eq_true h
  have dep2 : ∀ {c : Prog isa}, c.depth ≤ 2 → decide (c.depth ≤ 3) = true := fun h => decide_eq_true (by omega_using [h])
  exact ⟨noSp_of (Same.ok (sign_same (Comp.all _) (noSpB_of v.ok.nttFrom.nosp) (noSpB_of v.ok.invNtt.nosp)
      (noSpB_of v.ok.rej8.nosp) (noSpB_of v.ok.expandMask4.nosp) (noSpB_of v.ok.highPack.nosp)
      (noSpB_of v.ok.lowBits.nosp) (noSpB_of v.ok.normLt.nosp) (noSpB_of v.ok.hintT0.nosp)
      (noSpB_of (v.ok.dot 4 (.inl rfl)).nosp) (noSpB_of (v.ok.dot 5 (.inr (.inl rfl))).nosp)
      (noSpB_of (v.ok.dot 7 (.inr (.inr rfl))).nosp) (noSpB_of v.ok.addWin.nosp)
      (noSpB_of v.ok.bitPack.nosp) (noSpB_of v.ok.bitUnpack.nosp) (noSpB_of v.ok.expandMask8.nosp)
      (noSpB_of (Proof.MlKem.X86_64.absorbWith_nosp Q)) (noSpB_of (Proof.Sha3.X86_64.Instances.pad_nosp Q))
      (noSpB_of (Proof.Sha3.X86_64.Instances.squeeze_nosp Q)) (noSpB_of (Proof.MlDsa.X86_64.Sample.sampleInBall_nosp Q)) (noSpB_of (Proof.MlDsa.X86_64.Sample.ballOfState_nosp Q)) p (fun ℓ _ h => noSpB_of (v.ok.ahead ℓ _ h).nosp) (noSpB_of (v.ok.smallTable _ h3.eta).nosp) (noSpB_of v.ok.windows.nosp)
      (noSpB_of (Proof.MlDsa.X86_64.Sign.zeroCallee v.code.zero).nosp)) (sign0_noSp h3)),
    of_decide_eq_true (Same.ok (sign_same (depthCompN 3) (dep2 v.ok.nttFrom.depth) (dep2 v.ok.invNtt.depth)
      (dep v.ok.rej8.depth) (dep v.ok.expandMask4.depth) (dep2 v.ok.highPack.depth) (dep2 v.ok.lowBits.depth)
      (dep2 v.ok.normLt.depth) (dep2 v.ok.hintT0.depth) (dep2 (v.ok.dot 4 (.inl rfl)).depth)
      (dep2 (v.ok.dot 5 (.inr (.inl rfl))).depth) (dep2 (v.ok.dot 7 (.inr (.inr rfl))).depth) (dep2 v.ok.addWin.depth)
      (dep2 v.ok.bitPack.depth) (dep2 v.ok.bitUnpack.depth) (dep v.ok.expandMask8.depth)
      (decide_eq_true (by rw [Proof.MlKem.X86_64.absorbWith_depth Q]; decide))
      (decide_eq_true (by rw [Proof.Sha3.X86_64.Instances.pad_depth Q]; decide))
      (decide_eq_true (by rw [Proof.Sha3.X86_64.Instances.squeeze_depth Q]; decide))
      (decide_eq_true (by rw [Proof.MlDsa.X86_64.Sample.sampleInBall_depth Q]; decide))
      (decide_eq_true (by rw [Proof.MlDsa.X86_64.Sample.ballOfState_depth Q]; decide)) p (fun ℓ _ h => dep2 (v.ok.ahead ℓ _ h).depth) (dep2 (v.ok.smallTable _ h3.eta).depth) (dep2 v.ok.windows.depth)
      (decide_eq_true (by cases v.code.zero <;> decide)))
      (sign0_depth h3))⟩

/-! ## `vg_mldsa*_sign` of a variant, calling one body shared by every variant -/

theorem fillSlots_spSafe : ∀ (o : Nat) (ns : List String),
    (Impl.MlDsa.X86_64.Sign.fillSlots o ns).all (fun i => !isa.writesSp i) = true
  | _, [] => rfl
  | o, _ :: ns => by
    simp only [Impl.MlDsa.X86_64.Sign.fillSlots, List.all_cons, fillSlots_spSafe (o + 8) ns, Bool.and_true]
    rfl

theorem signVia_spSafe {a : Nat} {ns : List String} {n : String} {c : Prog isa}
    (hc : c.all (fun i => !isa.writesSp i) = true) :
    (Impl.MlDsa.X86_64.Sign.signVia a ns n c).all (fun i => !isa.writesSp i) = true := by
  simp only [Impl.MlDsa.X86_64.Sign.signVia, Code.all, hc, List.all_append, fillSlots_spSafe, Bool.and_true, Bool.true_and]
  rfl

theorem signVia_depth (a : Nat) (ns : List String) (n : String) (c : Prog isa) :
    (Impl.MlDsa.X86_64.Sign.signVia a ns n c).x86_64Depth = c.x86_64Depth + 8 + Impl.MlDsa.X86_64.Sign.viaBytes ns := by
  simp only [Impl.MlDsa.X86_64.Sign.signVia, Code.x86_64Depth, X86_64.Instr.frameBytes]
  omega_using []

/-- The callees of the shared body of the parameter set `p`, for the
arithmetic of `v` and the permutation `Q`. -/
abbrev viaNames (v : ArithImpl) (Q : Permutation) (p : Params) : List String :=
  Impl.MlDsa.X86_64.Sign.slotNames (primsWith v.code true Q.callee) p.ℓ

/-- `vg_mldsa*_sign` with the polynomial arithmetic of `v`, as a variant's entry
(`signVia`) that calls the body `n`, which calls the arithmetic by the
addresses the entry stores, as `sign_message` calls it. -/
theorem signViaFn (v : ArithImpl) (Q : Permutation) {p : Params} (hp : p ∈ params) (n : String) :
    SignFn p (viaNames v Q p)
      (Impl.MlDsa.X86_64.Sign.signVia ((primsWith v.code true Q.callee).aheadBit p.ℓ) (viaNames v Q p) n (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p)) := by
  have h3 := ok3_of hp
  have hdot : Proof.MlDsa.X86_64.Sign.DotSl (primsWith v.code true Q.callee) p (viaNames v Q p) :=
    ⟨fun _ => ⟨rfl, rfl, by rcases h3 with rfl | rfl | rfl <;> rfl, rfl⟩, (Proof.MlDsa.X86_64.Sign.aheadName_orAhead _ _).symm,
      (Proof.MlDsa.X86_64.Sign.ballName_ballFn _ _).symm, fun h => by
        obtain ⟨h1, h2⟩ := Proof.MlDsa.X86_64.Sign.ballOf_some h
        exact ⟨h1, h2, by revert h2; rcases h3 with rfl | rfl | rfl <;> decide⟩⟩
  have ha : (primsWith v.code true Q.callee).aheadBit p.ℓ =
      if Proof.MlDsa.X86_64.Sign.aheadSL (viaNames v Q p) then 1 else 0 := by
    rw [← hdot.2.1]; rfl
  obtain ⟨nosp, depth⟩ := sign_noSp_depth v Q hp
  have hns : viaNames v Q p ≠ [] := List.cons_ne_nil _ _
  have hlen : (viaNames v Q p).length = 19 := rfl
  have hB : Impl.MlDsa.X86_64.Sign.viaBytes (viaNames v Q p) < 4096 := by
    unfold Impl.MlDsa.X86_64.Sign.viaBytes; omega_using [hlen]
  have hv := fun σ h => sign_correct (Proof.MlDsa.X86_64.Sign.prims_okWithV v Q p.ℓ) h3 hdot
    (Proof.MlDsa.X86_64.Sign.sign_ctl v Q h3) σ h
  have e : 32 + Impl.MlDsa.X86_64.Sign.viaBytes (viaNames v Q p) + 8 = 192 := by
    unfold Impl.MlDsa.X86_64.Sign.viaBytes; omega_using [hlen]
  refine ⟨fun σ h => ?_, ?_, SpSafe.of_all (signVia_spSafe (Proof.MlDsa.X86_64.Sign.sign_spSafe v Q h3)), ?_⟩
  · rw [← e] at h
    obtain ⟨t, s', he, ha, hq⟩ := Sign.signVia_ok (D := 32) ha hns hB hv nosp (by omega_using [depth]) (by decide) h
    exact ⟨t, s', he, ha, e ▸ hq⟩
  · have hct := Sign.signVia_ct (n := n) ha hns hB hv (sign_ct (Proof.MlDsa.X86_64.Sign.prims_okWithV v Q p.ℓ) h3 hdot)
    rw [e] at hct
    exact hct
  · rw [signVia_depth, x86_64Depth_noSp nosp, ← e]
    omega_using [depth]

/-- `signViaFn`, as the entry of an encoded key calls it. -/
theorem kernelVia (v : ArithImpl) (Q : Permutation) {p : Params} (hp : p ∈ params) (n : String) :
    Sign.KernelFn p 192 (viaNames v Q p)
      (Impl.MlDsa.X86_64.Sign.signVia ((primsWith v.code true Q.callee).aheadBit p.ℓ) (viaNames v Q p) n (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p)) :=
  have h := signViaFn v Q hp n
  ⟨h.ok, h.ct, h.sp, h.depth, by decide⟩

theorem arg_wsp (d : Reg) (hd : d ∈ argRegs6) (a : Arg) : (a.mov d).all (fun i => !isa.writesSp i) = true := by
  simp only [argRegs6, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> cases a <;> rfl

theorem setArgs_wsp (as : List Arg) : (setArgs as).all (fun i => !isa.writesSp i) = true := by
  rw [List.all_eq_true]
  intro i hi
  simp only [setArgs, List.mem_flatMap] at hi
  obtain ⟨⟨d, a⟩, hm, hi⟩ := hi
  exact List.all_eq_true.mp (arg_wsp d (List.of_mem_zip hm).1 a) i hi

theorem flagAt_wsp {d : Reg} (hd : d ≠ .rsp) (len : Nat) (key : KeyForm) :
    (flagAt d .rdi len key).all (fun i => !isa.writesSp i) = true := by
  cases key <;> cases d <;> first | rfl | exact absurd rfl hd

theorem callFlag_all {d : Reg} {q : Instr → Bool} (hq : q (.alu .test d (.reg d)) = true) (hq' : q (.mov32 .rax (.imm 0)) = true)
    {n : String} {c : Prog isa} (hc : c.all q = true) (key : KeyForm) :
    (Impl.MlDsa.X86_64.callFlag d key n c).all q = true := by
  cases key <;> simp only [Impl.MlDsa.X86_64.callFlag, Code.all, List.all_cons, List.all_nil, hc, hq, hq', Bool.and_true]

theorem signMessage_spSafe {S : Sponge} (hK : SpOk S) {p : Params} {n : String} {c : Prog isa} (hc : c.all (fun i => !isa.writesSp i) = true)
    (key : KeyForm) : (Impl.MlDsa.X86_64.Message.signMessage S n c p key).all (fun i => !isa.writesSp i) = true := by
  generalize hq : (fun i => !isa.writesSp i) = q at hc ⊢
  have ha : S.absorb.all q = true := hq ▸ hK.spSafe.1
  have hp' : S.pad.all q = true := hq ▸ hK.spSafe.2.1
  have hs : S.squeeze.all q = true := hq ▸ hK.spSafe.2.2
  have hsa : ∀ as, (setArgs as).all q = true := fun as => hq ▸ setArgs_wsp as
  have hfl : ∀ len, (flagAt .r9 .rdi len key).all q = true := fun len => hq ▸ flagAt_wsp (by decide) len key
  have hmv : ∀ a, (Arg.mov .rdi a).all q = true := fun a => hq ▸ arg_wsp .rdi (by decide) a
  have hcf : ∀ n, (Impl.MlDsa.X86_64.callFlag .r9 key n c).all q = true :=
    fun n => callFlag_all (by subst hq; rfl) (by subst hq; rfl) hc key
  have hz : Impl.Zeroize.X86_64.zeroize.all q = true := hq ▸ zeroize_wsp
  simp only [Impl.MlDsa.X86_64.Message.signMessage, Impl.MlDsa.X86_64.Message.top, Impl.MlDsa.X86_64.Message.wipeE,
    Impl.MlDsa.X86_64.Message.muHash, Impl.MlDsa.X86_64.Message.zeroSt, Impl.MlDsa.X86_64.Message.kabs,
    Impl.MlDsa.X86_64.Message.kpad, Impl.MlDsa.X86_64.Message.ksqz, Impl.MlDsa.X86_64.Message.callA, Impl.MlDsa.X86_64.Message.callK, Code.all,
    hcf, ha, hp', hs, hsa, hmv, hfl, hz, Bool.and_true, Bool.true_and]
  subst hq
  decide

/-! ## `vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix`: the entries of the two forms of a key -/

/-- `vg_mldsa*_sign` of a variant that calls the body shared by every
variant, `b`. -/
theorem signEntryV_verified (v : ArithImpl) (Q : Permutation) {p : Params} (hp : p ∈ params) (n b : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Sign.entry n
      (Impl.MlDsa.X86_64.Sign.signVia ((primsWith v.code true Q.callee).aheadBit p.ℓ) (viaNames v Q p) b (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p)) .encoded p)
      (signContract p (X86_64.abi.withFns (viaNames v Q p)) 200) :=
  have hK := kernelVia v Q hp b
  have I := Sign.signKE_implies (ok3_of hp)
  VG.X86_64.Scrub.verified_withFns
    (fun s h => let ⟨t, s', he, ha, hq⟩ := Sign.entry_correct (k := .encoded) (n := n) hK s (I.pre s h)
      ⟨t, s', he, ha, I.post s s' h hq⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => Sign.entry_ct (k := .encoded) (n := n) hK s₁ s₂ t₁ t₂ s₁' s₂'
      (I.pre _ h₁) (I.pre _ h₂) ⟨I.pub _ _ h₁ h₂ hpub.1, hpub.2⟩ e₁ e₂)
    I.sat

/-- `signEntryV_verified`, with what it leaves in `scratch`. -/
theorem signEntryV_verifiedK (v : ArithImpl) (Q : Permutation) {p : Params} (hp : p ∈ params) (n b : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Sign.entry n
      (Impl.MlDsa.X86_64.Sign.signVia ((primsWith v.code true Q.callee).aheadBit p.ℓ) (viaNames v Q p) b (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p)) .encoded p)
      (Proof.MlDsa.Sign.signContractK p (Sign.keepNX p) (X86_64.abi.withFns (viaNames v Q p)) 200) :=
  have hK := kernelVia v Q hp b
  have I := Sign.signKE_impliesK (ok3_of hp)
  VG.X86_64.Scrub.verified_withFns
    (fun s h => let ⟨t, s', he, ha, hq⟩ := Sign.entry_correct (k := .encoded) (n := n) hK s (I.pre s h)
      ⟨t, s', he, ha, I.post s s' h hq⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => Sign.entry_ct (k := .encoded) (n := n) hK s₁ s₂ t₁ t₂ s₁' s₂'
      (I.pre _ h₁) (I.pre _ h₂) ⟨I.pub _ _ h₁ h₂ hpub.1, hpub.2⟩ e₁ e₂)
    I.sat

/-- `vg_mldsa*_sign_prepared_matrix` of a variant that calls the body shared by every
variant, `b`. -/
theorem signMatrixEntryV_verified (v : ArithImpl) (Q : Permutation) {p : Params} (hp : p ∈ params) (n b : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Sign.entry n
      (Impl.MlDsa.X86_64.Sign.signVia ((primsWith v.code true Q.callee).aheadBit p.ℓ) (viaNames v Q p) b (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p)) .matrix p)
      (matrixSignContract p (X86_64.abi.withFns (viaNames v Q p)) 200) :=
  have hK := kernelVia v Q hp b
  have I := Sign.matrixSignKE_implies (ok3_of hp)
  VG.X86_64.Scrub.verified_withFns
    (fun s h => let ⟨t, s', he, ha, hq⟩ := Sign.entry_correct (k := .matrix) (n := n) hK s (I.pre s h)
      ⟨t, s', he, ha, I.post s s' h hq⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => Sign.entry_ct (k := .matrix) (n := n) hK s₁ s₂ t₁ t₂ s₁' s₂'
      (I.pre _ h₁) (I.pre _ h₂) ⟨I.pub _ _ h₁ h₂ hpub.1, hpub.2⟩ e₁ e₂)
    I.sat

/-- `signMatrixEntryV_verified`, with what it leaves in `scratch`. -/
theorem signMatrixEntryV_verifiedK (v : ArithImpl) (Q : Permutation) {p : Params} (hp : p ∈ params) (n b : String) :
    Verified X86_64.target (Impl.MlDsa.X86_64.Sign.entry n
      (Impl.MlDsa.X86_64.Sign.signVia ((primsWith v.code true Q.callee).aheadBit p.ℓ) (viaNames v Q p) b (Impl.MlDsa.X86_64.Sign.sign (primsWith v.code true Q.callee) p)) .matrix p)
      (Proof.MlDsa.Sign.matrixSignContractK p (Sign.keepNXM p) (X86_64.abi.withFns (viaNames v Q p)) 200) :=
  have hK := kernelVia v Q hp b
  have I := Sign.matrixSignKE_impliesK (ok3_of hp)
  VG.X86_64.Scrub.verified_withFns
    (fun s h => let ⟨t, s', he, ha, hq⟩ := Sign.entry_correct (k := .matrix) (n := n) hK s (I.pre s h)
      ⟨t, s', he, ha, I.post s s' h hq⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => Sign.entry_ct (k := .matrix) (n := n) hK s₁ s₂ t₁ t₂ s₁' s₂'
      (I.pre _ h₁) (I.pre _ h₂) ⟨I.pub _ _ h₁ h₂ hpub.1, hpub.2⟩ e₁ e₂)
    I.sat

theorem signEntry_spSafe {p : Params} {n : String} {c : Prog isa} (hc : c.all (fun i => !isa.writesSp i) = true)
    (key : KeyForm) : (Impl.MlDsa.X86_64.Sign.entry n c key p).all (fun i => !isa.writesSp i) = true := by
  simp only [Impl.MlDsa.X86_64.Sign.entry, Code.all, callFlag_all (d := .r9) rfl rfl hc key, Bool.and_true]
  cases key <;> rfl

end VG.Proof.MlDsa.X86_64.Message
