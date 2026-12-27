module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Ball
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.Verify.Norm
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTStages
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.PrimsOk
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.StageC
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlDsa.Verify.Final
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintUnpack
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.BallCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTCompute
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Control
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Instrs
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.X86_64.Round


/-!
# ML-DSA verification on x86-64: correctness

`vg_mldsa*_verify` returns 1 only if `verifyMu` accepts the signature for some
bounds on the samplers' loops, and 0 only if it does not accept it with the
least bounds (`verify_correct`): a malformed hint returns 0 at once, a `z` too
large after the norms, and otherwise `r15` holds the result of the samplers
(`S4`) and then the comparison of `c̃` (`compute_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify

variable {mk : Bool}

/-- `verifyMu` of the inputs of a run from `σ`, with the bounds `b`. -/
abbrev vv (p : Params) (σ : State) (b : Bounds) : Option Bool := verifyMu p b (vPk p σ) (vMu σ) (vSig p σ)

/-- At the end, before the epilogue: the result in `r15`. -/
def Fin (p : Params) (σ s : State) : Prop :=
  T p σ s ∧ ((s.gpr .r15 = flag True ∧ ∃ b, vv p σ b = some true) ∨
    (s.gpr .r15 = flag False ∧ vv p σ minBounds ≠ some true))

theorem false_ne {p : Params} {σ : State} {b : Bounds} (h : vv p σ b = some false) : vv p σ minBounds ≠ some true :=
  fun hm => by
    have e₁ := verifyMu_mono (bmax_left b minBounds).rejNTT (bmax_left b minBounds).ball h
    have e₂ := verifyMu_mono (bmax_right b minBounds).rejNTT (bmax_right b minBounds).ball hm
    rw [e₁] at e₂
    cases e₂

/-- The facts about the parameters the proof needs. -/
theorem parChk : ∀ p ∈ params, ∀ mk : Bool, p.γ₁ ∈ gamma1s ∧ 0 < p.γ₁ - p.β ∧ keepB (vB p mk) [] (pH 0) (1024 * p.k) = true ∧
    ∀ i < p.ℓ, keepB (vB p mk) [] (pZ i) 1024 = true := by decide

theorem S2.flag {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ) {h : List (Vector Bool n)} {j : Nat}
    (hj : j ≤ p.ℓ) {s s' : State} (hs : S2 p h j σ s) (hP : PPostB s s' []) (e : s'.gpr .r15 = s.gpr .r15) :
    S2 p h j σ s' := by
  have L := hs.t.lay hp hv
  obtain ⟨_, _, kh, kz⟩ := parChk p hp mk
  exact ⟨hs.t.step hp hv hP (tChk_nil p hp mk), L.keepHint hP kh hs.hint,
    fun i hi => L.keepPoly hP (kz i (by omega_using [hj, hi])) (hs.z i hi), by rw [e]; exact hs.r15⟩

theorem S4.toSC {mont : Bool} {p : Params} {h : List (Vector Bool n)} {σ s : State} (hv : VPre p mk σ)
    (hs : S4 p h σ s) {q : Bool} (h15 : s.gpr .r15 = flag (q = true)) :
    SC mont p h (keyA p σ) (q = true) 0 (polyAt s.mem (pa s pC)) 0 0 0 σ s :=
  ⟨hs.t, hs.hint, Nat.le_refl _, Nat.zero_le _, fun _ _ _ _ _ _ hd => absurd hd (Nat.not_lt_zero _),
    fun h8 r hr c hc => ⟨(hv.key h8).2.1 r hr c hc, rfl⟩, hs.rho,
    fun i hi => by rw [iteN (Nat.not_lt_zero _)]; exact hs.z i hi, ⟨hs.redC, rfl⟩,
    fun _ h => absurd h (Nat.not_lt_zero _), h15⟩

/-- After the norms: the samplers, the rows, the hash and the comparison. -/
theorem cs_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
    {h : List (Vector Bool n)} (hh : vHint p (vSig p σ) = some h)
    (hn : ∀ i < p.ℓ, normRq [toRq (vZ p (vSig p σ) i)] < p.γ₁ - p.β) {s : State}
    (hs : S4 p h σ s) : WP isa (compute P p) s (Fin p σ) := by
  obtain ⟨q₀, h15, hq₀⟩ := hs.ok
  have hSC := hs.toSC (mont := P.montgomery) hv h15
  refine WP.mono (compute_ok C hp hv hSC hq₀) fun s' ⟨ht, A', q, hq, h15'⟩ => ⟨ht, ?_⟩
  cases q with
  | false =>
    refine .inr ⟨by rw [h15']; exact flag_congr (by simp), ?_⟩
    rcases hq.bad rfl with ⟨r, hr, c, hc, hn'⟩ | hn'
    · show verifyMu p minBounds _ _ _ ≠ some true
      rw [verifyMu_rej_none minBounds _ _ hh hr hc hn']; nofun
    · show verifyMu p minBounds _ _ _ ≠ some true
      rw [verifyMu_ball_none minBounds _ _ hh (Option.map_eq_none_iff.mp hn')]; nofun
  | true =>
    have hA := fun r hr c hc => hq.ok rfl r hr c hc fun _ => done_all hr hc
    have hB := hq.okC rfl
    obtain ⟨nA, hnA⟩ := common_bound (P := fun r n => ∀ c < p.ℓ,
        rejNTTPoly n (aSeed (vPk p σ) r c) = some (A' r c))
      (fun _ _ _ hle h c hc => rejNTTPoly_mono hle (h c hc)) p.k fun r hr =>
        common_bound (P := fun c n => rejNTTPoly n (aSeed (vPk p σ) r c) = some (A' r c))
          (fun _ _ _ hle h => rejNTTPoly_mono hle h) p.ℓ fun c hc =>
            let ⟨b, hb⟩ := hA r hr c hc; ⟨b.rejNTT, hb⟩
    obtain ⟨bB, hbB⟩ := hB
    obtain ⟨cc, hcc, hcc'⟩ := Option.map_eq_some_iff.mp hbB
    have hl : h.length = p.k := hs.hint.1
    have e := verifyMu_rows p ⟨0, 0, nA, bB.ball⟩ (vPk p σ) (vMu σ) (vSig p σ) hh hl hnA hcc
    obtain ⟨hg, hβ, _, _⟩ := parChk p hp mk
    rw [decide_eq_true ((normR_vZ_iff hβ p hg _).mpr hn), hcc', Bool.true_and] at e
    by_cases hE : H (vMu σ ++ w1Enc p σ h A' (polyAt s.mem (pa s pC)))
        p.ctildeLen = vCt p (vSig p σ)
    · exact .inl ⟨by rw [h15']; exact flag_congr (by simp [hE]),
        ⟨_, e.trans (congrArg some (beq_iff_eq.mpr hE.symm))⟩⟩
    · exact .inr ⟨by rw [h15']; exact flag_congr (by simp [hE]),
        false_ne (e.trans (congrArg some (beq_eq_false_iff_ne.mpr (Ne.symm hE))))⟩

theorem body_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
    {s : State} (ht : T p σ s) : WP isa (body P p) s (Fin p σ) := by
  unfold body
  refine WP.seq (WP.mono (hint_ok C hp hv ht) fun s₁ ⟨t₁, hm⟩ => ?_)
  split at hm
  · rename_i h hh
    obtain ⟨h15₁, hH⟩ := hm
    refine ifOk_ok (p := True) h15₁ (fun s₂ hP₂ e₂ _ => ?_) fun _ _ _ h => absurd trivial h
    obtain ⟨_, _, kh, _⟩ := parChk p hp mk
    have S : S2 p h 0 σ s₂ := ⟨t₁.step hp hv hP₂ (tChk_nil p hp mk), (t₁.lay hp hv).keepHint hP₂ kh hH,
      fun _ h => absurd h (Nat.not_lt_zero _), by rw [e₂, h15₁]; exact flag_congr (by simp)⟩
    refine WP.seq (WP.mono (seqR_ok (I := fun i => S2 p h i σ) p.ℓ 0
      (fun i _ hi st hst => zOne_ok C hp hv (by omega_using [hi]) hst) s₂ S) fun s₃ hs₃ => ?_)
    rw [Nat.zero_add] at hs₃
    refine ifOk_ok hs₃.r15 (fun s₄ hP₄ e₄ hn => ?_) fun s₄ hP₄ e₄ hn => ?_
    · refine WP.seq (WP.mono (samples_ok C hp hv (hs₃.flag hp hv (Nat.le_refl _) hP₄ e₄)
        (by rw [e₄, hs₃.r15]; exact flag_congr (iff_true_intro hn))) fun s₅ hs₅ => cs_ok C hp hv hh hn hs₅)
    · obtain ⟨hg, hβ, _, _⟩ := parChk p hp mk
      exact ⟨hs₃.t.step hp hv hP₄ (tChk_nil p hp mk), .inr ⟨by rw [e₄, hs₃.r15]; exact flag_congr (iff_false_intro hn),
        verifyMu_norm minBounds _ _ hh (by rw [normR_vZ_iff hβ p hg]; exact hn)⟩⟩
  · rename_i hh
    refine ifOk_ok (p := False) hm (fun _ _ _ h => h.elim) fun s₂ hP₂ e₂ _ =>
      ⟨t₁.step hp hv hP₂ (tChk_nil p hp mk), .inr ⟨by rw [e₂]; exact hm, ?_⟩⟩
    show verifyMu p minBounds _ _ _ ≠ some true
    rw [verifyMu_hint_none minBounds _ _ hh]
    nofun

theorem verify_correct {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) (σ : State) (hv : VPre p mk σ) :
    ∃ t s', Exec isa (verify P p) σ t s' ∧ abiPreserved σ s' ∧ (verifyK p).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp hv) fun s₁ ⟨h₁, _⟩ =>
    WP.seq (WP.mono (body_ok C hp hv h₁) fun s₂ ⟨h₂, hr⟩ =>
      WP.mono (epi_ok hp hv h₂) fun s₃ ⟨hres, hg⟩ =>
        (⟨hg, by
          rcases hr with ⟨e, hb⟩ | ⟨e, hb⟩
          · exact .inl ⟨by rw [hres, e]; rfl, hb⟩
          · exact .inr ⟨by rw [hres, e]; rfl, hb⟩⟩ : gprPreserved σ s₃ ∧ (verifyK p).post σ s₃)))
  exact ⟨t, s', he, abiPreserved_of_ctl (verify_ctl C hp) he hF.1, hF.2⟩

end VG.Proof.MlDsa.X86_64.Verify

end

/-!
# ML-DSA verification on x86-64: `vg_mldsa44_verify`, `vg_mldsa65_verify`, `vg_mldsa87_verify`

For primitives `P` that meet their contracts (`PrimsOk`), `verify P p` meets
`verifyContract p` (`verify_verified`): it is correct (`verify_correct`) and
leaks only its inputs, which the contract makes public (`verify_ct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt)

variable {mk : Bool}

theorem body_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p mk fun σ s => T p σ s ∧ s.gpr .r15 = flag True) (body P p) (RV p mk (T p)) := by
  unfold body
  refine RelCT.seq (hint_tr C hp) (ifOk_rel hp (fun _ _ h => h.1) ?_ ?_ (RelCT.seq (zs_tr C hp)
    (ifOk_rel hp (fun _ _ h => Iz.t h) ?_ ?_ (RelCT.seq (samples_tr C hp)
      (RelCT.mono (compute_tr C hp) ?_ fun _ _ h => h)))))
  · rintro x y ⟨σ₁, σ₂, _, _, pub, i₁, i₂⟩
    rw [S1.r15 i₁, S1.r15 i₂, pub.2.2.2.2.2.2.2.1]
  · intro σ s₀ s hv h₀ hP e hne
    have t₀ := h₀.1
    unfold S1 at h₀
    obtain ⟨_, hm⟩ := h₀
    split at hm
    · rename_i h hh
      obtain ⟨h15, hH⟩ := hm
      obtain ⟨_, _, kh, _⟩ := parChk p hp mk
      exact ⟨h, hh, t₀.step hp hv hP (tChk_nil p hp mk), (t₀.lay hp hv).keepHint hP kh hH,
        fun _ h => absurd h (Nat.not_lt_zero _), by rw [e, h15]; exact flag_congr (by simp)⟩
    · exact absurd (by rw [hm]; rfl) hne
  · rintro x y ⟨σ₁, σ₂, _, _, pub, ⟨_, _, hx⟩, ⟨_, _, hy⟩⟩
    rw [hx.r15, hy.r15, pub.2.2.2.2.2.2.2.1]
  · rintro σ s₀ s hv ⟨h, hh, hs⟩ hP e hne
    have hn := flag_ne (by rw [← hs.r15]; exact hne)
    exact ⟨h, ⟨hh, hn⟩, hs.flag hp hv (Nat.le_refl _) hP e, by rw [e, hs.r15]; exact flag_congr (iff_true_intro hn)⟩
  · rintro x y ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, _, hx⟩, ⟨h₂, _, hy⟩⟩
    obtain ⟨q₁, e₁, _⟩ := hx.ok
    obtain ⟨q₂, e₂, _⟩ := hy.ok
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, _, q₁, _, hx.toSC v₁ e₁⟩, ⟨h₂, _, q₂, _, hy.toSC v₂ e₂⟩⟩

theorem verify_ct {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    ConstantTime isa (verifyK p).pre (verifyK p).pub (verify P p) := by
  suffices h : ∀ mk, ConstantTime isa (VPre p mk) (verifyK p).pub (verify P p) from
    fun σ₁ σ₂ t₁ t₂ s₁ s₂ h₁ h₂ pub => h _ σ₁ σ₂ t₁ t₂ s₁ s₂ h₁
      (by have h₂ : VPre p _ σ₂ := h₂; rwa [← pub.2.2.2.2.2.2.2.2] at h₂) pub
  intro mk
  unfold verify
  exact relStart (RelCT.seq (relInv (I' := fun σ s => T p σ s ∧ s.gpr .r15 = flag True)
    (fun σ s hv hs => by subst hs; exact pro_ok hp hv) pro_tr) (RelCT.seq (body_tr C hp) epi_tr))

end VG.Proof.MlDsa.X86_64.Verify

end

/-!
# ML-DSA verification on x86-64: the primitives it calls

The x86-64 implementations of the primitives (`prims`) meet their contracts
with at most 16 bytes of stack, never write the stack pointer or load MXCSR,
and call at most two deep, with any implementation `v` of the polynomial
arithmetic and any Keccak-f[1600] permutation `Q` (`prims_okWith`), so
`verify (primsWith v.code Q.callee) p` meets `verifyContract p`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Impl.MlDsa.X86_64
open VG.Proof.MlDsa.X86_64 (FnOk ArithImpl)

/-- The x86-64 implementations of the primitives. -/
def prims : Prims where
  ntt := Arith.ntt
  invNtt := Arith.nttInv
  dot5 := Arith.dotSse2 5
  dot6 := Arith.dotSse2 6
  dot8 := Arith.dotSse2 8
  sub := Arith.sub
  ball := Sample.sampleInBall .scalar
  useHintPack := Round.W1.useHintPack false
  bitUnpack := Pack.bitUnpack
  unpackT1 := Pack.unpackT1
  hintUnpack := Pack.hintBitUnpack
  normLt := Round.normLt
  rej8 := Sample.Rej8.rej8 none
  rej7 := Sample.Rej8.rejh none .eight

/-- The primitives, with the polynomial arithmetic of `B`, and the sponge's
functions and `SampleInBall` over the Keccak-f[1600] permutation `K`. -/
def primsWith (B : Arith.Backend) (K : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prims :=
  { prims with
    ntt := B.ntt
    invNtt := B.invNtt
    dot5 := B.dot5
    dot6 := B.dot6
    dot8 := B.dot8
    sub := B.sub
    normLt := B.normLt
    useHintPack := B.useHintPack
    bitUnpack := B.bitUnpack
    unpackT1 := B.unpackT1
    rej8 := B.rej8
    rej7 := B.rej7
    sfx := B.sfx
    asfx := B.asfx
    nsfx := B.nsfx
    montgomery := B.montgomery
    absorb := Impl.Sha3.X86_64.Stream.absorbWith K
    pad := Impl.Sha3.X86_64.Stream.padWith K
    squeeze := Impl.Sha3.X86_64.Stream.squeezeWith K
    ksfx := K.suffix
    ball := Sample.sampleInBall K }

/-- A function of the polynomial arithmetic satisfies what the proofs of verification need of it. -/
theorem calleeOf {sig : Sig} {pre : Curry (sig.words X86_64.abi.ptrBits) (Mem → Prop)}
    {post : sig.Post X86_64.abi.ptrBits} {wa : Bool} {c : Prog isa}
    (h : FnOk (fun S => sig.contract X86_64.abi pre post wa S none) c) :
    CalleeOk c (sig.contract X86_64.abi pre post wa 16 none) :=
  CalleeOk.of_verified h.ver (by decide) ⟨h.nosp, h.mx⟩ (Nat.le_succ_of_le h.depth) h.ctl h.sp

theorem prims_okWith (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation := .scalar) :
    PrimsOk (primsWith v.code Q.callee) where
  ntt := by
    have h := v.ok.ntt
    have h' := h.ver
    unfold Proof.MlDsa.Arith.Representation.nttContract Proof.MlDsa.Arith.Representation.transformContract at h' ⊢
    exact CalleeOk.of_verified h' (by decide) ⟨h.nosp, h.mx⟩ (Nat.le_succ_of_le h.depth) h.ctl h.sp
  invNtt := by
    have h := v.ok.invNtt
    unfold Proof.MlDsa.Arith.Representation.inverseContract Proof.MlDsa.Arith.Representation.transformContract at h ⊢
    exact calleeOf h
  dot c hc := calleeOf (v.ok.dotV c hc)
  sub := calleeOf v.ok.sub
  ball := CalleeOk.of_verified (Proof.MlDsa.X86_64.Sample.sampleInBall_verified Q) (by decide)
    ⟨Proof.MlDsa.X86_64.Sample.sampleInBall_nosp Q, Proof.MlDsa.X86_64.Sample.sampleInBall_noTouch Q⟩
    (by show (Impl.MlDsa.X86_64.Sample.sampleInBall Q.callee).depth ≤ _; rw [Proof.MlDsa.X86_64.Sample.sampleInBall_depth Q]; decide)
    (Proof.MlDsa.X86_64.Sample.sampleInBall_ctl Q) (Code.all_of_allInstrs (Proof.MlDsa.X86_64.Sample.sampleInBall_spSafe Q))
  useHintPack := calleeOf v.ok.useHintPack
  bitUnpack := calleeOf v.ok.bitUnpack
  unpackT1 := calleeOf v.ok.unpackT1
  hintUnpack := (CalleeOk.of_verified Proof.MlDsa.X86_64.Pack.hintBitUnpack_verified (by decide)
    (Proof.MlKem.X86_64.nospMx_of (by lit_decide)) (by lit_decide) (by lit_decide)
    (Code.all_of_spTest (by lit_decide)) :
    CalleeOk prims.hintUnpack _)
  normLt := calleeOf v.ok.normLt
  rej8 := ⟨v.ok.rej8.ver.1, v.ok.rej8.ver.2.1, v.ok.rej8.nosp, v.ok.rej8.mx, v.ok.rej8.depth, v.ok.rej8.ctl, v.ok.rej8.sp⟩
  rej8Ret := v.ok.rej8.retPub
  rej8Val s hs := let ⟨t, s', e, a, h⟩ := v.ok.rej8.ver.1 s hs; ⟨t, s', e, a, h, v.ok.rej8.ret s t s' hs e⟩
  rej7 := v.ok.rej7
  keccak := .of_permutation Q rfl rfl rfl

end VG.Proof.MlDsa.X86_64.Verify
