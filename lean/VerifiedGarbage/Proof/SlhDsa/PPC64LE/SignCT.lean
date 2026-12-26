module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignBody
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignBody
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenCT

/-!
# SLH-DSA (SHAKE) on PPC64LE, `sign`: constant time

The blocks by the taint analysis, from the registers that hold the same
public values in both runs (`ct_*`); the hashes by `Top.hashM_ct`, the calls
of `forsSign` and `xmssTree` by their contracts (`RelCT.call`), whose public
data are pointers; each from the states the correctness proofs describe
(`TreeBase.relSeq`). Then `sign_verified`, against `signContract`, and
`signWith_verified`, for any body proven correct and constant time (as
SHA2's will be, over `bodyWith_ok` and `bodyWith_ct`). As AArch64's
(`Proof/SlhDsa/AArch64/SignCT.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sign

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar VParS)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (Shake6 Set7)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (taintR relSeq)
open VG.Proof.X25519.PPC64LE (eval_nonzero)
open VG.Impl.Sha3.PPC64LE.Pieces (Piece Len)
open VG.Proof.Sha3.PPC64LE.Pieces (HashOk hashRegs)

section
variable {P : State → State → Prop}

theorem ct_pro {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], x.gpr r = y.gpr r) :
    RelCT isa P (.block (proCode p)) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_fblock {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19, .r25], x.gpr r = y.gpr r) :
    RelCT isa P (.block (fblock p)) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_init {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r25], x.gpr r = y.gpr r) :
    RelCT isa P (.block (([.li .r21 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r20 .r25 (p.n + p.forsSigLen)))
      fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_lblock {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19, .r20, .r21], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r21 .r22 ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19, Impl.SlhDsa.PPC64LE.Thash4.mov .r4 .r23,
        Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r20] : List Instr))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_next {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r20, .r21], x.gpr r = y.gpr r) :
    RelCT isa P (.block (([.addi .r20 .r20 p.xmssSigLen] : List Instr) ++ Impl.SlhDsa.PPC64LE.movV .r11 (2 ^ p.hp - 1) ++
      ([.logic .and .r23 .r22 .r11, .lsr .d .r22 .r22 p.hp, .addi .r21 .r21 1, .subi .r9 .r21 p.d] :
        List Instr))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_epi (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.restoreRegsAt Layout.oTop Impl.SlhDsa.PPC64LE.Shake.topSaved ++
      ([.li .r3 1] : List Instr))) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_lsr (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r7], x.gpr r = y.gpr r) :
    RelCT isa P (.block [.lsr .d .r11 .r7 8]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_ret2 (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ ([] : List Reg), x.gpr r = y.gpr r) :
    RelCT isa P (.block [.li .r3 2]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

end

/-! ## The layers -/

open VG.Proof.SlhDsa.X86_64.SignTop (hsFold)

/-- What two runs share: the pointers and lengths, and `sp`. -/
structure PubE (σ₁ σ₂ : State) : Prop where
  regs : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], σ₁.gpr r = σ₂.gpr r
  sp : σ₁.sp = σ₂.sp

/-- Before a layer's call. -/
structure LB (p : Params) (σ : State) (j : Nat) (u : State) : Prop where
  ctx : Ctx p σ u
  env : ∃ pk a16, Env p u.mem (σ.gpr .r10) pk a16
  r3 : u.gpr .r3 = σ.gpr .r10
  r4 : (u.gpr .r4).toNat < 2 ^ 32
  r5 : u.gpr .r5 = σ.gpr .r9 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r20 : u.gpr .r20 = σ.gpr .r9 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r21 : u.gpr .r21 = BitVec.ofNat 64 j

theorem lb_wp {p : Params} (hP : LP p) {σ t : State} (hK : SG p σ) {pre M₀ : List Byte} {T₀ I₀ j : Nat}
    (hI : I₀ < 2 ^ p.hp) (hj : j < p.d) (hL : LI p σ pre M₀ T₀ I₀ j t) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r21 .r22 ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19, Impl.SlhDsa.PPC64LE.Thash4.mov .r4 .r23,
        Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r20] : List Instr))) t (LB p σ j) := by
  have hd := hP.d22
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hP.hp9
  have hI' := X86_64.SignTop.hsFold_leaf p (M := M₀) (skSeed := chunk (skB p σ) p.n 0)
    (pkSeed := chunk (skB p σ) p.n 2) (idxTree := T₀) hI j
  obtain ⟨a, he⟩ := hL.env
  exact lblock_ok hP.sz hK hL.ctx he (by rw [hL.r21, BitVec.toNat_ofNat]; omega)
    fun u hcu heu hgu h3 h4 h5 _ => ⟨hcu, ⟨_, _, heu⟩, h3, by rw [h4, hL.r23, BitVec.toNat_ofNat]; omega,
      by rw [h5, hL.r20], by rw [hgu .r20 (by decide), hL.r20], by rw [hgu .r21 (by decide), hL.r21]⟩

/-- After a layer's call. -/
structure LC (p : Params) (σ : State) (j : Nat) (u : State) : Prop where
  sp : u.sp = σ.sp
  r20 : u.gpr .r20 = σ.gpr .r9 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r21 : u.gpr .r21 = BitVec.ofNat 64 j

theorem layer_ct {p : Params} (hS : Set7 p) (hP : LP p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)
    {pre₁ M₁ pre₂ M₂ : List Byte} {T₁ I₁ T₂ I₂ j : Nat} (hI₁ : I₁ < 2 ^ p.hp) (hI₂ : I₂ < 2 ^ p.hp)
    (hj : j < p.d) :
    RelCT isa (fun a b => LI p σ₁ pre₁ M₁ T₁ I₁ j a ∧ LI p σ₂ pre₂ M₂ T₂ I₂ j b)
      (Impl.SlhDsa.PPC64LE.Shake.layerBody p f) fun _ _ => True := by
  have hsl := hP.sigLt
  have hoff : p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
    rw [hP.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have e9 : σ₁.gpr .r9 = σ₂.gpr .r9 := hE.regs .r9 (by decide)
  have e10 : σ₁.gpr .r10 = σ₂.gpr .r10 := hE.regs .r10 (by decide)
  unfold Impl.SlhDsa.PPC64LE.Shake.layerBody
  refine relSeq (ct_lblock hS fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.ctx.sp, hy'.ctx.sp, hE.sp], fun r hr => ?_⟩)
    (fun a ha => lb_wp hP hK₁ hI₁ hj ha) (fun b hb => lb_wp hP hK₂ hI₂ hj hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hx'.ctx.r19, hy'.ctx.r19, e10]
    · rw [hx'.r20, hy'.r20, e9]
    · rw [hx'.r21, hy'.r21]
  have cwp : ∀ {σ : State}, SG p σ → ∀ u, LB p σ j u →
      WP isa (.call f.xmssName (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f)) u (LC p σ j) := fun hK u hu => by
    obtain ⟨pk, a, he⟩ := hu.env
    exact xmssCall_ok hP.sz (by omega) hx hxn hK hu.ctx hu.r3 hu.r4 hu.r5 hoff hP.xpos he
      fun s' hcs hpres _ _ _ _ => ⟨hcs.sp, by rw [hpres .r20 (by decide), hu.r20],
        by rw [hpres .r21 (by decide), hu.r21]⟩
  refine relSeq (RelCT.call hx.1 hx.2.1 [] [⟨σ₁.gpr .r10, scratchLen⟩,
      ⟨σ₁.gpr .r9 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩] fun a b ⟨ha, hb⟩ => ?_)
    (cwp hK₁) (cwp hK₂) (ct_next hS fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.sp, hy'.sp, hE.sp], fun r hr => ?_⟩)
  · obtain ⟨pk₁, a₁, he₁⟩ := ha.env
    obtain ⟨pk₂, a₂, he₂⟩ := hb.env
    obtain ⟨q₁, c₁, w₁⟩ := xmss_pre (by omega) hK₁ ha.ctx ha.r3 ha.r4 ha.r5 hoff hP.xpos he₁
    obtain ⟨q₂, c₂, w₂⟩ := xmss_pre (by omega) hK₂ hb.ctx hb.r3 hb.r4 hb.r5 hoff hP.xpos he₂
    rw [← e9, ← e10] at q₂ c₂ w₂
    refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
    simp only [xmssContract, State.withRegions_gpr]
    rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
      State.callEntry_gpr _ (by decide), ha.r3, hb.r3, ha.r5, hb.r5, e9, e10]
    exact ⟨rfl, rfl, by simp only [State.withRegions, State.callEntry]; rw [ha.ctx.sp, hb.ctx.sp, hE.sp]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx'.r20, hy'.r20, e9]
    · rw [hx'.r21, hy'.r21]

theorem loop_ct {p : Params} (hS : Set7 p) (hP : LP p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true) (hd1 : 1 ≤ p.d)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)
    {pre₁ M₁ pre₂ M₂ : List Byte} {T₁ I₁ T₂ I₂ : Nat} (hT₁ : T₁ < 2 ^ 64) (hT₂ : T₂ < 2 ^ 64)
    (hI₁ : I₁ < 2 ^ p.hp) (hI₂ : I₂ < 2 ^ p.hp) :
    RelCT isa (fun a b => LI p σ₁ pre₁ M₁ T₁ I₁ 0 a ∧ LI p σ₂ pre₂ M₂ T₂ I₂ 0 b)
      (.loop (Impl.SlhDsa.PPC64LE.Shake.layerBody p f) (.nonzero .d .r9)) fun _ _ => True := by
  have hd := hP.d22
  refine RelCT.mono (RelCT.loop (I := fun n a b => ∃ j, j < p.d ∧ n = p.d - j ∧
      LI p σ₁ pre₁ M₁ T₁ I₁ j a ∧ LI p σ₂ pre₂ M₂ T₂ I₂ j b) (fun n => RelCT.exists_ fun j => ?_) p.d)
    (fun a b ⟨h₁, h₂⟩ => ⟨0, by omega, by omega, h₁, h₂⟩) fun _ _ h => h
  by_cases hjn : j < p.d ∧ n = p.d - j
  · obtain ⟨hj, hn⟩ := hjn
    refine RelCT.mono (RelCT.wp (layer_ct hS hP hx hxn hK₁ hK₂ hE hI₁ hI₂ hj) (F₁ := fun (w : State) =>
        LI p σ₁ pre₁ M₁ T₁ I₁ (j + 1) w ∧ w.gpr .r9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d)
      (F₂ := fun (w : State) => LI p σ₂ pre₂ M₂ T₂ I₂ (j + 1) w ∧ w.gpr .r9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d)
      fun a b ⟨ha, hb⟩ => ⟨layer_ok hP hx hxn hK₁ hT₁ hI₁ hj ha, layer_ok hP hx hxn hK₂ hT₂ hI₂ hj hb⟩)
      (fun a b h => ⟨h.2.2.1, h.2.2.2⟩) fun a b ⟨_, ⟨ha, h9a⟩, ⟨hb, h9b⟩⟩ => ?_
    rw [eval_nonzero, eval_nonzero, h9a, h9b]
    refine ⟨rfl, fun _ => trivial, fun h => ⟨p.d - (j + 1), ?_, j + 1, ?_, rfl, ha, hb⟩⟩ <;>
    · by_cases e : j + 1 = p.d
      · rw [e, BitVec.sub_self] at h; simp at h
      · omega
  · exact RelCT.of_false fun a b ⟨h, h', _⟩ => hjn ⟨h, h'⟩

/-! ## The body -/

theorem notr11 : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], r ∉ [Reg.r11] := by decide

/-- Two runs of the body of `sign` with the hashes `hR` and `hD`, given the
hashes' own two runs. -/
theorem bodyWith_ct {p : Params} (hS : Set7 p) (hp : VPar p) (hP : LP p)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode p f).noFrames = true)
    (hprep : TreeBase.PrepOk p f.prep) (hpct : TreeBase.PrepCT f.prep)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)
    (h7₁ : (σ₁.gpr .r7).toNat < 256) (h7₂ : (σ₂.gpr .r7).toNat < 256) {hR hD : Prog isa}
    (hRok : ∀ σ t, SG p σ → (σ.gpr .r7).toNat < 256 → Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ)
    (hDok : ∀ σ t, SG p σ → (σ.gpr .r7).toNat < 256 → Ctx p σ t → HRegs σ t → bytesAt t.mem (σ.gpr .r9) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ)
    (hRct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hR fun _ _ => True)
    (hDct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (σ₁.gpr .r9) p.n = Rv p σ₁) ∧
      (Ctx p σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (σ₂.gpr .r9) p.n = Rv p σ₂)) hD fun _ _ => True) :
    RelCT isa (fun a b => (Only [.r11] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11] σ₂ b ∧ b.lr = σ₂.lr))
      (Impl.SlhDsa.PPC64LE.Shake.signBodyWith p f hR hD) fun _ _ => True := by
  have hz := hP.sz
  have hn := hz.n32
  have hsl := hP.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hP.sigLen]; omega
  have e : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], σ₁.gpr r = σ₂.gpr r := hE.regs
  have e9 := e .r9 (by decide)
  have e10 := e .r10 (by decide)
  rw [signBodyWith_eq]
  -- the first block
  refine relSeq (ct_pro hS fun x y ⟨⟨hx', _⟩, ⟨hy', _⟩⟩ => ⟨by rw [hx'.sp, hy'.sp, hE.sp], fun r hr => by
      rw [hx'.get r (notr11 r hr), hy'.get r (notr11 r hr), e r hr]⟩)
    (fun a ⟨ha, la⟩ => pro_ok hz hK₁ h7₁ ha la) (fun b ⟨hb, lb⟩ => pro_ok hz hK₂ h7₂ hb lb) ?_
  -- the hashes
  refine relSeq hRct (fun a ⟨ca, ra⟩ => hRok σ₁ a hK₁ h7₁ ca ra) (fun b ⟨cb, rb⟩ => hRok σ₂ b hK₂ h7₂ cb rb) ?_
  refine relSeq hDct (fun a ⟨ca, ra, Ra⟩ => hDok σ₁ a hK₁ h7₁ ca ra Ra)
    (fun b ⟨cb, rb, Rb⟩ => hDok σ₂ b hK₂ h7₂ cb rb Rb) ?_
  -- `thash4`'s table
  have hfit : (σ₁.gpr .r10).toNat + 65536 ≤ 2 ^ 64 := by have := hK₁.f_scr; simpa [scratchLen] using this
  refine relSeq (hpct (S := σ₁.gpr .r10) (sp := σ₁.sp) hfit
      (fun a ⟨ca, _, _, _⟩ => ⟨ca.r19, ca.sp, by rw [ca.wr, hK₁.wr]; simp [scratchLen]⟩)
      (fun b ⟨cb, _, _, _⟩ => ⟨by rw [cb.r19, e10], by rw [cb.sp, hE.sp], by rw [cb.wr, hK₂.wr, ← e10]; simp [scratchLen]⟩))
    (fun a ⟨ca, ra, Ra, Da⟩ => prep_step hn hprep hK₁ ca ra Ra Da hp.m64)
    (fun b ⟨cb, rb, Rb, Db⟩ => prep_step hn hprep hK₂ cb rb Rb Db hp.m64) ?_
  -- the indices and the lanes
  refine relSeq (ct_fblock hS fun x y ⟨⟨cx, rx, _⟩, ⟨cy, ry, _⟩⟩ => ⟨by rw [cx.sp, cy.sp, hE.sp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [cx.r19, cy.r19, e10]
      · rw [rx.r25, ry.r25, e9]⟩)
    (fun a ⟨ca, ra, Ra, Da, Ta⟩ => fblock_ok hp hK₁ ca ra Ra Da Ta)
    (fun b ⟨cb, rb, Rb, Db, Tb⟩ => fblock_ok hp hK₂ cb rb Rb Db Tb) ?_
  -- FORS
  have hI₁ := Iv_lt hp σ₁
  have hI₂ := Iv_lt hp σ₂
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hP.hp9
  refine relSeq (RelCT.call hf.1 hf.2.1 [] [⟨σ₁.gpr .r10, scratchLen⟩,
      ⟨σ₁.gpr .r9 + BitVec.ofNat 64 p.n, p.forsSigLen⟩] fun a b ⟨ha, hb⟩ => ?_)
    (fun a ha => fors_ok hp hP hf hfn hK₁ ha) (fun b hb => fors_ok hp hP hf hfn hK₂ hb) ?_
  · obtain ⟨q₁, c₁, w₁⟩ := fors_pre (by omega) hK₁ ha.ctx ha.r3 (by rw [ha.r5, BitVec.toNat_ofNat]; omega) ha.r4
      (by omega) hp.fpos ha.env
    obtain ⟨q₂, c₂, w₂⟩ := fors_pre (by omega) hK₂ hb.ctx hb.r3 (by rw [hb.r5, BitVec.toNat_ofNat]; omega) hb.r4
      (by omega) hp.fpos hb.env
    rw [← e9, ← e10] at q₂ c₂ w₂
    refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
    simp only [forsContract, State.withRegions_gpr]
    rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
      State.callEntry_gpr _ (by decide), ha.r3, hb.r3, ha.r4, hb.r4, e9, e10]
    exact ⟨rfl, rfl, by simp only [State.withRegions, State.callEntry]; rw [ha.ctx.sp, hb.ctx.sp, hE.sp]⟩
  -- the layers
  refine relSeq (ct_init hS fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.ctx.sp, hy'.ctx.sp, hE.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx'.r25, hy'.r25, e9]⟩)
    (fun a ha => init_wp hP hK₁ ha) (fun b hb => init_wp hP hK₂ hb) ?_
  refine relSeq (loop_ct hS hP hx hxn hp.d1 hK₁ hK₂ hE (Tv_lt hp σ₁) (Tv_lt hp σ₂) hI₁ hI₂)
    (fun a ha => loop_ok hP hx hxn hp.d1 hK₁ (Tv_lt hp σ₁) hI₁ ha)
    (fun b hb => loop_ok hP hx hxn hp.d1 hK₂ (Tv_lt hp σ₂) hI₂ hb) ?_
  exact ct_epi fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.ctx.sp, hy'.ctx.sp, hE.sp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx'.ctx.r19, hy'.ctx.r19, e10]⟩

theorem body_ct {p : Params} (hS : Set7 p) (hp : VParS p) (hP : LP p)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (hpr : f.prep = .block [])
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode p f).noFrames = true)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)
    (h7₁ : (σ₁.gpr .r7).toNat < 256) (h7₂ : (σ₂.gpr .r7).toNat < 256) :
    RelCT isa (fun a b => (Only [.r11] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11] σ₂ b ∧ b.lr = σ₂.lr))
      (Impl.SlhDsa.PPC64LE.Shake.signBody p f) fun _ _ => True := by
  have hz := hP.sz
  have e : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], σ₁.gpr r = σ₂.gpr r := hE.regs
  -- the registers the hashes read agree
  have hregs : ∀ {a b : State}, Ctx p σ₁ a → HRegs σ₁ a → Ctx p σ₂ b → HRegs σ₂ b →
      ∀ r ∈ [Reg.r19, .r20, .r21, .r22, .r23, .r24, .r25, .r28], a.gpr r = b.gpr r := fun ca ra cb rb r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ca.r19, cb.r19, e .r10 (by decide)]
    · rw [ra.r20, rb.r20, e .r4 (by decide)]
    · rw [ra.r21, rb.r21, e .r5 (by decide)]
    · rw [ra.r22, rb.r22, e .r6 (by decide)]
    · rw [ra.r23, rb.r23, e .r7 (by decide)]
    · rw [ra.r24, rb.r24, e .r8 (by decide)]
    · rw [ra.r25, rb.r25, e .r9 (by decide)]
    · rw [ca.r28, cb.r28, e .r10 (by decide)]
  refine bodyWith_ct hS hp.toVPar hP hx hxn hf hfn (by rw [hpr]; exact TreeBase.prepOk_shake hp.shake)
    (by rw [hpr]; exact KeyGen.prepCT_shake) hK₁ hK₂ hE h7₁ h7₂
    (fun _ _ hK _ c r => hashR_ok hz hp.shake hK c r)
    (fun _ _ hK _ c r R => hashD_ok hz hp.shake hp.m64 hK c r R)
    ?_ ?_
  · exact Top.hashM_ct fun a b ⟨⟨ca, ra⟩, ⟨cb, rb⟩⟩ =>
      ⟨hashInR hz hK₁ ca ra, hashInR hz hK₂ cb rb, by rw [ca.sp, cb.sp, hE.sp], fun r hr => hregs ca ra cb rb r (by
        simp only [hashRegs, Top.mPieces, Impl.SlhDsa.PPC64LE.Shake.piece, List.cons_append, List.nil_append,
          List.flatMap_cons, List.flatMap_nil, Piece.regs, List.mem_cons, List.not_mem_nil,
          or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)⟩
  · exact Top.hashM_ct fun a b ⟨⟨ca, ra, _⟩, ⟨cb, rb, _⟩⟩ =>
      ⟨hashInD hz hp.m64 hK₁ ca ra, hashInD hz hp.m64 hK₂ cb rb, by rw [ca.sp, cb.sp, hE.sp],
        fun r hr => hregs ca ra cb rb r (by
        simp only [hashRegs, Top.mPieces, Impl.SlhDsa.PPC64LE.Shake.piece, List.cons_append, List.nil_append,
          List.flatMap_cons, List.flatMap_nil, Piece.regs, List.mem_cons, List.not_mem_nil,
          or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)⟩

/-! ## The function -/

/-- `sign` with the body `b` is constant time, given the body's two runs. -/
theorem signWith_ct {p : Params} {b : Prog isa}
    (hb : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ → (σ₁.gpr .r7).toNat < 256 → (σ₂.gpr .r7).toNat < 256 →
      RelCT isa (fun a b => (Only [.r11] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11] σ₂ b ∧ b.lr = σ₂.lr)) b
        fun _ _ => True) :
    ConstantTime isa (sgK p).pre (sgK p).pub (Impl.SlhDsa.PPC64LE.Shake.signWith b) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨p3, p4, p5, p6, p7, p8, p9, p10, psp⟩ := hpub
  have hK₁ : SG p s₁ := h₁
  have hK₂ : SG p s₂ := h₂
  have hE : PubE s₁ s₂ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption, psp⟩
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.PPC64LE.Shake.signWith b) fun _ _ => True := by
    unfold Impl.SlhDsa.PPC64LE.Shake.signWith
    refine relSeq (ct_lsr fun x y ⟨hx', hy'⟩ => ⟨by rw [hx', hy', psp], fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hx', hy', p7]⟩)
      (fun a ha => by rw [ha]; exact lsr_wp s₁) (fun b hb => by rw [hb]; exact lsr_wp s₂) ?_
    refine RelCT.ite (fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => by rw [eval_nonzero, eval_nonzero, ha, hb, p7])
      (ct_ret2 fun x y ⟨⟨⟨ox, _⟩, ⟨oy, _⟩⟩, _⟩ => ⟨by rw [ox.sp, oy.sp, psp], fun _ h => absurd h List.not_mem_nil⟩) ?_
    have h7 : ∀ {σ a : State}, a.gpr .r11 = σ.gpr .r7 >>> 8 → isa.eval (.nonzero .d .r11) a = some false →
        (σ.gpr .r7).toNat < 256 := fun {σ a} ha hc => by
      rw [eval_nonzero, ha, Option.some.injEq, lsr8_eq, decide_eq_false_iff_not] at hc; omega
    by_cases hl : (s₁.gpr .r7).toNat < 256
    · exact RelCT.mono (hb s₁ s₂ hK₁ hK₂ hE hl (by rw [← p7]; exact hl))
        (fun a b ⟨⟨⟨oa, la, _⟩, ⟨ob, lb, _⟩⟩, _⟩ => ⟨⟨oa, la⟩, ⟨ob, lb⟩⟩) fun _ _ h => h
    · exact RelCT.of_false fun a b ⟨⟨⟨_, _, ha⟩, _⟩, hc⟩ => hl (h7 ha hc)
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

def sgSat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r6 => 0x3000 | .r8 => 0x4000 | .r9 => 0x100000 | .r10 => 0x100000000 | _ => 0
  lr := 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, p.n⟩]
  wr := [⟨0x100000, p.sigLen⟩, ⟨0x100000000, scratchWords * 8⟩]

theorem sg_implies {p : Params} (hz : Sz p) (hsl : p.sigLen < 2 ^ 31) :
    (sgK p).Implies (Spec.SlhDsa.signContract p PPC64LE.abi 48) := by
  have hn := hz.n32
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨sgSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 l1 l2 l3 l4 l5 l6 a19 a20 a21 a22 a23
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, l1, l2, l3, l4, l5, l6, a19, a20, a21, a22, a23, h⟩
  · sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    obtain ⟨hsp, -, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, hsp⟩
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
    sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs, sgSat]
    sig_and_intros
    all_goals first
      | rfl
      | omega
      | (simp only [BitVec.reduceToNat]; omega)
      | (simp only [scratchWords, BitVec.reduceToNat]; omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [scratchWords, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)

/-- `sign` with the body `b` meets `signContract` in constant time, given the
body's correctness and its two runs. -/
theorem signWith_verified {p : Params} (hz : Sz p) (hsl : p.sigLen < 2 ^ 31) {b : Prog isa}
    (hbody : ∀ σ s, SG p σ → (σ.gpr .r7).toNat < 256 → Only [.r11] σ s → s.lr = σ.lr → WP isa b s (BodyPost p σ))
    (hb : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ → (σ₁.gpr .r7).toNat < 256 → (σ₂.gpr .r7).toNat < 256 →
      RelCT isa (fun a b => (Only [.r11] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11] σ₂ b ∧ b.lr = σ₂.lr)) b
        fun _ _ => True) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.signWith b) (Spec.SlhDsa.signContract p PPC64LE.abi 48) :=
  Verified.of_correct (fun _ h => by
      obtain ⟨t, s', e, hq⟩ := signWith_wp hbody h
      exact ⟨t, s', e, hq.1, hq.2⟩)
    (signWith_ct hb) (sg_implies hz hsl)

/-- `vg_slhdsa_shake_*_sign` for a SHAKE parameter set `p`, over any
`forsSign` and `xmssTree` verified against their contracts (and without
frames), meets `signContract` in constant time. -/
theorem sign_verified {p : Params} (hS : Set7 p) (hp : VParS p) (hP : LP p)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (hpr : f.prep = .block [])
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode p f).noFrames = true) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.sign p f) (Spec.SlhDsa.signContract p PPC64LE.abi 48) :=
  signWith_verified hP.sz hp.sigLt (fun _ _ hK h7 hs hl => body_ok hp hP hpr hx hxn hf hfn hK h7 hs hl)
    fun _ _ hK₁ hK₂ hE h7₁ h7₂ => body_ct hS hp hP hpr hx hxn hf hfn hK₁ hK₂ hE h7₁ h7₂

/-- What the layers need, of the seven parameter sets. -/
theorem Set7.lp {p : Params} (hp : Set7 p) : LP p := by
  have hz := hp.sz
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
    exact ⟨hz, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `VParS` of the six SHAKE parameter sets. -/
theorem Shake6.parS {p : Params} (hp : Shake6 p) : VParS p := X86_64.VerifyTop.S6.parS hp

/-- `vg_slhdsa_shake_*_sign` for each SHAKE parameter set, over any
`forsSign` and `xmssTree` verified against their contracts (and without
frames), meets `signContract` in constant time. -/
theorem sign_verified6 {p : Params} (hp : Shake6 p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (hpr : f.prep = .block [])
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode p f).noFrames = true) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.sign p f) (Spec.SlhDsa.signContract p PPC64LE.abi 48) :=
  sign_verified (.inl hp) (Shake6.parS hp) (Set7.lp (.inl hp)) hpr hx hxn hf hfn

end VG.Proof.SlhDsa.PPC64LE.Sign
