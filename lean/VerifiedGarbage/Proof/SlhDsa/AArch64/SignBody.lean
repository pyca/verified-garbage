module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignLoop
public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignHash
public import VerifiedGarbage.Proof.SlhDsa.AArch64.TopIdx
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on AArch64, `sign`: the body

The code after the hashes: the digest's indices, `PK.seed` and layer 0's
tree address in the lanes, and FORS's arguments (`fblock_ok`);
then the body as a whole (`body_ok`): `slh_sign_internal` of the formatted
message to `sig` (`SignTopSpec.signInternal_eq`), and 1.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sign

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar VParS)
open VG.Proof.MlKem.AArch64 (Only Keep wp_nil wp_addImm wp_movz)

/-- The digest's indices. -/
abbrev Tv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.1
abbrev Iv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.2

/-- The code after the hashes. -/
abbrev fcode (p : Params) : Prog isa :=
  .seq (.block (Impl.SlhDsa.AArch64.Shake.parseIdx p ++
      ([.movz .x .x10 0 0, Impl.SlhDsa.AArch64.Thash4.mov .x11 .x22] : List Instr)))
    (.seq (Impl.SlhDsa.AArch64.Shake.lanesCall p) (.block [Impl.SlhDsa.AArch64.Thash4.mov .x0 .x19,
      .addImm .x .x1 .x25 p.n, Impl.SlhDsa.AArch64.Thash4.mov .x2 .x23]))

/-- What holds at FORS's call. -/
structure FPre (p : Params) (σ u : State) : Prop where
  ctx : Ctx p σ u
  env : Env p u.mem (σ.gpr .x7) (chunk (skB p σ) p.n 2) (layerTree 0 (Tv p σ))
  x0 : u.gpr .x0 = σ.gpr .x7
  x1 : u.gpr .x1 = σ.gpr .x6 + BitVec.ofNat 64 p.n
  x2 : u.gpr .x2 = BitVec.ofNat 64 (Iv p σ)
  x22 : u.gpr .x22 = BitVec.ofNat 64 (Tv p σ)
  x23 : u.gpr .x23 = BitVec.ofNat 64 (Iv p σ)
  x25 : u.gpr .x25 = σ.gpr .x6
  r : bytesAt u.mem (σ.gpr .x6) p.n = Rv p σ
  dig : bytesAt u.mem (at' (σ.gpr .x7) Layout.oDigest) p.m = Dv p σ

theorem fblock_ok {p : Params} (hp : VPar p) {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t)
    (hR : bytesAt t.mem (σ.gpr .x6) p.n = Rv p σ)
    (hD : bytesAt t.mem (at' (σ.gpr .x7) Layout.oDigest) p.m = Dv p σ)
    (htab : (famOf p).Tab (chunk (skB p σ) p.n 2) t.mem (σ.gpr .x7)) :
    WP isa (fcode p) t (FPre p σ) := by
  have hz : Sz p := ⟨hp.n, hp.len, hp.w4, hp.fam⟩
  have hn := hz.n32
  have hw : (⟨σ.gpr .x7, scratchLen⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  have hsig : p.n ≤ p.sigLen := by simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hm := hp.m64
  refine WP.seq (parseIdx_ok hp hc.x19 hw fun s₂ o₂ e22 e23 => ?_)
  rw [hD] at e22 e23
  refine wp_movz fun s₃ o₃ e₃ => wp_addImm (by decide) fun s₃' o₃' e₃' => wp_nil ?_
  have hT : Tv p σ < 2 ^ 64 := by
    have := hp.tb; have := hp.tb'; simp only [Tv, splitDigest]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  have k₃ := (o₂.trans (o₃.trans o₃')).keep
  have hm₃ : s₃'.mem = t.mem := by rw [o₃'.mem, o₃.mem, o₂.mem]
  have h10 : s₃'.gpr .x10 = 0 := by rw [o₃'.get .x10, e₃]; rfl
  have h11 : s₃'.gpr .x11 = BitVec.ofNat 64 (Tv p σ) := by rw [e₃', BitVec.add_zero, o₃.get .x22, e22]
  refine WP.seq (lanesCall_ok (p := p) hz.nv (by rw [k₃.get .x19, hc.x19]) (by rw [k₃.wr]; exact hw)
    (by rw [h10]; decide) fun s₄ k₄ f₄ b₄ a₄ => ?_)
  rw [h10, h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT] at a₄
  rw [hm₃] at f₄ b₄
  refine wp_addImm (by decide) fun s₅ o₅ e₅ => wp_addImm (by omega) fun s₆ o₆ e₆ =>
    wp_addImm (by decide) fun s₇ o₇ e₇ => wp_nil ?_
  have k₇ : Keep [.x9, .x10, .x22, .x11, .x23, .x12, .x13, .x14, .x16, .x17, .x30, .x0, .x1, .x2] t s₇ :=
    (k₃.trans (k₄.trans (o₅.trans (o₆.trans o₇)).keep)).mono (by decide)
  have hm₇ : s₇.mem = s₄.mem := by rw [o₇.mem, o₆.mem, o₅.mem]
  have hpk : bytesAt t.mem (at' (σ.gpr .x7) Layout.oPkSeed) p.n = chunk (skB p σ) p.n 2 := by
    rw [show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide), key_chunk p σ (by decide)]
  have h23 : s₄.gpr .x23 = BitVec.ofNat 64 (Iv p σ) := by rw [k₄.get .x23, o₃'.get .x23, o₃.get .x23, e23]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.of_frame hn hK k₇.rd k₇.wr k₇.sp (k₇.get .x19) (fun r hr => k₇.get r (by revert r; decide)) k₇.vcs
      (by rw [hm₇]; exact f₄) (lanes_free hn σ)
  · rw [hm₇]; exact env_lanes hn htab f₄ (fun j hj b hb => (b₄ j hj b hb).trans hpk) a₄
  · rw [o₇.get .x0, o₆.get .x0, e₅, BitVec.add_zero, k₄.get .x19, k₃.get .x19, hc.x19]
  · rw [o₇.get .x1, e₆, o₅.get .x25, k₄.get .x25, k₃.get .x25, hr.x25]
  · rw [e₇, BitVec.add_zero, o₆.get .x23, o₅.get .x23, h23]
  · rw [o₇.get .x22, o₆.get .x22, o₅.get .x22, k₄.get .x22, o₃'.get .x22, o₃.get .x22, e22]
  · rw [o₇.get .x23, o₆.get .x23, o₅.get .x23, h23]
  · rw [k₇.get .x25, hr.x25]
  · rw [hm₇, bytesAt_frame f₄ (fun r hr => (hK.sig_scr.sub_left (Region.sub_prefix hsig)).sub_right (lanes_sub hn hr))
      (by omega), hR]
  · rw [hm₇, bytesAt_frame f₄ (fun r hr => lanes_disj hn hr (by simp only [Layout.oDigest, Layout.oA]; omega))
      (by omega), hD]

theorem bytesAt_take (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  apply List.ext_getElem (by simp [bytesAt]; omega)
  intro i h₁ h₂
  simp [bytesAt]

/-- `Fns.prep`: `thash4`'s table of `PK.seed`, keeping what the body's
hashes left. -/
theorem prep_step {p : Params} (hn : p.n ≤ 32) {f : Impl.SlhDsa.AArch64.Shake.Fns} (hprep : TreeBase.PrepOk p f.prep)
    {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) (hR : bytesAt t.mem (σ.gpr .x6) p.n = Rv p σ)
    (hD : bytesAt t.mem (at' (σ.gpr .x7) Layout.oDigest) p.m = Dv p σ) (hm : p.m ≤ 64) :
    WP isa f.prep t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .x6) p.n = Rv p σ ∧
      bytesAt t'.mem (at' (σ.gpr .x7) Layout.oDigest) p.m = Dv p σ ∧
      (famOf p).Tab (chunk (skB p σ) p.n 2) t'.mem (σ.gpr .x7) := by
  have hw : (⟨σ.gpr .x7, 65536⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp [scratchLen]
  have hfit : (σ.gpr .x7).toNat + 65536 ≤ 2 ^ 64 := by have := hK.f_scr; simpa [scratchLen] using this
  refine WP.mono (hprep t _ hc.x19 hw hfit) fun t' ⟨hrd, hwr, hsp, hcs, _, hv, htab, hf⟩ => ?_
  have hfree : ∀ r ∈ [(⟨σ.gpr .x7, 1024⟩ : Region), ⟨at' (σ.gpr .x7) tabOff, 64⟩], Free p σ r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl ⟨Region.sub_prefix (by simp only [scratchLen]; omega),
        (Offset.disjoint_base (σ.gpr .x7) (d := Layout.oTop) (n := 256) (k := 1024) (by simp only [Layout.oTop]; omega)
          (by simp only [Layout.oTop]; omega)).symm⟩
    · exact .inl ⟨Offset.sub_base (σ.gpr .x7) (d := tabOff) (n := 64) (k := scratchLen)
          (by simp only [scratchLen, tabOff]; omega),
        Offset.disjoint (σ.gpr .x7) (d := tabOff) (n := 64) (e := Layout.oTop) (k := 256)
          (by simp only [Layout.oTop, tabOff]; omega) (by simp only [tabOff]; omega)
          (by simp only [Layout.oTop]; omega)⟩
  have keepS : ∀ {o l : Nat}, 1024 ≤ o → o + l ≤ tabOff ∨ tabOff + 64 ≤ o → o + l ≤ 65536 →
      bytesAt t'.mem (at' (σ.gpr .x7) o) l = bytesAt t.mem (at' (σ.gpr .x7) o) l := fun {o l} h₁ h₂ h₃ =>
    bytesAt_frame hf (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint_base _ h₁ (by omega)
      · exact Offset.disjoint _ (by simp only [tabOff] at h₂ ⊢; omega) (by omega) (by simp only [tabOff]; omega))
      (by omega)
  refine ⟨hc.of_frame hn hK hrd hwr hsp (hcs _ (by decide) (by decide)) (fun r hr => hcs r (by revert r; decide)
      (by revert r; decide)) hv hf hfree, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hcs _ (by decide) (by decide), hr.x20]
  · rw [hcs _ (by decide) (by decide), hr.x21]
  · rw [hcs _ (by decide) (by decide), hr.x22]
  · rw [hcs _ (by decide) (by decide), hr.x23]
  · rw [hcs _ (by decide) (by decide), hr.x24]
  · rw [hcs _ (by decide) (by decide), hr.x25]
  · rw [bytesAt_frame hf (fun r hr => ?_) (by omega), hR]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hsig : p.n ≤ p.sigLen := by simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hs : Region.Disjoint ⟨σ.gpr .x6, p.n⟩ ⟨σ.gpr .x7, scratchLen⟩ :=
      hK.sig_scr.sub_left (Region.sub_prefix hsig)
    rcases hr with rfl | rfl
    · exact hs.sub_right (Region.sub_prefix (by simp only [scratchLen]; omega))
    · exact hs.sub_right (Offset.sub_base (σ.gpr .x7) (d := tabOff) (n := 64) (k := scratchLen)
        (by simp only [scratchLen, tabOff]; omega))
  · rw [keepS (by simp only [Layout.oDigest]; omega) (.inl (by simp only [Layout.oDigest, tabOff]; omega))
      (by simp only [Layout.oDigest]; omega), hD]
  · rw [show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide), key_chunk p σ (by decide)] at htab
    exact htab

theorem signBodyWith_eq (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) (hR hD : Prog isa) :
    Impl.SlhDsa.AArch64.Shake.signBodyWith p f hR hD =
      .seq (.block (proCode p)) (.seq hR (.seq hD (.seq f.prep
          (.seq (fcode p)
            (.seq (.call f.forsName (Impl.SlhDsa.AArch64.Shake.forsCode p f))
              (.seq (.block (([.movz .x .x21 0 0] : List Instr) ++ Impl.SlhDsa.AArch64.lea .x20 .x25 (p.n + p.forsSigLen)))
                (.seq (.loop (Impl.SlhDsa.AArch64.Shake.layerBody p f) (.nonzero .x .x9))
                  (.block (Impl.SlhDsa.AArch64.restoreRegsAt Layout.oTop Impl.SlhDsa.AArch64.Shake.topSaved ++
                    ([.movz .x .x0 1 0] : List Instr)))))))))) := by
  simp only [Impl.SlhDsa.AArch64.Shake.signBodyWith, List.append_assoc]

/-- FORS's signature and public key, of the entry state `σ`. -/
abbrev sigFv (p : Params) (σ : State) : List Byte :=
  forsSign p (splitDigest p (Dv p σ)).1 (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2)
    (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))
abbrev pkFv (p : Params) (σ : State) : List Byte :=
  forsPkFromSig p (sigFv p σ) (splitDigest p (Dv p σ)).1 (chunk (skB p σ) p.n 2) (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))

/-- After FORS. -/
structure FP (p : Params) (σ s' : State) : Prop where
  ctx : Ctx p σ s'
  x22 : s'.gpr .x22 = BitVec.ofNat 64 (Tv p σ)
  x23 : s'.gpr .x23 = BitVec.ofNat 64 (Iv p σ)
  x25 : s'.gpr .x25 = σ.gpr .x6
  msg : bytesAt s'.mem (at' (σ.gpr .x7) Layout.oMsg) p.n = pkFv p σ
  sig : bytesAt s'.mem (σ.gpr .x6) (p.n + p.forsSigLen) = Rv p σ ++ sigFv p σ
  env : ∃ a16, Env p s'.mem (σ.gpr .x7) (chunk (skB p σ) p.n 2) a16

theorem Tv_lt {p : Params} (hp : VPar p) (σ : State) : Tv p σ < 2 ^ 64 := by
  have := hp.tb; have := hp.tb'; simp only [Tv, splitDigest]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem Iv_lt {p : Params} (hp : VPar p) (σ : State) : Iv p σ < 2 ^ p.hp := by
  simp only [Iv, splitDigest, hp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The call of FORS. -/
theorem fors_ok {p : Params} (hp : VPar p) (hP : LP p) {f : Impl.SlhDsa.AArch64.Shake.Fns}
    (hf : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.AArch64.Shake.forsCode p f).aarch64Depth ≤ 3)
    {σ u : State} (hK : SG p σ) (hu : FPre p σ u) :
    WP isa (.call f.forsName (Impl.SlhDsa.AArch64.Shake.forsCode p f)) u (FP p σ) := by
  have hz := hP.sz
  have hn := hz.n32
  have hsl := hP.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hP.sigLen]; omega
  have hI := Iv_lt hp σ
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hP.hp9
  refine forsCall_ok hz hsl hf hfn hK hu.ctx hu.x0 (by rw [hu.x2, BitVec.toNat_ofNat]; omega) hu.x1
    (by omega) hp.fpos hu.env fun s' hcs hpres he hsig hpk hF => ?_
  have g : ∀ r ∈ [Reg.x19, .x22, .x23, .x25], s'.gpr r = u.gpr r := fun r hr =>
    hpres r (by revert r; decide) (by revert r; decide)
  have hmd : mdAt p u.mem (σ.gpr .x7) = (splitDigest p (Dv p σ)).1 := by
    simp only [mdAt, splitDigest]
    rw [← hu.dig, bytesAt_take _ _ (by rw [hp.m]; omega)]
  rw [hmd, hu.x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), key_chunk p σ (by decide)] at hsig hpk
  have hR' : bytesAt s'.mem (σ.gpr .x6) p.n = Rv p σ := by
    rw [bytesAt_frame hF (fun r hr => ?_) (by omega), hu.r]
    rcases List.mem_append.mp hr with hr | hr
    · exact (hK.sig_scr.sub_left (Region.sub_prefix (base := σ.gpr .x6) (len := p.n) (len' := p.sigLen) (by omega))).sub_right
        (changes_in hz r hr).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.base_disjoint _ (Nat.le_refl _) (by omega)
      · exact ((hK.stk_sig.sub_left (below_sub (by decide) (by decide))).sub_right
          (Region.sub_prefix (base := σ.gpr .x6) (len := p.n) (len' := p.sigLen) (by omega))).symm
  exact ⟨hcs, by rw [g .x22 (by decide), hu.x22], by rw [g .x23 (by decide), hu.x23], by rw [g .x25 (by decide), hu.x25],
    hpk, by rw [KeyGen.bytesAt_add', hR', hsig], ⟨_, he⟩⟩

/-- The block after FORS. -/
theorem init_wp {p : Params} (hP : LP p) {σ t : State} (hK : SG p σ) (ht : FP p σ t) :
    WP isa (.block (([.movz .x .x21 0 0] : List Instr) ++ Impl.SlhDsa.AArch64.lea .x20 .x25 (p.n + p.forsSigLen))) t
      (LI p σ (Rv p σ ++ sigFv p σ) (pkFv p σ) (Tv p σ) (Iv p σ) 0) := by
  have hsl := hP.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hP.sigLen]; omega
  rw [← List.append_nil (([.movz .x .x21 0 0] : List Instr) ++ Impl.SlhDsa.AArch64.lea .x20 .x25 (p.n + p.forsSigLen))]
  refine init_ok (p := p) (is := []) (by omega) fun w o e21 e20 => wp_nil ?_
  exact ⟨ht.ctx.of_frame hP.sz.n32 hK o.rd o.wr o.sp (o.get .x19) (fun r hr => o.get r (by revert r; decide)) o.vcs
      (rs := []) (fun x _ => by rw [o.mem]) (fun _ h => absurd h List.not_mem_nil),
    by rw [e20, ht.x25, Nat.zero_mul, Nat.add_zero], by rw [e21]; rfl,
    by rw [o.get .x22, ht.x22]; rfl, by rw [o.get .x23, ht.x23]; rfl,
    by rw [o.mem, ht.msg]; rfl,
    by rw [o.mem, Nat.zero_mul, Nat.add_zero, ht.sig]; simp,
    by obtain ⟨a, he⟩ := ht.env; exact ⟨a, by rw [o.mem]; exact he⟩⟩

/-- The body of `sign` with the hashes `hR` and `hD`, for any `forsSign` and
`xmssTree` verified against their contracts. -/
theorem bodyWith_ok {p : Params} (hp : VPar p) (hP : LP p) {f : Impl.SlhDsa.AArch64.Shake.Fns}
    (hx : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.AArch64.Shake.xmssCode p f).aarch64Depth ≤ 3)
    (hf : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.AArch64.Shake.forsCode p f).aarch64Depth ≤ 3)
    (hprep : TreeBase.PrepOk p f.prep)
    {σ s : State} (hK : SG p σ) (h4 : (σ.gpr .x4).toNat < 256) (hs : Only [.x9] σ s) {hR hD : Prog isa}
    (hRok : ∀ t, Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .x6) p.n = Rv p σ)
    (hDok : ∀ t, Ctx p σ t → HRegs σ t → bytesAt t.mem (σ.gpr .x6) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .x6) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .x7) Layout.oDigest) p.m = Dv p σ) :
    WP isa (Impl.SlhDsa.AArch64.Shake.signBodyWith p f hR hD) s (BodyPost p σ) := by
  have hz := hP.sz
  rw [signBodyWith_eq]
  refine WP.seq (WP.mono (pro_ok hz hK h4 hs) fun t₁ ⟨c₁, r₁⟩ => ?_)
  refine WP.seq (WP.mono (hRok t₁ c₁ r₁) fun t₂ ⟨c₂, r₂, R₂⟩ => ?_)
  refine WP.seq (WP.mono (hDok t₂ c₂ r₂ R₂) fun t₃ ⟨c₃, r₃, R₃, D₃⟩ => ?_)
  refine WP.seq (WP.mono (prep_step hz.n32 hprep hK c₃ r₃ R₃ D₃ hp.m64) fun t₄ ⟨c₄, r₄, R₄, D₄, T₄⟩ => ?_)
  refine WP.seq (WP.mono (fblock_ok hp hK c₄ r₄ R₄ D₄ T₄) fun u hu => ?_)
  refine WP.seq (WP.mono (fors_ok hp hP hf hfn hK hu) fun s' hs' => ?_)
  refine WP.seq (WP.mono (init_wp hP hK hs') fun w hw => ?_)
  refine WP.seq (WP.mono (loop_ok hP hx hxn hp.d1 hK (Tv_lt hp σ) (Iv_lt hp σ) hw) fun t₄ h₄ => ?_)
  refine WP.mono (epi_ok hK h₄.ctx) fun w ⟨habi, hret, hm⟩ => ⟨habi, hret, ?_⟩
  rw [hm, hP.sigLen, h₄.sig, X86_64.SignTop.signInternal_eq hp]

/-- The body of `sign` (SHAKE), for any `forsSign` and `xmssTree` verified against their contracts. -/
theorem body_ok {p : Params} (hp : VParS p) (hP : LP p) {f : Impl.SlhDsa.AArch64.Shake.Fns}
    (v : Proof.Sha3.AArch64.Permutation) (hv : f.keccak = v.callee) (hpr : f.prep = .block [])
    (hx : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.AArch64.Shake.xmssCode p f).aarch64Depth ≤ 3)
    (hf : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.AArch64.Shake.forsCode p f).aarch64Depth ≤ 3)
    {σ s : State} (hK : SG p σ) (h4 : (σ.gpr .x4).toNat < 256) (hs : Only [.x9] σ s) :
    WP isa (Impl.SlhDsa.AArch64.Shake.signBody p f) s (BodyPost p σ) :=
  bodyWith_ok hp.toVPar hP hx hxn hf hfn (by rw [hpr]; exact TreeBase.prepOk_shake hp.shake) hK h4 hs
    (fun _ c r => hashR_ok hP.sz hp.shake v hv hK c r)
    (fun _ c r R => hashD_ok hP.sz hp.shake hp.m64 v hv hK c r R)

end VG.Proof.SlhDsa.AArch64.Sign
