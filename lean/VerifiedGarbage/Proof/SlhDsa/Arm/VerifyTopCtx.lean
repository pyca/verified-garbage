module

-- separate module: the state of the body and its first block, which the digest, the calls and the constant-time proofs share

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTop
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `verify`: the body's first block

From the entry state `σ` (`scratch = scrB σ`): `Ctx` holds once the body's
first block (`verifyPro`) has saved the caller's registers at `oTop`, kept
the arguments in `r4`–`r8` and `r10`, written the formatted message's header
at `oHdr` and copied `PK.seed` and `PK.root` to `oPkSeed` and `oPkRoot`
(`pro_ok`): the permissions and `sp`, `r4 = scratch`, the saved registers,
the header and the keys, and that memory changed only in `scratch` and the
16 bytes below `sp`. Writes in `scratch` outside `PROT` (`oTop` to
`oDigest`) or below `sp` keep it (`Ctx.of_frame`). The digest's hash reads
the message and the context string from `r5`–`r8`, and `R` from `r10`
(`HRegs`). As AArch64's (`Proof/SlhDsa/AArch64/VerifyTopCtx.lean`); the
SHAKE and SHA2 parameter sets share it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.Sign (msgA msgL ctxA ctxL scrB SCR ARGS STK PROT Only12 prot_scr prot_sub)

/-- In the body, after its first block. -/
structure Ctx (p : Params) (σ t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  r4 : t.gpr .r4 = scrB σ
  saved : TopSaved t.mem (scrB σ) σ
  hdr : bytesAt t.mem (at' (scrB σ) Layout.oHdr) 2 = [0, BitVec.ofNat 8 (ctxL σ)]
  keys : ∀ c < 2, bytesAt t.mem (at' (scrB σ) (Layout.oPkSeed + 32 * c)) p.n =
    bytesAt σ.mem (at' (σ.gpr .r0) (p.n * c)) p.n
  frame : Frame [SCR σ, STK σ] σ.mem t.mem

/-- The registers the digest's hash reads: `msg`, `msg_len`, `ctx`,
`ctx_len`, and `sig`. -/
structure HRegs (σ t : State) : Prop where
  r5 : t.gpr .r5 = σ.gpr .r1
  r6 : t.gpr .r6 = σ.gpr .r2
  r7 : t.gpr .r7 = σ.gpr .r3
  r8 : t.gpr .r8 = stackArg σ 0
  r10 : t.gpr .r10 = sigV σ

theorem HRegs.of {σ t t' : State} (h : HRegs σ t) (hg : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r10], t'.gpr r = t.gpr r) :
    HRegs σ t' :=
  ⟨(hg .r5 (by decide)).trans h.r5, (hg .r6 (by decide)).trans h.r6, (hg .r7 (by decide)).trans h.r7,
    (hg .r8 (by decide)).trans h.r8, (hg .r10 (by decide)).trans h.r10⟩

/-- A region the body may write without breaking `Ctx`. -/
def Free (σ : State) (r : Region) : Prop :=
  (Region.Sub r (SCR σ) ∧ r.Disjoint (PROT σ)) ∨ Region.Sub r (STK σ)

theorem frame_free {σ : State} {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (h : ∀ r ∈ rs, Free σ r) : Frame [SCR σ, STK σ] m m' :=
  hf.sub fun r hr => by
    rcases h r hr with ⟨h1, -⟩ | h1
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩

/-- Bytes of `PROT` are kept by writes in free regions. -/
theorem prot_keep {p : Params} {σ : State} (hK : VG p σ) {rs : List Region}
    (h : ∀ r ∈ rs, Free σ r) {a : Addr} {n : Nat} (ha : Region.Sub ⟨a, n⟩ (PROT σ)) :
    ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r := fun r hr => by
  have hs : Region.Sub ⟨a, n⟩ (SCR σ) := fun x hx => prot_scr σ x (ha x hx)
  rcases h r hr with ⟨-, h1⟩ | h1
  · exact h1.symm.sub_left ha
  · exact (hK.stk_scr.symm.sub_left hs).sub_right h1

/-- `TopSaved` past writes of free regions. -/
theorem saved_keep {p : Params} {σ : State} (hK : VG p σ) {rs : List Region} (h : ∀ r ∈ rs, Free σ r)
    {m m' : Mem} (hf : Frame rs m m') (hs : TopSaved m (scrB σ) σ) : TopSaved m' (scrB σ) σ :=
  hs.frame hf (prot_keep hK h (prot_sub σ (Nat.le_refl _) (by omega_using [])))

theorem Ctx.of_frame {p : Params} (hn : p.n ≤ 32) {σ t t' : State} (hK : VG p σ) (hc : Ctx p σ t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (h4 : t'.gpr .r4 = t.gpr .r4)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hfr : ∀ r ∈ rs, Free σ r) : Ctx p σ t' := by
  refine ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.sp, h4.trans hc.r4,
    saved_keep hK hfr hf hc.saved, ?_, fun c hc' => ?_, hc.frame.trans (frame_free hf hfr)⟩
  · rw [bytesAt_frame hf (prot_keep hK hfr (prot_sub σ (by simp only [Layout.oHdr]; omega_using [])
      (by simp only [Layout.oHdr, Layout.oTop]; omega_using []))) (by decide)]
    exact hc.hdr
  · rw [bytesAt_frame hf (prot_keep hK hfr (prot_sub σ (by rw [oPkSeed_eq, oTop_eq]; omega_using [])
      (by rw [oPkSeed_eq, oTop_eq]; omega_using [hc', hn]))) (by omega_using [hn])]
    exact hc.keys c hc'

/-- `Ctx` across code that changes nothing but registers other than `r4`. -/
theorem Ctx.of_regs {p : Params} {σ t t' : State} (hc : Ctx p σ t) (hrd : t'.rd = t.rd)
    (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (h4 : t'.gpr .r4 = t.gpr .r4) (hm : t'.mem = t.mem) : Ctx p σ t' :=
  ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.sp, h4.trans hc.r4, hm ▸ hc.saved,
    by rw [hm]; exact hc.hdr, fun c h => by rw [hm]; exact hc.keys c h, by rw [hm]; exact hc.frame⟩

/-- `scratch`, in `r4`, in a state of `Ctx`. -/
theorem Ctx.scr {p : Params} {σ t : State} (hK : VG p σ) (hc : Ctx p σ t) : Scr t (scrB σ) :=
  ⟨hc.r4, by rw [hc.wr, hK.wr]; exact List.mem_cons_self .., hK.f_scr⟩

/-- What lies apart from `scratch` and the stack keeps its bytes. -/
theorem Ctx.bytes_out {p : Params} {σ t : State} (hc : Ctx p σ t) {a : Addr} {l : Nat} (hl : l ≤ 2 ^ 64)
    (h1 : Region.Disjoint ⟨a, l⟩ (SCR σ)) (h3 : Region.Disjoint ⟨a, l⟩ (STK σ)) :
    bytesAt t.mem a l = bytesAt σ.mem a l :=
  bytesAt_frame hc.frame (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h3) hl

/-! ## The keys -/

/-- After the copies of the first `c` of the two keys of `n` bytes from `X` to
`oPkSeed`. -/
structure PkPost (n c : Nat) (S X : BitVec 32) (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .r12 → s'.gpr r = s.gpr r
  keep : Keep s s'
  keys : ∀ i < c, bytesAt s'.mem (at' S (Layout.oPkSeed + 32 * i)) n = bytesAt s.mem (at' X (n * i)) n
  frame : Frame [⟨at' S Layout.oPkSeed, 64⟩] s.mem s'.mem

/-- The public key's two pieces of `n` bytes at `r0` (`X`) to
`oPkSeed + 32 c`, through `r12`. -/
theorem pkIn_ok {p : Params} (hn : NOk p.n) {s : State} {S X : BitVec 32} (hs : Scr s S) (hX : s.gpr .r0 = X)
    (hr : InRegions (s.rd ++ s.wr) (State.addr X) (p.n * 2)) (hfx : X.toNat + p.n * 2 ≤ 2 ^ 32)
    (hdis : Region.Disjoint ⟨State.addr X, p.n * 2⟩ ⟨at' S Layout.oPkSeed, 64⟩) :
    WP isa (.block ((List.range 2).flatMap fun c =>
      Impl.SlhDsa.Arm.copyWords .r4 (Layout.oPkSeed + 32 * c) .r0 (p.n * c) (p.n / 4))) s
      (PkPost p.n 2 S X s) := by
  have hn32 := hn.le
  have h4 := hn.four
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  refine wp_range_flatMap (P := fun j t => PkPost p.n j S X s t) 2
    ⟨fun _ _ => rfl, Keep.refl _, fun j hj => absurd hj (Nat.not_lt_zero _), Frame.refl _ _⟩ fun j hj t ht => ?_
  have hnj := mul_le_of_lt (n := p.n) hj
  have ht4 : t.gpr .r4 = S := by rw [ht.gpr _ (by decide), hs.r4]
  have htX : t.gpr .r0 = X := by rw [ht.gpr _ (by decide), hX]
  have hst : Scr t S := hs.keep (ht.gpr _ (by decide)) ht.keep
  have sX : Region.Sub ⟨at' X (p.n * j), p.n⟩ ⟨State.addr X, p.n * 2⟩ := Offset.sub_base _ hnj
  have sK : Region.Sub ⟨at' S (Layout.oPkSeed + 32 * j), p.n⟩ ⟨at' S Layout.oPkSeed, 64⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [hn32, hj])
  have hXt : bytesAt t.mem (at' X (p.n * j)) p.n = bytesAt s.mem (at' X (p.n * j)) p.n :=
    bytesAt_frame ht.frame (disj_one (hdis.sub_left sX)) (by omega_using [hn32])
  refine WP.mono (copyWords_ok (s := t) (t := .r4) (sr := .r0) (d₂ := Layout.oPkSeed + 32 * j) (d₁ := p.n * j)
    (w := p.n / 4) (by decide) (by decide) (by omega_using [h4, hnj, hn32]) (by rw [oPkSeed_eq]; omega_using [h4, hn32, hj])
    (by rw [htX]; omega_using [h4, hnj, hfx]) (by rw [ht4, oPkSeed_eq]; omega_using [h4, hn32, hj, hf])
    (by rw [htX, h4, ht.keep.rd, ht.keep.wr]; exact inRegions_off hr hnj)
    (by rw [ht4, h4]; exact hst.wrIn (by rw [oPkSeed_eq]; omega_using [hn32, hj]))
    (by rw [ht4, htX, h4]; exact (hdis.sub_left sX).sub_right sK |>.symm)) fun t₁ c₁ => ?_
  rw [ht4, htX, h4] at c₁
  refine ⟨fun r hr => by rw [c₁.gpr r hr hr, ht.gpr r hr], ht.keep.trans c₁.keep, fun i hi => ?_,
    ht.frame.trans (frame_in c₁.frame (List.mem_singleton_self _) sK)⟩
  by_cases e : i = j
  · subst e; rw [copy_bytesAt c₁, hXt]
  · rw [bytesAt_frame c₁.frame (disj_one (Offset.disjoint _ (by omega_using [e, hn32])
      (by rw [oPkSeed_eq]; omega_using [hn32, hi, hj]) (by rw [oPkSeed_eq]; omega_using [hn32, hj]))) (by omega_using [hn32])]
    exact ht.keys i (by omega_using [hi, e])

/-! ## The first block -/

/-- The body's first block, from the state after the tests. -/
theorem pro_ok {p : Params} (hn : NOk p.n) {σ s : State} (hK : VG p σ) (hs : Only12 σ s) :
    WP isa (.block (Impl.SlhDsa.Arm.Verify.verifyPro p)) s fun t => Ctx p σ t ∧ HRegs σ t := by
  have hn32 := hn.le
  obtain ⟨S, hS⟩ : ∃ S, scrB σ = S := ⟨_, rfl⟩
  have fS : S.toNat + scratchLen ≤ 2 ^ 32 := hS ▸ hK.f_scr
  have fS' : S.toNat + 65536 ≤ 2 ^ 32 := fS
  have hw : (⟨State.addr S, scratchLen⟩ : Region) ∈ s.wr := by rw [hs.wr, hK.wr, ← hS]; simp
  have hm : s.mem = σ.mem := hs.mem
  -- the stack arguments are apart from `scratch`
  have dA : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)], (ARGS σ).Disjoint r := fun h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    have e : Region.Disjoint ⟨State.addr S, scratchLen⟩ (ARGS σ) := by rw [← hS]; exact hK.scr_args
    exact e.symm.sub_right (Scr.sub S h)
  simp only [Impl.SlhDsa.Arm.Verify.verifyPro, List.append_assoc, List.cons_append, List.nil_append]
  refine Sign.wp_ldrSp (a := stackArgAddr σ 3) (by decide) (by rw [hs.sp]; rfl) (args_in hK hs.rd (by decide))
    fun s₁ u₁ => ?_
  have e12 : s₁.gpr .r12 = S := by rw [u₁.gpr, hm, ← hS]; rfl
  refine wp_app (saveTop_ok e12 (by rw [u₁.wr]; exact hw) fS) fun s₂ ⟨g₂, k₂, sv₂, f₂⟩ => ?_
  refine wp_movr fun s₃ u₃ => wp_movr fun s₄ u₄ => wp_movr fun s₅ u₅ => wp_movr fun s₆ u₆ => ?_
  have hm₆ : s₆.mem = s₂.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem]
  have k₆ : Keep s s₆ := (upd_keep u₁).trans (k₂.trans ((upd_keep u₃).trans ((upd_keep u₄).trans
    ((upd_keep u₅).trans (upd_keep u₆)))))
  have hf₂ : Frame [⟨at' S Layout.oTop, 36⟩] σ.mem s₆.mem := by rw [hm₆, ← hm, ← u₁.mem]; exact f₂
  have rarg : ∀ {i : Nat}, i < 4 → s₆.mem.readW (stackArgAddr σ i) 32 = stackArg σ i := fun hi =>
    arg_frame hK hf₂ (dA (by rw [oTop_eq]; omega_using [])) hi
  refine Sign.wp_ldrSp (a := stackArgAddr σ 0) (by decide) (by rw [k₆.sp, hs.sp]; rfl)
    (args_in hK (by rw [k₆.rd, hs.rd]) (by decide)) fun s₇ u₇ => ?_
  refine Sign.wp_ldrSp (a := stackArgAddr σ 1) (by decide) (by rw [u₇.sp, k₆.sp, hs.sp]; rfl)
    (args_in hK (by rw [u₇.rd, k₆.rd, hs.rd]) (by decide)) fun s₉ u₉ => ?_
  refine wp_mov (eval_imm (by decide)) fun s₁₀ u₁₀ => ?_
  have k₁₀ : Keep s s₁₀ := k₆.trans ((upd_keep u₇).trans ((upd_keep u₉).trans (upd_keep u₁₀)))
  have h4 : s₁₀.gpr .r4 = S := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, g₂, e12]
  have hsc : Scr s₁₀ S := ⟨h4, by rw [k₁₀.wr]; exact hw, fS⟩
  have hH : State.addr (s₁₀.gpr .r4 + BitVec.ofNat 32 Layout.oHdr) = at' S Layout.oHdr := by
    rw [h4]; exact addr_at' (by simp only [Layout.oHdr, Layout.oTop]; omega_using [fS'])
  refine wp_strb (by decide) hH (hsc.wrIn (by simp only [Layout.oHdr, Layout.oTop]; omega_using [])) fun s₁₁ m₁₁ => ?_
  have hH1 : State.addr (s₁₁.gpr .r4 + BitVec.ofNat 32 (Layout.oHdr + 1)) = at' S (Layout.oHdr + 1) := by
    rw [m₁₁.gpr, h4]; exact addr_at' (by simp only [Layout.oHdr, Layout.oTop]; omega_using [fS'])
  refine wp_strb (by decide) hH1 (by rw [m₁₁.wr]; exact hsc.wrIn (by simp only [Layout.oHdr, Layout.oTop]; omega_using []))
    fun s₁₂ m₁₂ => ?_
  have k₁₂ : Keep s s₁₂ := k₁₀.trans ((mupd_keep m₁₁).trans (mupd_keep m₁₂))
  have g₁₂ : s₁₂.gpr = s₁₀.gpr := by rw [m₁₂.gpr, m₁₁.gpr]
  have hsc₁₂ : Scr s₁₂ S := ⟨by rw [g₁₂, h4], by rw [k₁₂.wr]; exact hw, fS⟩
  -- the public key
  have h0 : s₁₂.gpr .r0 = σ.gpr .r0 := by
    rw [g₁₂, u₁₀.other _ (by decide), u₉.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), g₂,
      u₁.other _ (by decide), hs.gpr _ (by decide)]
  have hpk := hK.f_pk
  have dpk : Region.Disjoint ⟨State.addr (σ.gpr .r0), p.n * 2⟩ ⟨State.addr S, scratchLen⟩ := by
    rw [← hS, Nat.mul_comm]; exact hK.pk_scr
  simp only [Params.pkLen] at hpk
  refine WP.mono (pkIn_ok hn hsc₁₂ h0
    ⟨_, List.mem_append_left _ (by rw [k₁₂.rd, hs.rd, hK.rd]; exact List.mem_cons_self ..), by
      rw [Nat.mul_comm]; exact Region.contains_self _ _⟩ (by rw [Nat.mul_comm]; exact hpk)
    (dpk.sub_right (Scr.sub S (by rw [oPkSeed_eq]; omega_using [])))) fun t ht => ?_
  -- what the block writes
  have fH : Frame [⟨at' S Layout.oHdr, 2⟩] s₁₀.mem s₁₂.mem := by
    have c0 : (⟨at' S Layout.oHdr, 2⟩ : Region).Contains (at' S Layout.oHdr) 1 := by simp [Region.Contains]
    have c1 : (⟨at' S Layout.oHdr, 2⟩ : Region).Contains (at' S (Layout.oHdr + 1)) 1 := by
      rw [at'_add]; exact Offset.contains_base _ (by decide) (by decide)
    rw [m₁₂.mem, m₁₁.mem]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c0).writeW (List.mem_singleton_self _) _ c1
  have hm₁₀ : s₁₀.mem = s₆.mem := by rw [u₁₀.mem, u₉.mem, u₇.mem]
  have sub : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)],
      ∃ r' ∈ [SCR σ, STK σ], Region.Sub r r' := fun h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., by show Region.Sub _ ⟨State.addr (scrB σ), scratchLen⟩; rw [hS]; exact Scr.sub S h⟩
  have hall : Frame [SCR σ, STK σ] σ.mem t.mem :=
    ((hf₂.sub (sub (by rw [oTop_eq]; omega_using []))).trans
      (by rw [← hm₁₀]; exact fH.sub (sub (by simp only [Layout.oHdr, Layout.oTop]; omega_using [])))).trans
      (ht.frame.sub (sub (by rw [oPkSeed_eq]; omega_using [])))
  have dK : ∀ {o l : Nat}, o + l ≤ Layout.oPkSeed → ∀ r ∈ [(⟨at' S Layout.oPkSeed, 64⟩ : Region)],
      Region.Disjoint ⟨at' S o, l⟩ r := fun h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (.inl h) (by rw [oPkSeed_eq] at h; omega_using [h]) (by rw [oPkSeed_eq]; omega_using [])
  have gt : ∀ r, r ≠ .r12 → t.gpr r = s₁₀.gpr r := fun r h => by rw [ht.gpr r h, g₁₂]
  refine ⟨⟨by rw [ht.keep.rd, k₁₂.rd, hs.rd], by rw [ht.keep.wr, k₁₂.wr, hs.wr], by rw [ht.keep.sp, k₁₂.sp, hs.sp],
    by rw [gt _ (by decide), h4, hS], ?_, ?_, fun c hc => ?_, hall⟩, ?_⟩
  · -- the saved registers
    have sv : TopSaved s₂.mem S σ := fun i hi => by
      rw [sv₂ i hi]
      have hr : Impl.SlhDsa.Arm.Shake.topSaved[i] ≠ .r12 :=
        (show ∀ r ∈ Impl.SlhDsa.Arm.Shake.topSaved, r ≠ .r12 by decide) _ (List.getElem_mem hi)
      rw [u₁.other _ hr, hs.gpr _ hr]
    have sv' : TopSaved s₁₀.mem S σ := by rw [hm₁₀, hm₆]; exact sv
    rw [hS]
    exact (sv'.frame fH (disj_one (Offset.disjoint _ (by simp only [Layout.oHdr]; omega_using [])
      (by rw [oTop_eq]; omega_using []) (by simp only [Layout.oHdr, Layout.oTop]; omega_using [])))).frame ht.frame
      (dK (by rw [oTop_eq, oPkSeed_eq]; omega_using []))
  · -- the header
    have hne : at' S Layout.oHdr ≠ at' S (Layout.oHdr + 1) :=
      Offset.add_ofNat_ne _ (by decide) (by decide) (by decide)
    rw [hS, bytesAt_frame ht.frame (dK (by simp only [Layout.oHdr, Layout.oTop, Layout.oPkSeed, Layout.oKeys]; omega_using []))
      (by decide), Sign.bytes2, ← at'_add, m₁₂.mem, Sign.write8_at, Sign.write8_off _ _ _ _ hne, m₁₁.mem,
      Sign.write8_at, m₁₁.gpr, u₁₀.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide), u₇.gpr, rarg (by decide),
      Sign.setWidth8, Sign.setWidth8]
    rfl
  · -- the keys
    rw [hS, ht.keys c hc]
    have hnc : p.n * c + p.n ≤ 2 * p.n := by
      have := mul_le_of_lt (n := p.n) hc; rw [Nat.mul_comm 2]; exact this
    have dS : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)],
        Region.Disjoint ⟨at' (σ.gpr .r0) (p.n * c), p.n⟩ r := fun h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (dpk.sub_left (Offset.sub_base _ (by omega_using [hnc]))).sub_right (Scr.sub S h)
    rw [bytesAt_frame fH (dS (by simp only [Layout.oHdr, Layout.oTop]; omega_using [])) (by omega_using [hn32]),
      hm₁₀, bytesAt_frame hf₂ (dS (by rw [oTop_eq]; omega_using [])) (by omega_using [hn32])]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
        u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide),
        g₂, u₁.other _ (by decide), hs.gpr _ (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
        u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
        g₂, u₁.other _ (by decide), hs.gpr _ (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
        u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
        g₂, u₁.other _ (by decide), hs.gpr _ (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₇.gpr, rarg (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.gpr, u₇.mem, rarg (by decide)]

end VG.Proof.SlhDsa.Arm.VerifyTop
