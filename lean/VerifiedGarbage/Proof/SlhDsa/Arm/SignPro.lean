module

public import VerifiedGarbage.Proof.SlhDsa.Arm.SignCtx
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `sign`: the test of `ctx_len` and the body's first block

`signWith b` (`Impl.SlhDsa.Arm.Shake.signWith`) loads `ctx_len` from the
stack and tests it against 256 (`ctx_len ≫ 8`, `branch_ok`): above, it
returns 2; below, the body `b`, which writes `slh_sign_internal` of the
formatted message to `sig` and returns 1 (`BodyPost`; `signWith_wp`, for any
body). The body's first block (`signPro`) saves the caller's registers at
`oTop` (`scratch` from the stack), keeps the arguments in `r4`–`r10`
(`ctx_len`, `addrnd` and `sig` from the stack), writes the two bytes
`0 ‖ ctx_len` of `M′` at `oHdr` and copies the four keys to `oKeys`
(`pro_ok`): `Ctx`, and `HRegs`, the registers the hashes read. As AArch64's
(`Proof/SlhDsa/AArch64/SignTop.lean`, `SignPro.lean`), for the SHAKE and
SHA2 parameter sets alike.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks

/-! ## The stack arguments -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `ldr t, [sp, #off]`. -/
theorem wp_ldrSp {t : Reg} {off : Nat} {a : Addr} (ho : off < 4096) (ha : State.addr (s.sp + BitVec.ofNat 32 off) = a)
    (hin : InRegions (s.rd ++ s.wr) a 4) (k : ∀ s', Upd s s' t (s.mem.readW a 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.ldrSp t off :: is)) s Q := by
  subst ha
  exact WP.cons (by simp only [reduceExec, ho, ite_true, State.load32, hin, Option.map_some]) (k _ (Upd.setReg _ _ _))

end

theorem argAddr0 (σ : State) : stackArgAddr σ 0 = State.addr σ.sp := by
  simp [stackArgAddr]

theorem argAddr {p : Params} {σ : State} (hK : SG p σ) {i : Nat} (hi : i < 4) :
    stackArgAddr σ i = at' σ.sp (4 * i) := addr_at' (by have := hK.spf; omega_using [this, hi])

/-- The stack arguments' region. -/
theorem args_eq (σ : State) : ARGS σ = ⟨State.addr σ.sp, 16⟩ := by simp only [ARGS, argAddr0]

theorem args_contains {p : Params} {σ : State} (hK : SG p σ) {i : Nat} (hi : i < 4) :
    (ARGS σ).Contains (stackArgAddr σ i) 4 := by
  rw [args_eq, argAddr hK hi]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])

theorem args_in {p : Params} {σ : State} (hK : SG p σ) {t : State} (hrd : t.rd = σ.rd) {i : Nat} (hi : i < 4) :
    InRegions (t.rd ++ t.wr) (stackArgAddr σ i) 4 :=
  ⟨_, List.mem_append_left _ (by rw [hrd, hK.rd]; simp), args_contains hK hi⟩

/-- A stack argument, past writes apart from the stack arguments. -/
theorem arg_frame {p : Params} {σ : State} (hK : SG p σ) {rs : List Region} {m : Mem} (hf : Frame rs σ.mem m)
    (hd : ∀ r ∈ rs, (ARGS σ).Disjoint r) {i : Nat} (hi : i < 4) : m.readW (stackArgAddr σ i) 32 = stackArg σ i :=
  hf.readW (args_contains hK hi) hd (by decide)

/-! ## The test of `ctx_len` -/

theorem lsr8_eq (x y : BitVec 32) (hy : y.toNat = 0) : (x >>> 8 - y == 0) = decide (x.toNat < 256) := by
  have h : (x >>> 8).toNat = x.toNat / 256 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e : x >>> 8 - y = x >>> 8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hy]; have := (x >>> 8).isLt; omega_using [this]
  rw [e]
  by_cases hx : x.toNat < 256
  · have : x >>> 8 = 0 := BitVec.eq_of_toNat_eq (by rw [h]; simp; omega_using [hx])
    simp [this, hx]
  · have : x >>> 8 ≠ 0 := fun e => by rw [e] at h; simp at h; omega_using [h, hx]
    simp only [hx, decide_false, beq_eq_false_iff_ne]; exact this

/-- The test: `ctx_len ≫ 8` against 0, through `r12`. -/
theorem branch_ok {p : Params} {σ : State} (hK : SG p σ) :
    WP isa (.block [.ldrSp .r12 0, .mov .r12 (.shifted .r12 .lsr 8), .cmp .r12 (.imm 0)]) σ fun s =>
      Only12 σ s ∧ s.z = decide (ctxL σ < 256) := by
  refine wp_ldrSp (a := stackArgAddr σ 0) (by decide) rfl (args_in hK rfl (by decide)) fun s₁ u₁ => ?_
  refine wp_mov (eval_lsr ⟨by decide, by decide⟩) fun s₂ u₂ => wp_cmp (eval_imm (by decide)) fun s₃ g₃ f₃ => ?_
  refine WP.block_nil ⟨⟨fun r hr => by rw [g₃, u₂.other r hr, u₁.other r hr], by rw [f₃.sp, u₂.sp, u₁.sp],
    by rw [f₃.mem, u₂.mem, u₁.mem], by rw [f₃.rd, u₂.rd, u₁.rd], by rw [f₃.wr, u₂.wr, u₁.wr]⟩, ?_⟩
  rw [f₃.z, u₂.gpr, u₁.gpr, lsr8_eq _ _ rfl]
  rfl

theorem bytesAt_length' (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by simp [bytesAt]

theorem fmt_some {ctx M : List Byte} (h : ctx.length ≤ 255) :
    formatMessage ctx M = some ([0, BitVec.ofNat 8 ctx.length] ++ ctx ++ M) := by
  simp only [formatMessage, show ¬ ctx.length > 255 by omega_using [h], ite_false]
  simp [toByte]

theorem fmt_none {ctx M : List Byte} (h : 255 < ctx.length) : formatMessage ctx M = none := by
  simp only [formatMessage, h, ite_true]

/-- `sign` with the body `b`, from `sgK`'s precondition: its postcondition
and the calling convention, given the body's. -/
theorem signWith_wp {p : Params} {b : Prog isa}
    (hbody : ∀ σ s, SG p σ → ctxL σ < 256 → Only12 σ s → WP isa b s (BodyPost p σ))
    {σ : State} (hK : SG p σ) :
    WP isa (Impl.SlhDsa.Arm.Shake.signWith b) σ fun s' => abiPreserved σ s' ∧ (sgK p).post σ s' := by
  unfold Impl.SlhDsa.Arm.Shake.signWith
  refine WP.seq (WP.mono (branch_ok hK) fun s₁ ⟨o₁, z₁⟩ => ?_)
  have hl : (bytesAt σ.mem (ctxA σ) (ctxL σ)).length = ctxL σ := bytesAt_length' _ _ _
  refine WP.ite (!s₁.z) rfl (fun hc => ?_) (fun hc => ?_)
  · -- `ctx_len ≥ 256`
    have hc' : ¬ ctxL σ < 256 := by intro h; rw [z₁, decide_eq_true h] at hc; cases hc
    refine wp_mov (eval_imm (by decide)) fun s₂ u₂ => WP.block_nil ⟨⟨fun r hr => ?_, by rw [u₂.sp, o₁.sp]⟩, ?_⟩
    · have h0 : r ≠ .r0 := by rintro rfl; revert hr; decide
      have h12 : r ≠ .r12 := by rintro rfl; revert hr; decide
      rw [u₂.other r h0, o₁.gpr r h12]
    · show sgOut p σ s₂.mem (ret32 s₂)
      simp only [sgOut]
      rw [fmt_none (by rw [hl]; omega_using [hc']), u₂.mem, o₁.mem, ret32_eq, u₂.gpr]
      exact ⟨rfl, rfl⟩
  · -- `ctx_len < 256`: the body
    have hc' : ctxL σ < 256 := by
      by_contra h; rw [z₁, decide_eq_false h] at hc; cases hc
    refine WP.mono (hbody σ s₁ hK hc' o₁) fun s' h => ⟨h.abi, ?_⟩
    show sgOut p σ s'.mem (ret32 s')
    simp only [sgOut]
    rw [fmt_some (by rw [hl]; omega_using [hc']), hl, ret32_eq]
    exact ⟨h.ret, h.sig⟩

/-! ## The prologue -/

theorem write8_at (m : Mem) (a : Addr) (v : BitVec 8) : m.writeW a v a = v := by
  unfold Mem.writeW Mem.write
  apply BitVec.eq_of_toNat_eq; simp

theorem write8_off (m : Mem) (a x : Addr) (v : BitVec 8) (h : x ≠ a) : m.writeW a v x = m x := by
  refine Mem.write_apply fun hl => h ?_
  have h0 : (x - a).toNat = 0 := by simp only [Nat.reduceDiv] at hl; omega_using [hl]
  have : x - a = 0 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  rw [← BitVec.sub_add_cancel x a, this]; exact BitVec.zero_add _

theorem bytes2 (m : Mem) (a : Addr) : bytesAt m a 2 = [m a, m (a + BitVec.ofNat 64 1)] := by
  simp [bytesAt, List.range_succ]

/-- String `z` of the `c` strings of `n` bytes at `a`. -/
theorem chunk_bytesAt (m : Mem) (a : Addr) {n z c : Nat} (hz : z < c) :
    chunk (bytesAt m a (c * n)) n z = bytesAt m (a + BitVec.ofNat 64 (n * z)) n := by
  have hl : (chunk (bytesAt m a (c * n)) n z).length = n := by
    simp only [chunk, List.length_take, List.length_drop, bytesAt, List.length_map, List.length_range]
    have : n ≤ c * n - n * z := by
      rw [Nat.mul_comm n z, ← Nat.sub_mul]
      exact Nat.le_mul_of_pos_left n (by omega_using [hz])
    omega_using [this]
  apply List.ext_getElem (by rw [hl]; simp [bytesAt])
  intro i h₁ h₂
  have hi : i < n := by rw [hl] at h₁; exact h₁
  have hzn : n * z + i < c * n := by
    have : n * z + n ≤ c * n := by rw [Nat.mul_comm c n, ← Nat.mul_succ]; exact Nat.mul_le_mul_left n hz
    omega_using [this, hi]
  simp only [chunk, List.getElem_take, List.getElem_drop, bytesAt, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem key_chunk (p : Params) (σ : State) {c : Nat} (hc : c < 4) :
    bytesAt σ.mem (at' (σ.gpr .r0) (p.n * c)) p.n = chunk (skB p σ) p.n c := by
  rw [skB, show p.skLen = 4 * p.n from rfl, chunk_bytesAt _ _ hc]

theorem setWidth8 (x : BitVec 32) : x.setWidth 8 = BitVec.ofNat 8 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The body's first block, from the state after the test. -/
theorem pro_ok {p : Params} (hn : NOk p.n) {σ s : State} (hK : SG p σ) (hs : Only12 σ s) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.signPro p 4)) s fun t => Ctx p σ t ∧ HRegs σ t := by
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
  simp only [Impl.SlhDsa.Arm.Shake.signPro, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_ldrSp (a := stackArgAddr σ 3) (by decide) (by rw [hs.sp]; rfl) (args_in hK hs.rd (by decide))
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
  refine wp_ldrSp (a := stackArgAddr σ 0) (by decide) (by rw [k₆.sp, hs.sp]; rfl)
    (args_in hK (by rw [k₆.rd, hs.rd]) (by decide)) fun s₇ u₇ => ?_
  refine wp_ldrSp (a := stackArgAddr σ 1) (by decide) (by rw [u₇.sp, k₆.sp, hs.sp]; rfl)
    (args_in hK (by rw [u₇.rd, k₆.rd, hs.rd]) (by decide)) fun s₈ u₈ => ?_
  refine wp_ldrSp (a := stackArgAddr σ 2) (by decide) (by rw [u₈.sp, u₇.sp, k₆.sp, hs.sp]; rfl)
    (args_in hK (by rw [u₈.rd, u₇.rd, k₆.rd, hs.rd]) (by decide)) fun s₉ u₉ => ?_
  refine wp_mov (eval_imm (by decide)) fun s₁₀ u₁₀ => ?_
  have k₁₀ : Keep s s₁₀ := k₆.trans ((upd_keep u₇).trans ((upd_keep u₈).trans ((upd_keep u₉).trans (upd_keep u₁₀))))
  have h4 : s₁₀.gpr .r4 = S := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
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
  -- the private key
  have h0 : s₁₂.gpr .r0 = σ.gpr .r0 := by
    rw [g₁₂, u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), g₂,
      u₁.other _ (by decide), hs.gpr _ (by decide)]
  have hsk := hK.f_sk
  have dsk : Region.Disjoint ⟨State.addr (σ.gpr .r0), 4 * p.n⟩ ⟨State.addr S, scratchLen⟩ := by
    rw [← hS]; exact hK.sk_scr
  simp only [Params.skLen] at hsk
  refine WP.mono (keysIn_ok hn (c := 4) (by decide) (src := .r0) (by decide) hsc₁₂ h0
    ⟨_, List.mem_append_left _ (by rw [k₁₂.rd, hs.rd, hK.rd]; exact List.mem_cons_self ..), by
      rw [Nat.mul_comm]; exact Region.contains_self _ _⟩ (by rw [Nat.mul_comm]; exact hsk)
    (by rw [Nat.mul_comm]; exact dsk.sub_right (Scr.sub S (by rw [oKeys_eq]; omega_using []))))
    fun t ht => ?_
  -- what the block writes
  have fH : Frame [⟨at' S Layout.oHdr, 2⟩] s₁₀.mem s₁₂.mem := by
    have c0 : (⟨at' S Layout.oHdr, 2⟩ : Region).Contains (at' S Layout.oHdr) 1 := by simp [Region.Contains]
    have c1 : (⟨at' S Layout.oHdr, 2⟩ : Region).Contains (at' S (Layout.oHdr + 1)) 1 := by
      rw [at'_add]; exact Offset.contains_base _ (by decide) (by decide)
    rw [m₁₂.mem, m₁₁.mem]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c0).writeW (List.mem_singleton_self _) _ c1
  have hm₁₀ : s₁₀.mem = s₆.mem := by rw [u₁₀.mem, u₉.mem, u₈.mem, u₇.mem]
  have sub : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)],
      ∃ r' ∈ [SCR σ, SIG p σ, STK σ], Region.Sub r r' := fun h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., by show Region.Sub _ ⟨State.addr (scrB σ), scratchLen⟩; rw [hS]; exact Scr.sub S h⟩
  have hall : Frame [SCR σ, SIG p σ, STK σ] σ.mem t.mem :=
    ((hf₂.sub (sub (by rw [oTop_eq]; omega_using []))).trans
      (by rw [← hm₁₀]; exact fH.sub (sub (by simp only [Layout.oHdr, Layout.oTop]; omega_using [])))).trans
      (ht.frame.sub (sub (by rw [oKeys_eq]; omega_using [])))
  have dK : ∀ {o l : Nat}, o + l ≤ Layout.oKeys → ∀ r ∈ [(⟨at' S Layout.oKeys, 32 * 4⟩ : Region)],
      Region.Disjoint ⟨at' S o, l⟩ r := fun h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (.inl h) (by rw [oKeys_eq] at h; omega_using [h]) (by rw [oKeys_eq]; omega_using [])
  have gt : ∀ r, r ≠ .r12 → t.gpr r = s₁₀.gpr r := fun r h => by rw [ht.gpr r h, g₁₂]
  refine ⟨⟨by rw [ht.keep.rd, k₁₂.rd, hs.rd], by rw [ht.keep.wr, k₁₂.wr, hs.wr], by rw [ht.keep.sp, k₁₂.sp, hs.sp],
    by rw [gt _ (by decide), h4, hS], ?_, ?_, ?_, fun c hc => ?_, hall⟩, ?_⟩
  · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
      u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), g₂, u₁.other _ (by decide), hs.gpr _ (by decide)]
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
      (dK (by rw [oTop_eq, oKeys_eq]; omega_using []))
  · -- the header
    have hne : at' S Layout.oHdr ≠ at' S (Layout.oHdr + 1) :=
      Offset.add_ofNat_ne _ (by decide) (by decide) (by decide)
    rw [hS, bytesAt_frame ht.frame (dK (by simp only [Layout.oHdr, Layout.oTop, Layout.oKeys]; omega_using []))
      (by decide), bytes2, ← at'_add, m₁₂.mem, write8_at, write8_off _ _ _ _ hne, m₁₁.mem, write8_at, m₁₁.gpr,
      u₁₀.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, rarg (by decide),
      setWidth8, setWidth8]
    rfl
  · -- the keys
    rw [hS, ht.keys c hc]
    have hnc : p.n * c + p.n ≤ 4 * p.n := by
      have := mul_le_of_lt (n := p.n) hc; rw [Nat.mul_comm 4]; exact this
    have dS : ∀ {o l : Nat}, o + l ≤ 65536 → ∀ r ∈ [(⟨at' S o, l⟩ : Region)],
        Region.Disjoint ⟨at' (σ.gpr .r0) (p.n * c), p.n⟩ r := fun h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (dsk.sub_left (Offset.sub_base _ hnc)).sub_right (Scr.sub S h)
    rw [bytesAt_frame fH (dS (by simp only [Layout.oHdr, Layout.oTop]; omega_using [])) (by omega_using [hn32]),
      hm₁₀, bytesAt_frame hf₂ (dS (by rw [oTop_eq]; omega_using [])) (by omega_using [hn32]), key_chunk p σ hc]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
        u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide),
        g₂, u₁.other _ (by decide), hs.gpr _ (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
        u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
        g₂, u₁.other _ (by decide), hs.gpr _ (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
        u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
        g₂, u₁.other _ (by decide), hs.gpr _ (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr,
        rarg (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.mem, rarg (by decide)]
    · rw [gt _ (by decide), u₁₀.other _ (by decide), u₉.gpr, u₈.mem, u₇.mem, rarg (by decide)]

end VG.Proof.SlhDsa.Arm.Sign
