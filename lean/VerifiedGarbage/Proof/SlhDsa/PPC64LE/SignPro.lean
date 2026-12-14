module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignCtx
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenPro
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on PPC64LE, `sign`: the body's first block

From the entry `σ`, after `r11 ← ctx_len ≫ 8`: the return address and the
caller's registers saved at `oTop` (`scratch` in `r10`), the arguments kept
in `r19`–`r25`, `r28 = scratch + oStream`, the two bytes `0 ‖ ctx_len` of
`M′` at `oHdr`, and the four keys copied to `oKeys` (`pro_ok`): `Ctx`, and
`HRegs`, the registers the hashes read. As AArch64's
(`Proof/SlhDsa/AArch64/SignPro.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sign

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout copyWords saveRegsAt)
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)
open VG.Impl.SlhDsa.PPC64LE.Shake (topSaved)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest wp_li wp_addi wp_stb)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_mov bytesAt_frame)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (untouched topSaved_r0 topSaved_len in_scr)

/-- The registers the hashes read: `msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`, `sig`. -/
structure HRegs (σ t : State) : Prop where
  r20 : t.gpr .r20 = σ.gpr .r4
  r21 : t.gpr .r21 = σ.gpr .r5
  r22 : t.gpr .r22 = σ.gpr .r6
  r23 : t.gpr .r23 = σ.gpr .r7
  r24 : t.gpr .r24 = σ.gpr .r8
  r25 : t.gpr .r25 = σ.gpr .r9

/-- The body's first block. -/
abbrev proCode (p : Params) : List Instr :=
  saveRegsAt Layout.oTop .r10 topSaved ++
    [mov .r19 .r10, mov .r20 .r4, mov .r21 .r5, mov .r22 .r6, mov .r23 .r7, mov .r24 .r8, mov .r25 .r9,
      .addi .r28 .r19 Layout.oStream, .li .r9 0, .stb .r9 .r19 Layout.oHdr, .stb .r23 .r19 (Layout.oHdr + 1)] ++
    (List.range 4).flatMap (fun c => copyWords .r19 (Layout.oKeys + 32 * c) .r3 (p.n * c) (p.n / 8))

theorem write8_at (m : Mem) (a : Addr) (v : BitVec 8) : m.writeW a v a = v := by
  have := Blocks.write_in m a (n := 1) v (q := 0) (by decide) (by decide)
  unfold Mem.writeW
  simpa using this

theorem write8_off (m : Mem) (a x : Addr) (v : BitVec 8) (h : x ≠ a) : m.writeW a v x = m x := by
  unfold Mem.writeW
  refine Blocks.write_out m a (n := 1) _ ?_
  have : (x - a) ≠ 0 := fun e => h (by rw [← BitVec.sub_add_cancel x a, e]; simp)
  have : (x - a).toNat ≠ 0 := fun e => this (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  omega

theorem key_chunk (p : Params) (σ : State) {c : Nat} (hc : c < 4) :
    bytesAt σ.mem (σ.gpr .r3 + BitVec.ofNat 64 (p.n * c)) p.n = chunk (skB p σ) p.n c := by
  rw [skB, Params.skLen, KeyGen.chunk_bytesAt _ _ (c := 4) hc]

theorem bytes2 (m : Mem) (a : Addr) : bytesAt m a 2 = [m a, m (a + BitVec.ofNat 64 1)] := by
  simp [bytesAt, List.range_succ]

theorem pro_ok {p : Params} (hz : Sz p) {σ s : State} (hK : SG p σ) (h7 : (σ.gpr .r7).toNat < 256)
    (hs : Only [.r11] σ s) (hlr : s.lr = σ.lr) :
    WP isa (.block (proCode p)) s fun t => Ctx p σ t ∧ HRegs σ t := by
  have hn := hz.n32
  have h8 := hz.n8
  have hsc : scratchLen = 65536 := rfl
  have eT : Layout.oTop = 1536 := rfl
  have eH : Layout.oHdr = 1632 := rfl
  have eK : Layout.oKeys = 1664 := rfl
  have g : ∀ r, r ≠ .r11 → s.gpr r = σ.gpr r := fun r h => hs.get r (by simpa using h)
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .r10 = S := ⟨_, rfl⟩
  have fS : S.toNat + scratchLen ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr := by rw [hs.wr, hK.wr, hS]; simp
  have hsub : ∀ {o l : Nat}, o + l ≤ scratchLen → Region.Sub ⟨S + BitVec.ofNat 64 o, l⟩ ⟨S, scratchLen⟩ :=
    fun h => Offset.sub_base S h
  simp only [proCode, List.append_assoc, List.cons_append, List.nil_append]
  refine saveRegsAt_ok (s := s) (b := .r10) (by decide) ⟨by decide, by decide⟩ topSaved_r0
    (by rw [g _ (by decide), hS]; exact in_scr hw (by decide)) fun s₁ k₁ lr₁ sv₁ f₁ => ?_
  rw [g _ (by decide), hS] at sv₁ f₁ lr₁
  refine wp_mov (by decide) fun s₂ u₂ => wp_mov (by decide) fun s₃ u₃ => wp_mov (by decide) fun s₄ u₄ =>
    wp_mov (by decide) fun s₅ u₅ => wp_mov (by decide) fun s₆ u₆ => wp_mov (by decide) fun s₇ u₇ =>
    wp_mov (by decide) fun s₈ u₈ => wp_addi (by decide) (by decide) fun s₉ u₉ => wp_li (by decide) fun s₁₀ u₁₀ => ?_
  have K : Keep [.r0, .r19, .r20, .r21, .r22, .r23, .r24, .r25, .r28, .r9] s s₁₀ :=
    (k₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
      ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans
      ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans (u₁₀.rest (by decide))))))))))
  have hm₁₀ : s₁₀.mem = s₁.mem := by
    rw [u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem]
  have gs : ∀ r, r ≠ .r0 → s₁.gpr r = σ.gpr r ∨ r = .r11 := fun r h => by
    by_cases e : r = .r11
    · exact .inr e
    · exact .inl (by rw [k₁.gpr r (by simpa using h), g r e])
  have h19 : s₁₀.gpr .r19 = S := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      k₁.gpr .r10 (by decide), g _ (by decide), hS]
  have h28 : s₁₀.gpr .r28 = at' S Layout.oStream := by
    rw [u₁₀.other _ (by decide), u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      k₁.gpr .r10 (by decide), g _ (by decide), hS]
  have h23 : s₁₀.gpr .r23 = σ.gpr .r7 := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      k₁.gpr .r7 (by decide), g _ (by decide)]
  have hr : HRegs σ s₁₀ := by
    refine ⟨?_, ?_, ?_, h23, ?_, ?_⟩
    · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
        u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
        k₁.gpr .r4 (by decide), g _ (by decide)]
    · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
        u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
        k₁.gpr .r5 (by decide), g _ (by decide)]
    · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
        u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
        k₁.gpr .r6 (by decide), g _ (by decide)]
    · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr,
        u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
        u₂.other _ (by decide), k₁.gpr .r8 (by decide), g _ (by decide)]
    · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide),
        u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
        u₂.other _ (by decide), k₁.gpr .r9 (by decide), g _ (by decide)]
  refine wp_stb (a := S + BitVec.ofNat 64 Layout.oHdr) (by decide) (by decide) (by rw [h19])
    (by rw [K.wr]; exact in_scr hw (by decide)) fun s₁₁ m₁₁ => ?_
  refine wp_stb (a := S + BitVec.ofNat 64 (Layout.oHdr + 1)) (by decide) (by decide) (by rw [m₁₁.gpr, h19])
    (by rw [m₁₁.wr, K.wr]; exact in_scr hw (by decide)) fun s₁₂ m₁₂ => ?_
  have K₁₂ : Keep [.r0, .r19, .r20, .r21, .r22, .r23, .r24, .r25, .r28, .r9] s s₁₂ :=
    K.trans ((m₁₁.rest _).trans (m₁₂.rest _))
  -- the keys
  have hX : s₁₂.gpr .r3 = σ.gpr .r3 := by rw [K₁₂.gpr .r3 (by decide), g _ (by decide)]
  have hr₁₂ : (⟨σ.gpr .r3, p.n * 4⟩ : Region) ∈ s₁₂.rd := by
    rw [K₁₂.rd, hs.rd, hK.rd]; simp [Params.skLen, Nat.mul_comm]
  rw [← List.append_nil ((List.range 4).flatMap fun c => copyWords .r19 (Layout.oKeys + 32 * c) .r3 (p.n * c) (p.n / 8))]
  refine KeyGen.copyIn_ok (n := p.n) hn h8 (xd := .r19) (xs := .r3) (by decide) (by decide) (D := S)
    (X := σ.gpr .r3) (by rw [m₁₂.gpr, m₁₁.gpr, h19]) hX (o := Layout.oKeys) (K := 4) (by decide) ⟨by decide, by decide⟩
    (by rw [K₁₂.wr]; exact in_scr hw (by decide)) ⟨_, List.mem_append_left _ hr₁₂, Region.contains_self _ _⟩
    (by omega) (by have := hK.f_sk; simp only [Params.skLen] at this; omega)
    (by
      have := hK.sk_scr
      rw [hS] at this
      simp only [Params.skLen] at this
      rw [Nat.mul_comm]
      exact this.sub_right (hsub (by decide))) fun t ht => WP.block_nil ?_
  have aH : S + BitVec.ofNat 64 Layout.oHdr + BitVec.ofNat 64 1 = S + BitVec.ofNat 64 (Layout.oHdr + 1) :=
    KeyGen.addr_add _ _ _
  have hne : S + BitVec.ofNat 64 Layout.oHdr ≠ S + BitVec.ofNat 64 (Layout.oHdr + 1) :=
    Offset.add_ofNat_ne S (by omega) (by omega) (by omega)
  -- the writes, all in `scratch`
  have F₁₂ : Frame [⟨S + BitVec.ofNat 64 Layout.oHdr, 2⟩] s₁₀.mem s₁₂.mem := by
    rw [m₁₂.mem, m₁₁.mem]
    refine ((Blocks.frame_write _ _ (n := 1) _ (by decide)).sub fun r hr => ?_).trans
      ((Blocks.frame_write _ _ (n := 1) _ (by decide)).sub fun r hr => ?_) <;>
      simp only [List.mem_singleton] at hr <;> subst hr
    · exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩
  have hsc' : ∀ {o l : Nat}, o + l ≤ scratchLen → ∀ r ∈ [(⟨S + BitVec.ofNat 64 o, l⟩ : Region)],
      ∃ r' ∈ [SCR σ, SIG p σ, below σ.sp 48], Region.Sub r r' := fun {o l} h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., by show Region.Sub _ ⟨σ.gpr .r10, scratchLen⟩; rw [hS]; exact hsub h⟩
  have hall : Frame [SCR σ, SIG p σ, below σ.sp 48] σ.mem t.mem := by
    have h1 : Frame [SCR σ, SIG p σ, below σ.sp 48] s.mem s₁.mem :=
      f₁.sub (hsc' (by simp only [topSaved, List.length]; omega))
    have h2 : Frame [SCR σ, SIG p σ, below σ.sp 48] s₁.mem s₁₂.mem := by
      rw [← hm₁₀]; exact F₁₂.sub (hsc' (by omega))
    have h3 : Frame [SCR σ, SIG p σ, below σ.sp 48] s₁₂.mem t.mem := ht.frame.sub (hsc' (by omega))
    rw [← hs.mem]; exact h1.trans (h2.trans h3)
  -- a word of `oTop` is kept
  have hTop : ∀ {i : Nat}, i < 9 →
      t.mem.readW (S + BitVec.ofNat 64 (Layout.oTop + 8 * i)) 64 = s₁.mem.readW (S + BitVec.ofNat 64 (Layout.oTop + 8 * i)) 64 := by
    intro i hi
    have d1 : ∀ r ∈ [(⟨S + BitVec.ofNat 64 Layout.oKeys, 32 * 4⟩ : Region)],
        Region.Disjoint ⟨S + BitVec.ofNat 64 (Layout.oTop + 8 * i), 8⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    have d2 : ∀ r ∈ [(⟨S + BitVec.ofNat 64 Layout.oHdr, 2⟩ : Region)],
        Region.Disjoint ⟨S + BitVec.ofNat 64 (Layout.oTop + 8 * i), 8⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    rw [ht.frame.readW (Region.contains_self _ _) d1 (by decide),
      F₁₂.readW (Region.contains_self _ _) d2 (by decide), hm₁₀]
  refine ⟨⟨by rw [ht.keep.rd, K₁₂.rd, hs.rd], by rw [ht.keep.wr, K₁₂.wr, hs.wr], by rw [ht.keep.sp, K₁₂.sp, hs.sp],
    by rw [ht.keep.gpr .r19 (by decide), m₁₂.gpr, m₁₁.gpr, h19, hS],
    by rw [ht.keep.gpr .r28 (by decide), m₁₂.gpr, m₁₁.gpr, h28, hS], fun r hr => ?_, fun i hi => ?_, ?_, ?_,
    fun c hc => ?_, hall⟩, ?_⟩
  · rw [ht.keep.gpr r (by revert r; decide), K₁₂.gpr r (by revert r; decide), g r (by revert r; decide)]
  · rw [hS, hTop (by omega), sv₁ i (by rw [topSaved_len]; omega)]
    obtain ⟨r, hr⟩ : ∃ r, topSaved[i]'(by rw [topSaved_len]; omega) = r := ⟨_, rfl⟩
    have hr11 : r ≠ .r11 := by
      subst hr; exact (show ∀ q ∈ topSaved, q ≠ .r11 by decide) _ (List.getElem_mem _)
    rw [hr, g r hr11, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [topSaved_len]; omega),
      Option.getD_some, hr]
  · rw [hS, show Layout.oTop + 64 = Layout.oTop + 8 * 8 from rfl, hTop (by omega), ← hlr]
    exact lr₁
  · rw [hS, bytesAt_frame ht.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega))
      (by omega), bytes2, aH, m₁₂.mem, write8_at, write8_off _ _ _ _ hne, m₁₁.mem, write8_at, m₁₁.gpr, h23, u₁₀.gpr]
    simp only [List.cons.injEq, and_true]
    exact ⟨by decide, BitVec.eq_of_toNat_eq (by simp)⟩
  · rw [hS, ht.bytes c hc]
    have hnc : p.n * c + p.n ≤ p.n * 4 := by
      have := Nat.mul_le_mul_left p.n (show c + 1 ≤ 4 by omega); rwa [Nat.mul_succ] at this
    rw [bytesAt_frame F₁₂ (fun r hr => ?_) (by omega), hm₁₀, bytesAt_frame f₁ (fun r hr => ?_) (by omega), hs.mem] <;>
      simp only [List.mem_singleton] at hr <;> subst hr
    · have := hK.sk_scr; rw [hS] at this; simp only [Params.skLen] at this
      exact (this.sub_left (Offset.sub_base (n := p.n) (k := 4 * p.n) _ (by omega))).sub_right
        (hsub (by first | omega | (simp only [topSaved, List.length]; omega)))
    · have := hK.sk_scr; rw [hS] at this; simp only [Params.skLen] at this
      exact (this.sub_left (Offset.sub_base (n := p.n) (k := 4 * p.n) _ (by omega))).sub_right
        (hsub (by first | omega | (simp only [topSaved, List.length]; omega)))
  · exact ⟨by rw [ht.keep.gpr .r20 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r20],
      by rw [ht.keep.gpr .r21 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r21],
      by rw [ht.keep.gpr .r22 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r22],
      by rw [ht.keep.gpr .r23 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r23],
      by rw [ht.keep.gpr .r24 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r24],
      by rw [ht.keep.gpr .r25 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r25]⟩

end VG.Proof.SlhDsa.PPC64LE.Sign
