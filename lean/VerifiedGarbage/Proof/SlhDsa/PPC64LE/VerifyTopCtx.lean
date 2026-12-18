module

-- separate module: the state of the body and its first block, which the hash, the calls and the constant-time proofs share

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTop
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignPro
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE, `verify`: the body's first block

From the entry state `σ` (`scratch = S = r10`, `sig = r8`): `Ctx` holds once
the body's first block has saved the return address and the caller's
registers at `oTop`, kept the arguments in `r19`–`r24`, set
`r28 = S + oStream`, written the formatted message's header at `oHdr` and
copied `PK.seed` and `PK.root` to `oPkSeed` and `oPkRoot` (`pro_ok`): the
permissions and `sp`, `r19 = S`, `r24 = sig`, `r28`, the callee-saved
registers no code writes, the saved registers and return address, the
header and the keys, and that memory changed only in `scratch` and the 48
bytes below `sp`. Writes in `scratch` outside `PROT` (`oTop` to `oDigest`)
or below `sp` keep it (`Ctx.of_frame`). As AArch64's
(`Proof/SlhDsa/AArch64/VerifyTopCtx.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout copyWords saveRegsAt)
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)
open VG.Impl.SlhDsa.PPC64LE.Shake (topSaved)
open VG.Proof.SlhDsa.PPC64LE.Sign (SCR PROT prot_sub write8_at write8_off bytes2)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest wp_li wp_addi wp_stb)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_mov bytesAt_frame)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (untouched topSaved_r0 topSaved_len in_scr)

/-- In the body, after its first block. -/
structure Ctx (p : Params) (σ t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  r19 : t.gpr .r19 = σ.gpr .r10
  r24 : t.gpr .r24 = σ.gpr .r8
  r28 : t.gpr .r28 = at' (σ.gpr .r10) Layout.oStream
  cs : ∀ r ∈ untouched, t.gpr r = σ.gpr r
  saved : ∀ i < 8, t.mem.readW (at' (σ.gpr .r10) (Layout.oTop + 8 * i)) 64 = σ.gpr (topSaved.getD i .r19)
  lr : t.mem.readW (at' (σ.gpr .r10) (Layout.oTop + 64)) 64 = σ.lr
  hdr : bytesAt t.mem (at' (σ.gpr .r10) Layout.oHdr) 2 = [0, BitVec.ofNat 8 (σ.gpr .r7).toNat]
  keys : ∀ c < 2, bytesAt t.mem (at' (σ.gpr .r10) (Layout.oPkSeed + 32 * c)) p.n =
    bytesAt σ.mem (σ.gpr .r3 + BitVec.ofNat 64 (p.n * c)) p.n
  frame : Frame [SCR σ, below σ.sp 48] σ.mem t.mem

/-- The registers the hash reads: `msg`, `msg_len`, `ctx`, `ctx_len`. -/
structure HRegs (σ t : State) : Prop where
  r20 : t.gpr .r20 = σ.gpr .r4
  r21 : t.gpr .r21 = σ.gpr .r5
  r22 : t.gpr .r22 = σ.gpr .r6
  r23 : t.gpr .r23 = σ.gpr .r7

/-- A region the body may write without breaking `Ctx`. -/
def Free (σ : State) (r : Region) : Prop :=
  (Region.Sub r (SCR σ) ∧ r.Disjoint (PROT σ)) ∨ Region.Sub r (below σ.sp 48)

theorem frame_free {σ : State} {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (h : ∀ r ∈ rs, Free σ r) : Frame [SCR σ, below σ.sp 48] m m' :=
  hf.sub fun r hr => by
    rcases h r hr with ⟨h1, -⟩ | h1
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩

/-- Bytes of `PROT` are kept by writes in free regions. -/
theorem prot_keep {p : Params} {σ : State} (hK : VG p σ) {rs : List Region}
    (h : ∀ r ∈ rs, Free σ r) {a : Addr} {n : Nat} (ha : Region.Sub ⟨a, n⟩ (PROT σ)) :
    ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r := fun r hr => by
  rcases h r hr with ⟨-, h1⟩ | h1
  · exact (h1.symm.sub_left ha)
  · exact (hK.stk_scr.symm.sub_left (fun x hx => Offset.sub_base _ (by simp only [scratchLen]; decide) x (ha x hx))).sub_right h1

theorem Ctx.of_frame {p : Params} (hn : p.n ≤ 32) {σ t t' : State} (hK : VG p σ) (hc : Ctx p σ t) (hrd : t'.rd = t.rd)
    (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (h19 : t'.gpr .r19 = t.gpr .r19) (h24 : t'.gpr .r24 = t.gpr .r24)
    (h28 : t'.gpr .r28 = t.gpr .r28) (hcs : ∀ r ∈ untouched, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hfr : ∀ r ∈ rs, Free σ r) : Ctx p σ t' := by
  have eT : Layout.oTop = 1536 := rfl
  refine ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.sp, h19.trans hc.r19, h24.trans hc.r24, h28.trans hc.r28,
    fun r hr => (hcs r hr).trans (hc.cs r hr), fun i hi => ?_, ?_, ?_, fun c hc' => ?_,
    hc.frame.trans (frame_free hf hfr)⟩
  · rw [hf.readW (r := ⟨at' (σ.gpr .r10) (Layout.oTop + 8 * i), 8⟩) (Region.contains_self _ _)
      (prot_keep hK hfr (prot_sub σ (by omega) (by omega))) (by decide)]
    exact hc.saved i hi
  · rw [hf.readW (r := ⟨at' (σ.gpr .r10) (Layout.oTop + 64), 8⟩) (Region.contains_self _ _)
      (prot_keep hK hfr (prot_sub σ (by omega) (by omega))) (by decide)]
    exact hc.lr
  · rw [bytesAt_frame hf (prot_keep hK hfr (prot_sub σ (by simp only [Layout.oHdr]; omega)
      (by simp only [Layout.oHdr]; omega))) (by decide)]
    exact hc.hdr
  · rw [bytesAt_frame hf (prot_keep hK hfr (prot_sub σ (by simp only [Layout.oPkSeed, Layout.oKeys]; omega)
      (by simp only [Layout.oPkSeed, Layout.oKeys]; omega))) (by omega)]
    exact hc.keys c hc'

/-- A step that keeps the callee-saved registers keeps `Ctx`'s. -/
theorem Ctx.of_cs {p : Params} (hn : p.n ≤ 32) {σ t t' : State} (hK : VG p σ) (hc : Ctx p σ t) (hrd : t'.rd = t.rd)
    (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hcs : ∀ r ∈ preserved, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hfr : ∀ r ∈ rs, Free σ r) : Ctx p σ t' :=
  hc.of_frame hn hK hrd hwr hsp (hcs _ (by decide)) (hcs _ (by decide)) (hcs _ (by decide))
    (fun r hr => hcs r (by revert r; decide)) hf hfr

/-- A step that writes no memory and keeps `r19`, `r24`, `r28` and the untouched registers keeps `Ctx`. -/
theorem Ctx.of_only {p : Params} (hn : p.n ≤ 32) {σ t t' : State} (hK : VG p σ) (hc : Ctx p σ t) {rs : List Reg}
    (hk : Only rs t t') (h19 : Reg.r19 ∉ rs) (h24 : Reg.r24 ∉ rs) (h28 : Reg.r28 ∉ rs)
    (hu : ∀ r ∈ untouched, r ∉ rs) : Ctx p σ t' :=
  hc.of_frame hn hK hk.rd hk.wr hk.sp (hk.get .r19 h19) (hk.get .r24 h24) (hk.get .r28 h28)
    (fun r hr => hk.get r (hu r hr)) (rs := []) (fun x _ => by rw [hk.mem]) (fun _ h => absurd h List.not_mem_nil)

/-- What lies apart from `scratch` and the stack keeps its bytes. -/
theorem Ctx.bytes_out {p : Params} {σ t : State} (hc : Ctx p σ t) {a : Addr} {l : Nat} (hl : l ≤ 2 ^ 64)
    (h1 : Region.Disjoint ⟨a, l⟩ (SCR σ)) (h3 : Region.Disjoint ⟨a, l⟩ (below σ.sp 48)) :
    bytesAt t.mem a l = bytesAt σ.mem a l :=
  bytesAt_frame hc.frame (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> with_reducible assumption) hl

/-! ## The first block -/

/-- The body's first block. -/
abbrev proCode (p : Params) : List Instr :=
  saveRegsAt Layout.oTop .r10 topSaved ++
    [mov .r19 .r10, mov .r20 .r4, mov .r21 .r5, mov .r22 .r6, mov .r23 .r7, mov .r24 .r8,
      .addi .r28 .r19 Layout.oStream, .li .r9 0, .stb .r9 .r19 Layout.oHdr, .stb .r23 .r19 (Layout.oHdr + 1)] ++
    (List.range 2).flatMap (fun c => copyWords .r19 (Layout.oPkSeed + 32 * c) .r3 (p.n * c) (p.n / 8))

theorem pro_ok {p : Params} (hz : Sz p) {σ s : State} (hK : VG p σ) (hs : Only [.r11, .r12] σ s) (hlr : s.lr = σ.lr) :
    WP isa (.block (proCode p)) s fun t => Ctx p σ t ∧ HRegs σ t := by
  have hn := hz.n32
  have h8 := hz.n8
  have hsc : scratchLen = 65536 := rfl
  have eT : Layout.oTop = 1536 := rfl
  have eH : Layout.oHdr = 1632 := rfl
  have eK : Layout.oPkSeed = 1728 := rfl
  have hpk : p.pkLen = p.n * 2 := by simp only [Params.pkLen]; omega
  have g : ∀ r, r ≠ .r11 → r ≠ .r12 → s.gpr r = σ.gpr r := fun r h h' => hs.get r (by simp [h, h'])
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .r10 = S := ⟨_, rfl⟩
  have fS : S.toNat + scratchLen ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr := by rw [hs.wr, hK.wr, hS]; simp
  have hsub : ∀ {o l : Nat}, o + l ≤ scratchLen → Region.Sub ⟨S + BitVec.ofNat 64 o, l⟩ ⟨S, scratchLen⟩ :=
    fun h => Offset.sub_base S h
  simp only [proCode, List.append_assoc, List.cons_append, List.nil_append]
  refine saveRegsAt_ok (s := s) (b := .r10) (by decide) ⟨by decide, by decide⟩ topSaved_r0
    (by rw [g _ (by decide) (by decide), hS]; exact in_scr hw (by decide)) fun s₁ k₁ lr₁ sv₁ f₁ => ?_
  rw [g _ (by decide) (by decide), hS] at sv₁ f₁ lr₁
  refine wp_mov (by decide) fun s₂ u₂ => wp_mov (by decide) fun s₃ u₃ => wp_mov (by decide) fun s₄ u₄ =>
    wp_mov (by decide) fun s₅ u₅ => wp_mov (by decide) fun s₆ u₆ => wp_mov (by decide) fun s₇ u₇ =>
    wp_addi (by decide) (by decide) fun s₈ u₈ => wp_li (by decide) fun s₉ u₉ => ?_
  have K : Keep [.r0, .r19, .r20, .r21, .r22, .r23, .r24, .r28, .r9] s s₉ :=
    (k₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
      ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans
      ((u₈.rest (by decide)).trans (u₉.rest (by decide)))))))))
  have hm₉ : s₉.mem = s₁.mem := by
    rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem]
  have h19 : s₉.gpr .r19 = S := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      k₁.gpr .r10 (by decide), g _ (by decide) (by decide), hS]
  have h28 : s₉.gpr .r28 = at' S Layout.oStream := by
    rw [u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      k₁.gpr .r10 (by decide), g _ (by decide) (by decide), hS]
  have h23 : s₉.gpr .r23 = σ.gpr .r7 := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr,
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      k₁.gpr .r7 (by decide), g _ (by decide) (by decide)]
  have h24 : s₉.gpr .r24 = σ.gpr .r8 := by
    rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      k₁.gpr .r8 (by decide), g _ (by decide) (by decide)]
  have hr : HRegs σ s₉ := by
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
        u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
        k₁.gpr .r4 (by decide), g _ (by decide) (by decide)]
    · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
        u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
        k₁.gpr .r5 (by decide), g _ (by decide) (by decide)]
    · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
        u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
        k₁.gpr .r6 (by decide), g _ (by decide) (by decide)]
  refine wp_stb (a := S + BitVec.ofNat 64 Layout.oHdr) (by decide) (by decide) (by rw [h19])
    (by rw [K.wr]; exact in_scr hw (by decide)) fun s₁₁ m₁₁ => ?_
  refine wp_stb (a := S + BitVec.ofNat 64 (Layout.oHdr + 1)) (by decide) (by decide) (by rw [m₁₁.gpr, h19])
    (by rw [m₁₁.wr, K.wr]; exact in_scr hw (by decide)) fun s₁₂ m₁₂ => ?_
  have K₁₂ : Keep [.r0, .r19, .r20, .r21, .r22, .r23, .r24, .r28, .r9] s s₁₂ :=
    K.trans ((m₁₁.rest _).trans (m₁₂.rest _))
  -- the keys
  have hX : s₁₂.gpr .r3 = σ.gpr .r3 := by rw [K₁₂.gpr .r3 (by decide), g _ (by decide) (by decide)]
  have hr₁₂ : (⟨σ.gpr .r3, p.n * 2⟩ : Region) ∈ s₁₂.rd := by
    rw [K₁₂.rd, hs.rd, hK.rd, ← hpk]; simp
  rw [← List.append_nil ((List.range 2).flatMap fun c => copyWords .r19 (Layout.oPkSeed + 32 * c) .r3 (p.n * c) (p.n / 8))]
  refine KeyGen.copyIn_ok (n := p.n) hn h8 (xd := .r19) (xs := .r3) (by decide) (by decide) (D := S)
    (X := σ.gpr .r3) (by rw [m₁₂.gpr, m₁₁.gpr, h19]) hX (o := Layout.oPkSeed) (K := 2) (by decide) ⟨by decide, by decide⟩
    (by rw [K₁₂.wr]; exact in_scr hw (by decide)) ⟨_, List.mem_append_left _ hr₁₂, Region.contains_self _ _⟩
    (by omega) (by have := hK.f_pk; omega)
    (by
      have := hK.pk_scr
      rw [hS, hpk] at this
      exact this.sub_right (hsub (by decide))) fun t ht => WP.block_nil ?_
  have aH : S + BitVec.ofNat 64 Layout.oHdr + BitVec.ofNat 64 1 = S + BitVec.ofNat 64 (Layout.oHdr + 1) :=
    KeyGen.addr_add _ _ _
  have hne : S + BitVec.ofNat 64 Layout.oHdr ≠ S + BitVec.ofNat 64 (Layout.oHdr + 1) :=
    Offset.add_ofNat_ne S (by omega) (by omega) (by omega)
  -- the writes, all in `scratch`
  have F₁₂ : Frame [⟨S + BitVec.ofNat 64 Layout.oHdr, 2⟩] s₉.mem s₁₂.mem := by
    rw [m₁₂.mem, m₁₁.mem]
    refine ((Blocks.frame_write _ _ (n := 1) _ (by decide)).sub fun r hr => ?_).trans
      ((Blocks.frame_write _ _ (n := 1) _ (by decide)).sub fun r hr => ?_) <;>
      simp only [List.mem_singleton] at hr <;> subst hr
    · exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩
  have hsc' : ∀ {o l : Nat}, o + l ≤ scratchLen → ∀ r ∈ [(⟨S + BitVec.ofNat 64 o, l⟩ : Region)],
      ∃ r' ∈ [SCR σ, below σ.sp 48], Region.Sub r r' := fun {o l} h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., by show Region.Sub _ ⟨σ.gpr .r10, scratchLen⟩; rw [hS]; exact hsub h⟩
  have hall : Frame [SCR σ, below σ.sp 48] σ.mem t.mem := by
    have h1 : Frame [SCR σ, below σ.sp 48] s.mem s₁.mem :=
      f₁.sub (hsc' (by simp only [topSaved, List.length]; omega))
    have h2 : Frame [SCR σ, below σ.sp 48] s₁.mem s₁₂.mem := by
      rw [← hm₉]; exact F₁₂.sub (hsc' (by omega))
    have h3 : Frame [SCR σ, below σ.sp 48] s₁₂.mem t.mem := ht.frame.sub (hsc' (by omega))
    rw [← hs.mem]; exact h1.trans (h2.trans h3)
  -- a word of `oTop` is kept
  have hTop : ∀ {i : Nat}, i < 9 →
      t.mem.readW (S + BitVec.ofNat 64 (Layout.oTop + 8 * i)) 64 = s₁.mem.readW (S + BitVec.ofNat 64 (Layout.oTop + 8 * i)) 64 := by
    intro i hi
    have d1 : ∀ r ∈ [(⟨S + BitVec.ofNat 64 Layout.oPkSeed, 32 * 2⟩ : Region)],
        Region.Disjoint ⟨S + BitVec.ofNat 64 (Layout.oTop + 8 * i), 8⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    have d2 : ∀ r ∈ [(⟨S + BitVec.ofNat 64 Layout.oHdr, 2⟩ : Region)],
        Region.Disjoint ⟨S + BitVec.ofNat 64 (Layout.oTop + 8 * i), 8⟩ r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    rw [ht.frame.readW (Region.contains_self _ _) d1 (by decide),
      F₁₂.readW (Region.contains_self _ _) d2 (by decide), hm₉]
  refine ⟨⟨by rw [ht.keep.rd, K₁₂.rd, hs.rd], by rw [ht.keep.wr, K₁₂.wr, hs.wr], by rw [ht.keep.sp, K₁₂.sp, hs.sp],
    by rw [ht.keep.gpr .r19 (by decide), m₁₂.gpr, m₁₁.gpr, h19, hS],
    by rw [ht.keep.gpr .r24 (by decide), m₁₂.gpr, m₁₁.gpr, h24],
    by rw [ht.keep.gpr .r28 (by decide), m₁₂.gpr, m₁₁.gpr, h28, hS], fun r hr => ?_, fun i hi => ?_, ?_, ?_,
    fun c hc => ?_, hall⟩, ?_⟩
  · rw [ht.keep.gpr r (by revert r; decide), K₁₂.gpr r (by revert r; decide),
      g r (by revert r; decide) (by revert r; decide)]
  · rw [hS, hTop (by omega), sv₁ i (by rw [topSaved_len]; omega)]
    obtain ⟨r, hr⟩ : ∃ r, topSaved[i]'(by rw [topSaved_len]; omega) = r := ⟨_, rfl⟩
    have hr11 : r ≠ .r11 ∧ r ≠ .r12 := by
      subst hr; exact (show ∀ q ∈ topSaved, q ≠ .r11 ∧ q ≠ .r12 by decide) _ (List.getElem_mem _)
    rw [hr, g r hr11.1 hr11.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [topSaved_len]; omega),
      Option.getD_some, hr]
  · rw [hS, show Layout.oTop + 64 = Layout.oTop + 8 * 8 from rfl, hTop (by omega), ← hlr]
    exact lr₁
  · rw [hS, bytesAt_frame ht.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega))
      (by omega), bytes2, aH, m₁₂.mem, write8_at, write8_off _ _ _ _ hne, m₁₁.mem, write8_at, m₁₁.gpr, h23, u₉.gpr]
    simp only [List.cons.injEq, and_true]
    exact ⟨by decide, BitVec.eq_of_toNat_eq (by simp)⟩
  · rw [hS, ht.bytes c hc]
    have hnc : p.n * c + p.n ≤ p.n * 2 := by
      have := Nat.mul_le_mul_left p.n (show c + 1 ≤ 2 by omega); rwa [Nat.mul_succ] at this
    rw [bytesAt_frame F₁₂ (fun r hr => ?_) (by omega), hm₉, bytesAt_frame f₁ (fun r hr => ?_) (by omega), hs.mem] <;>
      simp only [List.mem_singleton] at hr <;> subst hr
    · have := hK.pk_scr; rw [hS, hpk] at this
      exact (this.sub_left (Offset.sub_base (n := p.n) (k := p.n * 2) _ (by omega))).sub_right
        (hsub (by first | omega | (simp only [topSaved, List.length]; omega)))
    · have := hK.pk_scr; rw [hS, hpk] at this
      exact (this.sub_left (Offset.sub_base (n := p.n) (k := p.n * 2) _ (by omega))).sub_right
        (hsub (by first | omega | (simp only [topSaved, List.length]; omega)))
  · exact ⟨by rw [ht.keep.gpr .r20 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r20],
      by rw [ht.keep.gpr .r21 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r21],
      by rw [ht.keep.gpr .r22 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r22],
      by rw [ht.keep.gpr .r23 (by decide), m₁₂.gpr, m₁₁.gpr, hr.r23]⟩

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
