module

-- separate module: the two hashes, over TopHash, rebuilt only when it or Ctx changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignPro
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopHash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on PPC64LE, `sign`: `R` and the digest

The two hashes of the body (`Top.hashM_ok`, over `Pieces.hash_ok`), from a
state of `Ctx` with the arguments in `r20`–`r25` (`HRegs`):
`R = PRF_msg(SK.prf, addrnd, M′)` to the signature's first `n` bytes
(`hashR_ok`), then the digest `H_msg(R, PK.seed, PK.root, M′)` to `oDigest`
(`hashD_ok`), each keeping `Ctx`; and what their two runs need
(`hashInR`, `hashInD`). As AArch64's (`Proof/SlhDsa/AArch64/SignHash.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sign

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.Sha3.PPC64LE.Pieces (Piece Len)
open VG.Proof.Sha3.PPC64LE.Pieces (KEnv PieceOk Kept kW HashOk)
open VG.Proof.SlhDsa.PPC64LE.Blocks (bytesAt_frame)
open VG.Proof.SlhDsa.PPC64LE.Top (stR mPieces)

/-- `R` and the digest of the entry state `σ`. -/
abbrev Rv (p : Params) (σ : State) : List Byte := prfMsg p (chunk (skB p σ) p.n 1) (rndB p σ) (mPrime σ)
abbrev Dv (p : Params) (σ : State) : List Byte :=
  hMsg p (Rv p σ) (chunk (skB p σ) p.n 2) (chunk (skB p σ) p.n 3) (mPrime σ)

/-- The address of the Keccak state. -/
abbrev stS (σ : State) : Addr := at' (σ.gpr .r10) Layout.oStream

/-- The pieces of `R`'s and of the digest's hashes. -/
abbrev rPieces (p : Params) : List Piece := [Impl.SlhDsa.PPC64LE.Shake.piece p .r19 Layout.oSkPrf, Impl.SlhDsa.PPC64LE.Shake.piece p .r24 0]
abbrev dPieces (p : Params) : List Piece :=
  [Impl.SlhDsa.PPC64LE.Shake.piece p .r25 0, Impl.SlhDsa.PPC64LE.Shake.piece p .r19 Layout.oPkSeed, Impl.SlhDsa.PPC64LE.Shake.piece p .r19 Layout.oPkRoot]

/-- What lies apart from `scratch`, `sig` and the stack keeps its bytes. -/
theorem Ctx.bytes_out {p : Params} {σ t : State} (hc : Ctx p σ t) {a : Addr} {l : Nat} (hl : l ≤ 2 ^ 64)
    (h1 : Region.Disjoint ⟨a, l⟩ (SCR σ)) (h2 : Region.Disjoint ⟨a, l⟩ (SIG p σ))
    (h3 : Region.Disjoint ⟨a, l⟩ (below σ.sp 48)) : bytesAt t.mem a l = bytesAt σ.mem a l :=
  bytesAt_frame hc.frame (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> with_reducible assumption) hl

section
variable {p : Params} {σ t : State}

theorem stream_sub (σ : State) : Region.Sub (stR (σ.gpr .r10)) (SCR σ) :=
  Offset.sub_base _ (by decide)

theorem stream_free (σ : State) : Free p σ (stR (σ.gpr .r10)) :=
  .inl ⟨stream_sub σ, Offset.disjoint _ (by decide) (by decide) (by decide)⟩

theorem kenv_of (hK : SG p σ) (hc : Ctx p σ t) : KEnv 840 (stS σ) t := by
  have eS : Layout.oStream = 2368 := rfl
  refine ⟨Nat.le_refl _, ?_, by rw [hc.sp]; exact hK.sp, by rw [hc.sp]; exact hK.stk_scr.sub_right (stream_sub σ)⟩
  rw [hc.wr, hK.wr]
  exact VG.Covers.one ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
    Offset.contains_base _ (by decide) (by have := hK.f_scr; simp only [scratchLen] at this; omega)⟩

/-- A piece in `scratch`, below the stream. -/
theorem pieceOk_scr (hK : SG p σ) (hc : Ctx p σ t) {o l : Nat} (h : o + l ≤ Layout.oStream) :
    PieceOk 840 (stS σ) t ⟨.r19, o, .imm l⟩ := by
  have hs : Region.Sub ⟨at' (σ.gpr .r10) o, l⟩ (SCR σ) :=
    Offset.sub_base _ (by simp only [Layout.oStream, scratchLen] at h ⊢; omega)
  have eR : Piece.R t.gpr ⟨.r19, o, .imm l⟩ = ⟨at' (σ.gpr .r10) o, l⟩ := by
    simp only [Piece.R, Piece.addr, Len.val, hc.r19]
  have eS : Layout.oStream = 2368 := rfl
  refine ⟨show Reg.r19 ∈ preserved by decide, show o < 2 ^ 15 by omega, show l < 2 ^ 15 by omega, ?_, ?_, ?_⟩
  · rw [eR, hc.rd, hc.wr, hK.wr]
    exact VG.Covers.one ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      Offset.contains_base _ (by simp only [scratchLen]; omega) (by have := hK.f_scr; simp only [scratchLen] at this; omega)⟩
  · rw [eR]; exact Offset.disjoint _ (by omega) (by omega) (by decide)
  · rw [eR, hc.sp]; exact hK.stk_scr.sub_right hs

/-- A piece apart from `scratch` and the stack, in the regions of `σ`. -/
theorem pieceOk_out (hc : Ctx p σ t) {b : Reg} (hb : b ∈ preserved) {L : Len} (hL : L.Ok) {a : Addr} {l : Nat}
    (ha : t.gpr b = a) (hl : L.val t.gpr = l) (hd : Region.Disjoint ⟨a, l⟩ (SCR σ))
    (hs : (below σ.sp 48).Disjoint ⟨a, l⟩) (hin : VG.Covers [⟨a, l⟩] (σ.rd ++ σ.wr)) :
    PieceOk 840 (stS σ) t ⟨b, 0, L⟩ := by
  have eR : Piece.R t.gpr ⟨b, 0, L⟩ = ⟨a, l⟩ := by
    simp only [Piece.R, Piece.addr, ha, hl, BitVec.add_zero]
  refine ⟨hb, show 0 < 2 ^ 15 by decide, hL, ?_, ?_, ?_⟩
  · rw [eR, hc.rd, hc.wr]; exact hin
  · rw [eR]; exact hd.sub_right (stream_sub σ)
  · rw [eR, hc.sp]; exact hs

/-- `M′`'s pieces. -/
theorem mPieces_ok (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    ∀ q ∈ mPieces, PieceOk 840 (stS σ) t q := by
  intro q hq
  simp only [mPieces, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact pieceOk_scr hK hc (by decide)
  · exact pieceOk_out hc (by decide) (show Reg.r23 ∈ preserved by decide) hr.r22 (by simp only [Len.val, hr.r23])
      hK.ctx_scr hK.stk_ctx (VG.Covers.one ⟨_, by rw [hK.rd]; simp, Region.contains_self _ _⟩)
  · exact pieceOk_out hc (by decide) (show Reg.r21 ∈ preserved by decide) hr.r20 (by simp only [Len.val, hr.r21])
      hK.msg_scr hK.stk_msg (VG.Covers.one ⟨_, by rw [hK.rd]; simp, Region.contains_self _ _⟩)

/-- `M′`, as the hash reads it. -/
theorem mprime_eq (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    (mPieces.map (Piece.bytes t.mem t.gpr)).flatten = mPrime σ := by
  simp only [mPieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    Piece.bytes, Piece.addr, Len.val, hc.r19, hr.r22, hr.r23, hr.r20, hr.r21, BitVec.add_zero]
  rw [hc.hdr, hc.bytes_out (by have := hK.f_ctx; omega) hK.ctx_scr hK.ctx_sig hK.stk_ctx.symm,
    hc.bytes_out (by have := hK.f_msg; omega) hK.msg_scr hK.msg_sig hK.stk_msg.symm]
  simp only [mPrime, List.append_assoc]

theorem ctx_kept (hz : Sz p) (hK : SG p σ) (hc : Ctx p σ t) {u : State} {D : Region} (hD : Free p σ D)
    (hk : Kept ([D] ++ kW 840 (stS σ) t.sp) t u) : Ctx p σ u :=
  hc.of_cs hz.n32 hK hk.rd hk.wr hk.sp hk.cs hk.frame fun r hr => by
    simp only [kW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hD
    · exact stream_free σ
    · exact .inr (.inr (by rw [hc.sp]; exact fun x hx => hx))

theorem hregs_kept {rs : List Region} {u : State} (hr : HRegs σ t) (hk : Kept rs t u) : HRegs σ u :=
  ⟨by rw [hk.cs .r20 (by decide), hr.r20], by rw [hk.cs .r21 (by decide), hr.r21],
    by rw [hk.cs .r22 (by decide), hr.r22], by rw [hk.cs .r23 (by decide), hr.r23],
    by rw [hk.cs .r24 (by decide), hr.r24], by rw [hk.cs .r25 (by decide), hr.r25]⟩

theorem sig_n : p.n ≤ p.sigLen := by
  simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega)

/-- What the hash of `R` needs. -/
theorem hashInR (hz : Sz p) (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    HashOk 840 p.n .r28 .r25 0 (rPieces p ++ mPieces) t := by
  have hn := hz.n32
  have hsig := sig_n (p := p)
  have e25 : t.gpr .r25 + BitVec.ofNat 64 0 = σ.gpr .r9 + BitVec.ofNat 64 0 := by rw [hr.r25]
  have hs : Region.Sub ⟨σ.gpr .r9 + BitVec.ofNat 64 0, p.n⟩ (SIG p σ) := Offset.sub_base _ (by omega)
  refine ⟨by decide, by decide, by decide, by omega, by simp, by rw [hc.r28]; exact kenv_of hK hc,
    fun q hq => ?_, ?_, ?_, ?_⟩
  · rw [hc.r28]
    rcases List.mem_append.mp hq with hq | hq
    · simp only [rPieces, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact pieceOk_scr hK hc (by simp only [Layout.oSkPrf, Layout.oKeys, Layout.oStream]; omega)
      · exact pieceOk_out hc (by decide) (show p.n < 2 ^ 15 by omega) hr.r24 rfl hK.rnd_scr hK.stk_rnd
          (VG.Covers.one ⟨_, by rw [hK.rd]; simp [Len.val], Region.contains_self _ _⟩)
    · exact mPieces_ok hK hc hr q hq
  · rw [e25, hc.wr, hK.wr]
    exact VG.Covers.one ⟨_, List.mem_cons_self .., Offset.contains_base _ (by omega) (by have := hK.f_sig; omega)⟩
  · rw [e25, hc.r28]; exact (hK.sig_scr.sub_left hs).sub_right (stream_sub σ)
  · rw [e25, hc.sp]; exact hK.stk_sig.sub_right hs

/-- `R` to the signature's first `n` bytes. -/
theorem hashR_ok (hz : Sz p) (hs : p.family = .shake) (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.PPC64LE.Shake.hashM' (rPieces p) .r25 0 p.n) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ := by
  have hn := hz.n32
  have H := hashInR hz hK hc hr
  have e25 : t.gpr .r25 + BitVec.ofNat 64 0 = σ.gpr .r9 + BitVec.ofNat 64 0 := by rw [hr.r25]
  refine WP.mono (Top.hashM_ok (S := σ.gpr .r10) H.pf H.po H.pn hc.r28 e25 (by rw [← hc.r28]; exact H.env)
    (by rw [← hc.r28]; exact H.ins) (by rw [← e25]; exact H.w) (by rw [← e25]; have := H.dsc; rw [hc.r28] at this; exact this)
    (by rw [← e25]; exact H.dsp)) fun t' ⟨hk, hb⟩ => ?_
  refine ⟨ctx_kept hz hK hc (.inr (.inl (Offset.sub_base _ (by have := sig_n (p := p); omega)))) hk, hregs_kept hr hk, ?_⟩
  rw [BitVec.add_zero] at hb
  rw [hb, Rv, prfMsg, hs, List.map_append, List.flatten_append,
    mprime_eq hK hc hr]
  simp only [rPieces, Impl.SlhDsa.PPC64LE.Shake.piece, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, Piece.bytes, Piece.addr, Len.val, hc.r19, hr.r24, BitVec.add_zero]
  rw [hc.bytes_out (by have := hK.f_rnd; omega) hK.rnd_scr hK.rnd_sig hK.stk_rnd.symm,
    show Layout.oSkPrf = Layout.oKeys + 32 * 1 from rfl, hc.keys 1 (by decide), key_chunk p σ (by decide)]

/-- What the hash of the digest needs. -/
theorem hashInD (hz : Sz p) (hm : p.m ≤ 64) (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    HashOk 840 p.m .r28 .r19 Layout.oDigest (dPieces p ++ mPieces) t := by
  have hn := hz.n32
  have hsig := sig_n (p := p)
  have eD : Layout.oDigest = 1792 := rfl
  have e19 : t.gpr .r19 + BitVec.ofNat 64 Layout.oDigest = at' (σ.gpr .r10) Layout.oDigest := by rw [hc.r19]
  refine ⟨by decide, by decide, by decide, by omega, by simp, by rw [hc.r28]; exact kenv_of hK hc,
    fun q hq => ?_, ?_, ?_, ?_⟩
  · rw [hc.r28]
    rcases List.mem_append.mp hq with hq | hq
    · simp only [dPieces, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · have hs : Region.Sub ⟨σ.gpr .r9, p.n⟩ (SIG p σ) := Region.sub_prefix hsig
        exact pieceOk_out hc (by decide) (show p.n < 2 ^ 15 by omega) hr.r25 rfl
          (hK.sig_scr.sub_left hs) (hK.stk_sig.sub_right hs) (VG.Covers.one ⟨SIG p σ, by rw [hK.wr]; simp,
            by simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Len.val]; exact hsig⟩)
      · exact pieceOk_scr hK hc (by simp only [Layout.oPkSeed, Layout.oKeys, Layout.oStream]; omega)
      · exact pieceOk_scr hK hc (by simp only [Layout.oPkRoot, Layout.oKeys, Layout.oStream]; omega)
    · exact mPieces_ok hK hc hr q hq
  · rw [e19, hc.wr, hK.wr]
    exact VG.Covers.one ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
      Offset.contains_base _ (by simp only [scratchLen]; omega) (by have := hK.f_scr; simp only [scratchLen] at this ⊢; omega)⟩
  · rw [e19, hc.r28]; exact Offset.disjoint _ (by simp only [Layout.oStream]; omega) (by omega) (by decide)
  · rw [e19, hc.sp]; exact hK.stk_scr.sub_right (Offset.sub_base _ (by simp only [scratchLen]; omega))

/-- The digest to `oDigest`. -/
theorem hashD_ok (hz : Sz p) (hs : p.family = .shake) (hm : p.m ≤ 64) (hK : SG p σ) (hc : Ctx p σ t)
    (hr : HRegs σ t) (hR : bytesAt t.mem (σ.gpr .r9) p.n = Rv p σ) :
    WP isa (Impl.SlhDsa.PPC64LE.Shake.hashM' (dPieces p) .r19 Layout.oDigest p.m) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ := by
  have hn := hz.n32
  have hsig := sig_n (p := p)
  have eD : Layout.oDigest = 1792 := rfl
  have H := hashInD hz hm hK hc hr
  have e19 : t.gpr .r19 + BitVec.ofNat 64 Layout.oDigest = at' (σ.gpr .r10) Layout.oDigest := by rw [hc.r19]
  have hfr : Free p σ ⟨at' (σ.gpr .r10) Layout.oDigest, p.m⟩ :=
    .inl ⟨Offset.sub_base _ (by simp only [scratchLen]; omega), Offset.disjoint _ (by simp only [Layout.oTop]; omega)
      (by omega) (by simp only [Layout.oTop]; omega)⟩
  refine WP.mono (Top.hashM_ok (S := σ.gpr .r10) H.pf H.po H.pn hc.r28 e19 (by rw [← hc.r28]; exact H.env)
    (by rw [← hc.r28]; exact H.ins) (by rw [← e19]; exact H.w) (by rw [← e19]; have := H.dsc; rw [hc.r28] at this; exact this)
    (by rw [← e19]; exact H.dsp)) fun t' ⟨hk, hb⟩ => ?_
  refine ⟨ctx_kept hz hK hc hfr hk, hregs_kept hr hk, ?_, ?_⟩
  · have hs' : Region.Sub ⟨σ.gpr .r9, p.n⟩ (SIG p σ) := Region.sub_prefix hsig
    rw [bytesAt_frame hk.frame (fun r hr => ?_) (by omega), hR]
    simp only [kW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hK.sig_scr.sub_left hs').sub_right (Offset.sub_base _ (by simp only [scratchLen]; omega))
    · exact (hK.sig_scr.sub_left hs').sub_right (stream_sub σ)
    · rw [hc.sp]; exact hK.stk_sig.symm.sub_left hs'
  · rw [hb, Dv, hMsg, hs, List.map_append, List.flatten_append, mprime_eq hK hc hr]
    simp only [dPieces, Impl.SlhDsa.PPC64LE.Shake.piece, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, Piece.bytes, Piece.addr, Len.val, hc.r19, hr.r25, BitVec.add_zero]
    rw [hR, show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide), key_chunk p σ (by decide),
      show Layout.oPkRoot = Layout.oKeys + 32 * 3 from rfl, hc.keys 3 (by decide), key_chunk p σ (by decide)]
    simp only [List.append_assoc]

end

end VG.Proof.SlhDsa.PPC64LE.Sign
