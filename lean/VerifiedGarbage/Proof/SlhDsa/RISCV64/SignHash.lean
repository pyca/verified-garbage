module

-- separate module: the SHAKE hashes of M′, over the sponge's proofs, which SHA2 signing does not need

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignTop
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopSponge
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on RISC-V, `sign`: `R` and the digest

The two hashes of the body, through `Sponge.hashM_ok`
(`Proof/SlhDsa/RISCV64/VerifyTopSponge.lean`), from a state of `Ctx` with
the arguments in `s3`–`s7` (`HRegs`): `R = PRF_msg(SK.prf, addrnd, M′)` to
the signature's first `n` bytes (`hashR_ok`), then the digest
`H_msg(R, PK.seed, PK.root, M′)` to `oDigest` (`hashD_ok`), each keeping
`Ctx`; in two runs, `Sponge.hashM_ct` takes what `hashInR` and `hashInD`
give.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Sponge
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (Arg)

/-! ## The hashes of the body -/

section
variable {p : Params} {W : Nat} {σ t : State}

theorem stk_sub (hW : 1168 ≤ W) (hK : SG p W σ) : Region.Sub (below σ.sp 1168) (below σ.sp W) :=
  VG.RISCV64.below_sub hW (by have h1 := σ.sp.isLt; have h2 := hK.sp; omega_using [h1, h2])

theorem stream_sub (σ : State) {o l : Nat} (h₂ : o + l ≤ 65536) :
    Region.Sub ⟨at' (σ.gpr .a7) o, l⟩ ⟨σ.gpr .a7, 65536⟩ := Offset.sub_base _ h₂

theorem ss_of (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) : SS t (σ.gpr .a7) := by
  refine ⟨hc.s2, hK.f_scr, hK.al_scr, by rw [hc.sp]; exact hK.sp_al, by rw [hc.sp]; omega_using [hK.sp, hW],
    by rw [hc.sp]; exact (hK.stk_scr.sub_left (stk_sub hW hK)).sub_right (stream_sub σ (by decide)), ?_⟩
  rw [hc.wr, hK.wr]
  refine Covers.of_sub fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Layout.oStream, rfl, show Layout.oStream + 200 ≤ 65536 by decide⟩

/-- A piece in `scratch`, apart from the stream. -/
theorem pieceIn_scr (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) {o l : Nat} (h : o + l ≤ Layout.oStream) :
    PieceIn t (σ.gpr .a7) (at' (σ.gpr .a7) o) l := by
  have eS : Layout.oStream = 1824 := rfl
  have hfit := hK.f_scr
  refine ⟨Offset.disjoint _ (.inl h) (by omega_using [hfit, h, eS]) (by omega_using [hfit, eS]),
    by rw [hc.sp]; exact (hK.stk_scr.sub_left (stk_sub hW hK)).sub_right (stream_sub σ (by omega_using [h, eS])), ?_⟩
  rw [hc.rd, hc.wr, hK.rd, hK.wr]
  refine Covers.of_sub fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), o, rfl,
    show o + l ≤ 65536 by omega_using [h, eS]⟩

/-- A piece apart from `scratch` and the stack, in the regions of `σ`. -/
theorem pieceIn_out (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) {a : Addr} {l : Nat}
    (hd : Region.Disjoint ⟨a, l⟩ ⟨σ.gpr .a7, 65536⟩) (hs : (below σ.sp W).Disjoint ⟨a, l⟩)
    (hin : ⟨a, l⟩ ∈ σ.rd ++ σ.wr) : PieceIn t (σ.gpr .a7) a l :=
  ⟨hd.sub_right (stream_sub σ (by decide)), by rw [hc.sp]; exact hs.sub_left (stk_sub hW hK),
    by rw [hc.rd, hc.wr]; exact Covers.one ⟨_, hin, Region.contains_self _ _⟩⟩

/-- A piece the hash writes: a part of `sig`. -/
theorem pieceOut_sig (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) {off l : Nat} (hl : off + l ≤ p.sigLen) :
    PieceOut t (σ.gpr .a7) (σ.gpr .a6 + BitVec.ofNat 64 off) l := by
  have hs : Region.Sub ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩ ⟨σ.gpr .a6, p.sigLen⟩ := Offset.sub_base _ hl
  refine ⟨(hK.sig_scr.sub_left hs).symm.sub_left (stream_sub σ (by decide)),
    by rw [hc.sp]; exact (hK.stk_sig.sub_left (stk_sub hW hK)).sub_right hs, ?_⟩
  rw [hc.wr, hK.wr]
  refine Covers.of_sub fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_cons_self .., off, rfl, hl⟩

/-- A piece the hash writes: a part of `scratch` below the stream. -/
theorem pieceOut_scr (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) {o l : Nat} (h : o + l ≤ Layout.oStream) :
    PieceOut t (σ.gpr .a7) (at' (σ.gpr .a7) o) l := by
  have eS : Layout.oStream = 1824 := rfl
  have hfit := hK.f_scr
  refine ⟨Offset.disjoint _ (.inr h) (by omega_using [hfit, eS]) (by omega_using [hfit, h, eS]),
    by rw [hc.sp]; exact (hK.stk_scr.sub_left (stk_sub hW hK)).sub_right (stream_sub σ (by omega_using [h, eS])), ?_⟩
  rw [hc.wr, hK.wr]
  refine Covers.of_sub fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), o, rfl, show o + l ≤ 65536 by omega_using [h, eS]⟩

theorem free_hash (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) {D : Region} (hD : Free p W σ D) :
    ∀ r ∈ hashR t (σ.gpr .a7) ++ [D], Free p W σ r := by
  intro r hr
  simp only [hashR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl
  · exact free_scr σ (by decide) (.inr (by decide)) hK.f_scr
  · rw [hc.sp]
    exact ⟨(hK.stk_scr.sub_left (stk_sub hW hK)).symm.sub_left (Offset.sub_base _ (by decide)),
      .inr (.inr (stk_sub hW hK))⟩
  · exact hD

theorem ctx_kept (hz : Sz p) (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) {u : State} {D : Region}
    (hD : Free p W σ D) (hk : Kp (hashR t (σ.gpr .a7) ++ [D]) t u) : Ctx p W σ u :=
  hc.of_frame hz.n32 hk.rd hk.wr hk.sp (fun r hr => hk.cs r (by revert hr; revert r; decide)) hk.frame
    (free_hash hW hK hc hD)

/-- `M′`, as the hash reads it. -/
theorem mprime_eq (hK : SG p W σ) (hc : Ctx p W σ t) (hr : HRegs σ t) :
    bytesAt t.mem (at' (σ.gpr .a7) Layout.oHdr) 2 ++ bytesAt t.mem (t.gpr .s5) (t.gpr .s6).toNat ++
      bytesAt t.mem (t.gpr .s3) (t.gpr .s4).toNat = mPrime σ := by
  rw [hc.hdr, hr.s5, hr.s6, hr.s3, hr.s4,
    hc.bytes_in (by have := hK.f_ctx; omega_using [this]) hK.ctx_scr hK.ctx_sig hK.stk_ctx.symm,
    hc.bytes_in (by have := hK.f_msg; omega_using [this]) hK.msg_scr hK.msg_sig hK.stk_msg.symm]

/-- What the hash of `R` needs. -/
theorem hashInR (hz : Sz p) (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t) (hr : HRegs σ t) :
    HashIn p.n t (σ.gpr .a7) [.scr Layout.oSkPrf, .reg .s7] (.reg .s8) p.n := by
  have hn := hz.n32
  have hsig := n_le_sig p
  have e8 : argVal t (.reg .s8) = σ.gpr .a6 + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact hc.s8
  have eS : ∀ o, argVal t (.scr o) = at' (σ.gpr .a7) o := fun o => by simp only [argVal, hc.s2]
  refine ⟨ss_of hW hK hc, fun x hx => ?_, by simp; omega_using [hn],
    pieceIn_scr hW hK hc (by decide),
    by rw [hr.s5, hr.s6]; exact pieceIn_out hW hK hc hK.ctx_scr hK.stk_ctx (by rw [hK.rd]; simp),
    by rw [hr.s3, hr.s4]; exact pieceIn_out hW hK hc hK.msg_scr hK.stk_msg (by rw [hK.rd]; simp),
    show Reg.s8 ∈ preserved by decide, by rw [e8]; exact pieceOut_sig hW hK hc (by omega_using [hsig]),
    by omega_using [hn]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨show Layout.oSkPrf < 2 ^ 31 by decide, by rw [eS]; exact pieceIn_scr hW hK hc (by
      simp only [Layout.oSkPrf, Layout.oKeys, Layout.oStream]; omega_using [hn])⟩
  · exact ⟨show Reg.s7 ∈ preserved by decide, by
      show PieceIn t _ (t.gpr .s7) p.n
      rw [hr.s7]; exact pieceIn_out hW hK hc hK.rnd_scr hK.stk_rnd (by rw [hK.rd]; simp)⟩

/-- `R` to the signature's first `n` bytes. -/
theorem hashR_ok (hz : Sz p) (hs : p.family = .shake) (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t)
    (hr : HRegs σ t) :
    WP isa (Shake.hashM' p [.scr Layout.oSkPrf, .reg .s7] (.reg .s8) p.n) t fun t' =>
      Ctx p W σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ := by
  have hn := hz.n32
  have hsig := n_le_sig p
  have e8 : argVal t (.reg .s8) = σ.gpr .a6 + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact hc.s8
  have eS : ∀ o, argVal t (.scr o) = at' (σ.gpr .a7) o := fun o => by simp only [argVal, hc.s2]
  refine WP.mono (hashM_ok p hn (hashInR hz hW hK hc hr)) fun t' ⟨hk, hb⟩ => ?_
  rw [e8] at hk hb
  refine ⟨ctx_kept hz hW hK hc ⟨(hK.sig_scr.sub_left (Offset.sub_base _ (by omega_using [hsig]))).symm.sub_left
      (Offset.sub_base _ (by decide)), .inr (.inl (Offset.sub_base _ (by omega_using [hsig])))⟩ hk,
    hr.of_keep hk.cs, ?_⟩
  rw [← BitVec.add_zero (σ.gpr .a6), hb, Rv, prfMsg, hs, ← mprime_eq hK hc hr]
  simp only [hashMsg, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, eS]
  rw [show argVal t (.reg .s7) = t.gpr .s7 from rfl, hr.s7,
    hc.bytes_in (by have := hK.f_rnd; omega_using [this]) hK.rnd_scr hK.rnd_sig hK.stk_rnd.symm,
    show Layout.oSkPrf = Layout.oKeys + 32 * 1 from rfl, hc.keys 1 (by decide), key_chunk p σ (by decide)]
  simp only [List.append_assoc]

/-- What the hash of the digest needs. -/
theorem hashInD (hz : Sz p) (hm : p.m ≤ 64) (hW : 1168 ≤ W) (hK : SG p W σ) (hc : Ctx p W σ t)
    (hr : HRegs σ t) :
    HashIn p.n t (σ.gpr .a7) [.reg .s8, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m := by
  have hn := hz.n32
  have hsig := n_le_sig p
  have eS : ∀ o, argVal t (.scr o) = at' (σ.gpr .a7) o := fun o => by simp only [argVal, hc.s2]
  refine ⟨ss_of hW hK hc, fun x hx => ?_, by simp; omega_using [hn],
    pieceIn_scr hW hK hc (by decide),
    by rw [hr.s5, hr.s6]; exact pieceIn_out hW hK hc hK.ctx_scr hK.stk_ctx (by rw [hK.rd]; simp),
    by rw [hr.s3, hr.s4]; exact pieceIn_out hW hK hc hK.msg_scr hK.stk_msg (by rw [hK.rd]; simp),
    show Layout.oDigest < 2 ^ 31 by decide,
    by rw [eS]; exact pieceOut_scr hW hK hc (by simp only [Layout.oDigest, Layout.oStream]; omega_using [hm]),
    by omega_using [hm]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨show Reg.s8 ∈ preserved by decide, ?_⟩
    show PieceIn t _ (t.gpr .s8) p.n
    rw [hc.s8]
    have hs : Region.Sub ⟨σ.gpr .a6, p.n⟩ ⟨σ.gpr .a6, p.sigLen⟩ := Region.sub_prefix hsig
    refine ⟨(hK.sig_scr.sub_left hs).sub_right (stream_sub σ (by decide)),
      by rw [hc.sp]; exact (hK.stk_sig.sub_left (stk_sub hW hK)).sub_right hs, ?_⟩
    rw [hc.rd, hc.wr, hK.rd, hK.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), 0, by simp, by simpa using hsig⟩
  · exact ⟨show Layout.oPkSeed < 2 ^ 31 by decide, by rw [eS]; exact pieceIn_scr hW hK hc (by
      simp only [Layout.oPkSeed, Layout.oKeys, Layout.oStream]; omega_using [hn])⟩
  · exact ⟨show Layout.oPkRoot < 2 ^ 31 by decide, by rw [eS]; exact pieceIn_scr hW hK hc (by
      simp only [Layout.oPkRoot, Layout.oKeys, Layout.oStream]; omega_using [hn])⟩

/-- The digest to `oDigest`. -/
theorem hashD_ok (hz : Sz p) (hs : p.family = .shake) (hm : p.m ≤ 64) (hW : 1168 ≤ W) (hK : SG p W σ)
    (hc : Ctx p W σ t) (hr : HRegs σ t) (hR : bytesAt t.mem (σ.gpr .a6) p.n = Rv p σ) :
    WP isa (Shake.hashM' p [.reg .s8, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m) t
      fun t' => Ctx p W σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = Dv p σ := by
  have hn := hz.n32
  have hsig := n_le_sig p
  have eS : ∀ o, argVal t (.scr o) = at' (σ.gpr .a7) o := fun o => by simp only [argVal, hc.s2]
  have hfr : Free p W σ ⟨at' (σ.gpr .a7) Layout.oDigest, p.m⟩ :=
    free_scr σ (by simp only [Layout.oDigest]; omega_using [hm]) (.inr (by decide)) hK.f_scr
  refine WP.mono (hashM_ok p hn (hashInD hz hm hW hK hc hr)) fun t' ⟨hk, hb⟩ => ?_
  rw [eS] at hk hb
  refine ⟨ctx_kept hz hW hK hc hfr hk, hr.of_keep hk.cs, ?_, ?_⟩
  · rw [bytesAt_frame hk.frame (fun r hr => ?_) (by omega_using [hn]), hR]
    simp only [hashR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hs : Region.Sub ⟨σ.gpr .a6, p.n⟩ ⟨σ.gpr .a6, p.sigLen⟩ := Region.sub_prefix hsig
    rcases hr with (rfl | rfl) | rfl
    · exact (hK.sig_scr.sub_left hs).sub_right (stream_sub σ (by decide))
    · rw [hc.sp]; exact (hK.stk_sig.sub_left (stk_sub hW hK)).symm.sub_left hs
    · exact (hK.sig_scr.sub_left hs).sub_right (stream_sub σ (by simp only [Layout.oDigest]; omega_using [hm]))
  · rw [hb, Dv, hMsg, hs, ← mprime_eq hK hc hr]
    simp only [hashMsg, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, eS]
    rw [show argVal t (.reg .s8) = t.gpr .s8 from rfl, hc.s8, hR,
      show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide), key_chunk p σ (by decide),
      show Layout.oPkRoot = Layout.oKeys + 32 * 3 from rfl, hc.keys 3 (by decide), key_chunk p σ (by decide)]
    simp only [List.append_assoc]

end

end VG.Proof.SlhDsa.RISCV64.Sign
