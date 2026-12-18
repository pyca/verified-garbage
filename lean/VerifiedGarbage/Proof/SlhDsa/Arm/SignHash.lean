module

-- separate module: SHAKE's hashes of R and the digest, apart from what SHA2 signing shares

public import VerifiedGarbage.Proof.SlhDsa.Arm.SignPro
public import VerifiedGarbage.Proof.SlhDsa.Arm.TopHash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on ARMv7, `sign`: `R` and the digest

The two hashes of the body (`Hash.hashM_ok`), from a state of `Ctx` with the
arguments in `r5`–`r10` (`HRegs`): `R = PRF_msg(SK.prf, addrnd, M′)` to the
signature's first `n` bytes (`hashR_ok`), then the digest
`H_msg(R, PK.seed, PK.root, M′)` to `oDigest` (`hashD_ok`), each keeping
`Ctx`; and what each needs, for the hashes' two runs (`hashInR`, `hashInD`).
As AArch64's (`Proof/SlhDsa/AArch64/SignHash.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Impl.SlhDsa.Arm.Shake (Arg)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Hash
open VG.Proof.SlhDsa.Arm.Blocks (addr_at' bytesAt_frame)
open VG.Proof.MlKem.Arm (Kept below regA)

/-- The `n ≤ N` bytes below the stack pointer are among the `N` below it. -/
theorem below_sub' (s : State) {n N : Nat} (hn : n ≤ N) (hN : N < 2 ^ 32) : Region.Sub (below s n) (below s N) := by
  have e : State.addr s.sp - BitVec.ofNat 64 n = State.addr s.sp - BitVec.ofNat 64 N + BitVec.ofNat 64 (N - n) := by
    have := s.sp.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [State.addr, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hn, hN]
  show Region.Sub ⟨State.addr s.sp - BitVec.ofNat 64 n, n⟩ _
  rw [e]
  exact Offset.sub_base _ (by omega_using [hn])

section
variable {p : Params} {σ t : State}

theorem stk8 (hc : Ctx p σ t) : below t 8 = below σ 8 := below_eq hc.sp 8

theorem stk8_sub (σ : State) : Region.Sub (below σ 8) (STK σ) := below_sub' σ (by decide) (by decide)

/-- A part of `scratch` in `scratch`'s region. -/
theorem scr_sub (σ : State) {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' (scrB σ) o, l⟩ (SCR σ) :=
  Scr.sub _ h

theorem ks_of (hK : SG p σ) (hc : Ctx p σ t) : KS t (scrB σ) := by
  have hst : Region.Sub (stR (scrB σ)) (SCR σ) := scr_sub σ (by rw [oStream_val]; omega_using [])
  have hwk : Region.Sub (wkR (scrB σ)) (SCR σ) := scr_sub σ (by rw [oStream_val]; omega_using [])
  refine ⟨hc.r4, hK.f_scr, by rw [hc.sp]; have := hK.sp; omega_using [this],
    by rw [stk8 hc]; exact (hK.stk_scr.sub_left (stk8_sub σ)).sub_right hst,
    by rw [stk8 hc]; exact (hK.stk_scr.sub_left (stk8_sub σ)).sub_right hwk, ?_⟩
  rw [hc.wr, hK.wr]
  refine Covers.of_sub fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Layout.oStream, rfl, by
      rw [oStream_val]; show 1888 + 200 ≤ 65536; decide⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Layout.oStream + 200, rfl, by
      rw [oStream_val]; show 1888 + 200 + 640 ≤ 65536; decide⟩

/-- A piece in `scratch`, apart from the stream. -/
theorem pieceIn_scr (hK : SG p σ) (hc : Ctx p σ t) {o l : Nat} (h : o + l ≤ Layout.oStream) :
    PieceIn t (scrB σ) (scrB σ + BitVec.ofNat 32 o) l := by
  have fS := hK.f_scr
  rw [oStream_val] at h
  have e : regA (scrB σ + BitVec.ofNat 32 o) l = ⟨at' (scrB σ) o, l⟩ :=
    regA_lea (by simp only [scratchLen] at fS; omega_using [h, fS]) l
  have hs : Region.Sub ⟨at' (scrB σ) o, l⟩ (SCR σ) := scr_sub σ (by omega_using [h])
  simp only [scratchLen] at fS
  have hf : (scrB σ + BitVec.ofNat 32 o).toNat + l ≤ 2 ^ 32 := by
    rw [toNat_lea (by omega_using [h, fS])]; omega_using [h, fS]
  refine ⟨hf, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact Offset.disjoint _ (by rw [oStream_val]; omega_using [h]) (by omega_using [h])
      (by rw [oStream_val]; omega_using [])
  · exact Offset.disjoint _ (by rw [oStream_val]; omega_using [h]) (by omega_using [h])
      (by rw [oStream_val]; omega_using [])
  · rw [stk8 hc]; exact (hK.stk_scr.sub_left (stk8_sub σ)).sub_right hs
  · rw [hc.rd, hc.wr, hK.rd, hK.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), o, rfl, by
      simp only [scratchLen]; omega_using [h]⟩

/-- A piece apart from `scratch` and the stack, a region of `σ`. -/
theorem pieceIn_out (hc : Ctx p σ t) {a : BitVec 32} {l : Nat} (hf : a.toNat + l ≤ 2 ^ 32)
    (hd : Region.Disjoint (regA a l) (SCR σ)) (hs : (STK σ).Disjoint (regA a l)) (hin : regA a l ∈ σ.rd ++ σ.wr) :
    PieceIn t (scrB σ) a l :=
  ⟨hf, hd.sub_right (scr_sub σ (by rw [oStream_val]; omega_using [])),
    hd.sub_right (scr_sub σ (by rw [oStream_val]; omega_using [])),
    by rw [stk8 hc]; exact hs.sub_left (stk8_sub σ),
    by rw [hc.rd, hc.wr]; exact Covers.one ⟨_, hin, Region.contains_self _ _⟩⟩

/-- The signature's first `n` bytes, as `R` is written. -/
theorem pieceOut_R (hK : SG p σ) (hc : Ctx p σ t) : PieceOut t (scrB σ) (sigB σ) p.n := by
  have hsig := n_sig p
  have hs : Region.Sub (regA (sigB σ) p.n) (SIG p σ) := Region.sub_prefix hsig
  refine ⟨by have := hK.f_sig; omega_using [this, hsig],
    (hK.sig_scr.sub_left hs).symm.sub_left (scr_sub σ (by rw [oStream_val]; omega_using [])),
    (hK.sig_scr.sub_left hs).sub_right (scr_sub σ (by rw [oStream_val]; omega_using [])),
    by rw [stk8 hc]; exact (hK.stk_sig.sub_left (stk8_sub σ)).sub_right hs, ?_⟩
  rw [hc.wr, hK.wr]
  exact Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., 0, by simp, by simpa using hsig⟩

/-- `R`, read back as the digest's hash reads it. -/
theorem pieceIn_R (hK : SG p σ) (hc : Ctx p σ t) : PieceIn t (scrB σ) (sigB σ) p.n := by
  have h := pieceOut_R hK hc
  exact ⟨h.fit, h.dst.symm, h.dwk, h.stk, Covers.right h.cov⟩

/-- The digest at `oDigest`, as its hash writes it. -/
theorem pieceOut_D (hm : p.m ≤ 64) (hK : SG p σ) (hc : Ctx p σ t) :
    PieceOut t (scrB σ) (scrB σ + BitVec.ofNat 32 Layout.oDigest) p.m := by
  have h := pieceIn_scr (o := Layout.oDigest) (l := p.m) hK hc (by rw [oDigest_eq, oStream_val]; omega_using [hm])
  refine ⟨h.fit, h.dst.symm, h.dwk, h.stk, ?_⟩
  have fS := hK.f_scr
  rw [regA_lea (by simp only [scratchLen] at fS; rw [oDigest_eq]; omega_using [fS]) p.m, hc.wr, hK.wr]
  exact Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Layout.oDigest, rfl, by
      rw [oDigest_eq]; simp only [scratchLen]; omega_using [hm]⟩

theorem free_hash (hc : Ctx p σ t) {D : Region} (hD : Free p σ D) :
    ∀ r ∈ hashR t (scrB σ) ++ [D], Free p σ r := by
  intro r hr
  simp only [hashR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl
  · exact .inl ⟨scr_sub σ (by rw [oStream_val]; omega_using []), Offset.disjoint _
      (by rw [oStream_val, oTop_eq]; omega_using []) (by rw [oStream_val]; omega_using []) (by rw [oTop_eq]; omega_using [])⟩
  · exact .inl ⟨scr_sub σ (by rw [oStream_val]; omega_using []), Offset.disjoint _
      (by rw [oStream_val, oTop_eq]; omega_using []) (by rw [oStream_val]; omega_using []) (by rw [oTop_eq]; omega_using [])⟩
  · exact .inr (.inr (by rw [stk8 hc]; exact stk8_sub σ))
  · exact hD

theorem hregs_kept {rs : List Region} {u : State} (hr : HRegs σ t) (hk : Kept rs t u) : HRegs σ u :=
  hr.of fun r hr' => hk.cs r (by revert r; decide) (by revert r; decide)

theorem ctx_kept (hn : NOk p.n) (hK : SG p σ) (hc : Ctx p σ t) {u : State} {D : Region} (hD : Free p σ D)
    (hk : Kept (hashR t (scrB σ) ++ [D]) t u) : Ctx p σ u :=
  hc.of_frame hn.le hK hk.rd hk.wr hk.sp (hk.cs .r4 (by decide) (by decide)) (hk.cs .r11 (by decide) (by decide))
    hk.frame (free_hash hc hD)

theorem hdr_addr (hK : SG p σ) : State.addr (scrB σ + BitVec.ofNat 32 Layout.oHdr) = at' (scrB σ) Layout.oHdr :=
  addr_at' (by have := hK.f_scr; simp only [scratchLen] at this; simp only [Layout.oHdr, Layout.oTop]; omega_using [this])

/-- `M′`, as the hash reads it. -/
theorem mprime_eq (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    bytesAt t.mem (State.addr (scrB σ + BitVec.ofNat 32 Layout.oHdr)) 2 ++
      bytesAt t.mem (State.addr (t.gpr .r7)) (t.gpr .r8).toNat ++
      bytesAt t.mem (State.addr (t.gpr .r5)) (t.gpr .r6).toNat = mPrime σ := by
  rw [hdr_addr hK, hc.hdr, hr.r7, hr.r8, hr.r5, hr.r6,
    hc.bytes_out (by have := hK.f_ctx; omega_using [this]) hK.ctx_scr hK.ctx_sig hK.stk_ctx.symm,
    hc.bytes_out (by have := hK.f_msg; omega_using [this]) hK.msg_scr hK.msg_sig hK.stk_msg.symm]

/-- What the hash of `R` needs. -/
theorem hashInR (hn : NOk p.n) (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    HashIn p.n t (scrB σ) [.scr Layout.oSkPrf, .reg .r9] (.reg .r10) p.n := by
  have hn32 := hn.le
  refine ⟨ks_of hK hc, fun x hx => ?_, by simp only [List.length_cons, List.length_nil]; omega_using [hn32],
    pieceIn_scr hK hc (by simp only [Layout.oHdr, Layout.oTop]; rw [oStream_val]; omega_using []),
    by rw [hr.r7, hr.r8]; exact pieceIn_out hc hK.f_ctx hK.ctx_scr hK.stk_ctx (by rw [hK.rd]; simp),
    by rw [hr.r5, hr.r6]; exact pieceIn_out hc hK.f_msg hK.msg_scr hK.stk_msg (by rw [hK.rd]; simp),
    ⟨by decide, by decide⟩, by show PieceOut t _ (t.gpr .r10) p.n; rw [hr.r10]; exact pieceOut_R hK hc,
    by omega_using [hn32]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨trivial, by rw [(ks_of hK hc).argScr]; exact pieceIn_scr hK hc (by
      simp only [Layout.oSkPrf, Layout.oKeys]; rw [oStream_val]; omega_using [hn32])⟩
  · exact ⟨⟨by decide, by decide⟩, by
      show PieceIn t _ (t.gpr .r9) p.n
      rw [hr.r9]; exact pieceIn_out hc hK.f_rnd hK.rnd_scr hK.stk_rnd (by rw [hK.rd]; simp)⟩

theorem keyAddr (hK : SG p σ) {c : Nat} (hc4 : c < 4) :
    State.addr (scrB σ + BitVec.ofNat 32 (Layout.oKeys + 32 * c)) = at' (scrB σ) (Layout.oKeys + 32 * c) :=
  addr_at' (by have := hK.f_scr; simp only [scratchLen] at this; rw [oKeys_eq]; omega_using [this, hc4])

/-- `R` to the signature's first `n` bytes. -/
theorem hashR_ok (hn : NOk p.n) (hs : p.family = .shake) (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.Arm.Shake.hashM' p [.scr Layout.oSkPrf, .reg .r9] (.reg .r10) p.n) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ := by
  have hsig := n_sig p
  have e10 : argVal t (.reg .r10) = sigB σ := hr.r10
  refine WP.mono (hashM_ok p hn.le (hashInR hn hK hc hr)) fun t' ⟨hk, hb⟩ => ?_
  rw [e10] at hk hb
  refine ⟨ctx_kept hn hK hc (.inr (.inl (Region.sub_prefix hsig))) hk, hregs_kept hr hk, ?_⟩
  rw [hb, Rv, prfMsg, hs, ← mprime_eq hK hc hr]
  simp only [hashMsg, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [(ks_of hK hc).argScr, show argVal t (.reg .r9) = t.gpr .r9 from rfl, hr.r9,
    hc.bytes_out (by have := hK.f_rnd; omega_using [this]) hK.rnd_scr hK.rnd_sig hK.stk_rnd.symm,
    show Layout.oSkPrf = Layout.oKeys + 32 * 1 from rfl, keyAddr hK (by decide), hc.keys 1 (by decide)]
  simp only [List.append_assoc]

/-- What the hash of the digest needs. -/
theorem hashInD (hn : NOk p.n) (hm : p.m ≤ 64) (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    HashIn p.n t (scrB σ) [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m := by
  have hn32 := hn.le
  refine ⟨ks_of hK hc, fun x hx => ?_, by simp only [List.length_cons, List.length_nil]; omega_using [hn32],
    pieceIn_scr hK hc (by simp only [Layout.oHdr, Layout.oTop]; rw [oStream_val]; omega_using []),
    by rw [hr.r7, hr.r8]; exact pieceIn_out hc hK.f_ctx hK.ctx_scr hK.stk_ctx (by rw [hK.rd]; simp),
    by rw [hr.r5, hr.r6]; exact pieceIn_out hc hK.f_msg hK.msg_scr hK.stk_msg (by rw [hK.rd]; simp),
    trivial, by rw [(ks_of hK hc).argScr]; exact pieceOut_D hm hK hc, by omega_using [hm]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨⟨by decide, by decide⟩, by show PieceIn t _ (t.gpr .r10) p.n; rw [hr.r10]; exact pieceIn_R hK hc⟩
  · exact ⟨trivial, by rw [(ks_of hK hc).argScr]; exact pieceIn_scr hK hc (by
      simp only [Layout.oPkSeed, Layout.oKeys]; rw [oStream_val]; omega_using [hn32])⟩
  · exact ⟨trivial, by rw [(ks_of hK hc).argScr]; exact pieceIn_scr hK hc (by
      simp only [Layout.oPkRoot, Layout.oKeys]; rw [oStream_val]; omega_using [hn32])⟩

/-- The digest to `oDigest`. -/
theorem hashD_ok (hn : NOk p.n) (hs : p.family = .shake) (hm : p.m ≤ 64) (hK : SG p σ) (hc : Ctx p σ t)
    (hr : HRegs σ t) (hR : bytesAt t.mem (State.addr (sigB σ)) p.n = Rv p σ) :
    WP isa (Impl.SlhDsa.Arm.Shake.hashM' p [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot]
      (.scr Layout.oDigest) p.m) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ := by
  have hsig := n_sig p
  have fS := hK.f_scr
  simp only [scratchLen] at fS
  have eD : regA (scrB σ + BitVec.ofNat 32 Layout.oDigest) p.m = ⟨at' (scrB σ) Layout.oDigest, p.m⟩ :=
    regA_lea (by rw [oDigest_eq]; omega_using [fS]) p.m
  have hfr : Free p σ ⟨at' (scrB σ) Layout.oDigest, p.m⟩ :=
    .inl ⟨scr_sub σ (by rw [oDigest_eq]; omega_using [hm]), Offset.disjoint _ (by rw [oDigest_eq, oTop_eq]; omega_using [])
      (by rw [oDigest_eq]; omega_using [hm]) (by rw [oTop_eq]; omega_using [])⟩
  refine WP.mono (hashM_ok p hn.le (hashInD hn hm hK hc hr)) fun t' ⟨hk, hb⟩ => ?_
  rw [(ks_of hK hc).argScr, eD] at hk
  rw [(ks_of hK hc).argScr, addr_at' (by rw [oDigest_eq]; omega_using [fS])] at hb
  refine ⟨ctx_kept hn hK hc hfr hk, hregs_kept hr hk, ?_, ?_⟩
  · have hs : Region.Sub ⟨State.addr (sigB σ), p.n⟩ (SIG p σ) := Region.sub_prefix hsig
    rw [bytesAt_frame hk.frame (fun r hr => ?_) (by have := hn.le; omega_using [this]), hR]
    simp only [hashR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact (hK.sig_scr.sub_left hs).sub_right (scr_sub σ (by rw [oStream_val]; omega_using []))
    · exact (hK.sig_scr.sub_left hs).sub_right (scr_sub σ (by rw [oStream_val]; omega_using []))
    · rw [stk8 hc]; exact ((hK.stk_sig.sub_left (stk8_sub σ)).sub_right hs).symm
    · exact (hK.sig_scr.sub_left hs).sub_right (scr_sub σ (by rw [oDigest_eq]; omega_using [hm]))
  · rw [hb, Dv, hMsg, hs, ← mprime_eq hK hc hr]
    simp only [hashMsg, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      (ks_of hK hc).argScr]
    rw [show argVal t (.reg .r10) = t.gpr .r10 from rfl, hr.r10, hR,
      show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, keyAddr hK (by decide), hc.keys 2 (by decide),
      show Layout.oPkRoot = Layout.oKeys + 32 * 3 from rfl, keyAddr hK (by decide), hc.keys 3 (by decide)]
    simp only [List.append_assoc]

end

end VG.Proof.SlhDsa.Arm.Sign
