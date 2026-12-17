module

-- separate module: SHAKE's digest, over TopHash, which SHA2's verification does not import

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopCtx
public import VerifiedGarbage.Proof.SlhDsa.Arm.TopHash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on ARMv7, `verify`: the digest

The hash of the body (`Hash.hashM_ok`), from a state of `Ctx` with the
message and the context string in `r5`–`r8` and `sig` in `r10` (`HRegs`):
the digest `H_msg(R, PK.seed, PK.root, M′)`, `R` the signature's first `n`
bytes, to `oDigest` (`hash_ok`), keeping `Ctx`; and what the hash needs in
each of two runs (`hashIn`). As AArch64's
(`Proof/SlhDsa/AArch64/VerifyTopHash.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Impl.SlhDsa.Arm.Shake (Arg)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Hash
open VG.Proof.SlhDsa.Arm.Blocks (addr_at' bytesAt_frame)
open VG.Proof.SlhDsa.Arm.Sign (msgA msgL ctxA ctxL scrB SCR ARGS STK mPrime)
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

theorem stk8_sub (σ : State) : Region.Sub (below σ 8) (STK σ) := below_sub' σ (by decide) (by decide)

/-- A part of `scratch` in `scratch`'s region. -/
theorem scr_sub (σ : State) {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' (scrB σ) o, l⟩ (SCR σ) :=
  Scr.sub _ h

section
variable {p : Params} {σ t : State}

theorem stk8 (hc : Ctx p σ t) : below t 8 = below σ 8 := below_eq hc.sp 8

theorem ks_of (hK : VG p σ) (hc : Ctx p σ t) : KS t (scrB σ) := by
  have hst : Region.Sub (stR (scrB σ)) (SCR σ) := scr_sub σ (by rw [oStream_val]; omega_using [])
  have hwk : Region.Sub (wkR (scrB σ)) (SCR σ) := scr_sub σ (by rw [oStream_val]; omega_using [])
  refine ⟨hc.r4, hK.f_scr, by rw [hc.sp]; have := hK.sp; omega_using [this],
    by rw [stk8 hc]; exact (hK.stk_scr.sub_left (stk8_sub σ)).sub_right hst,
    by rw [stk8 hc]; exact (hK.stk_scr.sub_left (stk8_sub σ)).sub_right hwk, ?_⟩
  rw [hc.wr, hK.wr]
  refine Covers.of_sub fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, List.mem_cons_self .., Layout.oStream, rfl, by
      rw [oStream_val]; show 1888 + 200 ≤ 65536; decide⟩
  · exact ⟨_, List.mem_cons_self .., Layout.oStream + 200, rfl, by
      rw [oStream_val]; show 1888 + 200 + 640 ≤ 65536; decide⟩

/-- A piece in `scratch`, apart from the stream. -/
theorem pieceIn_scr (hK : VG p σ) (hc : Ctx p σ t) {o l : Nat} (h : o + l ≤ Layout.oStream) :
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
    exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), o, rfl, by
      simp only [scratchLen]; omega_using [h]⟩

/-- A piece apart from `scratch` and the stack, in a region of `σ`. -/
theorem pieceIn_out (hc : Ctx p σ t) {a : BitVec 32} {l : Nat} (hf : a.toNat + l ≤ 2 ^ 32)
    (hd : Region.Disjoint (regA a l) (SCR σ)) (hs : (STK σ).Disjoint (regA a l))
    (hin : Covers [regA a l] (σ.rd ++ σ.wr)) : PieceIn t (scrB σ) a l :=
  ⟨hf, hd.sub_right (scr_sub σ (by rw [oStream_val]; omega_using [])),
    hd.sub_right (scr_sub σ (by rw [oStream_val]; omega_using [])),
    by rw [stk8 hc]; exact hs.sub_left (stk8_sub σ),
    by rw [hc.rd, hc.wr]; exact hin⟩

theorem n_sig (p : Params) : p.n ≤ p.sigLen := by
  simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega_using [])

/-- `R`, the signature's first `n` bytes. -/
theorem pieceIn_R (hK : VG p σ) (hsl : sigL σ = p.sigLen) (hc : Ctx p σ t) : PieceIn t (scrB σ) (sigV σ) p.n := by
  have hsig := n_sig p
  have hs : Region.Sub (regA (sigV σ) p.n) (SIGV σ) := Region.sub_prefix (by rw [hsl]; exact hsig)
  refine pieceIn_out hc (by have := hK.f_sig; omega_using [this, hsig, hsl]) (hK.sig_scr.sub_left hs)
    (hK.stk_sig.sub_right hs) ?_
  rw [hK.rd]
  exact Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))), 0, by simp, by simp only [Nat.zero_add]; omega_using [hsig, hsl]⟩

/-- The digest at `oDigest`, as its hash writes it. -/
theorem pieceOut_D (hm : p.m ≤ 64) (hK : VG p σ) (hc : Ctx p σ t) :
    PieceOut t (scrB σ) (scrB σ + BitVec.ofNat 32 Layout.oDigest) p.m := by
  have h := pieceIn_scr (o := Layout.oDigest) (l := p.m) hK hc (by rw [oDigest_eq, oStream_val]; omega_using [hm])
  refine ⟨h.fit, h.dst.symm, h.dwk, h.stk, ?_⟩
  have fS := hK.f_scr
  rw [regA_lea (by simp only [scratchLen] at fS; rw [oDigest_eq]; omega_using [fS]) p.m, hc.wr, hK.wr]
  exact Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., Layout.oDigest, rfl, by
      rw [oDigest_eq]; simp only [scratchLen]; omega_using [hm]⟩

theorem free_hash (hc : Ctx p σ t) {D : Region} (hD : Free σ D) :
    ∀ r ∈ hashR t (scrB σ) ++ [D], Free σ r := by
  intro r hr
  simp only [hashR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl
  · exact .inl ⟨scr_sub σ (by rw [oStream_val]; omega_using []), Offset.disjoint _
      (by rw [oStream_val, oTop_eq]; omega_using []) (by rw [oStream_val]; omega_using []) (by rw [oTop_eq]; omega_using [])⟩
  · exact .inl ⟨scr_sub σ (by rw [oStream_val]; omega_using []), Offset.disjoint _
      (by rw [oStream_val, oTop_eq]; omega_using []) (by rw [oStream_val]; omega_using []) (by rw [oTop_eq]; omega_using [])⟩
  · exact .inr (by rw [stk8 hc]; exact stk8_sub σ)
  · exact hD

theorem hregs_kept {rs : List Region} {u : State} (hr : HRegs σ t) (hk : Kept rs t u) : HRegs σ u :=
  hr.of fun r hr' => hk.cs r (by revert r; decide) (by revert r; decide)

theorem ctx_kept (hn : p.n ≤ 32) (hK : VG p σ) (hc : Ctx p σ t) {u : State} {D : Region} (hD : Free σ D)
    (hk : Kept (hashR t (scrB σ) ++ [D]) t u) : Ctx p σ u :=
  hc.of_frame hn hK hk.rd hk.wr hk.sp (hk.cs .r4 (by decide) (by decide)) hk.frame (free_hash hc hD)

theorem hdr_addr (hK : VG p σ) : State.addr (scrB σ + BitVec.ofNat 32 Layout.oHdr) = at' (scrB σ) Layout.oHdr :=
  addr_at' (by have := hK.f_scr; simp only [scratchLen] at this; simp only [Layout.oHdr, Layout.oTop]; omega_using [this])

/-- `M′`, as the hash reads it. -/
theorem mprime_eq (hK : VG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) :
    bytesAt t.mem (State.addr (scrB σ + BitVec.ofNat 32 Layout.oHdr)) 2 ++
      bytesAt t.mem (State.addr (t.gpr .r7)) (t.gpr .r8).toNat ++
      bytesAt t.mem (State.addr (t.gpr .r5)) (t.gpr .r6).toNat = mPrime σ := by
  rw [hdr_addr hK, hc.hdr, hr.r7, hr.r8, hr.r5, hr.r6,
    hc.bytes_out (by have := hK.f_ctx; omega_using [this]) hK.ctx_scr hK.stk_ctx.symm,
    hc.bytes_out (by have := hK.f_msg; omega_using [this]) hK.msg_scr hK.stk_msg.symm]

/-- What the hash of the digest needs. -/
theorem hashIn (hn : NOk p.n) (hm : p.m ≤ 64) (hK : VG p σ) (hsl : sigL σ = p.sigLen) (hc : Ctx p σ t)
    (hr : HRegs σ t) :
    HashIn p.n t (scrB σ) [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m := by
  have hn32 := hn.le
  have cC : Covers [regA (σ.gpr .r3) (ctxL σ)] (σ.rd ++ σ.wr) :=
    Covers.one ⟨_, (by rw [hK.rd]; simp), Region.contains_self _ _⟩
  have cM : Covers [regA (σ.gpr .r1) (msgL σ)] (σ.rd ++ σ.wr) :=
    Covers.one ⟨_, (by rw [hK.rd]; simp), Region.contains_self _ _⟩
  refine ⟨ks_of hK hc, fun x hx => ?_, by simp only [List.length_cons, List.length_nil]; omega_using [hn32],
    pieceIn_scr hK hc (by simp only [Layout.oHdr, Layout.oTop]; rw [oStream_val]; omega_using []),
    by rw [hr.r7, hr.r8]; exact pieceIn_out hc hK.f_ctx hK.ctx_scr hK.stk_ctx cC,
    by rw [hr.r5, hr.r6]; exact pieceIn_out hc hK.f_msg hK.msg_scr hK.stk_msg cM,
    trivial, by rw [(ks_of hK hc).argScr]; exact pieceOut_D hm hK hc, by omega_using [hm]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨⟨by decide, by decide⟩, by show PieceIn t _ (t.gpr .r10) p.n; rw [hr.r10]; exact pieceIn_R hK hsl hc⟩
  · exact ⟨trivial, by rw [(ks_of hK hc).argScr]; exact pieceIn_scr hK hc (by
      rw [oPkSeed_eq, oStream_val]; omega_using [hn32])⟩
  · exact ⟨trivial, by rw [(ks_of hK hc).argScr]; exact pieceIn_scr hK hc (by
      rw [oPkRoot_eq, oStream_val]; omega_using [hn32])⟩

theorem keyAddr (hK : VG p σ) {c : Nat} (hc2 : c < 2) :
    State.addr (scrB σ + BitVec.ofNat 32 (Layout.oPkSeed + 32 * c)) = at' (scrB σ) (Layout.oPkSeed + 32 * c) :=
  addr_at' (by have := hK.f_scr; simp only [scratchLen] at this; rw [oPkSeed_eq]; omega_using [this, hc2])

/-- The digest to `oDigest`. -/
theorem hash_ok (hn : NOk p.n) (hs : p.family = .shake) (hm : p.m ≤ 64) (hK : VG p σ) (hsl : sigL σ = p.sigLen)
    (hc : Ctx p σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.Arm.Shake.hashM' p [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot]
      (.scr Layout.oDigest) p.m) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ := by
  have hsig := n_sig p
  have fS := hK.f_scr
  simp only [scratchLen] at fS
  have eD : regA (scrB σ + BitVec.ofNat 32 Layout.oDigest) p.m = ⟨at' (scrB σ) Layout.oDigest, p.m⟩ :=
    regA_lea (by rw [oDigest_eq]; omega_using [fS]) p.m
  have hfr : Free σ ⟨at' (scrB σ) Layout.oDigest, p.m⟩ :=
    .inl ⟨scr_sub σ (by rw [oDigest_eq]; omega_using [hm]), Offset.disjoint _ (by rw [oDigest_eq, oTop_eq]; omega_using [])
      (by rw [oDigest_eq]; omega_using [hm]) (by rw [oTop_eq]; omega_using [])⟩
  refine WP.mono (hashM_ok p hn.le (hashIn hn hm hK hsl hc hr)) fun t' ⟨hk, hb⟩ => ?_
  rw [(ks_of hK hc).argScr, eD] at hk
  rw [(ks_of hK hc).argScr, addr_at' (by rw [oDigest_eq]; omega_using [fS])] at hb
  refine ⟨ctx_kept hn.le hK hc hfr hk, hregs_kept hr hk, ?_⟩
  have hsR : Region.Sub (regA (sigV σ) p.n) (SIGV σ) := Region.sub_prefix (by rw [hsl]; exact hsig)
  rw [hb, Dv, hMsg, hs, ← mprime_eq hK hc hr]
  simp only [hashMsg, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    (ks_of hK hc).argScr]
  rw [show argVal t (.reg .r10) = t.gpr .r10 from rfl, hr.r10,
    hc.bytes_out (by omega_using [hsig, hn.le]) (hK.sig_scr.sub_left hsR) (hK.stk_sig.sub_right hsR).symm,
    show Layout.oPkSeed = Layout.oPkSeed + 32 * 0 from rfl, keyAddr hK (by decide), hc.keys 0 (by decide),
    show Layout.oPkRoot = Layout.oPkSeed + 32 * 1 from rfl, keyAddr hK (by decide), hc.keys 1 (by decide)]
  simp only [List.append_assoc, Nat.mul_zero, Nat.mul_one, at', BitVec.add_zero]

end

end VG.Proof.SlhDsa.Arm.VerifyTop
