module

-- separate module: the digest, over the sponge, rebuilt only when it or the context changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopCtx
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopSponge
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on RISC-V, `verify`: the digest

The hash of the body (`Sponge.hashM_ok`), from a state of `Ctx` with
`W = 1168` bytes of stack, the sponge functions' frames: the digest
`H_msg(R, PK.seed, PK.root, M′)`, `R` the signature's first `n` bytes, to
`oDigest` (`hash_ok`), keeping `Base`. What the hash needs of a state of
`Ctx` (`hashIn`) is also what two runs need of it (`Sponge.hashM_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Sponge
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (Arg)

section
variable {p : Params} {W : Nat} {σ : State} {S : Addr} {u : State}

theorem Base.scr_wr (hK : VG p W σ) (hS : σ.gpr .a7 = S) (h : Base p W σ S u) : (⟨S, 65536⟩ : Region) ∈ u.wr := by
  rw [h.wr, hK.wr, hS]; simp

/-- A part of `scratch`, in `scratch`'s terms. -/
theorem scr_part (hK : VG p W σ) (hS : σ.gpr .a7 = S) {o l : Nat} (h : o + l ≤ 65536) :
    (below σ.sp W).Disjoint ⟨at' S o, l⟩ := by
  rw [← hS]; exact hK.stk_scr.sub_right (Offset.sub_base _ h)

/-- A part of an input region `⟨a, L⟩` of `σ` read by a step of the body. -/
theorem Base.in_part (h : Base p W σ S u) {a : Addr} {L off l : Nat} (hr : (⟨a, L⟩ : Region) ∈ σ.rd)
    (hl : off + l ≤ L) : Covers [⟨a + BitVec.ofNat 64 off, l⟩] (u.rd ++ u.wr) := by
  rw [h.rd]
  exact Covers.of_sub fun r hr' => by
    simp only [List.mem_singleton] at hr'; subst hr'
    exact ⟨_, List.mem_append_left _ hr, off, rfl, hl⟩

/-- What the hash of the digest needs, at a state of `Ctx`. -/
theorem hashIn (hz : Sz p) (hm : p.m ≤ 64) (hK : VG p 1168 σ) (hS : σ.gpr .a7 = S)
    (hsl : (σ.gpr .a6).toNat = p.sigLen) (hc : Ctx p 1168 σ S u) :
    HashIn p.n u S [.reg .s7, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m := by
  have hn := hz.n32
  have hsig : p.n ≤ p.sigLen := by simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hw := hc.scr_wr hK hS
  have eS : ∀ o, argVal u (.scr o) = at' S o := fun o => by simp only [argVal, hc.s2]
  have eSt : Layout.oStream = 1824 := rfl
  have scrIn : ∀ {o l : Nat}, o + l ≤ Layout.oStream → PieceIn u S (at' S o) l := fun {o l} h =>
    ⟨Offset.disjoint S (.inl h) (by rw [eSt] at h; omega) (by omega),
      by rw [hc.sp]; exact (scr_part hK hS (by rw [eSt] at h; omega)),
      Covers.right (Covers.one (in_scr hw (by rw [eSt] at h; omega)))⟩
  have outIn : ∀ {a : Addr} {L off l : Nat}, (⟨a, L⟩ : Region) ∈ σ.rd → off + l ≤ L →
      Region.Disjoint ⟨a, L⟩ ⟨S, 65536⟩ → (below σ.sp 1168).Disjoint ⟨a, L⟩ →
      PieceIn u S (a + BitVec.ofNat 64 off) l := fun {a L off l} hr hl hd hs =>
    ⟨(hd.sub_left (Offset.sub_base a hl)).sub_right (Offset.sub_base S (by omega)),
      by rw [hc.sp]; exact hs.sub_right (Offset.sub_base a hl), hc.toBase.in_part hr hl⟩
  have dstD : Region.Disjoint (stR S) ⟨at' S Layout.oDigest, p.m⟩ :=
    Offset.disjoint S (.inr (by simp only [Layout.oDigest, Layout.oStream]; omega)) (by decide)
      (by simp only [Layout.oDigest]; omega)
  refine ⟨⟨hc.s2, hfit, by rw [← hS]; exact hK.al_scr, by rw [hc.sp]; exact hK.sp_al, by rw [hc.sp]; exact hK.sp,
      by rw [hc.sp]; exact scr_part hK hS (by decide), Covers.one (in_scr hw (by decide))⟩,
    fun x hx => ?_, by simp; omega, scrIn (by decide), ?_, ?_, show Layout.oDigest < 2 ^ 31 by decide,
    ⟨by rw [eS]; exact dstD,
      by rw [eS, hc.sp]; exact scr_part hK hS (by simp only [Layout.oDigest]; omega),
      by rw [eS]; exact Covers.one (in_scr hw (by simp only [Layout.oDigest]; omega))⟩, by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨show Reg.s7 ∈ preserved by decide, ?_⟩
      show PieceIn u S (u.gpr .s7) p.n
      rw [hc.s7, ← BitVec.add_zero (σ.gpr .a5)]
      exact outIn (by rw [hK.rd]; simp) (by rw [hsl]; omega) (by rw [← hS]; exact hK.sig_scr) hK.stk_sig
    · exact ⟨show Layout.oPkSeed < 2 ^ 31 by decide, by rw [eS]; exact scrIn (by
        simp only [Layout.oPkSeed, Layout.oKeys, Layout.oStream]; omega)⟩
    · exact ⟨show Layout.oPkRoot < 2 ^ 31 by decide, by rw [eS]; exact scrIn (by
        simp only [Layout.oPkRoot, Layout.oKeys, Layout.oStream]; omega)⟩
  · rw [hc.s5, hc.s6, ← BitVec.add_zero (σ.gpr .a3)]
    exact outIn (by rw [hK.rd]; simp) (by omega) (by rw [← hS]; exact hK.ctx_scr) hK.stk_ctx
  · rw [hc.s3, hc.s4, ← BitVec.add_zero (σ.gpr .a1)]
    exact outIn (by rw [hK.rd]; simp) (by omega) (by rw [← hS]; exact hK.msg_scr) hK.stk_msg

/-- What the hash changes is free. -/
theorem hash_free (hK : VG p 1168 σ) (hS : σ.gpr .a7 = S) (hu : u.sp = σ.sp) (hm : p.m ≤ 64) :
    ∀ r ∈ hashR u S ++ [⟨at' S Layout.oDigest, p.m⟩], Free σ 1168 S r := by
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have eT : Layout.oTop = 512 := rfl
  intro r hr
  simp only [hashR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl
  · exact ⟨Offset.disjoint S (.inl (by decide)) (by decide) (by decide), .inl (Offset.sub_base S (by decide))⟩
  · rw [hu]
    exact ⟨(scr_part hK hS (by rw [eT]; decide)).symm, .inr fun _ h => h⟩
  · exact ⟨Offset.disjoint S (.inl (by decide)) (by decide) (by simp only [Layout.oDigest]; omega),
      .inl (Offset.sub_base S (by simp only [Layout.oDigest]; omega))⟩

/-- The digest to `oDigest`. -/
theorem hash_ok (hz : Sz p) (hsh : p.family = .shake) (hm : p.m ≤ 64) (hK : VG p 1168 σ) (hS : σ.gpr .a7 = S)
    (hsl : (σ.gpr .a6).toNat = p.sigLen) (hc : Ctx p 1168 σ S u) :
    WP isa (Shake.hashM' p [.reg .s7, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m) u
      fun t => Base p 1168 σ S t ∧ bytesAt t.mem (at' S Layout.oDigest) p.m = Dv p σ := by
  have hn := hz.n32
  have hsig : p.n ≤ p.sigLen := by simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega)
  have eS : ∀ o, argVal u (.scr o) = at' S o := fun o => by simp only [argVal, hc.s2]
  refine WP.mono (hashM_ok p hn (hashIn hz hm hK hS hsl hc)) fun t ⟨hk, hb⟩ => ?_
  rw [eS] at hk hb
  refine ⟨hc.toBase.of_frame hn hk.rd hk.wr hk.sp (fun r hr => hk.cs r (by revert hr; revert r; decide)) hk.frame
    (hash_free hK hS hc.sp hm), ?_⟩
  rw [hb, Dv, hMsg, hsh]
  simp only [hashMsg, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, eS]
  have dS : ∀ {a : Addr} {L : Nat}, Region.Disjoint ⟨a, L⟩ ⟨σ.gpr .a7, 65536⟩ →
      Region.Disjoint ⟨a, L⟩ ⟨S, 65536⟩ := fun h => by rw [← hS]; exact h
  have hR : bytesAt u.mem (u.gpr .s7) p.n = Rv p σ := by
    rw [hc.s7]
    exact hc.bytes_in (by omega) (dS (hK.sig_scr.sub_left (Region.sub_prefix (by omega))))
      (hK.stk_sig.symm.sub_left (Region.sub_prefix (by omega)))
  have hC : bytesAt u.mem (u.gpr .s5) (u.gpr .s6).toNat = bytesAt σ.mem (σ.gpr .a3) (σ.gpr .a4).toNat := by
    rw [hc.s5, hc.s6]
    exact hc.bytes_in (by omega) (dS hK.ctx_scr) hK.stk_ctx.symm
  have hM : bytesAt u.mem (u.gpr .s3) (u.gpr .s4).toNat = bytesAt σ.mem (σ.gpr .a1) (σ.gpr .a2).toNat := by
    rw [hc.s3, hc.s4]
    exact hc.bytes_in (by omega) (dS hK.msg_scr) hK.stk_msg.symm
  have k0 := hc.keys 0 (by decide)
  have k1 := hc.keys 1 (by decide)
  rw [show Layout.oPkSeed + 32 * 0 = Layout.oPkSeed from rfl, Nat.mul_zero, BitVec.add_zero] at k0
  rw [show Layout.oPkSeed + 32 * 1 = Layout.oPkRoot from rfl, Nat.mul_one] at k1
  show Spec.Sha3.shake256 (bytesAt u.mem (u.gpr .s7) p.n ++ (bytesAt u.mem (at' S Layout.oPkSeed) p.n ++
    bytesAt u.mem (at' S Layout.oPkRoot) p.n) ++ bytesAt u.mem (at' S Layout.oHdr) 2 ++
    bytesAt u.mem (u.gpr .s5) (u.gpr .s6).toNat ++ bytesAt u.mem (u.gpr .s3) (u.gpr .s4).toNat) p.m = _
  rw [hR, k0, k1, hc.hdr, hC, hM]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end

end VG.Proof.SlhDsa.RISCV64.VerifyTop
