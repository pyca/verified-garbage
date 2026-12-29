module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.AesCcm.AArch64
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Proof.AesCcm.AArch64.Env
public import VerifiedGarbage.Proof.AesCcm.AArch64.Header
public import VerifiedGarbage.Proof.AesCcm.Ctr
public import VerifiedGarbage.Proof.AesCcm.Scratch
public import VerifiedGarbage.Proof.AesGcm.AArch64.Env
public import VerifiedGarbage.Proof.CmacAes.AArch64.Variant
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Spec.Ccm.Contract
import VerifiedGarbage.Proof.Modes.Local
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Framework.AArch64.FramedArgs
import VerifiedGarbage.Proof.Aes.AArch64.Aese.Rounds
import VerifiedGarbage.Proof.AesCcm.AArch64.Crypt
import VerifiedGarbage.Proof.AesCcm.AArch64.CtrCT
import VerifiedGarbage.Proof.AesCcm.AArch64.Mac
import VerifiedGarbage.Proof.AesCcm.AArch64.Rel
import VerifiedGarbage.Proof.AesCcm.AArch64.Tag
import VerifiedGarbage.Proof.AesCcm.BytesAt
import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
import VerifiedGarbage.Proof.AesGcm.AArch64.Cmp
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Mem
import VerifiedGarbage.Proof.Cmac.Mem32
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.Groups
meta import VerifiedGarbage.Impl.AesCcm.AArch64
meta import VerifiedGarbage.Proof.AesCcm.AArch64.Crypt
meta import VerifiedGarbage.Proof.AesCcm.AArch64.CtrCT
meta import VerifiedGarbage.Proof.AesCcm.AArch64.Env
meta import VerifiedGarbage.Proof.AesCcm.AArch64.Mac
meta import VerifiedGarbage.Proof.AesCcm.AArch64.Rel
meta import VerifiedGarbage.Proof.AesCcm.AArch64.Tag
meta import VerifiedGarbage.Proof.AesCcm.BytesAt
meta import VerifiedGarbage.Proof.CmacAes.AArch64.Variant

/-!
# AES-CCM on AArch64: `vg_aes_ccm_seal`

Untrusted: everything here is checked by Lean. `seal` is `entry`, `Ctr₀`
(`ctrs`), the MAC of the payload (`mac 0`), encrypted at `W` (`tag 0`),
counter mode over the data (`ctr`), the tag copied to `tag`, whose address
the entry keeps in `W` (`loadTag_ok`, `tagOut_ok`), and `restore`
(`seal_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesCcm.AArch64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Proof.AesGcm.AArch64 (SavedAt exit_ok covers_left LoopPre copyLoop_ok loopRegs Others)
open VG.Impl.AesGcm.AArch64 (mov copyLoop)
open VG.Proof.AesCcm (xorFrom length_bytesAt crypt_eq take_xorFrom_zero mac_eq length_xorFrom BlockCipher)

/-- The entry keeps a buffer missing `W`. -/
theorem entry_buf {c : Cx} {s s₁ : State} (hf : Frame [entryR c.W] s.mem s₁.mem) {P : Addr} {len : Nat}
    (hP : Buf c s P len) : bytesAt s₁.mem P len = bytesAt s.mem P len :=
  Proof.AesGcm.AArch64.bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hP.wd (by first | decide | omega)) (by have := hP.lt; omega_using [this])

theorem entry_ciph {c : Cx} (L : Lay c) {s s₁ : State} (hf : Frame [entryR c.W] s.mem s₁.mem) :
    Spec.Ccm.ctxCiph s₁.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by
  unfold Spec.Ccm.ctxCiph
  rw [Proof.AesGcm.AArch64.bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (L.k_w' (by first | decide | omega)).sub_left (Region.sub_prefix L.rb)) (by have := L.rb; omega_using [this])]

theorem frame_ctrs_mut (c : Cx) : ∀ r ∈ [(⟨c.W + BitVec.ofNat 64 48, 16⟩ : Region)], ∃ r' ∈ mutR c, Region.Sub r r' := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact sub_lo (by first | decide | omega)

theorem tagR_mut (c : Cx) {y : Nat} (hy : y = 0 ∨ y = 96) :
    ∀ r ∈ [(⟨c.W + BitVec.ofNat 64 64, 16⟩ : Region), ⟨c.W + BitVec.ofNat 64 y, 16⟩,
      ⟨c.W + BitVec.ofNat 64 384, c.N⟩], ∃ r' ∈ mutR c, Region.Sub r r' := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact sub_lo (by first | decide | omega)
  · exact sub_lo (by omega_using [hy])
  · exact sub_hi (by first | decide | omega) (by first | decide | omega)

/-- `Ctr₀` is kept by the MAC's pieces. -/
theorem macR_c0 {c : Cx} (L : Lay c) {y : Nat} (hy : y = 0 ∨ y = 96) :
    ∀ r ∈ macR c.W c.N y, (⟨c.W + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rcases hy with rfl | rfl
    · exact L.w_w (.inr (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)
    · exact L.w_w (.inl (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)
  · exact L.w_w (.inr (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)
  · exact L.w_w (.inl (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)

/-- `Ctr₀` is kept by `tag`. -/
theorem tagR_c0 {c : Cx} (L : Lay c) {y : Nat} (hy : y = 0 ∨ y = 96) :
    ∀ r ∈ [(⟨c.W + BitVec.ofNat 64 64, 16⟩ : Region), ⟨c.W + BitVec.ofNat 64 y, 16⟩,
      ⟨c.W + BitVec.ofNat 64 384, c.N⟩], (⟨c.W + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact L.w_w (.inl (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)
  · rcases hy with rfl | rfl
    · exact L.w_w (.inr (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)
    · exact L.w_w (.inl (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)
  · exact L.w_w (.inl (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega)

/-- The address of the tag loaded from its slot into `r`. -/
theorem loadTag_ok {c : Cx} {s : State} (E : Env c s) (S : Slots c s.mem) (r : Reg) :
    WP isa (.block [.ldr .x r .x19 tagO]) s fun s₁ =>
      s₁.gpr r = c.T ∧ Others [r] s s₁ ∧ s₁.mem = s.mem ∧ s₁.sp = s.sp ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  have q := E.perm.wR (show 240 + 8 ≤ 384 + c.N by omega)
  refine Proof.AesGcm.AArch64.WP.run ⟨_, by carun [tagO, E.x19, q], rfl⟩ fun s₁ hs₁ => ?_
  subst hs₁
  refine ⟨?_, fun r' hr' => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [gpr_write, BitVec.setWidth_eq, ite_true]; rw [← S.tag]; rfl
  · simp only [List.mem_singleton] at hr'; simp [gpr_write, hr']

/-- `tagOut`: the first `tl` bytes at `W` copied to the tag at `T`, in `x11`. -/
theorem tagOut_ok {c : Cx} (L : Lay c) {s : State} (E : Env c s) (hx11 : s.gpr .x11 = c.T)
    (hTw : Covers [⟨c.T, c.tl⟩] s.wr) :
    WP isa tagOut s fun s' => Env c s' ∧ s'.mem = writeBytes s.mem c.T (bytesAt s.mem c.W c.tl) ∧
      s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨s₁, run₁, x12₁, x13₁, og₁, sp₁, m₁, rd₁, wr₁⟩ : ∃ s₁, runBlock isa [mov .x12 .x19, mov .x13 .x20] s =
      some s₁ ∧ s₁.gpr .x12 = c.W ∧ s₁.gpr .x13 = BitVec.ofNat 64 c.tl ∧ Others [.x12, .x13] s s₁ ∧
      s₁.sp = s.sp ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    refine ⟨_, by carun [], ?_⟩
    refine ⟨?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · simp [gpr_write, E.x19]
    · simp [gpr_write, E.x20]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [gpr_write, hr]
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  have E₁ : Env c s₁ := E.others og₁ (by first | decide | omega) sp₁ rd₁ wr₁
  have x11₁ : s₁.gpr .x11 = c.T := by rw [og₁ .x11 (by first | decide | omega), hx11]
  have lp : LoopPre s₁ c.W c.T c.tl :=
    ⟨by have := L.t16; omega_using [this], by simpa using E₁.perm.wCR (d := 0) (n := c.tl) (by have := L.t16; omega_using [this]),
      by rw [wr₁]; exact hTw, (L.t_w.sub_right (Region.sub_prefix (by have := L.t16; omega_using [this]))).symm⟩
  refine WP.mono (copyLoop_ok s₁ x12₁ x11₁ x13₁ (by have := L.t4; omega_using [this]) lp)
    fun s₂ ⟨hm₂, _, _, og₂, sp₂, rd₂, wr₂⟩ => ⟨E₁.others og₂ (by first | decide | omega) sp₂ rd₂ wr₂, by rw [hm₂, m₁],
      by rw [sp₂, sp₁], by rw [rd₂, rd₁], by rw [wr₂, wr₁]⟩

/-- `vg_aes_ccm_seal`, for its arguments. -/
theorem seal_wp' (v : Proof.CmacAes.AArch64.UpdateImpl) {c : Cx} {N : Addr} {s : State} (Ar : Args c N s)
    (hv : v.scratch ≤ c.N)
    (hTw : Covers [⟨c.T, c.tl⟩] s.wr) :
    WP isa («seal» v.callee v.ctr.callee) s fun s' => GprAbi s s' ∧
      Spec.Ccm.encryptWith (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n)
        (bytesAt s.mem c.A c.al) = (bytesAt s'.mem c.D c.n, bytesAt s'.mem c.T c.tl) := by
  have L := Ar.lay
  refine WP.seq (WP.mono (entry_ok Ar) fun s₁ En => ?_)
  have hN₁ : Buf c s₁ N c.nl := Ar.nonce.of_eq En.rd En.wr
  refine WP.seq (WP.mono (ctrs_ok L En.env hN₁ En.x2 En.x3) fun s₂ ⟨E₂, f₂, c₂, rd₂, wr₂⟩ => ?_)
  rw [entry_buf En.frame Ar.nonce] at c₂
  have hnl : (bytesAt s.mem N c.nl).length = c.nl := length_bytesAt _ _ _
  have f₂' : Frame (mutR c) s₁.mem s₂.mem := f₂.sub (frame_ctrs_mut c)
  have S₂ := En.slots.mut L f₂'
  refine WP.seq (WP.mono (mac_ok v L hv E₂ S₂ hnl c₂ (.inl rfl)) fun s₃ M => ?_)
  have c₃ : bytesAt s₃.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock (bytesAt s.mem N c.nl) 0 := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame M.frame (macR_c0 L (.inl rfl)) (by first | decide | omega), c₂]
  refine WP.seq (WP.mono (tag_ok v.ctr L (Nat.le_trans v.ctrScratch hv) M.env hnl c₃ (.inl rfl)) fun s₄ ⟨E₄, rd₄, wr₄, f₄, h₄⟩ => ?_)
  have c₄ : bytesAt s₄.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock (bytesAt s.mem N c.nl) 0 := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame f₄ (tagR_c0 L (.inl rfl)) (by first | decide | omega), c₃]
  refine WP.seq (WP.mono (ctr_ok v.ctr L (Nat.le_trans v.ctrScratch hv) E₄ hnl c₄) fun s₅ ⟨E₅, rd₅, wr₅, f₅, h₅⟩ => ?_)
  have f₁₃ : Frame (mutR c) s₁.mem s₃.mem := f₂'.trans (M.frame.sub (macR_mut (.inl rfl)))
  have f₁₄ : Frame (mutR c) s₁.mem s₄.mem := f₁₃.trans (f₄.sub (tagR_mut c (.inl rfl)))
  have f₁₅ : Frame (mutR c) s₁.mem s₅.mem := f₁₄.trans (f₅.sub (ctrR_mut c))
  have sv₅ : SavedAt s₅.mem c.W s := saved_mut L f₁₅ En.saved
  -- The tag copied to `T`.
  refine WP.seq (WP.mono (loadTag_ok E₅ (En.slots.mut L f₁₅) .x11) fun s₆ ⟨x11₆, og₆, m₆, sp₆, rd₆, wr₆⟩ => ?_)
  have E₆ : Env c s₆ := E₅.others og₆ (by first | decide | omega) sp₆ rd₆ wr₆
  have rw₆ : s₆.wr = s.wr := by rw [wr₆, wr₅, wr₄, M.wr, wr₂, En.wr]
  refine WP.seq (WP.mono (tagOut_ok L E₆ x11₆ (by rw [rw₆]; exact hTw)) fun s₇ ⟨E₇, m₇, sp₇, rd₇, wr₇⟩ => ?_)
  have hx : (bytesAt s₆.mem c.W c.tl).length = c.tl := length_bytesAt _ _ _
  have f₇ : Frame [⟨c.T, c.tl⟩] s₆.mem s₇.mem := by
    rw [m₇]; exact Proof.AesGcm.AArch64.writeBytes_frame' _ hx
  have sv₇ : SavedAt s₇.mem c.W s := (m₆ ▸ sv₅).frame f₇ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (L.t_w.sub_right (Lay.wSub (by first | decide | omega))).symm
  refine WP.mono (exit_ok E₇.x19 (by rw [E₇.sp, Ar.sp]) (covers_left E₇.perm.w) sv₇ (by omega))
    fun s' ⟨ga, hm, _, _, _⟩ => ⟨ga, ?_⟩
  -- The ciphertext and the tag.
  have hBC : ∀ m : Mem, BlockCipher (Spec.Ccm.ctxCiph m c.K c.R) := fun _ x => Proof.Cmac.aesWith_length _ _ x
  have k₁ := entry_ciph L En.frame
  have k₂ : Spec.Ccm.ctxCiph s₂.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₂', k₁]
  have k₃ : Spec.Ccm.ctxCiph s₃.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₁₃, k₁]
  have k₄ : Spec.Ccm.ctxCiph s₄.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₁₄, k₁]
  have hd₁ : bytesAt s₁.mem c.D c.n = bytesAt s.mem c.D c.n := entry_buf En.frame (L.bufD Ar.perm)
  have ha₁ : bytesAt s₁.mem c.A c.al = bytesAt s.mem c.A c.al := entry_buf En.frame (L.bufA Ar.perm)
  have hd₂ : bytesAt s₂.mem c.D c.n = bytesAt s.mem c.D c.n := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame f₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.d_w' (by first | decide | omega)) (by have := L.n_lt; omega_using [this]), hd₁]
  have ha₂ : bytesAt s₂.mem c.A c.al = bytesAt s.mem c.A c.al := by rw [aad_mut L f₂', ha₁]
  have hd₄ : bytesAt s₄.mem c.D c.n = bytesAt s.mem c.D c.n := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame f₄ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> exact L.d_w' (by first | decide | omega)) (by have := L.n_lt; omega_using [this]),
      buf_macR (L.bufD M.env.perm) (by first | decide | omega) M.frame, hd₂]
  have w₅ : bytesAt s₅.mem c.W c.tl = bytesAt s₄.mem c.W c.tl :=
    Proof.AesGcm.AArch64.bytesAt_frame f₅ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact L.w0_w (by have := L.t16; omega_using [this]) (by first | decide | omega)
      · exact L.w0_w (by have := L.t16; omega_using [this]) (by first | decide | omega)
      · exact (L.d_w.sub_right (Region.sub_prefix (by have := L.t16; omega_using [this]))).symm) (by have := L.t16; omega_using [this])
  have e0 : c.W + BitVec.ofNat 64 0 = c.W := BitVec.add_zero c.W
  have M' := M.out
  rw [e0] at h₄ M'
  have hY := congrArg List.length h₄
  rw [length_bytesAt, length_xorFrom] at hY
  simp only [Spec.Ccm.encryptWith, Prod.mk.injEq]
  have d₇ : bytesAt s₇.mem c.D c.n = bytesAt s₅.mem c.D c.n := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame f₇ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.t_d.symm) (by have := L.n_lt; omega_using [this]), m₆]
  have t₇ : bytesAt s₇.mem c.T c.tl = bytesAt s₅.mem c.W c.tl := by
    have e := Proof.AesCcm.bytesAt_writeBytes_at s₆.mem c.T (o := 0) (n := c.tl) (bytesAt s₆.mem c.W c.tl)
      (by rw [hx]; omega_using []) (by have := L.t16; omega_using [this])
    rw [BitVec.add_zero, List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by rw [length_bytesAt, hx]), List.append_nil] at e
    rw [m₇, e, m₆]
  refine ⟨?_, ?_⟩
  · rw [hm, d₇, h₅, k₄, hd₄, crypt_eq (hBC _)]
  · rw [hm, t₇, w₅, Proof.AesCcm.bytesAt_prefix s₄.mem c.W L.t16, h₄, k₃,
      take_xorFrom_zero (hBC _) _ hY.symm L.t16, M', k₂, ha₂, hd₂,
      ← mac_eq _ _ (by rw [hnl]; have := L.h13; omega_using [this])]

/-- `vg_aes_ccm_seal`. -/
theorem scratch_le (v : Proof.CmacAes.AArch64.UpdateImpl) : v.scratch ≤ 2176 := by
  rcases v.scratch_ok with h | h <;> omega

/-- `vg_aes_ccm_seal`, with the working space `v` needs. -/
theorem seal_wp (v : Proof.CmacAes.AArch64.UpdateImpl) {s : State} (h : (sealAArch64 v.scratch).pre s) :
    WP isa («seal» v.callee v.ctr.callee) s fun s' => GprAbi s s' ∧ (sealAArch64 v.scratch).post s s' := by
  have A := args_of_seal (scratch_le v) h
  refine WP.mono (seal_wp' v A.1 (Nat.le_refl _) A.2) fun s' ⟨ga, hp⟩ => ⟨ga, ?_⟩
  simp only [sealAArch64]
  simpa only [cxOf] using hp

end VG.Proof.AesCcm.AArch64

end

/-!
# AES-CCM on AArch64: `vg_aes_ccm_open` is constant time

Untrusted: everything here is checked by Lean. As `seal_ct`, with the
decryption first; then the load of the address of the received tag from its
slot, and the comparison of the tags, the result and the mask of the data,
whose branches and loops depend only on the tag length and the data's length,
by the taint analysis from that address, which correctness says both runs
load. Whether the function returns 1 or 0
leaks nothing: the comparison has no branch, and the mask writes every byte.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.AArch64.Taint VG.Impl.AesCcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Impl.AesGcm.AArch64 (imm)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq ct_of)
open VG.Proof.AesCcm (length_bytesAt)

theorem open_ct (v : Proof.CmacAes.AArch64.UpdateImpl) :
    ConstantTime isa (openAArch64 v.scratch).pre (openAArch64 v.scratch).pub
      (Impl.AesCcm.AArch64.open v.callee v.ctr.callee) := by
  refine ct_of fun σ₁ σ₂ h₁ h₂ hq => ?_
  obtain ⟨A₁, A₂⟩ := args_two (args_of_open (scratch_le v) h₁) (args_of_open (scratch_le v) h₂) hq.1
  have hv : v.scratch ≤ (cxOf v.scratch (scratch_le v) σ₁).N := Nat.le_refl _
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, -, -⟩ := hq.1
  have L := A₁.lay
  refine rel_seq (entry_rel A₁ A₂ (by agree_tac [q0, q1, q2, q3, q4, q5, q6, q7])) (entry_ok A₁) (entry_ok A₂)
    fun τ₁ τ₂ En₁ En₂ => ?_
  refine rel_seq (rel_env [.x2, .x3] En₁.env En₂.env (by agree_tac [En₁.x2, En₂.x2, En₁.x3, En₂.x3])
      ⟨_, by taint_decide⟩)
    (ctrs_ok L En₁.env (A₁.nonce.of_eq En₁.rd En₁.wr) En₁.x2 En₁.x3)
    (ctrs_ok L En₂.env (A₂.nonce.of_eq En₂.rd En₂.wr) En₂.x2 En₂.x3)
    fun ρ₁ ρ₂ ⟨E₁, f₁, c₁, _, _⟩ ⟨E₂, f₂, c₂, _, _⟩ => ?_
  have hn₁ := length_bytesAt τ₁.mem (σ₁.gpr .x2) (cxOf v.scratch (scratch_le v) σ₁).nl
  have hn₂ := length_bytesAt τ₂.mem (σ₁.gpr .x2) (cxOf v.scratch (scratch_le v) σ₁).nl
  refine rel_seq (ctr_rel v.ctr L (Nat.le_trans v.ctrScratch hv) E₁ E₂ hn₁ hn₂ c₁ c₂) (ctr_ok v.ctr L (Nat.le_trans v.ctrScratch hv) E₁ hn₁ c₁) (ctr_ok v.ctr L (Nat.le_trans v.ctrScratch hv) E₂ hn₂ c₂)
    fun π₁ π₂ ⟨F₁, _, _, g₁, _⟩ ⟨F₂, _, _, g₂, _⟩ => ?_
  have S₁ := En₁.slots.mut L ((f₁.sub (frame_ctrs_mut _)).trans (g₁.sub (ctrR_mut _)))
  have S₂ := En₂.slots.mut L ((f₂.sub (frame_ctrs_mut _)).trans (g₂.sub (ctrR_mut _)))
  have d₁ := (Proof.AesGcm.AArch64.bytesAt_frame g₁ (ctrR_disj L (.inl (by first | decide | omega))) (by first | decide | omega)).trans c₁
  have d₂ := (Proof.AesGcm.AArch64.bytesAt_frame g₂ (ctrR_disj L (.inl (by first | decide | omega))) (by first | decide | omega)).trans c₂
  refine rel_seq (mac_rel v L hv F₁ F₂ (.inr rfl) S₁ S₂ hn₁ hn₂ d₁ d₂) (mac_ok v L hv F₁ S₁ hn₁ d₁ (.inr rfl))
    (mac_ok v L hv F₂ S₂ hn₂ d₂ (.inr rfl)) fun κ₁ κ₂ M₁ M₂ => ?_
  have e₁ := (Proof.AesGcm.AArch64.bytesAt_frame M₁.frame (macR_c0 L (.inr rfl)) (by first | decide | omega)).trans d₁
  have e₂ := (Proof.AesGcm.AArch64.bytesAt_frame M₂.frame (macR_c0 L (.inr rfl)) (by first | decide | omega)).trans d₂
  refine rel_seq (tag_rel v.ctr L (Nat.le_trans v.ctrScratch hv) M₁.env M₂.env hn₁ hn₂ e₁ e₂ (.inr rfl))
    (tag_ok v.ctr L (Nat.le_trans v.ctrScratch hv) M₁.env hn₁ e₁ (.inr rfl)) (tag_ok v.ctr L (Nat.le_trans v.ctrScratch hv) M₂.env hn₂ e₂ (.inr rfl))
    fun ω₁ ω₂ ⟨G₁, _, _, k₁, _⟩ ⟨G₂, _, _, k₂, _⟩ => ?_
  have T₁ := S₁.mut L ((M₁.frame.sub (macR_mut (.inr rfl))).trans (k₁.sub (tagR_mut _ (.inr rfl))))
  have T₂ := S₂.mut L ((M₂.frame.sub (macR_mut (.inr rfl))).trans (k₂.sub (tagR_mut _ (.inr rfl))))
  refine rel_seq (rel_env [] G₁ G₂ (by simp) ⟨_, by taint_decide⟩) (loadTag_ok G₁ T₁ .x12) (loadTag_ok G₂ T₂ .x12)
    fun ρ₁ ρ₂ ⟨x₁, og₁, _, sp₁, rd₁, wr₁⟩ ⟨x₂, og₂, _, sp₂, rd₂, wr₂⟩ => ?_
  exact rel_env [.x12] (G₁.others og₁ (by first | decide | omega) sp₁ rd₁ wr₁) (G₂.others og₂ (by first | decide | omega) sp₂ rd₂ wr₂)
    (by agree_tac [x₁, x₂]) ⟨_, by taint_decide⟩

end VG.Proof.AesCcm.AArch64

end

/-! ### `AesCcm.AArch64.Cmp`, which only this module used -/

section

/-!
# AES-CCM on AArch64: checking a received tag (`cmp`, `mask`)

Untrusted: everything here is checked by Lean. `cmp` pads the `tl` bytes of
the received tag at `T` (in `x12`) and of the computed one at `W + 96` with
zeros, and
leaves 0 in `x10` if they are equal, 1 if not (`cmp_ok`), as AES-GCM's
`cmpSeg` does; `mask` ANDs every byte of the data with `x10 − 1`, sixteen at
a time (`maskVLoop_ok`) and then the last `n mod 16` one at a time
(`maskLoop_ok`): it keeps the data if the tags are equal, and overwrites it
with zeros if not (`mask_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesCcm.AArch64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Ccm (zeros)
open VG.Impl.AesGcm.AArch64 (mov ptr imm copyLoop)
open VG.Proof.AesGcm.AArch64 (LoopPre copyLoop_ok loopRegs Others add_ofNat_assoc eval_zero eval_nonzero
  words_eq pad_bytes carry_val in_of_covers succ_ofNat bytesAt_succ read_one writeBytes_frame' in_left)
open VG.Proof.AesCcm (length_bytesAt)

/-- `cmp`: 0 in `x10` iff the first `tl` bytes of the tag at `W + 96` are
those at `T`, in `x12`. -/
theorem cmp_ok {c : Cx} (L : Lay c) {s : State} (E : Env c s) (hx12 : s.gpr .x12 = c.T) :
    WP isa cmp s fun s' =>
      s'.gpr .x10 = BitVec.ofNat 64
        (if bytesAt s.mem (c.W + BitVec.ofNat 64 96) c.tl = bytesAt s.mem c.T c.tl then 0 else 1) ∧
      Env c s' ∧ Others [.x9, .x10, .x11, .x12, .x13, .x14, .x15] s s' ∧
      Frame [⟨c.W + BitVec.ofNat 64 256, 32⟩] s.mem s'.mem := by
  have ht4 := L.t4
  have ht16 := L.t16
  have w (d : Nat) (h : d + 8 ≤ 384 + c.N) := E.perm.wW h
  obtain ⟨s₁, run₁, hm₁, x11₁, x12₁, x13₁, og₁, sp₁, rd₁, wr₁⟩ : ∃ s₁, runBlock isa [imm .x9 0,
      .str .x .x9 .x19 vO, .str .x .x9 .x19 (vO + 8), .str .x .x9 .x19 rO, .str .x .x9 .x19 (rO + 8),
      ptr .x11 .x19 rO, mov .x13 .x20] s = some s₁ ∧
      s₁.mem = (((s.mem.writeW (c.W + BitVec.ofNat 64 256) (0 : BitVec 64)).writeW (c.W + BitVec.ofNat 64 264)
        (0 : BitVec 64)).writeW (c.W + BitVec.ofNat 64 272) (0 : BitVec 64)).writeW (c.W + BitVec.ofNat 64 280)
          (0 : BitVec 64) ∧
      s₁.gpr .x11 = c.W + BitVec.ofNat 64 272 ∧ s₁.gpr .x12 = c.T ∧ s₁.gpr .x13 = BitVec.ofNat 64 c.tl ∧
      Others [.x9, .x11, .x13] s s₁ ∧ s₁.sp = s.sp ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    refine ⟨_, by carun [E.x19, w 256 (by first | decide | omega), w 264 (by first | decide | omega), w 272 (by first | decide | omega), w 280 (by first | decide | omega)], ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp only [mem_write]; rfl
    · simp [gpr_write, E.x19]
    · simp [gpr_write, hx12]
    · simp [gpr_write, E.x20]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [gpr_write, hr]
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.seq ?_
  obtain E₁ : Env c s₁ := E.others og₁ (by first | decide | omega) sp₁ rd₁ wr₁
  obtain dW : (⟨c.T, c.tl⟩ : Region).Disjoint ⟨c.W + BitVec.ofNat 64 272, c.tl⟩ :=
    L.t_w.sub_right (Lay.wSub (by omega_arith))
  obtain lp : LoopPre s₁ c.T (c.W + BitVec.ofNat 64 272) c.tl :=
    ⟨by omega_arith, E₁.perm.t, E₁.perm.wC (by omega_arith), dW⟩
  refine WP.mono (copyLoop_ok s₁ x12₁ x11₁ x13₁ (by omega_arith) lp) fun s₂ ⟨hm₂, _, _, og₂, sp₂, rd₂, wr₂⟩ => ?_
  obtain E₂ : Env c s₂ := E₁.others og₂ (by first | decide | omega) sp₂ rd₂ wr₂
  refine WP.seq ?_
  obtain ⟨s₃, run₃, hm₃, x11₃, x12₃, x13₃, og₃, sp₃, rd₃, wr₃⟩ : ∃ s₃, runBlock isa [ptr .x11 .x19 vO,
      ptr .x12 .x19 uO, mov .x13 .x20] s₂ = some s₃ ∧ s₃.mem = s₂.mem ∧
      s₃.gpr .x11 = c.W + BitVec.ofNat 64 256 ∧ s₃.gpr .x12 = c.W + BitVec.ofNat 64 96 ∧
      s₃.gpr .x13 = BitVec.ofNat 64 c.tl ∧
      Others [.x11, .x12, .x13] s₂ s₃ ∧ s₃.sp = s₂.sp ∧ s₃.rd = s₂.rd ∧ s₃.wr = s₂.wr := by
    refine ⟨_, by carun [E₂.x19], ?_⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [gpr_write, E₂.x19]
    · simp [gpr_write, E₂.x19]
    · simp [gpr_write, E₂.x20]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [gpr_write, hr]
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  obtain E₃ : Env c s₃ := E₂.others og₃ (by first | decide | omega) sp₃ rd₃ wr₃
  obtain dU : (⟨c.W + BitVec.ofNat 64 96, c.tl⟩ : Region).Disjoint ⟨c.W + BitVec.ofNat 64 256, c.tl⟩ :=
    L.w_w (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  obtain lp₃ : LoopPre s₃ (c.W + BitVec.ofNat 64 96) (c.W + BitVec.ofNat 64 256) c.tl :=
    ⟨by omega_arith, E₃.perm.wCR (by omega_arith), E₃.perm.wC (by omega_arith), dU⟩
  refine WP.seq (WP.mono (copyLoop_ok s₃ x12₃ x11₃ x13₃ (by omega_arith) lp₃)
    fun s₄ ⟨hm₄, _, _, og₄, sp₄, rd₄, wr₄⟩ => ?_)
  obtain E₄ : Env c s₄ := E₃.others og₄ (by first | decide | omega) sp₄ rd₄ wr₄
  have r (d : Nat) (h : d + 8 ≤ 384 + c.N) := E₄.perm.wR h
  obtain ⟨s₅, run₅, x10₅, og₅, sp₅, m₅, rd₅, wr₅⟩ : ∃ s₅, runBlock isa [.ldr .x .x9 .x19 vO, .ldr .x .x10 .x19 rO,
      .logic .eor .x .x9 .x9 .x10, .ldr .x .x10 .x19 (vO + 8), .ldr .x .x11 .x19 (rO + 8),
      .logic .eor .x .x10 .x10 .x11, .logic .orr .x .x9 .x9 .x10, imm .x11 0, .subImm .x .x12 .x11 1,
      .adds .x .x9 .x9 .x12, .adcs .x .x10 .x11 .x11] s₄ = some s₅ ∧
      s₅.gpr .x10 = BitVec.ofNat 64 (if (s₄.mem.readW (c.W + BitVec.ofNat 64 256) 64 ^^^
        s₄.mem.readW (c.W + BitVec.ofNat 64 272) 64) ||| (s₄.mem.readW (c.W + BitVec.ofNat 64 264) 64 ^^^
        s₄.mem.readW (c.W + BitVec.ofNat 64 280) 64) = 0 then 0 else 1) ∧
      Others [.x9, .x10, .x11, .x12] s₄ s₅ ∧ s₅.sp = s₄.sp ∧ s₅.mem = s₄.mem ∧ s₅.rd = s₄.rd ∧ s₅.wr = s₄.wr := by
    refine ⟨_, by carun [E₄.x19, r 256 (by first | decide | omega), r 264 (by first | decide | omega), r 272 (by first | decide | omega), r 280 (by first | decide | omega),
      gpr_addWithCarry, c_addWithCarry, mem_addWithCarry, rd_addWithCarry, wr_addWithCarry, sp_addWithCarry,
      c_write], ?_⟩
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · simp only [gpr_addWithCarry, gpr_write, Mem.readW, BitVec.setWidth_eq, ite_true, Size.bits, Nat.reduceAdd,
        show (BitVec.setWidth 64 0#16 <<< (16 * 0) : BitVec 64) = 0 from rfl, Nat.reduceDiv, Nat.reduceMul]
      exact carry_val _
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [gpr_write, gpr_addWithCarry, hr]
  refine WP.of_runBlock ⟨s₅, run₅, ?_⟩
  have e8 (a : Nat) : c.W + BitVec.ofNat 64 (a + 8) = c.W + BitVec.ofNat 64 a + BitVec.ofNat 64 8 :=
    (add_ofNat_assoc c.W a 8).symm
  obtain hm₁' : s₁.mem = (((s.mem.writeW (c.W + BitVec.ofNat 64 256) (0 : BitVec 64)).writeW
      (c.W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) (0 : BitVec 64)).writeW (c.W + BitVec.ofNat 64 272)
        (0 : BitVec 64)).writeW (c.W + BitVec.ofNat 64 272 + BitVec.ofNat 64 8) (0 : BitVec 64) := by
    rw [hm₁, ← e8, ← e8]
  obtain fa := Proof.Cmac.frame_store2 (m := s.mem) (c.W + BitVec.ofNat 64 256) 0 0
  obtain fb := Proof.Cmac.frame_store2 (m := (s.mem.writeW (c.W + BitVec.ofNat 64 256) (0 : BitVec 64)).writeW
      (c.W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) (0 : BitVec 64)) (c.W + BitVec.ofNat 64 272) 0 0
  have sR (d n : Nat) (h₁ : 256 ≤ d) (h₂ : d + n ≤ 288) :
      ∃ r' ∈ [(⟨c.W + BitVec.ofNat 64 256, 32⟩ : Region)], Region.Sub ⟨c.W + BitVec.ofNat 64 d, n⟩ r' :=
    ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega_arith) (by omega_arith)⟩
  obtain f₁ : Frame [⟨c.W + BitVec.ofNat 64 256, 32⟩] s.mem s₁.mem := by
    rw [hm₁']
    refine (fa.sub fun r hr => ?_).trans (fb.sub fun r hr => ?_) <;>
      (simp only [List.mem_singleton] at hr; subst hr)
    · exact sR 256 16 (by first | decide | omega) (by first | decide | omega)
    · exact sR 272 16 (by first | decide | omega) (by first | decide | omega)
  obtain z₁ : bytesAt s₁.mem (c.W + BitVec.ofNat 64 272) 16 = zeros 16 := by
    rw [hm₁', Proof.Cmac.bytesAt_store2]; rfl
  obtain z₀ : bytesAt s₁.mem (c.W + BitVec.ofNat 64 256) 16 = zeros 16 := by
    rw [hm₁', Proof.AesGcm.AArch64.bytesAt_frame fb (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inl (by first | decide | omega)) (by first | decide | omega) (by first | decide | omega))
      (by first | decide | omega), Proof.Cmac.bytesAt_store2]; rfl
  obtain f₂ : Frame [⟨c.W + BitVec.ofNat 64 272, c.tl⟩] s₁.mem s₂.mem := by
    rw [hm₂]; exact writeBytes_frame' _ (length_bytesAt _ _ _)
  obtain f₄ : Frame [⟨c.W + BitVec.ofNat 64 256, c.tl⟩] s₂.mem s₄.mem := by
    rw [hm₄, hm₃]; exact writeBytes_frame' _ (length_bytesAt _ _ _)
  obtain f₁₂ : Frame [⟨c.W + BitVec.ofNat 64 256, 32⟩] s.mem s₂.mem :=
    f₁.trans (f₂.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact sR 272 c.tl (by first | decide | omega) (by omega_arith))
  obtain f₁₄ : Frame [⟨c.W + BitVec.ofNat 64 256, 32⟩] s.mem s₄.mem :=
    f₁₂.trans (f₄.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact sR 256 c.tl (by first | decide | omega) (by omega_arith))
  obtain hA : bytesAt s₁.mem c.T c.tl = bytesAt s.mem c.T c.tl :=
    Proof.AesGcm.AArch64.bytesAt_frame f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact L.t_w.sub_right (Lay.wSub (by first | decide | omega))) (by omega_arith)
  obtain hB : bytesAt s₂.mem (c.W + BitVec.ofNat 64 96) c.tl = bytesAt s.mem (c.W + BitVec.ofNat 64 96) c.tl :=
    Proof.AesGcm.AArch64.bytesAt_frame f₁₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact L.w_w (.inl (by omega_arith)) (by omega_arith) (by first | decide | omega)) (by omega_arith)
  obtain p₁ : bytesAt s₂.mem (c.W + BitVec.ofNat 64 272) 16 = bytesAt s.mem c.T c.tl ++ zeros (16 - c.tl) := by
    rw [hm₂, pad_bytes z₁ _ (by rw [length_bytesAt]; omega_arith), length_bytesAt, hA]
    rfl
  obtain z₀' : bytesAt s₂.mem (c.W + BitVec.ofNat 64 256) 16 = zeros 16 := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame f₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inl (by first | decide | omega)) (by first | decide | omega) (by omega_arith))
      (by first | decide | omega), z₀]
  obtain p₀ : bytesAt s₄.mem (c.W + BitVec.ofNat 64 256) 16 =
      bytesAt s.mem (c.W + BitVec.ofNat 64 96) c.tl ++ zeros (16 - c.tl) := by
    rw [hm₄, hm₃, pad_bytes z₀' _ (by rw [length_bytesAt]; omega_arith), length_bytesAt, hB]
    rfl
  obtain q₁ : bytesAt s₄.mem (c.W + BitVec.ofNat 64 272) 16 = bytesAt s₂.mem (c.W + BitVec.ofNat 64 272) 16 :=
    Proof.AesGcm.AArch64.bytesAt_frame f₄ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inr (by omega_arith)) (by first | decide | omega) (by omega_arith))
      (by first | decide | omega)
  obtain key : ((s₄.mem.readW (c.W + BitVec.ofNat 64 256) 64 ^^^ s₄.mem.readW (c.W + BitVec.ofNat 64 272) 64) |||
      (s₄.mem.readW (c.W + BitVec.ofNat 64 264) 64 ^^^ s₄.mem.readW (c.W + BitVec.ofNat 64 280) 64) = 0) ↔
      bytesAt s.mem (c.W + BitVec.ofNat 64 96) c.tl = bytesAt s.mem c.T c.tl := by
    rw [show (264 : Nat) = 256 + 8 from rfl, show (280 : Nat) = 272 + 8 from rfl, e8 256, e8 272, words_eq, p₀,
      q₁, p₁]
    exact ⟨List.append_cancel_right, fun h => by rw [h]⟩
  obtain og : Others [.x9, .x10, .x11, .x12, .x13, .x14, .x15] s s₅ := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h9, h10, h11, h12, h13, h14, h15⟩ := hr
    obtain hl : r ∉ loopRegs := by simp [loopRegs, h11, h12, h13, h14, h15]
    rw [og₅ r (by simp [h9, h10, h11, h12]), og₄ r hl, og₃ r (by simp [h11, h12, h13]), og₂ r hl,
      og₁ r (by simp [h9, h11, h13])]
  refine ⟨by rw [x10₅]; simp only [key], E₄.others og₅ (by first | decide | omega) sp₅ rd₅ wr₅, og, ?_⟩
  rw [m₅]; exact f₁₄

/-- The bytes at `D`, each ANDed with `b`. -/
def maskBytes (m : Mem) (D : Addr) (b : Byte) (n : Nat) : List Byte := (bytesAt m D n).map (· &&& b)

theorem length_maskBytes (m : Mem) (D : Addr) (b : Byte) (n : Nat) : (maskBytes m D b n).length = n := by
  simp [maskBytes, length_bytesAt]

theorem maskBytes_succ (m : Mem) (D : Addr) (b : Byte) (i : Nat) :
    maskBytes m D b (i + 1) = maskBytes m D b i ++ [m (D + BitVec.ofNat 64 i) &&& b] := by
  simp [maskBytes, bytesAt_succ]

theorem byte_and (a : BitVec (8 * 1)) (x : BitVec 64) :
    BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 a)) &&& BitVec.setWidth 32 x))) =
      a &&& x.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, show i < 64 by omega_arith, show i < 32 by omega_arith,
    hi, decide_true, Bool.true_and]

/-- A byte at `D + i`, not yet written by a write of `i` bytes at `D`. -/
theorem writeBytes_at_len (m : Mem) (D : Addr) (xs : List Byte) {i : Nat} (hxs : xs.length = i)
    (hi : i < 2 ^ 64) : writeBytes m D xs (D + BitVec.ofNat 64 i) = m (D + BitVec.ofNat 64 i) := by
  simp only [writeBytes, hxs, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.lt_irrefl, ite_false]

abbrev maskRegs : List Reg := [.x12, .x13, .x14]

theorem maskStep_ok (s : State) {A : Addr} (ha : s.gpr .x12 + BitVec.ofNat 64 0 = A)
    (w : InRegions s.wr A 1) :
    ∃ s', runBlock isa maskBody s = some s' ∧ s'.mem = s.mem.writeW A (s.mem A &&& (s.gpr .x11).setWidth 8) ∧
      s'.gpr .x12 = s.gpr .x12 + 1 ∧ s'.gpr .x13 = s.gpr .x13 - 1 ∧
      (∀ r, r ∉ maskRegs → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain wa := in_left (rd := s.rd) w
  refine ⟨_, by
    simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLT, Nat.reduceMul, Nat.reduceMod, and_self, maskBody,
      runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, State.store, Size.bits, State.read,
      gpr_write, mem_write, rd_write, wr_write, Option.bind_some, Option.map_some, BitVec.setWidth_eq, ha, w, wa]
    rfl, ?_⟩
  refine ⟨?_, by simp [gpr_write], by simp [gpr_write], fun r h => ?_, rfl, rfl, rfl⟩
  · simp only [mem_write, Mem.writeW, byte_and, read_one, Nat.reduceDiv, Nat.reduceMul, BitVec.setWidth_eq]
    done
  · simp only [maskRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    simp [gpr_write, h₁, h₂, h₃]

/-- The loop: the `n` (at least 1) bytes at `D` (`x12`) ANDed with the low
byte of `x11`. -/
theorem maskLoop_ok (s : State) {D : Addr} {n : Nat} (hD : s.gpr .x12 = D) (hn : s.gpr .x13 = BitVec.ofNat 64 n)
    (hpos : 0 < n) (hlt : n < 2 ^ 64) (hw : Covers [⟨D, n⟩] s.wr) :
    WP isa (.loop (.block maskBody) (.nonzero .x .x13)) s fun s' =>
      s'.mem = writeBytes s.mem D (maskBytes s.mem D ((s.gpr .x11).setWidth 8) n) ∧
      (∀ r, r ∉ maskRegs → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine WP.loop (M := isa) (body := .block maskBody) (c := .nonzero .x .x13)
    (fun (k : Nat) (t : State) => ∃ i, k = n - i ∧ i < n ∧ t.gpr .x12 = D + BitVec.ofNat 64 i ∧
      t.gpr .x13 = BitVec.ofNat 64 (n - i) ∧
      t.mem = writeBytes s.mem D (maskBytes s.mem D ((s.gpr .x11).setWidth 8) i) ∧
      (∀ r, r ∉ maskRegs → t.gpr r = s.gpr r) ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr) ?_ (n - 0) _
    ⟨0, rfl, hpos, by rw [hD]; simp, by rw [hn, Nat.sub_zero],
      by simp [maskBytes, bytesAt, writeBytes_nil], fun _ _ => rfl, rfl, rfl, rfl⟩
  rintro k t ⟨i, rfl, hi, x12, x13, mem, g, sp, rd, wr⟩
  obtain ⟨t', run', mem', x12', x13', g', sp', rd', wr'⟩ := maskStep_ok t
    (A := D + BitVec.ofNat 64 i) (by rw [x12, BitVec.add_zero])
    (by rw [wr]; exact in_of_covers hw hi hlt)
  refine WP.of_runBlock ⟨t', run', ?_⟩
  obtain hlen := length_maskBytes s.mem D ((s.gpr .x11).setWidth 8) i
  obtain x11t : t.gpr .x11 = s.gpr .x11 := g .x11 (by first | decide | omega)
  obtain hmem : t'.mem = writeBytes s.mem D (maskBytes s.mem D ((s.gpr .x11).setWidth 8) (i + 1)) := by
    rw [mem', mem, writeBytes_at_len _ _ _ hlen (by omega_arith), x11t, maskBytes_succ,
      writeBytes_snoc s.mem D _ _ (by rw [hlen]; omega_arith), hlen]
  obtain x13'' : t'.gpr .x13 = BitVec.ofNat 64 (n - (i + 1)) := by
    rw [x13', x13, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Offset.ofNat_sub_ofNat (by omega_arith)]; rfl
  obtain ev := eval_nonzero (r := .x13) (a := n - (i + 1)) x13'' (by omega_arith)
  obtain gg : ∀ r, r ∉ maskRegs → t'.gpr r = s.gpr r := fun r hr => by rw [g' r hr, g r hr]
  by_cases he : i + 1 = n
  · left
    refine ⟨by rw [ev]; simp [he], by rw [hmem, he], gg, by rw [sp', sp], by rw [rd', rd], by rw [wr', wr]⟩
  · right
    refine ⟨by rw [ev]; simp; omega_arith, n - (i + 1), by omega_arith, i + 1, rfl, by omega_arith,
      by rw [x12', x12, BitVec.add_assoc, succ_ofNat], x13'', hmem, gg, by rw [sp', sp], by rw [rd', rd],
      by rw [wr', wr]⟩

theorem mask_byte {ok : Bool} :
    ((BitVec.ofNat 64 (if ok then 0 else 1) - 1 : BitVec 64).setWidth 8 : Byte) = if ok then 0xff else 0 := by
  cases ok <;> decide

/-! ## Sixteen bytes at a time -/

theorem vbyte_and (a b : BitVec 128) (i : Nat) : vbyte (a &&& b) i = vbyte a i &&& vbyte b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [vbyte, BitVec.getLsbD_extractLsb', hj]

/-- Sixteen bytes masked in place: `writeBytes` of them masked. -/
theorem writeW_mask (m : Mem) (A : Addr) (kb : Byte) :
    m.writeW A (m.readW A 128 &&& ofVBytes fun _ => kb) = writeBytes m A ((bytesAt m A 16).map (· &&& kb)) := by
  funext x
  simp only [Mem.writeW, Mem.write, writeBytes, List.length_map, length_bytesAt, Nat.reduceDiv, Nat.reduceMul,
    BitVec.setWidth_eq]
  split
  · rename_i h
    obtain hb := Proof.Cmac.getD_bytesAt m A (n := 16) h
    obtain hl : (x - A).toNat < (bytesAt m A 16).length := by rw [length_bytesAt]; exact h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some,
      Option.getD_some, hb]
    show vbyte _ _ = _
    rw [vbyte_and, Proof.Aes.AArch64.Aese.vbyte_readW _ _ h, VG.AArch64.vbyte_ofVBytes _ h]
  · rfl

theorem maskVStep_ok (s : State) {A : Addr} (ha : s.gpr .x12 = A) (w : InRegions s.wr A 16) :
    WP isa (.block maskV) s fun s' => s'.mem = s.mem.writeW A (s.mem.readW A 128 &&& s.v .v16) ∧
      s'.gpr .x12 = A + BitVec.ofNat 64 16 ∧ s'.gpr .x14 = s.gpr .x14 - 1 ∧ s'.v .v16 = s.v .v16 ∧
      Others [.x12, .x14] s s' ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain wa := in_left (rd := s.rd) w
  simp only [maskV]
  rw [WP.block_cons_iff]
  refine ⟨_, Proof.Gcm.AArch64.Pmull.exec_ldrq (t := .v17) (off := 0) (by first | decide | omega) (by first | decide | omega)
    (by rw [ha, BitVec.add_zero]; exact wa), ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, rfl, ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, Proof.Gcm.AArch64.Pmull.exec_strq (t := .v17) (off := 0) (by first | decide | omega) (by first | decide | omega)
    (by simpa only [gpr_setV, wr_setV, ha, BitVec.add_zero] using w), ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_addImm_x (imm := 16) (by first | decide | omega), ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_subImm_x (imm := 1) (by first | decide | omega), WP.block_nil ?_⟩
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · simp only [mem_write, mem_setV, gpr_setV, v_setV_self, ha, BitVec.add_zero, Mem.writeW, Mem.readW,
      BitVec.setWidth_eq, Nat.reduceDiv, Nat.reduceMul, v_setV_of_ne _ _ (show VReg.v16 ≠ VReg.v17 by decide)]
  · simp only [gpr_write, ite_true, ite_false, reduceCtorEq, State.read, BitVec.setWidth_eq, Size.bits]
    show s.gpr .x12 + _ = _
    rw [ha]
  · simp only [gpr_write, ite_true, ite_false, reduceCtorEq, State.read, BitVec.setWidth_eq, Size.bits]
    rfl
  · simp only [v_write, v_setV_of_ne _ _ (show VReg.v16 ≠ VReg.v17 by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_write, hr.1, hr.2, ite_false]
    rfl

/-- The bytes past what `writeBytes` wrote. -/
theorem bytesAt_writeBytes_after (m : Mem) (D : Addr) (xs : List Byte) (k : Nat) (h : xs.length + k < 2 ^ 64) :
    bytesAt (writeBytes m D xs) (D + BitVec.ofNat 64 xs.length) k = bytesAt m (D + BitVec.ofNat 64 xs.length) k := by
  apply List.ext_getElem (by simp [length_bytesAt])
  intro j h₁ h₂
  obtain hj : j < k := by rw [length_bytesAt] at h₂; exact h₂
  obtain e₁ := Proof.Cmac.getD_bytesAt (writeBytes m D xs) (D + BitVec.ofNat 64 xs.length) hj
  obtain e₂ := Proof.Cmac.getD_bytesAt m (D + BitVec.ofNat 64 xs.length) hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some] at e₁
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at e₂
  rw [e₁, e₂, Offset.add_add]
  simp only [writeBytes, Offset.add_sub_cancel_left, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show xs.length + j < 2 ^ 64 by omega_arith)]
  rw [ite_eq_right (by omega_arith)]

theorem maskVLoop_ok (s : State) {D : Addr} {q : Nat} {kb : Byte} (hd : s.gpr .x12 = D)
    (hq : s.gpr .x14 = BitVec.ofNat 64 q) (hq1 : 1 ≤ q) (hql : 16 * q < 2 ^ 64) (hv : s.v .v16 = ofVBytes fun _ => kb)
    (hw : Covers [⟨D, 16 * q⟩] s.wr) :
    WP isa (.loop (.block maskV) (.nonzero .x .x14)) s fun s' =>
      s'.mem = writeBytes s.mem D (maskBytes s.mem D kb (16 * q)) ∧ s'.gpr .x12 = D + BitVec.ofNat 64 (16 * q) ∧
      Others [.x12, .x14] s s' ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine WP.loop (M := isa) (body := .block maskV) (c := .nonzero .x .x14)
    (fun (k : Nat) (t : State) => ∃ i, k = q - i ∧ i < q ∧ t.gpr .x12 = D + BitVec.ofNat 64 (16 * i) ∧
      t.gpr .x14 = BitVec.ofNat 64 (q - i) ∧ t.mem = writeBytes s.mem D (maskBytes s.mem D kb (16 * i)) ∧
      t.v .v16 = s.v .v16 ∧ Others [.x12, .x14] s t ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr) ?_ (q - 0) _
    ⟨0, rfl, by omega_arith, by rw [hd]; simp, by rw [hq, Nat.sub_zero], by simp [maskBytes, bytesAt, writeBytes_nil],
      rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  rintro k t ⟨i, rfl, hi, x12, x14, mem, v16, g, sp, rd, wr⟩
  refine WP.mono (maskVStep_ok t (A := D + BitVec.ofNat 64 (16 * i)) x12
    (by rw [wr]; exact Proof.AesGcm.AArch64.in_off hw (show 16 * i + 16 ≤ 16 * q by omega_arith) hql))
    fun t' ⟨mem', x12', x14', v16', g', sp', rd', wr'⟩ => ?_
  obtain hlen : (maskBytes s.mem D kb (16 * i)).length = 16 * i := length_maskBytes _ _ _ _
  obtain hmem : t'.mem = writeBytes s.mem D (maskBytes s.mem D kb (16 * (i + 1))) := by
    obtain hb := bytesAt_writeBytes_after s.mem D (maskBytes s.mem D kb (16 * i)) 16 (by rw [hlen]; omega_arith)
    obtain hap := writeBytes_append s.mem D (maskBytes s.mem D kb (16 * i))
      ((bytesAt s.mem (D + BitVec.ofNat 64 (16 * i)) 16).map (· &&& kb)) (by simp [length_maskBytes, length_bytesAt]; omega_arith)
    rw [hlen] at hb hap
    rw [mem', v16, hv, writeW_mask, mem, hb, hap]
    simp only [maskBytes]
    rw [show 16 * (i + 1) = 16 * i + 16 by omega_arith, Proof.Cmac.bytesAt_add, List.map_append]
  obtain x14'' : t'.gpr .x14 = BitVec.ofNat 64 (q - (i + 1)) := by
    rw [x14', x14, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Offset.ofNat_sub_ofNat (by omega_arith)]; rfl
  obtain ev := eval_nonzero (r := .x14) (a := q - (i + 1)) x14'' (by omega_arith)
  obtain gg : Others [.x12, .x14] s t' := fun r hr => by rw [g' r hr, g r hr]
  obtain x12'' : t'.gpr .x12 = D + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [x12', Offset.add_add, show 16 * i + 16 = 16 * (i + 1) by omega_arith]
  by_cases he : i + 1 = q
  · left
    exact ⟨by rw [ev]; simp [he], by rw [hmem, he], by rw [x12'', he], gg, by rw [sp', sp], by rw [rd', rd],
      by rw [wr', wr]⟩
  · right
    exact ⟨by rw [ev]; simp; omega_arith, q - (i + 1), by omega_arith, i + 1, rfl, by omega_arith, x12'', x14'', hmem,
      by rw [v16', v16], gg, by rw [sp', sp], by rw [rd', rd], by rw [wr', wr]⟩

/-! ## The mask -/

/-- `mask`: the data kept if `x10` is 0, zeros if it is 1. -/
theorem mask_ok {c : Cx} (L : Lay c) {s : State} (E : Env c s) {ok : Bool}
    (h10 : s.gpr .x10 = BitVec.ofNat 64 (if ok then 0 else 1)) :
    WP isa mask s fun s' =>
      bytesAt s'.mem c.D c.n = (if ok then bytesAt s.mem c.D c.n else zeros c.n) ∧
      Env c s' ∧ Others [.x11, .x12, .x13, .x14] s s' ∧ Frame [⟨c.D, c.n⟩] s.mem s'.mem := by
  have hn := L.n_lt
  obtain hq16 : 16 * (c.n / 16) ≤ c.n := Nat.mul_div_le _ _
  let kb : Byte := (BitVec.ofNat 64 (if ok then 0 else 1) - 1 : BitVec 64).setWidth 8
  have hkb : kb = if ok then 0xff else 0 := mask_byte
  obtain hres : ∀ m : Mem, (if ok then bytesAt m c.D c.n else zeros c.n) = maskBytes m c.D kb c.n := fun m => by
    rw [hkb]
    cases ok
    · simp only [maskBytes, Bool.false_eq_true, ite_false]
      apply List.ext_getElem (by simp [length_bytesAt, zeros])
      intro i h₁ h₂; simp [zeros]
    · simp only [maskBytes, ite_true]
      apply List.ext_getElem (by simp [length_bytesAt])
      intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_zipWith]
      generalize (bytesAt m c.D c.n)[i] = x
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (255 : BitVec 8).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt x.isLt]
  -- What `mask` leaves: the data masked.
  obtain fin : ∀ s', s'.mem = writeBytes s.mem c.D (maskBytes s.mem c.D kb c.n) → Env c s' →
      Others [.x11, .x12, .x13, .x14] s s' →
      bytesAt s'.mem c.D c.n = (if ok then bytesAt s.mem c.D c.n else zeros c.n) ∧
      Env c s' ∧ Others [.x11, .x12, .x13, .x14] s s' ∧ Frame [⟨c.D, c.n⟩] s.mem s'.mem := fun s' hm E' o' => by
    refine ⟨?_, E', o', by rw [hm]; exact writeBytes_frame' _ (length_maskBytes _ _ _ _)⟩
    rw [hm, Proof.AesCcm.bytesAt_writeBytes_base _ _ _ (by rw [length_maskBytes]) hn,
      length_maskBytes, List.drop_eq_nil_of_le (by rw [length_bytesAt]), List.append_nil, hres]
  -- The mask, the pointer and the counts.
  obtain hpre : WP isa (.block [.subImm .x .x11 .x10 1, mov .x12 .x27, .vop (.dup .b16 .v16 .x11),
      .lsr .x .x14 .x28 4, .lsl .x .x13 .x14 4, .sub .x .x13 .x28 .x13]) s fun s₁ =>
      s₁.gpr .x11 = BitVec.ofNat 64 (if ok then 0 else 1) - 1 ∧ s₁.gpr .x12 = c.D ∧
      s₁.gpr .x14 = BitVec.ofNat 64 (c.n / 16) ∧ s₁.gpr .x13 = BitVec.ofNat 64 (c.n - 16 * (c.n / 16)) ∧
      s₁.v .v16 = (ofVBytes fun _ => kb) ∧ Others [.x11, .x12, .x13, .x14] s s₁ ∧ s₁.mem = s.mem ∧ s₁.sp = s.sp ∧
      s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    rw [show ([.subImm .x .x11 .x10 1, mov .x12 .x27, .vop (.dup .b16 .v16 .x11),
        .lsr .x .x14 .x28 4, .lsl .x .x13 .x14 4, .sub .x .x13 .x28 .x13] : List Instr) =
        [.subImm .x .x11 .x10 1, mov .x12 .x27] ++
        (.vop (.dup .b16 .v16 .x11) :: [.lsr .x .x14 .x28 4, .lsl .x .x13 .x14 4, .sub .x .x13 .x28 .x13]) from rfl,
      WP.block_append_iff]
    refine Proof.AesGcm.AArch64.WP.run ⟨_, by carun [], rfl⟩ fun u hu => ?_
    rw [WP.block_cons_iff]
    refine ⟨_, rfl, Proof.AesGcm.AArch64.WP.run ⟨_, by carun [], rfl⟩ fun u₂ hu₂ => ?_⟩
    subst hu hu₂
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · simp [gpr_write, gpr_setV, State.read, h10]
    · simp [gpr_write, gpr_setV, E.x27]
    · simp [gpr_write, gpr_setV, State.read, E.x28, Proof.AesGcm.AArch64.lsr_ofNat _ _ hn]
    · simp only [gpr_write, gpr_setV, ite_true, ite_false, reduceCtorEq, State.read, BitVec.setWidth_eq, Size.bits,
        E.x28]
      rw [Proof.AesGcm.AArch64.lsr_ofNat _ _ hn, Proof.AesGcm.AArch64.lsl4_ofNat,
        Proof.AesGcm.AArch64.ofNat_sub (by omega_arith) hn]
    · simp [v_write, gpr_write, State.read, kb, h10]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [gpr_write, gpr_setV, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  refine WP.seq (WP.mono hpre fun s₁ ⟨x11₁, x12₁, x14₁, x13₁, v16₁, o₁, hm₁, sp₁, rd₁, wr₁⟩ => ?_)
  obtain E₁ : Env c s₁ := E.others o₁ (by first | decide | omega) sp₁ rd₁ wr₁
  -- Sixteen bytes at a time.
  obtain hvec : WP isa (.ite (.zero .x .x14) (.block []) (.loop (.block maskV) (.nonzero .x .x14))) s₁ fun s₂ =>
      s₂.mem = writeBytes s.mem c.D (maskBytes s.mem c.D kb (16 * (c.n / 16))) ∧
      s₂.gpr .x12 = c.D + BitVec.ofNat 64 (16 * (c.n / 16)) ∧ Others [.x12, .x14] s₁ s₂ ∧ s₂.sp = s₁.sp ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr := by
    refine WP.ite (decide (c.n / 16 = 0)) (eval_zero x14₁ (by omega_arith)) (fun h => ?_) (fun h => ?_)
    · have h0 : c.n / 16 = 0 := by simpa using h
      refine WP.block_nil ⟨?_, by rw [x12₁, h0]; simp, fun _ _ => rfl, rfl, rfl, rfl⟩
      rw [h0, hm₁]; simp [maskBytes, bytesAt, writeBytes_nil]
    · have h1 : 1 ≤ c.n / 16 := by simp at h; omega_arith
      exact WP.mono (maskVLoop_ok s₁ x12₁ x14₁ h1 (by omega_arith) v16₁
        (Proof.AesGcm.AArch64.covers_prefix E₁.perm.d hq16)) fun s₂ ⟨m₂, x12₂, o₂, sp₂, rd₂, wr₂⟩ =>
          ⟨by rw [m₂, hm₁], x12₂, o₂, sp₂, rd₂, wr₂⟩
  refine WP.seq (WP.mono hvec fun s₂ ⟨m₂, x12₂, o₂, sp₂, rd₂, wr₂⟩ => ?_)
  obtain O₂ : Others [.x11, .x12, .x13, .x14] s s₂ := fun r hr => by
    rw [o₂ r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.2.1, hr.2.2.2⟩),
      o₁ r hr]
  obtain E₂ : Env c s₂ := E.others O₂ (by first | decide | omega) (by rw [sp₂, sp₁]) (by rw [rd₂, rd₁]) (by rw [wr₂, wr₁])
  obtain x13₂ : s₂.gpr .x13 = BitVec.ofNat 64 (c.n - 16 * (c.n / 16)) := by rw [o₂ _ (by first | decide | omega), x13₁]
  obtain x11₂ : s₂.gpr .x11 = s₁.gpr .x11 := o₂ _ (by first | decide | omega)
  obtain hlq : (maskBytes s.mem c.D kb (16 * (c.n / 16))).length = 16 * (c.n / 16) := length_maskBytes _ _ _ _
  -- The last bytes, one at a time.
  refine WP.ite (decide (c.n - 16 * (c.n / 16) = 0)) (eval_zero x13₂ (by omega_arith)) (fun h => ?_) (fun h => ?_)
  · have h0 : c.n - 16 * (c.n / 16) = 0 := by simpa using h
    refine WP.block_nil (fin s₂ ?_ E₂ O₂)
    rw [m₂, show 16 * (c.n / 16) = c.n by omega_arith]
  · have h1 : 1 ≤ c.n - 16 * (c.n / 16) := by simp at h; omega_arith
    refine WP.mono (maskLoop_ok s₂ x12₂ x13₂ h1 (by omega_arith)
      (by rw [wr₂, wr₁]; exact Proof.AesGcm.AArch64.covers_off E.perm.d (by omega_arith) hn))
      fun s₃ ⟨m₃, o₃, sp₃, rd₃, wr₃⟩ => ?_
    obtain O₃ : Others [.x11, .x12, .x13, .x14] s s₃ := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [o₃ r (by simp [maskRegs, hr.2.1, hr.2.2.1, hr.2.2.2]), O₂ r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])]
    refine fin s₃ ?_ (E.others O₃ (by first | decide | omega) (by rw [sp₃, sp₂, sp₁]) (by rw [rd₃, rd₂, rd₁])
      (by rw [wr₃, wr₂, wr₁])) O₃
    obtain hb := bytesAt_writeBytes_after s.mem c.D (maskBytes s.mem c.D kb (16 * (c.n / 16)))
      (c.n - 16 * (c.n / 16)) (by rw [hlq]; omega_arith)
    obtain hap := writeBytes_append s.mem c.D (maskBytes s.mem c.D kb (16 * (c.n / 16)))
      ((bytesAt s.mem (c.D + BitVec.ofNat 64 (16 * (c.n / 16))) (c.n - 16 * (c.n / 16))).map (· &&& kb))
      (by simp [length_maskBytes, length_bytesAt]; omega_arith)
    rw [hlq] at hb hap
    obtain k₁ : (s₁.gpr .x11).setWidth 8 = kb := by rw [x11₁]
    rw [m₃, m₂, x11₂, k₁]
    simp only [maskBytes] at hb hap ⊢
    rw [hb, hap, ← List.map_append, ← Proof.Cmac.bytesAt_add, show 16 * (c.n / 16) + (c.n - 16 * (c.n / 16)) = c.n by
      omega_arith]

end VG.Proof.AesCcm.AArch64

end

end

/-!
# AES-CCM on AArch64: `vg_aes_ccm_open`

Untrusted: everything here is checked by Lean. `open` is `entry`, `Ctr₀`
(`ctrs`), counter mode over the data (`ctr`), which decrypts it, the MAC of
the plaintext (`mac 96`), encrypted at `W + 96` (`tag 96`), the comparison
with the received tag at `tag`, whose address the entry keeps in `W`
(`loadTag_ok`, `cmp`), the result, the data masked with it (`mask`) and
`restore` (`open_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesCcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Ccm (zeros)
open VG.Proof.AesGcm.AArch64 (SavedAt exit_ok covers_left Others)
open VG.Impl.AesGcm.AArch64 (imm)
open VG.Proof.AesCcm (xorFrom length_bytesAt crypt_eq take_xorFrom_zero mac_eq length_xorFrom BlockCipher
  cryptTag_eq_iff)

theorem cmpR_mut (c : Cx) : ∀ r ∈ [(⟨c.W + BitVec.ofNat 64 256, 32⟩ : Region)], ∃ r' ∈ mutR c, Region.Sub r r' := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact sub_hi (by first | decide | omega) (by first | decide | omega)

theorem maskR_mut (c : Cx) : ∀ r ∈ [(⟨c.D, c.n⟩ : Region)], ∃ r' ∈ mutR c, Region.Sub r r' := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact sub_data

/-- `x0 := 1 − x10`. -/
theorem ret_ok {s : State} {b : Bool} (h10 : s.gpr .x10 = BitVec.ofNat 64 (if b then 0 else 1)) :
    WP isa (.block [imm .x0 1, .sub .x .x0 .x0 .x10]) s fun s' =>
      s'.gpr .x0 = BitVec.ofNat 64 (if b then 1 else 0) ∧ Others [.x0] s s' ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
        s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine Proof.AesGcm.AArch64.WP.run ⟨_, by carun [], rfl⟩ fun s' hs' => ?_
  subst hs'
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [gpr_write, BitVec.setWidth_eq, ite_true, h10]; cases b <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [gpr_write, hr]

theorem length_chain {ciph : Spec.Ccm.Cipher} (hc : BlockCipher ciph) :
    ∀ (ms : List (List Byte)) (c : List Byte), c.length = 16 → (Spec.Cmac.chain ciph c ms).length = 16
  | [], _, h => h
  | _ :: ms, _, _ => length_chain hc ms _ (hc _)

/-- `vg_aes_ccm_open`, for its arguments. -/
theorem open_wp' (v : Proof.CmacAes.AArch64.UpdateImpl) {c : Cx} {N : Addr} {s : State} (Ar : Args c N s)
    (hv : v.scratch ≤ c.N) :
    WP isa («open» v.callee v.ctr.callee) s fun s' => GprAbi s s' ∧
      openOut (Spec.Ccm.decryptWith (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
          (bytesAt s.mem c.D c.n) (bytesAt s.mem c.A c.al) (bytesAt s.mem c.T c.tl)) (s'.gpr .x0)
        (bytesAt s'.mem c.D c.n) c.n := by
  have L := Ar.lay
  have ht16 := L.t16
  refine WP.seq (WP.mono (entry_ok Ar) fun s₁ En => ?_)
  obtain hN₁ : Buf c s₁ N c.nl := Ar.nonce.of_eq En.rd En.wr
  refine WP.seq (WP.mono (ctrs_ok L En.env hN₁ En.x2 En.x3) fun s₂ ⟨E₂, f₂, c₂, rd₂, wr₂⟩ => ?_)
  rw [entry_buf En.frame Ar.nonce] at c₂
  obtain hnl : (bytesAt s.mem N c.nl).length = c.nl := length_bytesAt _ _ _
  obtain f₂' : Frame (mutR c) s₁.mem s₂.mem := f₂.sub (frame_ctrs_mut c)
  refine WP.seq (WP.mono (ctr_ok v.ctr L (Nat.le_trans v.ctrScratch hv) E₂ hnl c₂) fun s₃ ⟨E₃, rd₃, wr₃, f₃, h₃⟩ => ?_)
  obtain f₁₃ : Frame (mutR c) s₁.mem s₃.mem := f₂'.trans (f₃.sub (ctrR_mut c))
  obtain S₃ := En.slots.mut L f₁₃
  obtain c₃ : bytesAt s₃.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock (bytesAt s.mem N c.nl) 0 := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame f₃ (ctrR_disj L (.inl (by first | decide | omega))) (by first | decide | omega), c₂]
  refine WP.seq (WP.mono (mac_ok v L hv E₃ S₃ hnl c₃ (.inr rfl)) fun s₄ M => ?_)
  obtain c₄ : bytesAt s₄.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock (bytesAt s.mem N c.nl) 0 := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame M.frame (macR_c0 L (.inr rfl)) (by first | decide | omega), c₃]
  refine WP.seq (WP.mono (tag_ok v.ctr L (Nat.le_trans v.ctrScratch hv) M.env hnl c₄ (.inr rfl)) fun s₅ ⟨E₅, rd₅, wr₅, f₅, h₅⟩ => ?_)
  obtain f₁₄ : Frame (mutR c) s₁.mem s₄.mem := f₁₃.trans (M.frame.sub (macR_mut (.inr rfl)))
  obtain f₁₅ : Frame (mutR c) s₁.mem s₅.mem := f₁₄.trans (f₅.sub (tagR_mut c (.inr rfl)))
  -- The address of the received tag, from its slot.
  refine WP.seq (WP.mono (loadTag_ok E₅ (En.slots.mut L f₁₅) .x12) fun s₉ ⟨x12₉, og₉, m₉, sp₉, rd₉, wr₉⟩ => ?_)
  obtain E₉ : Env c s₉ := E₅.others og₉ (by first | decide | omega) sp₉ rd₉ wr₉
  refine WP.seq (WP.mono (cmp_ok L E₉ x12₉) fun s₆ ⟨x10₆, E₆, og₆, f₆⟩ => ?_)
  rw [m₉] at x10₆ f₆
  refine WP.seq (WP.mono (ret_ok (b := decide (bytesAt s₅.mem (c.W + BitVec.ofNat 64 96) c.tl =
      bytesAt s₅.mem c.T c.tl)) (by rw [x10₆]; congr 1; simp)) fun s₇ ⟨x0₇, og₇, hm₇, sp₇, rd₇, wr₇⟩ => ?_)
  obtain E₇ : Env c s₇ := E₆.others og₇ (by first | decide | omega) sp₇ rd₇ wr₇
  refine WP.seq (WP.mono (mask_ok L E₇ (ok := decide (bytesAt s₅.mem (c.W + BitVec.ofNat 64 96) c.tl =
      bytesAt s₅.mem c.T c.tl)) (by rw [og₇ _ (by first | decide | omega), x10₆]; congr 1; simp))
    fun s₈ ⟨hd₈, E₈, og₈, f₈⟩ => ?_)
  obtain f₁₆ : Frame (mutR c) s₁.mem s₆.mem := f₁₅.trans (f₆.sub (cmpR_mut c))
  obtain f₁₈ : Frame (mutR c) s₁.mem s₈.mem := by
    rw [hm₇] at f₈; exact f₁₆.trans (f₈.sub (maskR_mut c))
  obtain sv₈ : SavedAt s₈.mem c.W s := saved_mut L f₁₈ En.saved
  refine WP.mono (exit_ok E₈.x19 (by rw [E₈.sp, Ar.sp]) (covers_left E₈.perm.w) sv₈ (by omega))
    fun s' ⟨ga, hm, x0', _, _⟩ => ⟨ga, ?_⟩
  -- The result.
  obtain hBC : ∀ m : Mem, BlockCipher (Spec.Ccm.ctxCiph m c.K c.R) := fun _ x => Proof.Cmac.aesWith_length _ _ x
  obtain k₁ := entry_ciph L En.frame
  obtain k₂ : Spec.Ccm.ctxCiph s₂.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₂', k₁]
  obtain k₃ : Spec.Ccm.ctxCiph s₃.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₁₃, k₁]
  obtain k₄ : Spec.Ccm.ctxCiph s₄.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₁₄, k₁]
  obtain hd₂ : bytesAt s₂.mem c.D c.n = bytesAt s.mem c.D c.n := by
    rw [Proof.AesGcm.AArch64.bytesAt_frame f₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.d_w' (by first | decide | omega)) (by have := L.n_lt; omega_using [this]),
      entry_buf En.frame (L.bufD Ar.perm)]
  obtain ha₃ : bytesAt s₃.mem c.A c.al = bytesAt s.mem c.A c.al := by
    rw [aad_mut L f₁₃, entry_buf En.frame (L.bufA Ar.perm)]
  obtain hpt : bytesAt s₃.mem c.D c.n =
      Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n) := by
    rw [h₃, k₂, hd₂, crypt_eq (hBC _)]
  obtain hd₇ : bytesAt s₇.mem c.D c.n = bytesAt s₃.mem c.D c.n := by
    rw [hm₇, Proof.AesGcm.AArch64.bytesAt_frame f₆ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.d_w' (by first | decide | omega)) (by have := L.n_lt; omega_using [this]),
      Proof.AesGcm.AArch64.bytesAt_frame f₅ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> exact L.d_w' (by first | decide | omega | (simp only [uO]; omega))) (by have := L.n_lt; omega_using [this]),
      buf_macR (L.bufD M.env.perm) (by first | decide | omega | (simp only [uO]; omega)) M.frame]
  obtain hrecv : bytesAt s₅.mem c.T c.tl = bytesAt s.mem c.T c.tl := by
    rw [tag_mut L f₁₅ ht16, Proof.AesGcm.AArch64.bytesAt_frame En.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.t_w.sub_right (Lay.wSub (by first | decide | omega))) (by omega_using [ht16])]
  obtain hY := congrArg List.length h₅
  rw [length_bytesAt, length_xorFrom] at hY
  obtain hcomp : bytesAt s₅.mem (c.W + BitVec.ofNat 64 96) c.tl =
      Spec.Ccm.cryptTag (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
        (Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl) (bytesAt s.mem c.A c.al)
          (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n))) := by
    rw [show c.W + BitVec.ofNat 64 96 = c.W + BitVec.ofNat 64 uO from rfl, Proof.AesCcm.bytesAt_prefix s₅.mem _ L.t16, h₅, k₄, take_xorFrom_zero (hBC _) _ hY.symm L.t16, M.out, k₃,
      ha₃, hpt, ← mac_eq _ _ (by rw [hnl]; have := L.h13; omega_using [this])]
  obtain hmlen : (Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl) (bytesAt s.mem c.A c.al)
      (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n))).length =
      c.tl := by
    rw [mac_eq _ _ (by rw [hnl]; have := L.h13; omega_using [this]), List.length_take,
      length_chain (hBC _) _ _ (by simp [Spec.Cmac.zeros])]
    omega_using [ht16]
  obtain hiff := cryptTag_eq_iff (hBC s.mem) L.t16 (bytesAt s.mem N c.nl) hmlen (length_bytesAt s.mem c.T c.tl)
  simp only [openOut, Spec.Ccm.decryptWith]
  rw [hcomp, hrecv] at hd₈ x0₇
  by_cases he : Spec.Ccm.cryptTag (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
      (bytesAt s.mem c.T c.tl) = Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
        (bytesAt s.mem c.A c.al) (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl)
          (bytesAt s.mem c.D c.n))
  · have hq : Spec.Ccm.cryptTag (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
        (Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl) (bytesAt s.mem c.A c.al)
          (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n))) =
        bytesAt s.mem c.T c.tl := hiff.mpr he.symm
    simp only [he, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [x0', og₈ _ (by first | decide | omega), x0₇]; simp [hq]
    · rw [hm, hd₈]; simp only [hq, decide_true, ↓reduceIte]; rw [hd₇, hpt]
  · have hq : ¬ Spec.Ccm.cryptTag (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
        (Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl) (bytesAt s.mem c.A c.al)
          (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n))) =
        bytesAt s.mem c.T c.tl := fun h => he (hiff.mp h).symm
    simp only [he, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [x0', og₈ _ (by first | decide | omega), x0₇]; simp [hq]
    · rw [hm, hd₈]; simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- `vg_aes_ccm_open`. -/
theorem open_wp (v : Proof.CmacAes.AArch64.UpdateImpl) {s : State} (h : (openAArch64 v.scratch).pre s) :
    WP isa («open» v.callee v.ctr.callee) s fun s' => GprAbi s s' ∧ (openAArch64 v.scratch).post s s' := by
  obtain Ar := args_of_open (scratch_le v) h
  refine WP.mono (open_wp' v Ar (Nat.le_refl _)) fun s' ⟨ga, hp⟩ => ⟨ga, ?_⟩
  exact hp

end VG.Proof.AesCcm.AArch64

end

/-!
# AES-CCM on AArch64, without secret residue

The postconditions of `vg_aes_ccm_seal` and `vg_aes_ccm_open` read the memory
on return only within the data and the tag (`Scrub.ScrubAllOk`): each
implementation, generic over the CMAC implementation it calls and its counter
mode, returns with every register it may leave secret cleared and its whole
stack zeroed (`Impl.Scrub.AArch64.scrubAll`, in the function as emitted). Its frame is sized to what its
callees need (`Frame.lean`: 416 bytes with the Cryptographic Extension, 2592
otherwise), so that the zeroing costs little where the callees need no
working space.
-/

@[expose] public section

namespace VG.Proof.AesCcm.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub

/-- The bytes of a buffer on which two memories agree. -/
theorem bytesAt_of {m₁ m₂ : Mem} {p : Addr} {L : Nat} (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a)
    {n : Nat} (hn : n ≤ L) : Spec.Aes.bytesAt m₂ p n = Spec.Aes.bytesAt m₁ p n := by
  simp only [Spec.Aes.bytesAt]
  exact List.map_congr_left fun i hi => (h _ (Region.contains_ofNat p (by have := List.mem_range.mp hi; omega))).symm

theorem sealOk (stack : Nat) :
    ScrubAllOk (Spec.Ccm.sealContract abi stack) stack (Spec.Ccm.sealSig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Ccm.sealSig) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, np, nl, ap, al, dp, dl, tp, tl], _ =>
      simp only [Spec.Ccm.sealSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64]
        (Spec.Ccm.sealPost 64) _ m m₁ r at h
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64]
        (Spec.Ccm.sealPost 64) _ m m₂ r
      dsimp only [Curry.apply, Spec.Ccm.sealPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
      intro key hk
      rw [h key hk, bytesAt_of hb.2.2.2.1 (by simp), bytesAt_of hb.2.2.2.2 (by simp)]

theorem openOk (stack : Nat) :
    ScrubAllOk (Spec.Ccm.openContract abi stack) stack (Spec.Ccm.openSig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Ccm.openSig) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, np, nl, ap, al, dp, dl, tp, tl], _ =>
      simp only [Spec.Ccm.openSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64]
        (Spec.Ccm.openPost 64) _ m m₁ r at h
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64]
        (Spec.Ccm.openPost 64) _ m m₂ r
      dsimp only [Curry.apply, Spec.Ccm.openPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
      intro key hk
      rw [bytesAt_of hb.2.2.2.1 (by simp)]
      exact h key hk

end VG.Proof.AesCcm.AArch64.Scrub

end

/-! ### `AesCcm.AArch64.SealCT`, which only this module used -/

section

/-!
# AES-CCM on AArch64: `vg_aes_ccm_seal` is constant time

Untrusted: everything here is checked by Lean. Two runs with the same public
arguments (`args_two`): the entry by `entry_rel`, `Ctr₀` by the taint
analysis, the MAC by `mac_rel`, the tag by `tag_rel` and the encryption by
`ctr_rel`; the load of the address of `tag` from its slot by the taint
analysis, and the copy of the tag there and the restore by the taint
analysis from that address, which correctness says both runs load; between
them, the states the correctness proofs describe
(`Proof.AesGcm.AArch64.rel_seq`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.AArch64.Taint VG.Impl.AesCcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq ct_of)
open VG.Proof.AesCcm (length_bytesAt)

theorem seal_ct (v : Proof.CmacAes.AArch64.UpdateImpl) :
    ConstantTime isa (sealAArch64 v.scratch).pre (sealAArch64 v.scratch).pub
      (Impl.AesCcm.AArch64.seal v.callee v.ctr.callee) := by
  refine ct_of fun σ₁ σ₂ h₁ h₂ hq => ?_
  obtain ⟨A₁, A₂⟩ := args_two (args_of_seal (scratch_le v) h₁).1 (args_of_seal (scratch_le v) h₂).1 hq
  have hv : v.scratch ≤ (cxOf v.scratch (scratch_le v) σ₁).N := Nat.le_refl _
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, -, -⟩ := hq
  have L := A₁.lay
  refine rel_seq (entry_rel A₁ A₂ (by agree_tac [q0, q1, q2, q3, q4, q5, q6, q7])) (entry_ok A₁) (entry_ok A₂)
    fun τ₁ τ₂ En₁ En₂ => ?_
  refine rel_seq (rel_env [.x2, .x3] En₁.env En₂.env (by agree_tac [En₁.x2, En₂.x2, En₁.x3, En₂.x3])
      ⟨_, by taint_decide⟩)
    (ctrs_ok L En₁.env (A₁.nonce.of_eq En₁.rd En₁.wr) En₁.x2 En₁.x3)
    (ctrs_ok L En₂.env (A₂.nonce.of_eq En₂.rd En₂.wr) En₂.x2 En₂.x3)
    fun ρ₁ ρ₂ ⟨E₁, f₁, c₁, _, _⟩ ⟨E₂, f₂, c₂, _, _⟩ => ?_
  have S₁ := En₁.slots.mut L (f₁.sub (frame_ctrs_mut _))
  have S₂ := En₂.slots.mut L (f₂.sub (frame_ctrs_mut _))
  have hn₁ := length_bytesAt τ₁.mem (σ₁.gpr .x2) (cxOf v.scratch (scratch_le v) σ₁).nl
  have hn₂ := length_bytesAt τ₂.mem (σ₁.gpr .x2) (cxOf v.scratch (scratch_le v) σ₁).nl
  refine rel_seq (mac_rel v L hv E₁ E₂ (.inl rfl) S₁ S₂ hn₁ hn₂ c₁ c₂) (mac_ok v L hv E₁ S₁ hn₁ c₁ (.inl rfl))
    (mac_ok v L hv E₂ S₂ hn₂ c₂ (.inl rfl)) fun κ₁ κ₂ M₁ M₂ => ?_
  have d₁ := (Proof.AesGcm.AArch64.bytesAt_frame M₁.frame (macR_c0 L (.inl rfl)) (by first | decide | omega)).trans c₁
  have d₂ := (Proof.AesGcm.AArch64.bytesAt_frame M₂.frame (macR_c0 L (.inl rfl)) (by first | decide | omega)).trans c₂
  refine rel_seq (tag_rel v.ctr L (Nat.le_trans v.ctrScratch hv) M₁.env M₂.env hn₁ hn₂ d₁ d₂ (.inl rfl)) (tag_ok v.ctr L (Nat.le_trans v.ctrScratch hv) M₁.env hn₁ d₁ (.inl rfl))
    (tag_ok v.ctr L (Nat.le_trans v.ctrScratch hv) M₂.env hn₂ d₂ (.inl rfl)) fun ω₁ ω₂ ⟨F₁, _, _, g₁, _⟩ ⟨F₂, _, _, g₂, _⟩ => ?_
  have e₁ := (Proof.AesGcm.AArch64.bytesAt_frame g₁ (tagR_c0 L (.inl rfl)) (by first | decide | omega)).trans d₁
  have e₂ := (Proof.AesGcm.AArch64.bytesAt_frame g₂ (tagR_c0 L (.inl rfl)) (by first | decide | omega)).trans d₂
  refine rel_seq (ctr_rel v.ctr L (Nat.le_trans v.ctrScratch hv) F₁ F₂ hn₁ hn₂ e₁ e₂) (ctr_ok v.ctr L (Nat.le_trans v.ctrScratch hv) F₁ hn₁ e₁) (ctr_ok v.ctr L (Nat.le_trans v.ctrScratch hv) F₂ hn₂ e₂)
    fun π₁ π₂ ⟨G₁, _, _, h₁, _⟩ ⟨G₂, _, _, h₂, _⟩ => ?_
  have T₁ := S₁.mut L ((M₁.frame.sub (macR_mut (.inl rfl))).trans ((g₁.sub (tagR_mut _ (.inl rfl))).trans
    (h₁.sub (ctrR_mut _))))
  have T₂ := S₂.mut L ((M₂.frame.sub (macR_mut (.inl rfl))).trans ((g₂.sub (tagR_mut _ (.inl rfl))).trans
    (h₂.sub (ctrR_mut _))))
  refine rel_seq (rel_env [] G₁ G₂ (by simp) ⟨_, by taint_decide⟩) (loadTag_ok G₁ T₁ .x11) (loadTag_ok G₂ T₂ .x11)
    fun ρ₁ ρ₂ ⟨x₁, og₁, _, sp₁, rd₁, wr₁⟩ ⟨x₂, og₂, _, sp₂, rd₂, wr₂⟩ => ?_
  exact rel_env [.x11] (G₁.others og₁ (by first | decide | omega) sp₁ rd₁ wr₁) (G₂.others og₂ (by first | decide | omega) sp₂ rd₂ wr₂)
    (by agree_tac [x₁, x₂]) ⟨_, by taint_decide⟩

end VG.Proof.AesCcm.AArch64

end

end

/-! ### `AesCcm.AArch64.Verified`, which only this module used -/

section

/-!
# AES-CCM on AArch64: `Verified`

Untrusted: everything here is checked by Lean. Correctness and constant time
(for any implementation `v` of `vg_cmac_aes_update`, with the `vg_aes_ctr32`
that goes with it), states satisfying the preconditions, and the shared
contracts of `Spec/Ccm/Contract.lean` with the working space as a last
argument (`Proof/AesCcm/Scratch.lean`), with no stack: the calls keep the
return address in `x30`, which each function saves in the working space.
`Frame.lean` allocates the working space.
-/

@[expose] public section

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.Impl.AesCcm.AArch64

/-! ## v8–v15 -/

theorem seal_keepsV (v : Proof.CmacAes.AArch64.UpdateImpl) :
    («seal» v.callee v.ctr.callee).allInstrs keepsV = true := by
  simp only [«seal», mac, b0, flagsSeg, aadHead, header, absorbPad, absTail, updBlock, tag, ctr, ctrChunk,
    ctrTail, ctrs, tagOut, callUpdate, callCtr, Code.allInstrs, v.keepsV, v.ctr.keepsV]
  decide +kernel

theorem open_keepsV (v : Proof.CmacAes.AArch64.UpdateImpl) :
    («open» v.callee v.ctr.callee).allInstrs keepsV = true := by
  simp only [«open», mac, b0, flagsSeg, aadHead, header, absorbPad, absTail, updBlock, tag, ctr, ctrChunk,
    ctrTail, ctrs, cmp, mask, callUpdate, callCtr, Code.allInstrs, v.keepsV, v.ctr.keepsV]
  decide +kernel

/-! ## Correctness and constant time -/

theorem seal_correct (v : Proof.CmacAes.AArch64.UpdateImpl) (s : State) (hs : (sealAArch64 v.scratch).pre s) :
    ∃ t s', Exec isa («seal» v.callee v.ctr.callee) s t s' ∧ abiPreserved s s' ∧ (sealAArch64 v.scratch).post s s' :=
  WP.withPreservedV (seal_wp v hs) (seal_keepsV v)

theorem open_correct (v : Proof.CmacAes.AArch64.UpdateImpl) (s : State) (hs : (openAArch64 v.scratch).pre s) :
    ∃ t s', Exec isa («open» v.callee v.ctr.callee) s t s' ∧ abiPreserved s s' ∧ (openAArch64 v.scratch).post s s' :=
  WP.withPreservedV (open_wp v hs) (open_keepsV v)

/-- A state satisfying the precondition of `vg_aes_ccm_seal`: a 7-byte nonce,
no associated data, no data, a 4-byte tag at `0x5000` and `work` at 0. -/
def sealSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 10 | .x2 => 0x2000 | .x3 => 7 | .x4 => 0x3000 | .x6 => 0x4000 | _ => 0
  sp := 0x8000
  mem a := if a = 0x8008 then 4 else if a = 0x8001 then 0x50 else 0
  rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x8000, 24⟩]
  wr := [⟨0x4000, 0⟩, ⟨0x5000, 4⟩, ⟨0, 2560⟩]

/-- A state satisfying the precondition of `vg_aes_ccm_open`: as `sealSat`,
with the tag read only. -/
def openSat : State :=
  { sealSat with rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x5000, 4⟩, ⟨0x8000, 24⟩],
                 wr := [⟨0x4000, 0⟩, ⟨0, 2560⟩] }

/-! ## The shared contracts -/

/-- `vg_aes_ccm_seal` with `work: *mut [u64; w]`: `w = 48 + n / 8` for
callees that need `n` bytes of working space (`UpdateImpl.scratch`). -/
def sealScratchSigW (w : Nat) : Sig where
  params := [("schedule", .array false .u8 240), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("data", .slice true .u8 "len"), ("tag", .slice true .u8 "tag_len"),
    ("work", .array true .u64 w)]

/-- `Proof.AesCcm.sealScratchContract` with `w` words of `work`. -/
def sealScratchContractW {M : ISA} (A : Abi M) (w : Nat) (stack : Nat := 0) : Contract M :=
  (sealScratchSigW w).contract A
    (pre := fun sch rounds nonce nonceLen aad aadLen data len tag tagLen _work =>
      Spec.Ccm.sealPre A.ptrBits sch rounds nonce nonceLen aad aadLen data len tag tagLen)
    (post := fun sch rounds nonce nonceLen aad aadLen data len tag tagLen _work =>
      Proof.AesCcm.sealRoundsPost A.ptrBits sch rounds nonce nonceLen aad aadLen data len tag tagLen)
    (writeArgs := true) (stack := stack)

/-- `vg_aes_ccm_open` with `work: *mut [u64; w]`. -/
def openScratchSigW (w : Nat) : Sig where
  params := [("schedule", .array false .u8 240), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("data", .slice true .u8 "len"), ("tag", .slice false .u8 "tag_len"),
    ("work", .array true .u64 w)]
  ret := some .u32

/-- `Proof.AesCcm.openScratchContract` with `w` words of `work`. -/
def openScratchContractW {M : ISA} (A : Abi M) (w : Nat) (stack : Nat := 0) : Contract M :=
  (openScratchSigW w).contract A
    (pre := fun sch rounds nonce nonceLen aad aadLen data len tag tagLen _work =>
      Spec.Ccm.openPre A.ptrBits sch rounds nonce nonceLen aad aadLen data len tag tagLen)
    (post := fun sch rounds nonce nonceLen aad aadLen data len tag tagLen _work =>
      Proof.AesCcm.openRoundsPost A.ptrBits sch rounds nonce nonceLen aad aadLen data len tag tagLen)
    (writeArgs := true) (stack := stack)
    (leak := some fun sch rounds nonce nonceLen aad aadLen data len tag tagLen _work =>
      Spec.Ccm.openLeak A.ptrBits sch rounds nonce nonceLen aad aadLen data len tag tagLen)

/-- `sealSat` with `n` bytes of `work`. -/
def sealSatW (n : Nat) : State := { sealSat with wr := [⟨0x4000, 0⟩, ⟨0x5000, 4⟩, ⟨0, n⟩] }

/-- `openSat` with `n` bytes of `work`. -/
def openSatW (n : Nat) : State := { openSat with wr := [⟨0x4000, 0⟩, ⟨0, n⟩] }

theorem seal_verified (v : Proof.CmacAes.AArch64.UpdateImpl) :
    Verified AArch64.target («seal» v.callee v.ctr.callee) (sealScratchContractW AArch64.abi (48 + v.scratch / 8)) := by
  obtain hc := seal_correct v
  obtain ht := seal_ct v
  rcases v.scratch_ok with h | h <;> simp only [h, Nat.reduceAdd, Nat.reduceDiv] at hc ht ⊢
  · exact Verified.of_correct hc ht (by
      sig_implies [sealScratchContractW, sealScratchSigW, Spec.Ccm.sealPre, Proof.AesCcm.sealRoundsPost,
        sealAArch64, sealPre, oneLay, onePub, args, rounds, AArch64.abi, AArch64.argRegs, AArch64.stackArg,
        AArch64.stackArgAddr, List.getD, List.range, List.range.loop]
        [sealSatW, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sealSatW 384)
  · exact Verified.of_correct hc ht (by
      sig_implies [sealScratchContractW, sealScratchSigW, Spec.Ccm.sealPre, Proof.AesCcm.sealRoundsPost,
        sealAArch64, sealPre, oneLay, onePub, args, rounds, AArch64.abi, AArch64.argRegs, AArch64.stackArg,
        AArch64.stackArgAddr, List.getD, List.range, List.range.loop]
        [sealSatW, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sealSatW 2560)

theorem open_verified (v : Proof.CmacAes.AArch64.UpdateImpl) :
    Verified AArch64.target («open» v.callee v.ctr.callee) (openScratchContractW AArch64.abi (48 + v.scratch / 8)) := by
  obtain hc := open_correct v
  obtain ht := open_ct v
  rcases v.scratch_ok with h | h <;> simp only [h, Nat.reduceAdd, Nat.reduceDiv] at hc ht ⊢
  · exact Verified.of_correct hc ht (by
      sig_implies [openScratchContractW, openScratchSigW, Spec.Ccm.openPre, Proof.AesCcm.openRoundsPost,
        Spec.Ccm.openLeak, openAArch64, openPre, oneLay, onePub, openRes, openLeak, args, rounds, AArch64.abi,
        AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr, List.getD, List.range, List.range.loop]
        [openSatW, openSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openSatW 384)
  · exact Verified.of_correct hc ht (by
      sig_implies [openScratchContractW, openScratchSigW, Spec.Ccm.openPre, Proof.AesCcm.openRoundsPost,
        Spec.Ccm.openLeak, openAArch64, openPre, oneLay, onePub, openRes, openLeak, args, rounds, AArch64.abi,
        AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr, List.getD, List.range, List.range.loop]
        [openSatW, openSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openSatW 2560)

end VG.Proof.AesCcm.AArch64

end

end

/-!
# AES-CCM on AArch64, with its working space on the stack

`seal` and `open` run their code, proved with the working space as their
last argument (`Verified.lean`), in a frame that allocates it
(`Verified.stackArgScratch`): their working space is their third stack
argument, after `tag` and `tag_len`, so the frame of `416 + n` bytes (`n` the
working space of the functions called: 2176, or none) holds a copy
of those two, the address of the working space and the working space, at the
next 16-byte boundary. The code itself uses no stack: its calls keep the
return address in `x30`. `open`'s leak, whether it succeeds, reads only its
buffers (`openLeak_local`).
-/

@[expose] public section

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.Impl.AesCcm.AArch64

/-- A state satisfying `vg_aes_ccm_seal`'s precondition, without the working
space: `tag` and `tag_len`, its two stack arguments. -/
def sealFrameSat : State :=
  { sealSat with rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x8000, 16⟩],
                 wr := [⟨0x4000, 0⟩, ⟨0x5000, 4⟩] }

theorem sealFrameSat_pre416 : ∃ s, (Proof.AesCcm.sealRoundsContract AArch64.abi 416).pre s := by
  implies_sat [Proof.AesCcm.sealRoundsContract, Spec.Ccm.sealSig, Spec.Ccm.sealPre, Proof.AesCcm.sealRoundsPost,
    AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr, List.getD, List.range,
    List.range.loop] [sealFrameSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using sealFrameSat

theorem sealFrameSat_pre2592 : ∃ s, (Proof.AesCcm.sealRoundsContract AArch64.abi 2592).pre s := by
  implies_sat [Proof.AesCcm.sealRoundsContract, Spec.Ccm.sealSig, Spec.Ccm.sealPre, Proof.AesCcm.sealRoundsPost,
    AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr, List.getD, List.range,
    List.range.loop] [sealFrameSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using sealFrameSat

/-- `vg_aes_ccm_seal` in a frame of `416 + n` bytes, `n` the working space
its callees need (`UpdateImpl.scratch`). -/
theorem seal_framed (v : Proof.CmacAes.AArch64.UpdateImpl) :
    Verified AArch64.target
      (Impl.StackScratch.AArch64.withStackArgScratch (416 + v.scratch) 2 («seal» v.callee v.ctr.callee))
      (Proof.AesCcm.sealRoundsContract AArch64.abi (416 + v.scratch)) := by
  obtain hv := seal_verified v
  rcases v.scratch_ok with h | h <;> simp only [h, Nat.reduceAdd, Nat.reduceDiv] at hv ⊢
  · exact AArch64.Verified.stackArgScratch (sig := Spec.Ccm.sealSig) (nm := "work") (e := .u64)
      (n := 48) (pre := Spec.Ccm.sealPre AArch64.abi.ptrBits)
      (post := Proof.AesCcm.sealRoundsPost AArch64.abi.ptrBits) (wa := true) (stack := 0) (bytes := 416)
      hv (by decide) (by decide) (sealPre_local _) (sealPost_local _) (sealPostOut_local _) sealFrameSat_pre416
  · exact AArch64.Verified.stackArgScratch (sig := Spec.Ccm.sealSig) (nm := "work") (e := .u64)
      (n := 320) (pre := Spec.Ccm.sealPre AArch64.abi.ptrBits)
      (post := Proof.AesCcm.sealRoundsPost AArch64.abi.ptrBits) (wa := true) (stack := 0) (bytes := 2592)
      hv (by decide) (by decide) (sealPre_local _) (sealPost_local _) (sealPostOut_local _) sealFrameSat_pre2592

/-- A state satisfying `vg_aes_ccm_open`'s precondition, without the working
space: `tag` and `tag_len`, its two stack arguments. -/
def openFrameSat : State :=
  { openSat with rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x5000, 4⟩, ⟨0x8000, 16⟩],
                 wr := [⟨0x4000, 0⟩] }

theorem openFrameSat_pre416 : ∃ s, (Proof.AesCcm.openRoundsContract AArch64.abi 416).pre s := by
  implies_sat [Proof.AesCcm.openRoundsContract, Spec.Ccm.openSig, Spec.Ccm.openPre, Proof.AesCcm.openRoundsPost,
    Spec.Ccm.openLeak, AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr,
    List.getD, List.range, List.range.loop] [openFrameSat, openSat, sealSat, stackArg, stackArgAddr,
    Mem.readW, Mem.read] using openFrameSat

theorem openFrameSat_pre2592 : ∃ s, (Proof.AesCcm.openRoundsContract AArch64.abi 2592).pre s := by
  implies_sat [Proof.AesCcm.openRoundsContract, Spec.Ccm.openSig, Spec.Ccm.openPre, Proof.AesCcm.openRoundsPost,
    Spec.Ccm.openLeak, AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr,
    List.getD, List.range, List.range.loop] [openFrameSat, openSat, sealSat, stackArg, stackArgAddr,
    Mem.readW, Mem.read] using openFrameSat

/-- `vg_aes_ccm_open` in a frame of `416 + n` bytes. -/
theorem open_framed (v : Proof.CmacAes.AArch64.UpdateImpl) :
    Verified AArch64.target
      (Impl.StackScratch.AArch64.withStackArgScratch (416 + v.scratch) 2 («open» v.callee v.ctr.callee))
      (Proof.AesCcm.openRoundsContract AArch64.abi (416 + v.scratch)) := by
  obtain hv := open_verified v
  rcases v.scratch_ok with h | h <;> simp only [h, Nat.reduceAdd, Nat.reduceDiv] at hv ⊢
  · exact AArch64.Verified.stackArgScratch (sig := Spec.Ccm.openSig) (nm := "work") (e := .u64)
      (n := 48) (pre := Spec.Ccm.openPre AArch64.abi.ptrBits)
      (post := Proof.AesCcm.openRoundsPost AArch64.abi.ptrBits) (wa := true) (stack := 0) (bytes := 416)
      (leak := some (Spec.Ccm.openLeak AArch64.abi.ptrBits))
      hv (by decide) (by decide) (openPre_local _) (openPost_local _) (openPostOut_local _) openFrameSat_pre416
      (hleak := openLeak_local _)
  · exact AArch64.Verified.stackArgScratch (sig := Spec.Ccm.openSig) (nm := "work") (e := .u64)
      (n := 320) (pre := Spec.Ccm.openPre AArch64.abi.ptrBits)
      (post := Proof.AesCcm.openRoundsPost AArch64.abi.ptrBits) (wa := true) (stack := 0) (bytes := 2592)
      (leak := some (Spec.Ccm.openLeak AArch64.abi.ptrBits))
      hv (by decide) (by decide) (openPre_local _) (openPost_local _) (openPostOut_local _) openFrameSat_pre2592
      (hleak := openLeak_local _)

end VG.Proof.AesCcm.AArch64

/-! ## The functions, as emitted

`vg_aes_ccm_seal` and `vg_aes_ccm_open` with their cleanup
(`Impl.AesCcm.AArch64.Fn`), around an implementation `v` of
`vg_cmac_aes_update` and its counter mode: each meets its contract in
constant time and returns without secret residue (`VerifiedScrubbed`), which
is what its registration binds. What the cleanup needs of the code
(`Scrub.scrubSide`) is proved of each function's own instructions here,
once, with code that does nothing in the place of the functions it calls,
and of each implementation where it is defined (`UpdateImpl.scrub`,
`Ctr32Impl.scrub`). -/

namespace VG.Proof.AesCcm.AArch64

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.AesCcm.AArch64

private theorem seal_all {p : Instr → Bool} (B : Nat) (u : Impl.CmacAes.AArch64.Update) (c : Impl.Aes.AArch64.Ctr32)
    (h0 : sideAll p (Impl.StackScratch.AArch64.withStackArgScratch B 2 («seal» ⟨"", .block [], ⟨[], [], []⟩, 0⟩ ⟨"", .block [], ⟨[], [], []⟩, 0⟩)) = true)
    (hu : sideAll p u.code = true) (hc : sideAll p c.code = true) :
    sideAll p (Impl.StackScratch.AArch64.withStackArgScratch B 2 («seal» u c)) = true := by
  simp only [Impl.StackScratch.AArch64.withStackArgScratch, «seal», mac, b0, updBlock, callUpdate, absTail, absorbPad, aadHead, tag, callCtr, ctrChunk, ctrTail, ctr, sideAll,
    Bool.and_eq_true] at h0 ⊢
  simp only [h0, hu, hc, and_self]

private theorem seal_own (B : Nat) :
    calleeSide (Impl.StackScratch.AArch64.withStackArgScratch B 2 («seal» ⟨"", .block [], ⟨[], [], []⟩, 0⟩ ⟨"", .block [], ⟨[], [], []⟩, 0⟩))
      Impl.AesCcm.AArch64.Fn.sealOwn = true := by
  kernel_rfl

private theorem seal_depth (u : Impl.CmacAes.AArch64.Update) (c : Impl.Aes.AArch64.Ctr32)
    (hu : u.code.aarch64Depth = 0) (hc : c.code.aarch64Depth = 0) : («seal» u c).aarch64Depth = 0 := by
  simp only [«seal», mac, b0, updBlock, callUpdate, absTail, absorbPad, aadHead, tag, callCtr, ctrChunk, ctrTail, ctr, Code.aarch64Depth, hu, hc]
  decide

theorem seal_side (v : Proof.CmacAes.AArch64.UpdateImpl) :
    scrubSide (Impl.StackScratch.AArch64.withStackArgScratch (416 + v.scratch) 2 («seal» v.callee v.ctr.callee)) (416 + v.scratch) 0
      ((Impl.AesCcm.AArch64.Fn.sealOwn.union v.callee.clear).union v.ctr.callee.clear) [] = true := by
  refine scrubSide_union ?_ ?_ (by decide)
    (seal_all _ v.callee v.ctr.callee (sideAll_union_left (sideAll_union_left (seal_own _)))
      (sideAll_union_left (sideAll_union_right v.scrub)) (sideAll_union_right v.ctr.scrub))
    (linkRegs_union (by decide))
  · rcases v.scratch_ok with h | h <;> rw [h] <;> decide
  · simp only [Impl.StackScratch.AArch64.withStackArgScratch, Code.aarch64Depth, Instr.frameUnits,
      seal_depth _ _ (Proof.Aes.AArch64.depth_of_noFrames v.noFrames)
        (Proof.Aes.AArch64.depth_of_noFrames v.ctr.noFrames)]
    rcases v.scratch_ok with h | h <;> rw [h] <;> decide

/-- `seal_scrubbed`, before the function is put in its frame. -/
theorem seal_scrubbed.body (v : Proof.CmacAes.AArch64.UpdateImpl) :
    VerifiedScrubbed AArch64.target
      (Impl.AesCcm.AArch64.Fn.seal.body v.callee v.ctr.callee)
      (Spec.Ccm.sealContract AArch64.abi (416 + v.scratch)) 0 := by
  unfold Impl.AesCcm.AArch64.Fn.seal.body
  rw [v.scratch_eq]
  exact verifiedScrubbedAll (api := Spec.Ccm.sealApi)
    { code := Impl.StackScratch.AArch64.withStackArgScratch (416 + v.scratch) 2 («seal» v.callee v.ctr.callee)
      verified := Proof.AesCcm.seal_keyed (seal_framed v) } _
    (Scrub.sealOk _) (seal_side v)

/-- `vg_aes_ccm_seal` as emitted, cleanup included. -/
theorem seal_scrubbed (v : Proof.CmacAes.AArch64.UpdateImpl) :
    VerifiedScrubbed AArch64.target
      (Impl.AesCcm.AArch64.Fn.seal v.callee v.ctr.callee)
      (Spec.Ccm.sealContract AArch64.abi (416 + v.scratch + 16 * 2 + 32)) 0 :=
  AArch64.framedArgs_recorded (d := 2) (Proof.Modes.ccmSeal_local _) (seal_scrubbed.body v)
    (by
      unfold Impl.AesCcm.AArch64.Fn.seal.body
      rw [v.scratch_eq]
      exact AArch64.recordable_scrubAll (seal_side v) (fun h => absurd h (by omega_using [])))
    (AArch64.sat_argsOf (m := fun _ => 0) [0, 10, 0, 7, 0, 0, 0, 0, 0, 4] (by rcases v.scratch_ok with h | h <;> rw [h] <;> decide) (by decide)
      (by decide +kernel) (by and_intros <;> decide +kernel)) rfl

private theorem open_all {p : Instr → Bool} (B : Nat) (u : Impl.CmacAes.AArch64.Update) (c : Impl.Aes.AArch64.Ctr32)
    (h0 : sideAll p (Impl.StackScratch.AArch64.withStackArgScratch B 2 («open» ⟨"", .block [], ⟨[], [], []⟩, 0⟩ ⟨"", .block [], ⟨[], [], []⟩, 0⟩)) = true)
    (hu : sideAll p u.code = true) (hc : sideAll p c.code = true) :
    sideAll p (Impl.StackScratch.AArch64.withStackArgScratch B 2 («open» u c)) = true := by
  simp only [Impl.StackScratch.AArch64.withStackArgScratch, «open», mac, b0, updBlock, callUpdate, absTail, absorbPad, aadHead, tag, callCtr, ctrChunk, ctrTail, ctr, sideAll,
    Bool.and_eq_true] at h0 ⊢
  simp only [h0, hu, hc, and_self]

private theorem open_own (B : Nat) :
    calleeSide (Impl.StackScratch.AArch64.withStackArgScratch B 2 («open» ⟨"", .block [], ⟨[], [], []⟩, 0⟩ ⟨"", .block [], ⟨[], [], []⟩, 0⟩))
      Impl.AesCcm.AArch64.Fn.openOwn = true := by
  kernel_rfl

private theorem open_depth (u : Impl.CmacAes.AArch64.Update) (c : Impl.Aes.AArch64.Ctr32)
    (hu : u.code.aarch64Depth = 0) (hc : c.code.aarch64Depth = 0) : («open» u c).aarch64Depth = 0 := by
  simp only [«open», mac, b0, updBlock, callUpdate, absTail, absorbPad, aadHead, tag, callCtr, ctrChunk, ctrTail, ctr, Code.aarch64Depth, hu, hc]
  decide

theorem open_side (v : Proof.CmacAes.AArch64.UpdateImpl) :
    scrubSide (Impl.StackScratch.AArch64.withStackArgScratch (416 + v.scratch) 2 («open» v.callee v.ctr.callee)) (416 + v.scratch) 32
      ((Impl.AesCcm.AArch64.Fn.openOwn.union v.callee.clear).union v.ctr.callee.clear) [] = true := by
  refine scrubSide_union ?_ ?_ (by decide)
    (open_all _ v.callee v.ctr.callee (sideAll_union_left (sideAll_union_left (open_own _)))
      (sideAll_union_left (sideAll_union_right v.scrub)) (sideAll_union_right v.ctr.scrub))
    (linkRegs_union (by decide))
  · rcases v.scratch_ok with h | h <;> rw [h] <;> decide
  · simp only [Impl.StackScratch.AArch64.withStackArgScratch, Code.aarch64Depth, Instr.frameUnits,
      open_depth _ _ (Proof.Aes.AArch64.depth_of_noFrames v.noFrames)
        (Proof.Aes.AArch64.depth_of_noFrames v.ctr.noFrames)]
    rcases v.scratch_ok with h | h <;> rw [h] <;> decide

/-- `open_scrubbed`, before the function is put in its frame. -/
theorem open_scrubbed.body (v : Proof.CmacAes.AArch64.UpdateImpl) :
    VerifiedScrubbed AArch64.target
      (Impl.AesCcm.AArch64.Fn.open.body v.callee v.ctr.callee)
      (Spec.Ccm.openContract AArch64.abi (416 + v.scratch)) 32 := by
  unfold Impl.AesCcm.AArch64.Fn.open.body
  rw [v.scratch_eq]
  exact verifiedScrubbedAll (api := Spec.Ccm.openApi)
    { code := Impl.StackScratch.AArch64.withStackArgScratch (416 + v.scratch) 2 («open» v.callee v.ctr.callee)
      verified := Proof.AesCcm.open_keyed (open_framed v) } _
    (Scrub.openOk _) (open_side v)

/-- `vg_aes_ccm_open` as emitted, cleanup included. -/
theorem open_scrubbed (v : Proof.CmacAes.AArch64.UpdateImpl) :
    VerifiedScrubbed AArch64.target
      (Impl.AesCcm.AArch64.Fn.open v.callee v.ctr.callee)
      (Spec.Ccm.openContract AArch64.abi (416 + v.scratch + 16 * 2 + 32)) 32 :=
  AArch64.framedArgs_recorded (d := 2) (Proof.Modes.ccmOpen_local _) (open_scrubbed.body v)
    (by
      unfold Impl.AesCcm.AArch64.Fn.open.body
      rw [v.scratch_eq]
      exact AArch64.recordable_scrubAll (open_side v) (fun h => absurd h (by omega_using [])))
    (AArch64.sat_argsOf (m := fun _ => 0) [0, 10, 0, 7, 0, 0, 0, 0, 0, 4] (by rcases v.scratch_ok with h | h <;> rw [h] <;> decide) (by decide)
      (by decide +kernel) (by and_intros <;> decide +kernel)) rfl

end VG.Proof.AesCcm.AArch64
