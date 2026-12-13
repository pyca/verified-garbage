module

public import VerifiedGarbage.Impl.Sm4Gcm.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTBase
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTText
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Env
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamInit
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Run
public import VerifiedGarbage.Proof.Framework.PPC64LE.Spill
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Gcm.PPC64LE.Ghash
public import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.CTFin
public import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.Contract
public import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.Crypt
public import VerifiedGarbage.Spec.Gcm
public import VerifiedGarbage.Spec.TripleDes
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Absorb
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTVerify
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Compare
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Fn
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Ghash1
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamCrypt
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamVerify
import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchArgs
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.CTOpen
import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.Seal
import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.StreamCrypt
import VerifiedGarbage.Proof.Sm4Gcm.Scratch
meta import VerifiedGarbage.Impl.Sm4Gcm.PPC64LE
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Absorb
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTBase
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTText
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTVerify
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Compare
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Env
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Fn
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Ghash1
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamCrypt
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamInit
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamVerify
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Gcm.PPC64LE.Ghash
meta import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.CTFin
meta import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.Contract
meta import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.Crypt
meta import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.StreamCrypt
meta import VerifiedGarbage.Spec.Gcm
meta import VerifiedGarbage.TCB.PPC64LE.Target

/-! ### `Sm4Gcm.PPC64LE.StreamVerify`, which this module and modules that import it used -/

section

/-!
# SM4-GCM on PPC64LE: `vg_sm4_gcm_stream_verify`

Untrusted: everything here is checked by Lean. As AES-GCM's
(`Proof/AesGcm/PPC64LE/StreamVerify.lean`), with SM4's tag: the entry saves our caller's
registers and keeps the arguments in `r19`–`r30` (`ver1_wp`); a tag length
`tagLenOk` rejects returns 0; otherwise `recv` pads the received tag, `finTag 0`
puts the tag into `W` and `cmp 0` compares its first bytes with the
received ones (`ver_run`, `streamVerify_wp`).
-/

@[expose] public section

namespace VG.Proof.Sm4Gcm.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4Gcm.PPC64LE
open VG.Impl.AesGcm.PPC64LE (mov recv cmp tagLenOk)
open VG.Proof.AesGcm.PPC64LE (Env Lay Perm Keeps Entered SavedAt savedR save_ok restore_ok covers_mem
  covers_prefix covers_off bytesAt_frame blockAt_frame ctxH_keep saved_w toNat_mod16 WP.forall_det
  WP.with_rdwr Lay.saved_st bytesAt_take tagLenOk_bounds tagLenOk_ok recv_ok cmp_ok eval_zero)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt StreamRepr ctxH ghashInput fullTag zeros)
open VG.Spec.Sm4.Gcm (ctxCiph)

section
variable {s₀ : State} (h : verPre s₀)
include h

theorem verLay : Lay (s₀.gpr .r3) (s₀.gpr .r4) (s₀.gpr .r9) := by
  obtain ⟨-, -, dcs, dcw, -, dsw, -, fc, fs, -, fw, -⟩ := h
  have fw' : (s₀.gpr .r9).toNat + 288 ≤ 2 ^ 64 := fw
  exact Lay.of fc fs (by omega_using [fw']) dcs (dcw.sub_right (Region.sub_prefix (by decide)))
    (dsw.sub_right (Region.sub_prefix (by decide)))

theorem verX : XOk (s₀.gpr .r3) (s₀.gpr .r4) (s₀.gpr .r9) (s₀.gpr .r10) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, dcx, dsx, -, dwx, fx⟩ := h
  exact ⟨fx, dcx, dsx, dwx⟩

theorem ver_W' : Covers [⟨s₀.gpr .r9, scrBytes⟩] s₀.wr := by
  rw [h.2.1]; exact covers_mem (by simp)

theorem ver_W : Covers [⟨s₀.gpr .r9, 288⟩] s₀.wr := covers_prefix (ver_W' h) (by decide)

theorem ver_X : Covers [xR (s₀.gpr .r10)] s₀.wr := by
  rw [h.2.1]; exact covers_mem (by simp)

end

/-- After the entry of `verify`, from `s₀`. -/
structure SV1 (s₀ s₁ : State) : Prop where
  en : Entered s₀ (s₀.gpr .r9) s₁
  r31 : s₁.gpr .r31 = s₀.gpr .r9
  r30 : s₁.gpr .r30 = s₀.gpr .r4
  r29 : s₁.gpr .r29 = s₀.gpr .r3
  r22 : s₁.gpr .r22 = s₀.gpr .r5
  r23 : s₁.gpr .r23 = s₀.gpr .r6
  r20 : s₁.gpr .r20 = s₀.gpr .r7
  r19 : s₁.gpr .r19 = s₀.gpr .r8
  r28 : s₁.gpr .r28 = s₀.gpr .r10

theorem ver1_wp {s₀ : State} (hW : Covers [⟨s₀.gpr .r9, 288⟩] s₀.wr) :
    WP isa (.block verEntry) s₀ (SV1 s₀) := by
  refine WP.block_append (WP.mono (save_ok (b := .r9) (by decide) hW) fun s₁ ⟨hg, h31, hk, hsv, hf⟩ => ?_)
  obtain e3 : s₁.gpr .r3 = s₀.gpr .r3 := hg _ (by decide) (by decide)
  obtain e4 : s₁.gpr .r4 = s₀.gpr .r4 := hg _ (by decide) (by decide)
  obtain e5 : s₁.gpr .r5 = s₀.gpr .r5 := hg _ (by decide) (by decide)
  obtain e6 : s₁.gpr .r6 = s₀.gpr .r6 := hg _ (by decide) (by decide)
  obtain e7 : s₁.gpr .r7 = s₀.gpr .r7 := hg _ (by decide) (by decide)
  obtain e8 : s₁.gpr .r8 = s₀.gpr .r8 := hg _ (by decide) (by decide)
  obtain e10 : s₁.gpr .r10 = s₀.gpr .r10 := hg _ (by decide) (by decide)
  crun [mov, BitVec.or_self, e3, e4, e5, e6, e7, e8, e10, h31]
  refine ⟨⟨fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [hg],
    ⟨hk.rd, hk.wr, hk.sp, hk.lr⟩, hsv, hf⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [h31]

/-- The environment after the entry. -/
theorem ver_env {s₀ s₁ : State} (h : verPre s₀) (h1 : SV1 s₀ s₁) : Env s₁.gpr s₀.sp s₁ := by
  obtain ⟨hrd, hwr, -⟩ := h
  obtain perm : Perm (s₀.gpr .r3) (s₀.gpr .r4) (s₀.gpr .r9) s₁ :=
    (⟨covers_mem (by rw [hrd]; simp), covers_mem (by rw [hwr]; simp),
      covers_prefix (covers_mem (r := ⟨s₀.gpr .r9, scrBytes⟩) (by rw [hwr]; simp)) (by decide)⟩ :
      Perm (s₀.gpr .r3) (s₀.gpr .r4) (s₀.gpr .r9) s₀).of_eq h1.en.keeps.rd h1.en.keeps.wr
  exact ⟨fun _ _ => rfl, h1.en.keeps.sp, by rw [h1.r29, h1.r30, h1.r31]; exact perm⟩

/-- What `verify` promises, for the additional data `a` and the text `ct`. -/
def VerPost (s₀ : State) (a ct : List Byte) (s : State) : Prop :=
  ∀ iv, StreamRepr s₀.mem (s₀.gpr .r4) (ctxCiph s₀.mem (s₀.gpr .r3))
      (ctxH s₀.mem (s₀.gpr .r3)) iv a ct → s₀.gpr .r5 = BitVec.ofNat 64 a.length →
    let t := fullTag (ctxCiph s₀.mem (s₀.gpr .r3)) (ctxH s₀.mem (s₀.gpr .r3)) iv a ct
    if Spec.Gcm.tagLenOk (s₀.gpr .r8).toNat ∧ t.take (s₀.gpr .r8).toNat = bytesAt s₀.mem (s₀.gpr .r7)
        (s₀.gpr .r8).toNat then s.gpr .r3 = 1
    else s.gpr .r3 = 0

theorem ver_run [VG.Proof.Gcm.PPC64LE.GhashLaw] {s₀ : State} (h : verPre s₀) {a ct : List Byte} (ha : a.length % 16 = (s₀.gpr .r5).toNat % 16)
    (hP : (s₀.gpr .r6).toNat = ct.length) :
    WP isa streamVerify s₀ fun s' => abiPreserved s₀ s' ∧ VerPost s₀ a ct s' := by
  obtain L₀ := verLay h
  obtain X₀ := verX h
  have hh := h
  obtain ⟨hrd, -, -, -, -, dsw, dtw, -, -, -, -, -⟩ := hh
  obtain hTr : Covers [⟨s₀.gpr .r7, (s₀.gpr .r8).toNat⟩] (s₀.rd ++ s₀.wr) :=
    covers_mem (List.mem_append_left _ (by rw [hrd]; simp))
  obtain dT : ∀ {d k : Nat}, d + k ≤ 288 → (⟨s₀.gpr .r7, (s₀.gpr .r8).toNat⟩ : Region).Disjoint
      ⟨s₀.gpr .r9 + BitVec.ofNat 64 d, k⟩ := fun hd => dtw.sub_right (VG.Offset.sub_base _ (by simp only [scrBytes]; omega_using [hd]))
  refine WP.seq (WP.mono (ver1_wp (ver_W h)) fun s₁ h1 => ?_)
  obtain he₁ := ver_env h h1
  obtain L := L₀.v h1.r29 h1.r30 h1.r31
  obtain tl19 : s₁.gpr .r19 = BitVec.ofNat 64 (s₀.gpr .r8).toNat := by
    rw [h1.r19, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.seq (WP.mono (tagLenOk_ok tl19 (s₀.gpr .r8).isLt) fun s₃ ⟨h25, g₃, k₃⟩ => ?_)
  obtain he₃ := he₁.keep (fun r hr => g₃ r (by revert r; decide) (by revert r; decide)) k₃.sp k₃.rd k₃.wr
  obtain sv₃ : SavedAt s₃.mem (s₀.gpr .r9) s₀ := k₃.mem ▸ h1.en.saved
  obtain mid : WP isa (.ite (.zero .d .r25) (.block [.li .r3 0]) (.seq recv (.seq (finTag 0) (cmp 0)))) s₃
      fun s' => Env s₁.gpr s₀.sp s' ∧ SavedAt s'.mem (s₀.gpr .r9) s₀ ∧ VerPost s₀ a ct s' := by
    refine WP.ite _ (eval_zero h25 (by split <;> decide)) (fun ht => ?_) (fun hf => ?_)
    · have hbad : Spec.Gcm.tagLenOk (s₀.gpr .r8).toNat = false := by
        cases e : Spec.Gcm.tagLenOk (s₀.gpr .r8).toNat
        · rfl
        · simp [e] at ht
      obtain h₀ : WP isa (.block [.li .r3 0]) s₃ fun s' => s'.gpr .r3 = 0 ∧
          (∀ r, r ≠ .r3 → s'.gpr r = s₃.gpr r) ∧ Keeps s₃ s' := by
        crun []
        exact ⟨fun r a => by simp [a], ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      refine WP.mono h₀ fun s' ⟨z3, g, k⟩ => ⟨he₃.keep (fun r hr => g r (by revert r; decide)) k.sp k.rd k.wr,
        k.mem ▸ sv₃, fun iv _ _ => ?_⟩
      simp only [hbad, Bool.false_eq_true, false_and, ite_false]
      exact z3
    obtain hok : Spec.Gcm.tagLenOk (s₀.gpr .r8).toNat = true := by
      cases e : Spec.Gcm.tagLenOk (s₀.gpr .r8).toNat
      · simp [e] at hf
      · rfl
    obtain ⟨t1, t16⟩ := tagLenOk_bounds hok
    obtain hTr₃ : Covers [⟨s₁.gpr .r20, (s₀.gpr .r8).toNat⟩] (s₃.rd ++ s₃.wr) := by
      rw [k₃.rd, k₃.wr, h1.en.keeps.rd, h1.en.keeps.wr, h1.r20]; exact hTr
    obtain hTd : (⟨s₁.gpr .r20, (s₀.gpr .r8).toNat⟩ : Region).Disjoint ⟨s₁.gpr .r31 + BitVec.ofNat 64 256, 16⟩ := by
      rw [h1.r20, h1.r31]; exact dT (by decide)
    refine WP.seq (WP.mono (recv_ok he₃ tl19 t1 t16 hTr₃ hTd) fun s₄ ⟨hb₄, hf₄, g₄, k₄⟩ => ?_)
    obtain he₄ := he₃.keep (fun r hr => g₄ r (by revert r; decide) (by revert r; decide) (by revert r; decide)
      (by revert r; decide) (by revert r; decide)) k₄.sp k₄.rd k₄.wr
    rw [h1.r31] at hf₄ hb₄
    obtain f₀₄ : Frame [savedR (s₀.gpr .r9), ⟨s₀.gpr .r9 + BitVec.ofNat 64 256, 16⟩] s₀.mem s₄.mem :=
      (h1.en.frame.mono (by simp)).trans ((k₃.mem ▸ hf₄ : Frame _ s₁.mem s₄.mem).mono (by simp))
    obtain dc₀₄ : ∀ r ∈ [savedR (s₀.gpr .r9), ⟨s₀.gpr .r9 + BitVec.ofNat 64 256, 16⟩],
        (⟨s₀.gpr .r3, 256⟩ : Region).Disjoint r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact L₀.cw'.sub_right (Lay.wSub (by decide))
      · exact L₀.cw'.sub_right (Lay.wSub (by decide))
    obtain ds₀₄ : ∀ r ∈ [savedR (s₀.gpr .r9), ⟨s₀.gpr .r9 + BitVec.ofNat 64 256, 16⟩],
        (⟨s₀.gpr .r4, 80⟩ : Region).Disjoint r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simpa using (L₀.saved_st (d := 0) (k := 80) (by decide)).symm
      · exact dsw.sub_right (VG.Offset.sub_base _ (by decide))
    obtain hH₄ : blockAt s₄.mem (s₁.gpr .r29 + BitVec.ofNat 64 240) = ctxH s₀.mem (s₀.gpr .r3) := by
      rw [h1.r29]; exact ctxH_keep f₀₄ dc₀₄
    obtain X : XOk (s₁.gpr .r29) (s₁.gpr .r30) (s₁.gpr .r31) (s₁.gpr .r28) := by rw [h1.r29, h1.r30, h1.r31, h1.r28]; exact X₀
    refine WP.seq (WP.mono (WP.with_rdwr (finTag_ok L X (o := 0) (.inl rfl) (a := a) (ct := ct) he₄
      (by rw [h1.r28, k₄.wr, k₃.wr, h1.en.keeps.wr]; exact ver_X h) hH₄ (by rw [h1.r22]; exact ha)
      (by rw [h1.r23]; exact hP))) fun s₅ ⟨fo, rd₅, wr₅, _⟩ => ?_)
    refine WP.mono (cmp_ok fo.env (o := 0) (.inl rfl) tl19 t1 t16) fun s₇ ⟨h3₇, hf₇, g₇, k₇⟩ => ?_
    have fof := fo.frame
    rw [h1.r30, h1.r31, h1.r28] at fof
    refine ⟨fo.env.keep (fun r hr => g₇ r (by revert r; decide) (by revert r; decide) (by revert r; decide)
      (by revert r; decide) (by revert r; decide)) k₇.sp k₇.rd k₇.wr, ?_, fun iv hs hl => ?_⟩
    · have sv₅ := (sv₃.frame hf₄ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact saved_w (by decide) (.inr (by decide)))).frame fof
        (saved_tagFrame L₀ X₀ (.inl rfl))
      rw [h1.r31] at hf₇
      exact sv₅.frame hf₇ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact saved_w (by decide) (.inr (by decide)))
    · have ht' : bytesAt s₅.mem (s₁.gpr .r31 + BitVec.ofNat 64 0) 16 =
          fullTag (ctxCiph s₀.mem (s₀.gpr .r3)) (ctxH s₀.mem (s₀.gpr .r3)) iv a ct :=
        fin_out f₀₄ dc₀₄ ds₀₄ h1.r29 h1.r30 h1.r22 fo hs hl
      obtain hrc : bytesAt s₅.mem (s₁.gpr .r31 + BitVec.ofNat 64 256) 16 =
          bytesAt s₀.mem (s₀.gpr .r7) (s₀.gpr .r8).toNat ++ zeros (16 - (s₀.gpr .r8).toNat) := by
        rw [h1.r31, bytesAt_frame fof (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact ((dsw.sub_right (VG.Offset.sub_base (d := 256) (n := 16) _ (by decide))).sub_left
                (Region.sub_prefix (by decide))).symm
            · exact Lay.w_w (.inr (by decide)) (by decide) (by decide)
            · simpa using Lay.w_w (w := s₀.gpr .r9) (a := 256) (n := 16) (d := 0) (k := 16) (.inr (by decide))
                (by decide) (by decide)
            · exact X₀.wx.sub_left (Lay.wSub (by decide))) (by decide), hb₄, k₃.mem,
          ← h1.r20, bytesAt_frame h1.en.frame (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; rw [h1.r20]
            exact dT (d := 128) (k := 120) (by decide)) (by omega_using []), h1.r20]
      obtain hX : (bytesAt s₅.mem (s₁.gpr .r31 + BitVec.ofNat 64 0) (s₀.gpr .r8).toNat ++
            zeros (16 - (s₀.gpr .r8).toNat) = bytesAt s₅.mem (s₁.gpr .r31 + BitVec.ofNat 64 256) 16) ↔
          (fullTag (ctxCiph s₀.mem (s₀.gpr .r3)) (ctxH s₀.mem (s₀.gpr .r3)) iv a ct).take
            (s₀.gpr .r8).toNat = bytesAt s₀.mem (s₀.gpr .r7) (s₀.gpr .r8).toNat := by
        rw [bytesAt_take _ _ t16, ht', hrc, List.append_cancel_right_eq]
      simp only [hok, true_and]
      by_cases e : (fullTag (ctxCiph s₀.mem (s₀.gpr .r3)) (ctxH s₀.mem (s₀.gpr .r3)) iv a ct).take
          (s₀.gpr .r8).toNat = bytesAt s₀.mem (s₀.gpr .r7) (s₀.gpr .r8).toNat
      · simp only [e, ite_true]
        rw [h3₇]; simp only [hX.mpr e, ite_true]
      · simp only [e, ite_false]
        rw [h3₇]; simp only [show ¬ _ from fun x => e (hX.mp x), ite_false]
  refine WP.seq (WP.mono mid fun s₄ ⟨he, sv, vp⟩ => ?_)
  obtain e31 : s₄.gpr .r31 = s₀.gpr .r9 := (he.fr _ (by decide)).trans h1.r31
  refine WP.mono (restore_ok e31 (by have := he.perm.w; rw [h1.r31] at this; exact Covers.right this) sv
    he.sp (fun r hr => by rw [he.fr r (by revert hr; revert r; decide)]; exact h1.en.low r hr))
    fun s' ⟨ga, _, h3, _⟩ => ⟨ga, fun iv hs hl => ?_⟩
  have := vp iv hs hl
  rw [h3]; exact this

theorem streamVerify_wp [VG.Proof.Gcm.PPC64LE.GhashLaw] {s₀ : State} (h : streamVerifyPPC64LE.pre s₀) :
    WP isa streamVerify s₀ fun s' => abiPreserved s₀ s' ∧ streamVerifyPPC64LE.post s₀ s' := by
  have h' : verPre s₀ := h
  obtain h₀ := ver_run h' (a := List.replicate ((s₀.gpr .r5).toNat % 16) 0)
    (ct := List.replicate (s₀.gpr .r6).toNat 0) (by simp) (by simp)
  refine WP.mono (WP.forall_det (WP.mono h₀ fun _ hh => hh.1)
    (P := fun i : List Byte × List Byte =>
      s₀.gpr .r5 = BitVec.ofNat 64 i.1.length ∧ (s₀.gpr .r6).toNat = i.2.length)
    fun i hi => WP.mono (ver_run h' (a := i.1) (ct := i.2) (by rw [hi.1, toNat_mod16]) hi.2) fun _ hh => hh.2)
    fun s' hh => ⟨hh.1, fun iv a c hs hl hp => by
      have := hh.2 ⟨a, c⟩ ⟨hl, hp⟩ iv hs hl
      simp only at this ⊢
      split <;> simp_all⟩

end VG.Proof.Sm4Gcm.PPC64LE

end

end

/-!
# SM4-GCM on PPC64LE: `vg_sm4_gcm_stream_verify` is constant time

Untrusted: everything here is checked by Lean. As AES-GCM's
(`Proof/AesGcm/PPC64LE/CTVerify.lean`): the invariant fixes what `finish`'s
does (`FinI`), and the received tag's address and length (`r20`, `r19`);
the branch on the tag length is on that public length, and the comparison
does not branch.
-/

@[expose] public section

namespace VG.Proof.Sm4Gcm.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4Gcm.PPC64LE
open VG.Impl.AesGcm.PPC64LE (recv cmp tagLenOk)
open VG.Proof.AesGcm.PPC64LE (CT ct_of CT.taintEq Env Lay Keeps covers_mem eval_zero recv_ok cmp_ok
  tagLenOk_ok tagLenOk_bounds tagLenOk_taint recv_taint cmp_taint li3_taint WP.with_rdwr)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)

/-- In `verify`, after the entry: the received tag's `tl` bytes at `Tp`,
apart from `W`, which the state may read. -/
def VerI (c st w x sp : Addr) (A T Tp : BitVec 64) (tl : Nat) (s : State) : Prop :=
  ∃ V : Reg → BitVec 64, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r28 = x ∧ V .r22 = A ∧
    V .r23 = T ∧ V .r20 = Tp ∧ V .r19 = BitVec.ofNat 64 tl ∧ Env V sp s ∧ Covers [⟨Tp, tl⟩] (s.rd ++ s.wr) ∧
    (⟨Tp, tl⟩ : Region).Disjoint ⟨w, 288⟩ ∧ Covers [xR x] s.wr

theorem verEntry_taint : ∃ h, (VG.Taint.check VG.PPC64LE.taint
    (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10]) (.block verEntry) h).isSome = true :=
  ⟨_, by taint_decide⟩

section
variable {c st w x sp : Addr} (L : Lay c st w) (X : XOk c st w x) {A T Tp : BitVec 64}
  {tl : Nat}
include L X

/-- `verify` after the tag length is known to be allowed. -/
theorem verOk_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] (t1 : 1 ≤ tl) (t16 : tl ≤ 16) :
    CT (VerI c st w x sp A T Tp tl) (.seq recv (.seq (finTag 0) (cmp 0))) := by
  refine CT.seq (J := VerI c st w x sp A T Tp tl) ?_ (fun s ⟨V, a, b, d, e, f, g, i, j, he, hT, hTd, hx⟩ => ?_) ?_
  · obtain ⟨_, hc⟩ := recv_taint
    refine CT.taint _ (fun s₁ s₂ ⟨_, _, _, d₁, _, _, _, i₁, j₁, h₁, _⟩ ⟨_, _, _, d₂, _, _, _, i₂, j₂, h₂, _⟩ =>
      ⟨h₁.sp.trans h₂.sp.symm, fun r hr => ?_⟩) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h₁.fr _ (by decide), h₂.fr _ (by decide), j₁, j₂]
    · rw [h₁.fr _ (by decide), h₂.fr _ (by decide), i₁, i₂]
    · rw [h₁.r31, h₂.r31, d₁, d₂]
  · refine WP.mono (recv_ok he j t1 t16 (by rw [i]; exact hT) (by rw [i, d]; exact hTd.sub_right (Lay.wSub
      (by decide)))) fun s' ⟨_, _, hg, hk⟩ => ⟨V, a, b, d, e, f, g, i, j, he.keep (fun r hr => hg r
        (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r; decide)
        (by revert r; decide)) hk.sp hk.rd hk.wr, by rw [hk.rd, hk.wr]; exact hT, hTd, by rw [hk.wr]; exact hx⟩
  refine CT.seq (J := VerI c st w x sp A T Tp tl)
    ((finTag_ct L X (o := 0) (.inl rfl)).mono fun s ⟨V, a, b, d, e, f, g, _, _, he, _, _, hx⟩ =>
      ⟨V, a, b, d, e, f, g, he, hx⟩)
    (fun s ⟨V, a, b, d, e, f, g, i, j, he, hT, hTd, hx⟩ => WP.mono (WP.with_rdwr (finTag_ok (L.v a b d)
      (by rw [a, b, d, e]; exact X) (o := 0)
      (.inl rfl) (a := List.replicate (A.toNat % 16) 0) (ct := List.replicate T.toNat 0) he (by rw [e]; exact hx) rfl
      (by simp [f]) (by simp [g]))) fun s' ⟨fo, rd, wr, _⟩ =>
        ⟨V, a, b, d, e, f, g, i, j, fo.env, by rw [rd, wr]; exact hT, hTd, by rw [wr]; exact hx⟩) ?_
  obtain ⟨_, hc⟩ := cmp_taint
  refine CT.taint _ (fun s₁ s₂ ⟨_, _, _, d₁, _, _, _, _, j₁, h₁, _⟩ ⟨_, _, _, d₂, _, _, _, _, j₂, h₂, _⟩ =>
    ⟨h₁.sp.trans h₂.sp.symm, fun r hr => ?_⟩) hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [h₁.fr _ (by decide), h₂.fr _ (by decide), j₁, j₂]
  · rw [h₁.r31, h₂.r31, d₁, d₂]

/-- The same, for correctness: `W` is kept in `r31`. -/
theorem verOk_wp [VG.Proof.Gcm.PPC64LE.GhashLaw] (t1 : 1 ≤ tl) (t16 : tl ≤ 16) {s : State} (h : VerI c st w x sp A T Tp tl s) :
    WP isa (.seq recv (.seq (finTag 0) (cmp 0))) s fun s' => s'.gpr .r31 = w ∧ s'.sp = sp := by
  obtain ⟨V, a, b, d, e, f, g, i, j, he, hT, hTd, hx⟩ := h
  refine WP.seq (WP.mono (recv_ok he j t1 t16 (by rw [i]; exact hT) (by rw [i, d]; exact hTd.sub_right (Lay.wSub
    (by decide)))) fun s₁ ⟨_, _, hg, hk⟩ => ?_)
  have he₁ := he.keep (fun r hr => hg r (by revert r; decide) (by revert r; decide) (by revert r; decide)
    (by revert r; decide) (by revert r; decide)) hk.sp hk.rd hk.wr
  refine WP.seq (WP.mono (finTag_ok (L.v a b d) (by rw [a, b, d, e]; exact X) (o := 0) (.inl rfl)
    (a := List.replicate (A.toNat % 16) 0)
    (ct := List.replicate T.toNat 0) he₁ (by rw [e, hk.wr]; exact hx) rfl (by simp [f]) (by simp [g])) fun s₂ fo => ?_)
  refine WP.mono (cmp_ok fo.env (o := 0) (.inl rfl) j t1 t16) fun s' ⟨_, _, hg', hk'⟩ =>
    ⟨by rw [hg' _ (by decide) (by decide) (by decide) (by decide) (by decide), fo.env.r31, d],
      by rw [hk'.sp, fo.env.sp]⟩

end

theorem streamVerify_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] : ConstantTime isa streamVerifyPPC64LE.pre streamVerifyPPC64LE.pub streamVerify := by
  refine ct_of fun σ₁ σ₂ h₁ h₂ hq => ?_
  obtain ⟨q3, q4, q5, q6, q7, q8, q9, q10, qsp⟩ := hq
  have h₁' : verPre σ₁ := h₁
  have L := verLay h₁'
  have X := verX h₁'
  let I₀ : State → Prop := fun s => verPre s ∧ s.gpr .r3 = σ₁.gpr .r3 ∧ s.gpr .r4 = σ₁.gpr .r4 ∧
    s.gpr .r5 = σ₁.gpr .r5 ∧ s.gpr .r6 = σ₁.gpr .r6 ∧ s.gpr .r7 = σ₁.gpr .r7 ∧ s.gpr .r8 = σ₁.gpr .r8 ∧
    s.gpr .r9 = σ₁.gpr .r9 ∧ s.gpr .r10 = σ₁.gpr .r10 ∧ s.sp = σ₁.sp
  refine ⟨I₀, ⟨h₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨h₂, q3.symm, q4.symm, q5.symm, q6.symm, q7.symm,
    q8.symm, q9.symm, q10.symm, qsp.symm⟩, ?_⟩
  let tl := (σ₁.gpr .r8).toNat
  let VI := VerI (σ₁.gpr .r3) (σ₁.gpr .r4) (σ₁.gpr .r9) (σ₁.gpr .r10) σ₁.sp (σ₁.gpr .r5) (σ₁.gpr .r6)
    (σ₁.gpr .r7) tl
  refine CT.seq (J := VI) ?_ (fun s ⟨hs, e3, e4, e5, e6, e7, e8, e9, e10, esp⟩ => ?_) ?_
  · obtain ⟨_, hc⟩ := verEntry_taint
    exact CT.taintEq (I := I₀) _ σ₁.gpr σ₁.sp (fun s ⟨_, e3, e4, e5, e6, e7, e8, e9, e10, esp⟩ =>
      ⟨esp, by simp [e3, e4, e5, e6, e7, e8, e9, e10]⟩) hc
  · refine WP.mono (ver1_wp (ver_W hs)) fun s₁ h1 => ?_
    have hT : Covers [⟨s.gpr .r7, (s.gpr .r8).toNat⟩] (s₁.rd ++ s₁.wr) := by
      rw [h1.en.keeps.rd, h1.en.keeps.wr, hs.1]; exact covers_mem (List.mem_append_left _ (by simp))
    have hTd : (⟨s.gpr .r7, (s.gpr .r8).toNat⟩ : Region).Disjoint ⟨s.gpr .r9, 288⟩ :=
      hs.2.2.2.2.2.2.1.sub_right (Region.sub_prefix (by decide))
    refine ⟨s₁.gpr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1.r29, e3]
    · rw [h1.r30, e4]
    · rw [h1.r31, e9]
    · rw [h1.r28, e10]
    · rw [h1.r22, e5]
    · rw [h1.r23, e6]
    · rw [h1.r20, e7]
    · rw [h1.r19, e8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [← esp]; exact ver_env hs h1
    · simp only [tl]; rw [← e7, ← e8]; exact hT
    · simp only [tl]; rw [← e7, ← e8, ← e9]; exact hTd
    · rw [← e10, h1.en.keeps.wr]; exact ver_X hs
  -- the tag length
  let ok := Spec.Gcm.tagLenOk tl
  let J : State → Prop := fun s => VI s ∧ s.gpr .r25 = BitVec.ofNat 64 (if ok then 1 else 0)
  refine CT.seq (J := J) ?_ (fun s ⟨V, a, b, d, e, f, g, i, j, he, hT, hTd, hx⟩ => ?_) ?_
  · obtain ⟨_, hc⟩ := tagLenOk_taint
    refine CT.taint _ (fun s₁ s₂ ⟨_, _, _, _, _, _, _, _, j₁, h₁, _⟩ ⟨_, _, _, _, _, _, _, _, j₂, h₂, _⟩ =>
      ⟨h₁.sp.trans h₂.sp.symm, fun r hr => ?_⟩) hc
    simp only [List.mem_singleton] at hr; subst hr
    rw [h₁.fr _ (by decide), h₂.fr _ (by decide), j₁, j₂]
  · refine WP.mono (tagLenOk_ok (by rw [he.fr _ (by decide), j]) (σ₁.gpr .r8).isLt) fun s' ⟨h25, hg, hk⟩ =>
      ⟨⟨V, a, b, d, e, f, g, i, j, he.keep (fun r hr => hg r (by revert r; decide) (by revert r; decide))
        hk.sp hk.rd hk.wr, by rw [hk.rd, hk.wr]; exact hT, hTd, by rw [hk.wr]; exact hx⟩, h25⟩
  have ev : ∀ s, J s → isa.eval (.zero .d .r25) s = some (decide ((if ok then 1 else 0) = 0)) :=
    fun s h => eval_zero h.2 (by split <;> decide)
  refine CT.seq (J := fun s => s.gpr .r31 = σ₁.gpr .r9 ∧ s.sp = σ₁.sp) ?_ (fun s hs => ?_) ?_
  · refine CT.ite _ ev (fun hb => ?_) (fun hb => ?_)
    · obtain ⟨_, hc⟩ := li3_taint
      exact CT.taint _ (fun s₁ s₂ ⟨⟨_, _, _, _, _, _, _, _, _, h₁, _⟩, _⟩ ⟨⟨_, _, _, _, _, _, _, _, _, h₂, _⟩, _⟩ =>
        ⟨h₁.sp.trans h₂.sp.symm, fun r hr => by simp at hr⟩) hc
    · have hok : ok = true := by cases e : ok <;> simp_all
      obtain ⟨t1, t16⟩ := tagLenOk_bounds hok
      exact (verOk_ct L X t1 t16).mono fun s h => h.1
  · refine WP.ite _ (ev s hs) (fun hb => ?_) (fun hb => ?_)
    · obtain ⟨⟨V, _, _, d, _, _, _, _, _, he, _⟩, _⟩ := hs
      have h₀ : WP isa (.block [.li .r3 0]) s fun s' => (∀ r, r ≠ .r3 → s'.gpr r = s.gpr r) ∧ Keeps s s' := by
        crun []
        exact ⟨fun r a => by simp [a], ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      exact WP.mono h₀ fun s' ⟨hg, hk⟩ => ⟨by rw [hg _ (by decide), he.r31, d], by rw [hk.sp, he.sp]⟩
    · have hok : ok = true := by cases e : ok <;> simp_all
      obtain ⟨t1, t16⟩ := tagLenOk_bounds hok
      exact verOk_wp L X t1 t16 hs.1
  obtain ⟨_, hc⟩ := restore_taint
  exact CT.taintEq _ (fun _ => σ₁.gpr .r9) σ₁.sp (fun s ⟨e31, esp⟩ => ⟨esp, by simp [e31]⟩) hc

end VG.Proof.Sm4Gcm.PPC64LE

end

/-! ### `Sm4Gcm.PPC64LE.CTCryptFn`, which only this module used -/

section

/-!
# SM4-GCM on PPC64LE: `vg_sm4_gcm_stream_encrypt` and `vg_sm4_gcm_stream_decrypt` are constant time

Untrusted: everything here is checked by Lean. As AES-GCM's
(`Proof/AesGcm/PPC64LE/Frame.lean`): the entry by the taint analysis
from the public arguments, which it keeps in registers the pieces preserve
(`DI`); then `crypt` (`crypt_ct`) and `textAbsorb` (`textAbsorb_ct`), in
either order, from the invariants their correctness gives; then the exit
from `W`.
-/

@[expose] public section

namespace VG.Proof.Sm4Gcm.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4Gcm.PPC64LE
open VG.Impl.AesGcm.PPC64LE (textArgs textAbsorb)
open VG.Proof.AesGcm.PPC64LE (CT ct_of CT.taintEq Env Lay DataW TA textArgs_ok textAbsorb_ok textAbsorb_ct
  WP.with_rdwr)

/-- After the entry: the arguments kept, `len` (`N`) bytes at `data` (`D`),
after `aad_len` (`A`) bytes of additional data and `text_len` (`T`) of
text. -/
def DI (c st w x sp D : Addr) (N A T : BitVec 64) (s : State) : Prop :=
  ∃ V : Reg → BitVec 64, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r28 = x ∧ V .r20 = D ∧ V .r19 = N ∧
    V .r22 = A ∧ V .r23 = T ∧ Env V sp s ∧ DataW c st w s D N.toNat ∧ Covers [xR x] s.wr ∧
    (⟨D, N.toNat⟩ : Region).Disjoint (xR x)

/-- Before `crypt`, with the arguments kept. -/
def CI (c st w x sp D : Addr) (N A T : BitVec 64) (s : State) : Prop :=
  ∃ V icb P, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r28 = x ∧ V .r20 = D ∧ V .r19 = N ∧ V .r22 = A ∧
    V .r23 = T ∧ P % 16 = T.toNat % 16 ∧ CrIn V sp icb P D N.toNat s

theorem cryptEntry_taint : ∃ h, (VG.Taint.check VG.PPC64LE.taint
    (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10]) (.block cryptEntry) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem cryptEntryArgs_taint : ∃ h, (VG.Taint.check VG.PPC64LE.taint
    (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10]) (.block (cryptEntry ++ textArgs)) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem textArgs_taint : ∃ h, (VG.Taint.check VG.PPC64LE.taint (Taint.ofRegs [.r19, .r20, .r23])
    (.block textArgs) h).isSome = true := ⟨_, by taint_decide⟩

/-- The entry. -/
theorem sc_DI {s₀ : State} (h : streamCryptPre s₀) :
    WP isa (.block cryptEntry) s₀ (DI (s₀.gpr .r3) (s₀.gpr .r4) (s₀.gpr .r9) (s₀.gpr .r10) s₀.sp (s₀.gpr .r7)
      (s₀.gpr .r8) (s₀.gpr .r5) (s₀.gpr .r6)) :=
  WP.mono (sc1_wp (sc_W h)) fun s₁ h1 => ⟨s₁.gpr, h1.r29, h1.r30, h1.r31, h1.r28, h1.r20, h1.r19, h1.r22,
    h1.r23, sc_env h h1, sc_dataW h h1.en.keeps.wr, by rw [h1.en.keeps.wr]; exact sc_X h, sc_dx h⟩

section
variable {c st w x sp D : Addr} {N A T : BitVec 64}

theorem di_ta {s : State} (h : DI c st w x sp D N A T s) : TA c st w sp D N A T s :=
  let ⟨V, h29, h30, h31, _, h20, h19, h22, h23, he, hd, _⟩ := h
  ⟨V, h29, h30, h31, h20, h19, h22, h23, he, hd.ok⟩

theorem ci_cr {s : State} (h : CI c st w x sp D N A T s) : CrI c st w x sp D N.toNat (T.toNat % 16) s :=
  let ⟨V, icb, P, h29, h30, h31, h28, _, _, _, _, hP, ci⟩ := h
  ⟨V, icb, P, h29, h30, h31, h28, hP, ci⟩

theorem ta_exit {s : State} (h : TA c st w sp D N A T s) : s.gpr .r31 = w ∧ s.sp = sp :=
  let ⟨_, _, _, h31, _, _, _, _, he, _⟩ := h
  ⟨(he.fr _ (by decide)).trans h31, he.sp⟩

/-- The arguments of `crypt`. -/
theorem di_textArgs {s : State} (h : DI c st w x sp D N A T s) :
    WP isa (.block textArgs) s (CI c st w x sp D N A T) := by
  obtain ⟨V, h29, h30, h31, h28, h20, h19, h22, h23, he, hd, hx, hdx⟩ := h
  refine WP.mono textArgs_ok fun s₂ ⟨h24, h25, h26, hg, hk⟩ => ?_
  have he₂ := he.keep (fun r hr => hg r (by revert r; decide) (by revert r; decide) (by revert r; decide)
    (by revert r; decide)) hk.sp hk.rd hk.wr
  exact ⟨V, 0, T.toNat, h29, h30, h31, h28, h20, h19, h22, h23, rfl, he₂, by rw [h24, he.fr _ (by decide), h20],
    by rw [h25, he.fr _ (by decide), h19, BitVec.ofNat_toNat, BitVec.setWidth_eq],
    by rw [h26, he.fr _ (by decide), h23], by rw [h29, h30, h31]; exact hd.of_eq hk.rd hk.wr,
    by rw [h28, hk.wr]; exact hx, by rw [h28]; exact hdx⟩

variable (L : Lay c st w) (X : XOk c st w x)
include L

include X in
theorem ci_crypt {s : State} (h : CI c st w x sp D N A T s) : WP isa crypt s (TA c st w sp D N A T) := by
  obtain ⟨V, icb, P, h29, h30, h31, h28, h20, h19, h22, h23, _, ci⟩ := h
  refine WP.mono (WP.with_rdwr (crypt_ok (L.v h29 h30 h31) (by rw [h29, h30, h31, h28]; exact X) ci))
    fun s' ⟨co, rd, wr, _⟩ => ⟨V, h29, h30, h31, h20, h19, h22, h23, co.env, ?_⟩
  have := ci.data.ok.of_eq rd wr
  rw [h30, h31] at this
  exact this

theorem di_textAbsorb [VG.Proof.Gcm.PPC64LE.GhashLaw] {s : State} (h : DI c st w x sp D N A T s) :
    WP isa textAbsorb s (DI c st w x sp D N A T) := by
  obtain ⟨V, h29, h30, h31, h28, h20, h19, h22, h23, he, hd, hx, hdx⟩ := h
  refine WP.mono (WP.with_rdwr (textAbsorb_ok (L.v h29 h30 h31) (a := List.replicate (A.toNat % 16) 0)
    (ct := List.replicate T.toNat 0) he rfl (by rw [h20, h19, h30, h31]; exact hd.ok) (by simp [h22])
    (by simp [h23]))) fun s' ⟨ta, rd, wr, _⟩ => ⟨V, h29, h30, h31, h28, h20, h19, h22, h23, ta.env,
      hd.of_eq rd wr, by rw [wr]; exact hx, hdx⟩

theorem ta_textAbsorb [VG.Proof.Gcm.PPC64LE.GhashLaw] {s : State} (h : TA c st w sp D N A T s) :
    WP isa textAbsorb s fun s' => s'.gpr .r31 = w ∧ s'.sp = sp := by
  obtain ⟨V, h29, h30, h31, h20, h19, h22, h23, he, hd⟩ := h
  exact WP.mono (textAbsorb_ok (L.v h29 h30 h31) (a := List.replicate (A.toNat % 16) 0)
    (ct := List.replicate T.toNat 0) he rfl (by rw [h20, h19, h30, h31]; exact hd) (by simp [h22])
    (by simp [h23])) fun s' ta => ⟨(ta.env.fr _ (by decide)).trans h31, ta.env.sp⟩

end

/-- The invariant of the entry, from the public arguments of `σ`. -/
abbrev SCI (σ : State) (s : State) : Prop :=
  streamCryptPre s ∧ s.gpr .r3 = σ.gpr .r3 ∧ s.gpr .r4 = σ.gpr .r4 ∧ s.gpr .r5 = σ.gpr .r5 ∧
    s.gpr .r6 = σ.gpr .r6 ∧ s.gpr .r7 = σ.gpr .r7 ∧ s.gpr .r8 = σ.gpr .r8 ∧ s.gpr .r9 = σ.gpr .r9 ∧
    s.gpr .r10 = σ.gpr .r10 ∧ s.sp = σ.sp

theorem sci_of {σ₁ σ₂ : State} (h₁ : streamCryptPre σ₁) (h₂ : streamCryptPre σ₂) (hq : streamCryptPub σ₁ σ₂) :
    SCI σ₁ σ₁ ∧ SCI σ₁ σ₂ := by
  obtain ⟨q3, q4, q5, q6, q7, q8, q9, q10, qsp⟩ := hq
  exact ⟨⟨h₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨h₂, q3.symm, q4.symm, q5.symm, q6.symm, q7.symm, q8.symm, q9.symm, q10.symm, qsp.symm⟩⟩

theorem sci_DI {σ s : State} (h : SCI σ s) :
    WP isa (.block cryptEntry) s (DI (σ.gpr .r3) (σ.gpr .r4) (σ.gpr .r9) (σ.gpr .r10) σ.sp (σ.gpr .r7)
      (σ.gpr .r8) (σ.gpr .r5) (σ.gpr .r6)) := by
  obtain ⟨hs, e3, e4, e5, e6, e7, e8, e9, e10, esp⟩ := h
  have := sc_DI hs
  rw [e3, e4, e5, e6, e7, e8, e9, e10, esp] at this
  exact this

theorem streamEncrypt_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    ConstantTime isa streamEncryptPPC64LE.pre streamEncryptPPC64LE.pub streamEncrypt := by
  refine ct_of fun σ₁ σ₂ h₁ h₂ hq => ?_
  have h₁' : streamCryptPre σ₁ := h₁
  have L := scLay h₁'
  have X := scX h₁'
  obtain ⟨i₁, i₂⟩ := sci_of h₁' h₂ hq
  refine ⟨SCI σ₁, i₁, i₂, ?_⟩
  refine CT.seq (J := CI (σ₁.gpr .r3) (σ₁.gpr .r4) (σ₁.gpr .r9) (σ₁.gpr .r10) σ₁.sp (σ₁.gpr .r7)
    (σ₁.gpr .r8) (σ₁.gpr .r5) (σ₁.gpr .r6)) ?_
    (fun s h => WP.block_append (WP.mono (sci_DI h) fun _ h' => di_textArgs h')) ?_
  · obtain ⟨_, hc⟩ := cryptEntryArgs_taint
    exact CT.taintEq _ σ₁.gpr σ₁.sp (fun s ⟨_, e3, e4, e5, e6, e7, e8, e9, e10, esp⟩ =>
      ⟨esp, by simp [e3, e4, e5, e6, e7, e8, e9, e10]⟩) hc
  refine CT.seq ((crypt_ct L X).mono fun _ h => ci_cr h) (fun _ h => ci_crypt L X h) ?_
  refine CT.seq (J := fun s => s.gpr .r31 = σ₁.gpr .r9 ∧ s.sp = σ₁.sp) (textAbsorb_ct L)
    (fun _ h => ta_textAbsorb L h) ?_
  obtain ⟨_, hc⟩ := restore_taint
  exact CT.taintEq _ (fun _ => σ₁.gpr .r9) σ₁.sp (fun s ⟨e31, esp⟩ => ⟨esp, by simp [e31]⟩) hc

theorem streamDecrypt_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    ConstantTime isa streamDecryptPPC64LE.pre streamDecryptPPC64LE.pub streamDecrypt := by
  refine ct_of fun σ₁ σ₂ h₁ h₂ hq => ?_
  have h₁' : streamCryptPre σ₁ := h₁
  have L := scLay h₁'
  have X := scX h₁'
  obtain ⟨i₁, i₂⟩ := sci_of h₁' h₂ hq
  refine ⟨SCI σ₁, i₁, i₂, ?_⟩
  refine CT.seq (J := DI (σ₁.gpr .r3) (σ₁.gpr .r4) (σ₁.gpr .r9) (σ₁.gpr .r10) σ₁.sp (σ₁.gpr .r7)
    (σ₁.gpr .r8) (σ₁.gpr .r5) (σ₁.gpr .r6)) ?_ (fun s h => sci_DI h) ?_
  · obtain ⟨_, hc⟩ := cryptEntry_taint
    exact CT.taintEq _ σ₁.gpr σ₁.sp (fun s ⟨_, e3, e4, e5, e6, e7, e8, e9, e10, esp⟩ =>
      ⟨esp, by simp [e3, e4, e5, e6, e7, e8, e9, e10]⟩) hc
  refine CT.seq ((textAbsorb_ct L).mono fun _ h => di_ta h) (fun _ h => di_textAbsorb L h) ?_
  refine CT.seq ?_ (fun _ h => di_textArgs h) ?_
  · obtain ⟨_, hc⟩ := textArgs_taint
    refine CT.taint _ (fun s₁ s₂ ⟨_, _, _, _, _, a20, a19, _, a23, e₁, _⟩
      ⟨_, _, _, _, _, b20, b19, _, b23, e₂, _⟩ => ⟨e₁.sp.trans e₂.sp.symm, fun r hr => ?_⟩) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [e₁.fr _ (by decide), e₂.fr _ (by decide), a19, b19]
    · rw [e₁.fr _ (by decide), e₂.fr _ (by decide), a20, b20]
    · rw [e₁.fr _ (by decide), e₂.fr _ (by decide), a23, b23]
  refine CT.seq ((crypt_ct L X).mono fun _ h => ci_cr h) (fun _ h => ci_crypt L X h) ?_
  obtain ⟨_, hc⟩ := restore_taint
  exact CT.taintEq _ (fun _ => σ₁.gpr .r9) σ₁.sp (fun s h => ⟨(ta_exit h).2, by simp [(ta_exit h).1]⟩) hc

end VG.Proof.Sm4Gcm.PPC64LE

end

end

/-! ### `Sm4Gcm.PPC64LE.Verified`, which only this module used -/

section

/-!
# SM4-GCM on PPC64LE: `Verified`

Untrusted: everything here is checked by Lean. Correctness and constant time,
a state satisfying each precondition, and the shared contracts of
`Spec/Sm4/Gcm/Contract.lean` with AES-GCM's working space (36 doublewords)
and SM4's (`sm4`, 408) as the last two arguments (`scratch2`; with no
stack: the code calls nothing, and each function saves the link register in
`W`).
-/

@[expose] public section

namespace VG.Proof.Sm4Gcm.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4Gcm.PPC64LE

/-- The shared contract of `sig`, with AES-GCM's working space `nm` and
SM4's `sm4` as two more arguments, whatever they hold. -/
abbrev scratch2 (sig : Sig) (nm : String) (pre : Curry (sig.words PPC64LE.abi.ptrBits) (Mem → Prop))
    (post : sig.Post PPC64LE.abi.ptrBits)
    (leak : Option (Curry (sig.words PPC64LE.abi.ptrBits) (Mem → List Nat)) := none) : Contract isa :=
  Sig.scratchContract PPC64LE.abi (sig.withScratch nm .u64 36) "sm4" .u64 408
    (Curry.withScratch PPC64LE.abi.ptrBits nm .u64 36 sig.params pre)
    (Curry.withScratch PPC64LE.abi.ptrBits nm .u64 36 sig.params post) true 0
    (leak.map (Curry.withScratch PPC64LE.abi.ptrBits nm .u64 36 sig.params))

theorem init_correct (s : State) (hs : initPPC64LE.pre s) :
    ∃ t s', Exec isa init s t s' ∧ abiPreserved s s' ∧ initPPC64LE.post s s' :=
  init_wp hs

theorem streamEncrypt_correct [VG.Proof.Gcm.PPC64LE.GhashLaw] (s : State) (hs : streamEncryptPPC64LE.pre s) :
    ∃ t s', Exec isa streamEncrypt s t s' ∧ abiPreserved s s' ∧ streamEncryptPPC64LE.post s s' :=
  streamEncrypt_wp hs

theorem streamDecrypt_correct [VG.Proof.Gcm.PPC64LE.GhashLaw] (s : State) (hs : streamDecryptPPC64LE.pre s) :
    ∃ t s', Exec isa streamDecrypt s t s' ∧ abiPreserved s s' ∧ streamDecryptPPC64LE.post s s' :=
  streamDecrypt_wp hs

theorem streamFinish_correct [VG.Proof.Gcm.PPC64LE.GhashLaw] (s : State) (hs : streamFinishPPC64LE.pre s) :
    ∃ t s', Exec isa streamFinish s t s' ∧ abiPreserved s s' ∧ streamFinishPPC64LE.post s s' :=
  streamFinish_wp hs

theorem streamVerify_correct [VG.Proof.Gcm.PPC64LE.GhashLaw] (s : State) (hs : streamVerifyPPC64LE.pre s) :
    ∃ t s', Exec isa streamVerify s t s' ∧ abiPreserved s s' ∧ streamVerifyPPC64LE.post s s' :=
  streamVerify_wp hs

theorem seal_correct [VG.Proof.Gcm.PPC64LE.GhashLaw] (s : State) (hs : sealPPC64LE.pre s) :
    ∃ t s', Exec isa «seal» s t s' ∧ abiPreserved s s' ∧ sealPPC64LE.post s s' :=
  seal_wp hs

theorem open_correct [VG.Proof.Gcm.PPC64LE.GhashLaw] (s : State) (hs : openPPC64LE.pre s) :
    ∃ t s', Exec isa «open» s t s' ∧ abiPreserved s s' ∧ openPPC64LE.post s s' :=
  open_wp hs

/-! ## States satisfying the preconditions (with empty buffers) -/

def initSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x4000 | .r6 => 0x6000 | _ => 0
  lr := 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 256⟩, ⟨0x4000, 288⟩, ⟨0x6000, 3264⟩]

def streamCryptSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x3000 | .r7 => 0x2000 | .r9 => 0x4000 | .r10 => 0x6000 | _ => 0
  lr := 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 256⟩]
  wr := [⟨0x3000, 80⟩, ⟨0x2000, 0⟩, ⟨0x4000, 288⟩, ⟨0x6000, 3264⟩]

def finSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x3000 | .r7 => 0x5000 | .r8 => 0x4000 | .r9 => 0x6000 | _ => 0
  lr := 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 256⟩]
  wr := [⟨0x3000, 80⟩, ⟨0x5000, 16⟩, ⟨0x4000, 288⟩, ⟨0x6000, 3264⟩]

def verSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x3000 | .r7 => 0x5000 | .r9 => 0x4000 | .r10 => 0x6000 | _ => 0
  lr := 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 256⟩, ⟨0x5000, 0⟩]
  wr := [⟨0x3000, 80⟩, ⟨0x4000, 288⟩, ⟨0x6000, 3264⟩]

/-! ## The shared contracts -/

theorem init_verified :
    Verified PPC64LE.target init (scratch2 Spec.Sm4.Gcm.initSig "scratch" (Curry.const (fun _ => True) _)
      (Spec.Sm4.Gcm.initPost PPC64LE.abi.ptrBits)) :=
  Verified.of_correct init_correct init_ct (by
    sig_implies [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.initSig,
      Spec.Sm4.Gcm.initPost, initPPC64LE, PPC64LE.abi, PPC64LE.argRegs] [initSat] using initSat)

theorem streamEncrypt_verified [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target streamEncrypt (scratch2 Spec.Sm4.Gcm.streamCryptSig "scratch"
      (Curry.const (fun _ => True) _) (Spec.Sm4.Gcm.streamEncryptPost PPC64LE.abi.ptrBits)) :=
  Verified.of_correct streamEncrypt_correct streamEncrypt_ct (by
    sig_implies [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.streamCryptSig,
      Spec.Sm4.Gcm.streamEncryptPost, streamEncryptPPC64LE, streamCryptPre, streamCryptPub, PPC64LE.abi,
      PPC64LE.argRegs] [streamCryptSat] using streamCryptSat)

theorem streamDecrypt_verified [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target streamDecrypt (scratch2 Spec.Sm4.Gcm.streamCryptSig "scratch"
      (Curry.const (fun _ => True) _) (Spec.Sm4.Gcm.streamDecryptPost PPC64LE.abi.ptrBits)) :=
  Verified.of_correct streamDecrypt_correct streamDecrypt_ct (by
    sig_implies [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.streamCryptSig,
      Spec.Sm4.Gcm.streamDecryptPost, streamDecryptPPC64LE, streamCryptPre, streamCryptPub, PPC64LE.abi,
      PPC64LE.argRegs] [streamCryptSat] using streamCryptSat)

theorem streamFinish_verified [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target streamFinish (scratch2 Spec.Sm4.Gcm.streamFinishSig "work"
      (Curry.const (fun _ => True) _) (Spec.Sm4.Gcm.streamFinishPost PPC64LE.abi.ptrBits)) :=
  Verified.of_correct streamFinish_correct streamFinish_ct (by
    sig_implies [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.streamFinishSig,
      Spec.Sm4.Gcm.streamFinishPost, streamFinishPPC64LE, finPre, PPC64LE.abi, PPC64LE.argRegs]
      [finSat] using finSat)

theorem streamVerify_verified [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target streamVerify (scratch2 Spec.Sm4.Gcm.streamVerifySig "work"
      (Curry.const (fun _ => True) _) (Spec.Sm4.Gcm.streamVerifyPost PPC64LE.abi.ptrBits)) :=
  Verified.of_correct streamVerify_correct streamVerify_ct (by
    sig_implies [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.streamVerifySig,
      Spec.Sm4.Gcm.streamVerifyPost, streamVerifyPPC64LE, verPre, PPC64LE.abi, PPC64LE.argRegs]
      [verSat] using verSat)

/-- The working space at `0x6000` and SM4's at `0x7000`, the stack arguments. -/
def sealSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r6 => 0x3000 | .r8 => 0x2800 | .r10 => 0x5000 | _ => 0
  lr := 0
  sp := 0x9000
  mem a := bif Nat.beq a.toNat 0x9061 then 0x60 else bif Nat.beq a.toNat 0x9069 then 0x70 else 0
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x9060, 16⟩]
  wr := [⟨0x2800, 0⟩, ⟨0x5000, 16⟩, ⟨0x6000, 288⟩, ⟨0x7000, 3264⟩]

theorem seal_verified [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target «seal» (scratch2 Spec.Sm4.Gcm.sealSig "work" (Curry.const (fun _ => True) _)
      (Spec.Sm4.Gcm.sealPost PPC64LE.abi.ptrBits)) :=
  Verified.of_correct seal_correct seal_ct (by
    sig_implies [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.sealSig,
      Spec.Sm4.Gcm.sealPost, sealPPC64LE, sealPre, onePub, args, PPC64LE.abi, PPC64LE.argRegs,
      stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
      [sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sealSat)

/-- `tag_len` 0, the working space at `0x6000` and SM4's at `0x7000`, the stack arguments. -/
def openSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r6 => 0x3000 | .r8 => 0x2800 | .r10 => 0x5000 | _ => 0
  lr := 0
  sp := 0x9000
  mem a := bif Nat.beq a.toNat 0x9069 then 0x60 else bif Nat.beq a.toNat 0x9071 then 0x70 else 0
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x5000, 0⟩, ⟨0x9060, 24⟩]
  wr := [⟨0x2800, 0⟩, ⟨0x6000, 288⟩, ⟨0x7000, 3264⟩]

/-- The leak `open` may have: whether it succeeds. -/
theorem leak_bool {a b : Bool} (h : [if a = true then 1 else 0] = [if b = true then 1 else 0]) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The postconditions match on `openResult`; the result is the low 32 bits
of `r3`; and `open`'s public data include its leak, whether it succeeds. -/
theorem open_verified [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target «open» (scratch2 Spec.Sm4.Gcm.openSig "work" (Curry.const (fun _ => True) _)
      (Spec.Sm4.Gcm.openPost PPC64LE.abi.ptrBits) (some (Spec.Sm4.Gcm.openLeak PPC64LE.abi.ptrBits))) :=
  Verified.of_correct open_correct open_ct
    { pre := by
        sig_implies_pre [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.openSig,
          openPPC64LE, openPre, onePub, args, PPC64LE.abi, PPC64LE.argRegs,
          stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
      post := by
        intro s s' _ h
        sig_eval [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.openSig,
          Spec.Sm4.Gcm.openPost, PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range,
          List.range.loop]
        simp only [openPPC64LE] at h
        exact h
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.openSig,
          Spec.Sm4.Gcm.openLeak, openPPC64LE, openPre, onePub, args, PPC64LE.abi, PPC64LE.argRegs, stackArg,
          stackArgAddr, List.getD, List.range, List.range.loop] at h
        obtain ⟨hsp, hl, h3, h4, h5, h6, h7, h8, h9, h10, a0, a1, a2⟩ := h
        refine ⟨⟨h3, h4, h5, h6, h7, h8, h9, h10, hsp, fun i hi => ?_⟩, leak_bool hl⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega_using [hi]) with rfl | rfl | rfl
        · exact a0
        · exact a1
        · exact a2
      sat := by
        sig_implies_sat [scratch2, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Sm4.Gcm.openSig,
          openPPC64LE, openPre, onePub, args, PPC64LE.abi, PPC64LE.argRegs,
          stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
          [openSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openSat }

end VG.Proof.Sm4Gcm.PPC64LE

end

end

/-! ### `Sm4Gcm.PPC64LE.Scratch`, which only this module used -/

section

/-!
# SM4-GCM on PPC64LE: two working spaces

Untrusted: everything here is checked by Lean. The functions keep AES-GCM's
working space and SM4's each in a frame of their own (a frame is less than
a page, too small for both): around the code, proved with both as its last
two arguments, a frame allocates SM4's, and around that frame another
allocates AES-GCM's. Each frame needs the contract of the code inside it to
read the memory on entry only within the function's buffers; the inner
frame's contract has AES-GCM's working space as one more argument, which
it ignores (`Curry.withScratch`), and stays local (`local_withScratch`,
`leakLocal_withScratch`).
-/

@[expose] public section

namespace VG.Proof.Sm4Gcm.PPC64LE

open VG

/-- A function of the arguments and the memory on entry that reads the
memory only within the buffers does so too taking one more array argument,
last, which it ignores. -/
theorem local_withScratch {α : Type} {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat)
    {f : Curry (sig.words pb) (Mem → α)} {R : α → α → Prop}
    (h : ∀ vs m₁ m₂, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      R (Curry.apply (sig.words pb) f vs m₁) (Curry.apply (sig.words pb) f vs m₂)) :
    ∀ vs m₁ m₂, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      R (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) vs m₁)
        (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) vs m₂) := by
  intro vs m₁ m₂ hl hb
  rw [Sig.words_withScratch, List.length_append, List.length_singleton] at hl
  obtain ⟨vs', x, rfl⟩ : ∃ vs' x, vs = vs' ++ [x] := by
    rcases List.eq_nil_or_concat vs with h0 | ⟨L, b, rfl⟩
    · subst h0; simp at hl
    · exact ⟨L, b, List.concat_eq_append ..⟩
  have hl' : vs'.length = (sig.words pb).length := by
    rw [List.length_append, List.length_singleton] at hl; omega_using [hl]
  show R (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) (vs' ++ [x]) m₁)
    (Curry.apply _ (Curry.withScratch pb nm e n sig.params f) (vs' ++ [x]) m₂)
  rw [Curry.apply_withScratch pb nm e n sig.params f vs' x hl']
  refine h vs' m₁ m₂ hl' fun b hb' => hb b ?_
  show b ∈ Sig.bufs (sig.params ++ [((nm, .array true e n) : String × Param)]) (vs' ++ [x])
  rw [Sig.bufs_append_array pb nm e n x sig.params vs' hl']
  exact List.mem_append_left _ hb'

/-- `local_withScratch`, for a precondition. -/
theorem pre_withScratch {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat)
    {pre : Curry (sig.words pb) (Mem → Prop)}
    (h : ∀ vs m₁ m₂, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words pb) pre vs m₁ → Curry.apply (sig.words pb) pre vs m₂) :
    ∀ vs m₁ m₂, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ (Curry.withScratch pb nm e n sig.params pre) vs m₁ →
        Curry.apply _ (Curry.withScratch pb nm e n sig.params pre) vs m₂ :=
  local_withScratch nm e n (R := fun P Q => P → Q) h

/-- `local_withScratch`, for a postcondition. -/
theorem post_withScratch {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat) {post : sig.Post pb}
    (h : ∀ vs m₁ m₂ m' r, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words pb) post vs m₁ m' r → Curry.apply (sig.words pb) post vs m₂ m' r) :
    ∀ vs m₁ m₂ m' r, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m₁ m' r →
        Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m₂ m' r :=
  fun vs m₁ m₂ m' r hl hb => local_withScratch nm e n
    (R := fun (P Q : Mem → BitVec (sig.retBits pb) → Prop) => ∀ m' r, P m' r → Q m' r)
    (fun vs m₁ m₂ hl hb m' r => h vs m₁ m₂ m' r hl hb) vs m₁ m₂ hl hb m' r

/-- A postcondition that reads the memory on return only within the buffers
still does, taking one more array argument. -/
theorem postOut_withScratch {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat) {post : sig.Post pb}
    (h : ∀ vs m m₁ m₂ r, vs.length = (sig.words pb).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words pb) post vs m m₁ r → Curry.apply (sig.words pb) post vs m m₂ r) :
    ∀ vs m m₁ m₂ r, vs.length = ((sig.withScratch nm e n).words pb).length →
      (∀ b ∈ Sig.bufs (sig.withScratch nm e n).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m m₁ r →
        Curry.apply _ (Curry.withScratch pb nm e n sig.params post) vs m m₂ r := by
  intro vs m m₁ m₂ r hl hb
  rw [Sig.words_withScratch, List.length_append, List.length_singleton] at hl
  obtain ⟨vs', x, rfl⟩ : ∃ vs' x, vs = vs' ++ [x] := by
    rcases List.eq_nil_or_concat vs with h0 | ⟨L, b, rfl⟩
    · subst h0; simp at hl
    · exact ⟨L, b, List.concat_eq_append ..⟩
  have hl' : vs'.length = (sig.words pb).length := by
    rw [List.length_append, List.length_singleton] at hl; omega_using [hl]
  show Curry.apply _ (Curry.withScratch pb nm e n sig.params post) (vs' ++ [x]) m m₁ r →
    Curry.apply _ (Curry.withScratch pb nm e n sig.params post) (vs' ++ [x]) m m₂ r
  rw [Curry.apply_withScratch pb nm e n sig.params post vs' x hl']
  refine h vs' m m₁ m₂ r hl' fun b hb' => hb b ?_
  show b ∈ Sig.bufs (sig.params ++ [((nm, .array true e n) : String × Param)]) (vs' ++ [x])
  rw [Sig.bufs_append_array pb nm e n x sig.params vs' hl']
  exact List.mem_append_left _ hb'

/-- A leak local within the buffers stays local taking one more array argument. -/
theorem leakLocal_withScratch {pb : Nat} {sig : Sig} (nm : String) (e : Elem) (n : Nat)
    {leak : Option (Curry (sig.words pb) (Mem → List Nat))} (h : Sig.LeakLocal pb sig leak) :
    Sig.LeakLocal pb (sig.withScratch nm e n) (leak.map (Curry.withScratch pb nm e n sig.params)) := by
  cases leak with
  | none => trivial
  | some f => exact local_withScratch nm e n (R := Eq) h

end VG.Proof.Sm4Gcm.PPC64LE

end

end

/-!
# SM4-GCM on PPC64LE, with its working spaces on the stack

Each function runs its code, proved with AES-GCM's working space and SM4's
as its last two arguments (`Verified.lean`), in two frames: the inner one
allocates SM4's (3296 bytes), the outer one AES-GCM's (320 bytes), each
less than a page (`Verified.stackScratch`). The inner frame's contract is
the function's with AES-GCM's working space as one more argument, which the
pre- and postcondition ignore (`Scratch.lean`). For `seal` and `open`, whose
working spaces arrive on the stack, each frame also copies the stack
arguments before them (`Verified.stackScratchArgs`): 400 and 3376 bytes for
`seal`, 400 and 3392 for `open`.
-/

@[expose] public section

namespace VG.Proof.Sm4Gcm.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4Gcm.PPC64LE

/-! ## `init` -/

def initInnerSat : State := { initSat with wr := [⟨0x2000, 256⟩, ⟨0x4000, 288⟩] }

theorem initInnerSat_pre : ∃ s, ((Spec.Sm4.Gcm.initSig.withScratch "scratch" .u64 36).contract PPC64LE.abi
    (Curry.withScratch PPC64LE.abi.ptrBits "scratch" .u64 36 Spec.Sm4.Gcm.initSig.params
      (Curry.const (fun _ => True) _))
    (Curry.withScratch PPC64LE.abi.ptrBits "scratch" .u64 36 Spec.Sm4.Gcm.initSig.params
      (Spec.Sm4.Gcm.initPost PPC64LE.abi.ptrBits)) true (0 + 3296)).pre s := by
  implies_sat [Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.initSig, Spec.Sm4.Gcm.initPost,
    PPC64LE.abi, PPC64LE.argRegs] [initInnerSat, initSat] using initInnerSat

def initFrameSat : State := { initSat with wr := [⟨0x2000, 256⟩] }

theorem initFrameSat_pre : ∃ s, (Spec.Sm4.Gcm.initContract PPC64LE.abi 3616).pre s := by
  implies_sat [Spec.Sm4.Gcm.initContract, Spec.Sm4.Gcm.initSig, Spec.Sm4.Gcm.initPost, PPC64LE.abi,
    PPC64LE.argRegs] [initFrameSat, initSat] using initFrameSat

theorem init_framed :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 320 .r5
      (Impl.StackScratch.PPC64LE.withStackScratch 3296 .r6 init))
      (Spec.Sm4.Gcm.initContract PPC64LE.abi 3616) :=
  PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.initSig) (nm := "scratch") (e := .u64) (n := 36)
    (pre := Curry.const (fun _ => True) _) (post := Spec.Sm4.Gcm.initPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 3296) (bytes := 320)
    (PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.initSig.withScratch "scratch" .u64 36) (nm := "sm4")
      (e := .u64) (n := 408) (wa := true) (stack := 0) (bytes := 3296) init_verified (by decide) (by decide)
      (pre_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.pre_local _ _))
      (post_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.initPost_local _))
      (fun vs m m₁ m₂ r hl _ => postOut_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.initPostOut_local _) vs m m₁ m₂ r hl) initInnerSat_pre)
    (by decide) (by decide) (Proof.Sm4Gcm.pre_local _ _) (Proof.Sm4Gcm.initPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4Gcm.initPostOut_local _ vs m m₁ m₂ r hl) initFrameSat_pre

/-! ## `stream_encrypt` -/

def streamEncryptInnerSat : State := { streamCryptSat with wr := [⟨0x3000, 80⟩, ⟨0x2000, 0⟩, ⟨0x4000, 288⟩] }

theorem streamEncryptInnerSat_pre : ∃ s, ((Spec.Sm4.Gcm.streamCryptSig.withScratch "scratch" .u64 36).contract PPC64LE.abi
    (Curry.withScratch PPC64LE.abi.ptrBits "scratch" .u64 36 Spec.Sm4.Gcm.streamCryptSig.params (Curry.const (fun _ => True) _))
    (Curry.withScratch PPC64LE.abi.ptrBits "scratch" .u64 36 Spec.Sm4.Gcm.streamCryptSig.params (Spec.Sm4.Gcm.streamEncryptPost PPC64LE.abi.ptrBits)) true
    (0 + 3296)).pre s := by
  implies_sat [Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.streamCryptSig, Spec.Sm4.Gcm.streamEncryptPost, PPC64LE.abi, PPC64LE.argRegs]
    [streamEncryptInnerSat, streamCryptSat] using streamEncryptInnerSat

def streamEncryptFrameSat : State := { streamCryptSat with wr := [⟨0x3000, 80⟩, ⟨0x2000, 0⟩] }

theorem streamEncryptFrameSat_pre : ∃ s, (Spec.Sm4.Gcm.streamCryptSig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamEncryptPost PPC64LE.abi.ptrBits)
    (writeArgs := true) (stack := 3616)).pre s := by
  implies_sat [Spec.Sm4.Gcm.streamCryptSig, Spec.Sm4.Gcm.streamEncryptPost, PPC64LE.abi, PPC64LE.argRegs] [streamEncryptFrameSat, streamCryptSat] using streamEncryptFrameSat

theorem streamEncrypt_framed [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9
      (Impl.StackScratch.PPC64LE.withStackScratch 3296 .r10 streamEncrypt))
      (Spec.Sm4.Gcm.streamCryptSig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamEncryptPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := 3616)) :=
  PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamCryptSig) (nm := "scratch") (e := .u64) (n := 36)
    (pre := Curry.const (fun _ => True) _) (post := Spec.Sm4.Gcm.streamEncryptPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 3296) (bytes := 320)
    (PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamCryptSig.withScratch "scratch" .u64 36) (nm := "sm4")
      (e := .u64) (n := 408) (wa := true) (stack := 0) (bytes := 3296) streamEncrypt_verified (by decide) (by decide)
      (pre_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.pre_local _ _))
      (post_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.streamEncryptPost_local _))
      (fun vs m m₁ m₂ r hl _ => postOut_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.streamEncryptPostOut_local _) vs m m₁ m₂ r hl) streamEncryptInnerSat_pre)
    (by decide) (by decide) (Proof.Sm4Gcm.pre_local _ _) (Proof.Sm4Gcm.streamEncryptPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4Gcm.streamEncryptPostOut_local _ vs m m₁ m₂ r hl) streamEncryptFrameSat_pre

/-! ## `stream_decrypt` -/

def streamDecryptInnerSat : State := { streamCryptSat with wr := [⟨0x3000, 80⟩, ⟨0x2000, 0⟩, ⟨0x4000, 288⟩] }

theorem streamDecryptInnerSat_pre : ∃ s, ((Spec.Sm4.Gcm.streamCryptSig.withScratch "scratch" .u64 36).contract PPC64LE.abi
    (Curry.withScratch PPC64LE.abi.ptrBits "scratch" .u64 36 Spec.Sm4.Gcm.streamCryptSig.params (Curry.const (fun _ => True) _))
    (Curry.withScratch PPC64LE.abi.ptrBits "scratch" .u64 36 Spec.Sm4.Gcm.streamCryptSig.params (Spec.Sm4.Gcm.streamDecryptPost PPC64LE.abi.ptrBits)) true
    (0 + 3296)).pre s := by
  implies_sat [Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.streamCryptSig, Spec.Sm4.Gcm.streamDecryptPost, PPC64LE.abi, PPC64LE.argRegs]
    [streamDecryptInnerSat, streamCryptSat] using streamDecryptInnerSat

def streamDecryptFrameSat : State := { streamCryptSat with wr := [⟨0x3000, 80⟩, ⟨0x2000, 0⟩] }

theorem streamDecryptFrameSat_pre : ∃ s, (Spec.Sm4.Gcm.streamCryptSig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamDecryptPost PPC64LE.abi.ptrBits)
    (writeArgs := true) (stack := 3616)).pre s := by
  implies_sat [Spec.Sm4.Gcm.streamCryptSig, Spec.Sm4.Gcm.streamDecryptPost, PPC64LE.abi, PPC64LE.argRegs] [streamDecryptFrameSat, streamCryptSat] using streamDecryptFrameSat

theorem streamDecrypt_framed [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9
      (Impl.StackScratch.PPC64LE.withStackScratch 3296 .r10 streamDecrypt))
      (Spec.Sm4.Gcm.streamCryptSig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamDecryptPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := 3616)) :=
  PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamCryptSig) (nm := "scratch") (e := .u64) (n := 36)
    (pre := Curry.const (fun _ => True) _) (post := Spec.Sm4.Gcm.streamDecryptPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 3296) (bytes := 320)
    (PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamCryptSig.withScratch "scratch" .u64 36) (nm := "sm4")
      (e := .u64) (n := 408) (wa := true) (stack := 0) (bytes := 3296) streamDecrypt_verified (by decide) (by decide)
      (pre_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.pre_local _ _))
      (post_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.streamDecryptPost_local _))
      (fun vs m m₁ m₂ r hl _ => postOut_withScratch "scratch" .u64 36 (Proof.Sm4Gcm.streamDecryptPostOut_local _) vs m m₁ m₂ r hl) streamDecryptInnerSat_pre)
    (by decide) (by decide) (Proof.Sm4Gcm.pre_local _ _) (Proof.Sm4Gcm.streamDecryptPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4Gcm.streamDecryptPostOut_local _ vs m m₁ m₂ r hl) streamDecryptFrameSat_pre

/-! ## `stream_finish` -/

def streamFinishInnerSat : State := { finSat with wr := [⟨0x3000, 80⟩, ⟨0x5000, 16⟩, ⟨0x4000, 288⟩] }

theorem streamFinishInnerSat_pre : ∃ s, ((Spec.Sm4.Gcm.streamFinishSig.withScratch "work" .u64 36).contract PPC64LE.abi
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.streamFinishSig.params (Curry.const (fun _ => True) _))
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.streamFinishSig.params (Spec.Sm4.Gcm.streamFinishPost PPC64LE.abi.ptrBits)) true
    (0 + 3296)).pre s := by
  implies_sat [Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.streamFinishSig, Spec.Sm4.Gcm.streamFinishPost, PPC64LE.abi, PPC64LE.argRegs]
    [streamFinishInnerSat, finSat] using streamFinishInnerSat

def streamFinishFrameSat : State := { finSat with wr := [⟨0x3000, 80⟩, ⟨0x5000, 16⟩] }

theorem streamFinishFrameSat_pre : ∃ s, (Spec.Sm4.Gcm.streamFinishSig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamFinishPost PPC64LE.abi.ptrBits)
    (writeArgs := true) (stack := 3616)).pre s := by
  implies_sat [Spec.Sm4.Gcm.streamFinishSig, Spec.Sm4.Gcm.streamFinishPost, PPC64LE.abi, PPC64LE.argRegs] [streamFinishFrameSat, finSat] using streamFinishFrameSat

theorem streamFinish_framed [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 320 .r8
      (Impl.StackScratch.PPC64LE.withStackScratch 3296 .r9 streamFinish))
      (Spec.Sm4.Gcm.streamFinishSig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamFinishPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := 3616)) :=
  PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamFinishSig) (nm := "work") (e := .u64) (n := 36)
    (pre := Curry.const (fun _ => True) _) (post := Spec.Sm4.Gcm.streamFinishPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 3296) (bytes := 320)
    (PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamFinishSig.withScratch "work" .u64 36) (nm := "sm4")
      (e := .u64) (n := 408) (wa := true) (stack := 0) (bytes := 3296) streamFinish_verified (by decide) (by decide)
      (pre_withScratch "work" .u64 36 (Proof.Sm4Gcm.pre_local _ _))
      (post_withScratch "work" .u64 36 (Proof.Sm4Gcm.streamFinishPost_local _))
      (fun vs m m₁ m₂ r hl _ => postOut_withScratch "work" .u64 36 (Proof.Sm4Gcm.streamFinishPostOut_local _) vs m m₁ m₂ r hl) streamFinishInnerSat_pre)
    (by decide) (by decide) (Proof.Sm4Gcm.pre_local _ _) (Proof.Sm4Gcm.streamFinishPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4Gcm.streamFinishPostOut_local _ vs m m₁ m₂ r hl) streamFinishFrameSat_pre

/-! ## `stream_verify` -/

def streamVerifyInnerSat : State := { verSat with wr := [⟨0x3000, 80⟩, ⟨0x4000, 288⟩] }

theorem streamVerifyInnerSat_pre : ∃ s, ((Spec.Sm4.Gcm.streamVerifySig.withScratch "work" .u64 36).contract PPC64LE.abi
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.streamVerifySig.params (Curry.const (fun _ => True) _))
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.streamVerifySig.params (Spec.Sm4.Gcm.streamVerifyPost PPC64LE.abi.ptrBits)) true
    (0 + 3296)).pre s := by
  implies_sat [Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.streamVerifySig, Spec.Sm4.Gcm.streamVerifyPost, PPC64LE.abi, PPC64LE.argRegs]
    [streamVerifyInnerSat, verSat] using streamVerifyInnerSat

def streamVerifyFrameSat : State := { verSat with wr := [⟨0x3000, 80⟩] }

theorem streamVerifyFrameSat_pre : ∃ s, (Spec.Sm4.Gcm.streamVerifySig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamVerifyPost PPC64LE.abi.ptrBits)
    (writeArgs := true) (stack := 3616)).pre s := by
  implies_sat [Spec.Sm4.Gcm.streamVerifySig, Spec.Sm4.Gcm.streamVerifyPost, PPC64LE.abi, PPC64LE.argRegs] [streamVerifyFrameSat, verSat] using streamVerifyFrameSat

theorem streamVerify_framed [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9
      (Impl.StackScratch.PPC64LE.withStackScratch 3296 .r10 streamVerify))
      (Spec.Sm4.Gcm.streamVerifySig.contract PPC64LE.abi (post := Spec.Sm4.Gcm.streamVerifyPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := 3616)) :=
  PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamVerifySig) (nm := "work") (e := .u64) (n := 36)
    (pre := Curry.const (fun _ => True) _) (post := Spec.Sm4.Gcm.streamVerifyPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 3296) (bytes := 320)
    (PPC64LE.Verified.stackScratch (sig := Spec.Sm4.Gcm.streamVerifySig.withScratch "work" .u64 36) (nm := "sm4")
      (e := .u64) (n := 408) (wa := true) (stack := 0) (bytes := 3296) streamVerify_verified (by decide) (by decide)
      (pre_withScratch "work" .u64 36 (Proof.Sm4Gcm.pre_local _ _))
      (post_withScratch "work" .u64 36 (Proof.Sm4Gcm.streamVerifyPost_local _))
      (fun vs m m₁ m₂ r hl _ => postOut_withScratch "work" .u64 36 (Proof.Sm4Gcm.streamVerifyPostOut_local _) vs m m₁ m₂ r hl) streamVerifyInnerSat_pre)
    (by decide) (by decide) (Proof.Sm4Gcm.pre_local _ _) (Proof.Sm4Gcm.streamVerifyPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4Gcm.streamVerifyPostOut_local _ vs m m₁ m₂ r hl) streamVerifyFrameSat_pre

/-! ## `seal` -/

/-- `sealSat` with the working space alone on the stack. -/
def sealInnerSat : State := { sealSat with
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x9060, 8⟩]
  wr := [⟨0x2800, 0⟩, ⟨0x5000, 16⟩, ⟨0x6000, 288⟩] }

theorem sealInnerSat_pre : ∃ s, ((Spec.Sm4.Gcm.sealSig.withScratch "work" .u64 36).contract PPC64LE.abi
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.sealSig.params
      (Curry.const (fun _ => True) _))
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.sealSig.params
      (Spec.Sm4.Gcm.sealPost PPC64LE.abi.ptrBits)) true (0 + 3376)).pre s := by
  implies_sat [Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.sealSig, Spec.Sm4.Gcm.sealPost,
    PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
    [sealInnerSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sealInnerSat

/-- `sealSat` without the stack arguments. -/
def sealFrameSat : State := { sealSat with
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩]
  wr := [⟨0x2800, 0⟩, ⟨0x5000, 16⟩] }

theorem sealFrameSat_pre : ∃ s, (Spec.Sm4.Gcm.sealContract PPC64LE.abi 3776).pre s := by
  implies_sat [Spec.Sm4.Gcm.sealContract, Spec.Sm4.Gcm.sealSig, Spec.Sm4.Gcm.sealPost, PPC64LE.abi,
    PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
    [sealFrameSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sealFrameSat

/-- `seal`: the outer frame passes the working space's address as the first
stack argument, and the inner frame copies it, then SM4's working space's
address, above its stack pointer (`Verified.stackScratchArgs`). -/
theorem seal_framed [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratchArgs 400 0
      (Impl.StackScratch.PPC64LE.withStackScratchArgs 3376 1 «seal»))
      (Spec.Sm4.Gcm.sealContract PPC64LE.abi 3776) :=
  PPC64LE.Verified.stackScratchArgs (sig := Spec.Sm4.Gcm.sealSig) (nm := "work") (e := .u64) (n := 36)
    (pre := Curry.const (fun _ => True) _) (post := Spec.Sm4.Gcm.sealPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 3376) (bytes := 400) (m := 0)
    (PPC64LE.Verified.stackScratchArgs (sig := Spec.Sm4.Gcm.sealSig.withScratch "work" .u64 36) (nm := "sm4")
      (e := .u64) (n := 408) (wa := true) (stack := 0) (bytes := 3376) (m := 1) seal_verified (by decide)
      (by decide) (pre_withScratch "work" .u64 36 (Proof.Sm4Gcm.pre_local _ _))
      (post_withScratch "work" .u64 36 (Proof.Sm4Gcm.sealPost_local _))
      (fun vs m m₁ m₂ r hl _ => postOut_withScratch "work" .u64 36 (Proof.Sm4Gcm.sealPostOut_local _) vs m m₁ m₂ r hl) sealInnerSat_pre)
    (by decide) (by decide) (Proof.Sm4Gcm.pre_local _ _) (Proof.Sm4Gcm.sealPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4Gcm.sealPostOut_local _ vs m m₁ m₂ r hl) sealFrameSat_pre

/-! ## `open` -/

/-- `openSat` with `tag_len` and the working space on the stack. -/
def openInnerSat : State := { openSat with
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x5000, 0⟩, ⟨0x9060, 16⟩]
  wr := [⟨0x2800, 0⟩, ⟨0x6000, 288⟩] }

theorem openInnerSat_pre : ∃ s, ((Spec.Sm4.Gcm.openSig.withScratch "work" .u64 36).contract PPC64LE.abi
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.openSig.params
      (Curry.const (fun _ => True) _))
    (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.openSig.params
      (Spec.Sm4.Gcm.openPost PPC64LE.abi.ptrBits)) true (0 + 3392)
    ((some (Spec.Sm4.Gcm.openLeak PPC64LE.abi.ptrBits)).map
      (Curry.withScratch PPC64LE.abi.ptrBits "work" .u64 36 Spec.Sm4.Gcm.openSig.params))).pre s := by
  implies_sat [Sig.withScratch, Curry.withScratch, Curry.app, Spec.Sm4.Gcm.openSig, Spec.Sm4.Gcm.openPost,
    Spec.Sm4.Gcm.openLeak, PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range,
    List.range.loop] [openInnerSat, openSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openInnerSat

/-- `openSat` with `tag_len` alone on the stack. -/
def openFrameSat : State := { openSat with
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x5000, 0⟩, ⟨0x9060, 8⟩]
  wr := [⟨0x2800, 0⟩] }

theorem openFrameSat_pre : ∃ s, (Spec.Sm4.Gcm.openContract PPC64LE.abi 3792).pre s := by
  implies_sat [Spec.Sm4.Gcm.openContract, Spec.Sm4.Gcm.openSig, Spec.Sm4.Gcm.openPost, Spec.Sm4.Gcm.openLeak,
    PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
    [openFrameSat, openSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openFrameSat

/-- `open`, whose `tag_len` arrives on the stack before the working spaces. -/
theorem open_framed [VG.Proof.Gcm.PPC64LE.GhashLaw] :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratchArgs 400 1
      (Impl.StackScratch.PPC64LE.withStackScratchArgs 3392 2 «open»))
      (Spec.Sm4.Gcm.openContract PPC64LE.abi 3792) :=
  PPC64LE.Verified.stackScratchArgs (sig := Spec.Sm4.Gcm.openSig) (nm := "work") (e := .u64) (n := 36)
    (pre := Curry.const (fun _ => True) _) (post := Spec.Sm4.Gcm.openPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 3392) (bytes := 400) (m := 1)
    (leak := some (Spec.Sm4.Gcm.openLeak PPC64LE.abi.ptrBits))
    (PPC64LE.Verified.stackScratchArgs (sig := Spec.Sm4.Gcm.openSig.withScratch "work" .u64 36) (nm := "sm4")
      (e := .u64) (n := 408) (wa := true) (stack := 0) (bytes := 3392) (m := 2) open_verified (by decide)
      (by decide) (pre_withScratch "work" .u64 36 (Proof.Sm4Gcm.pre_local _ _))
      (post_withScratch "work" .u64 36 (Proof.Sm4Gcm.openPost_local _))
      (fun vs m m₁ m₂ r hl _ => postOut_withScratch "work" .u64 36 (Proof.Sm4Gcm.openPostOut_local _) vs m m₁ m₂ r hl) openInnerSat_pre
      (hleak := leakLocal_withScratch "work" .u64 36 (Proof.Sm4Gcm.openLeak_local _)))
    (by decide) (by decide) (Proof.Sm4Gcm.pre_local _ _) (Proof.Sm4Gcm.openPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.Sm4Gcm.openPostOut_local _ vs m m₁ m₂ r hl) openFrameSat_pre
    (hleak := Proof.Sm4Gcm.openLeak_local _)

end VG.Proof.Sm4Gcm.PPC64LE
