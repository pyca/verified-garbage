module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.AesSiv.PPC64LE
public import VerifiedGarbage.Impl.AesSiv.PPC64LE.Fn
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.AesCcm.PPC64LE.Rel
public import VerifiedGarbage.Proof.AesCtr.PPC64LE.Call
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.CtrLoop
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.Enc
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.Entry
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.Env
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.MacCT
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.S2v
public import VerifiedGarbage.Proof.AesSiv.Scratch
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Gather.PPC64LE.LoopCT
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.AesCcm.BytesAt
import VerifiedGarbage.Proof.AesCcm.PPC64LE.Wp
import VerifiedGarbage.Proof.AesSiv.Ctr32
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Fn
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Init
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Long
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Mac
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchLists
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Siv.Spec
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Rel
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Wp
meta import VerifiedGarbage.Proof.AesSiv.Ctr32
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.CtrLoop
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Enc
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Fn
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Long
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Mac
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.MacCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Gather.PPC64LE.LoopCT
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# AES-SIV on PPC64LE: `decrypt`

Untrusted: everything here is checked by Lean. After S2V of the associated
data (`encS2v_wp`), `decrypt` copies the received synthetic IV `V` to `W`,
decrypts the data in place by CTR from `V`'s counter, finishes S2V with the
plaintext into `W + 112`, compares the two IVs without a branch, ANDs every
byte of the data with the mask of the comparison and returns its result
(`decrypt_wp`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.PPC64LE

open VG VG.Impl.AesSiv.PPC64LE VG.WriteBytes
open VG.PPC64LE hiding wp_add wp_addi wp_and wp_ld wp_li wp_lsl wp_lsr wp_lwz wp_std wp_stw wp_sub wp_subi
  wp_xor Upd Mupd
open VG.Proof.ChaCha20Poly1305.PPC64LE (Upd Mupd)
open VG.Proof.AesCcm.PPC64LE (wp_mv)
open VG.Spec.Aes (bytesAt)

/-- `vg_aes_siv_decrypt`: with `P` the plaintext of the data under the
received synthetic IV `V` and `T` S2V's IV of it, the result is whether
`V = T`, and the data is `P`, or zeros if not. -/
theorem decrypt_wp {c : Cx} {s : State} (Ar : Args c s) (hA : Ads c s.mem s) :
    WP isa decrypt s fun s' => abiPreserved s s' ∧
      let mac := Spec.Siv.ctxMac s.mem c.C c.R
      let V := bytesAt s.mem c.V 16
      let P := Spec.Siv.ctr (Spec.Siv.ctxCiph s.mem c.C c.R) (Spec.Siv.counter V) (bytesAt s.mem c.D c.n)
      let T := Spec.Siv.s2vFinish mac (Spec.Siv.s2vAcc mac (Spec.Siv.components 64 s.mem c.A c.N)) P
      s'.gpr .r3 = BitVec.ofNat 64 (if V = T then 1 else 0) ∧
        bytesAt s'.mem c.D c.n = P.map fun b => if V = T then b else 0 := by
  have L := Ar.lay
  have hn := L.n_lt
  unfold decrypt
  refine encS2v_wp Ar hA fun s₁ s₄ S _ _ => ?_
  obtain ⟨wf₄, acc₄⟩ := S.facts L hA
  have E₄ := S.inv.env
  -- The received IV in.
  refine WP.seq (WP.mono (sivIn_wp L E₄) fun s₅ ⟨pk₅, m₅⟩ => ?_)
  obtain E₅ := E₄.of_pk pk₅
  obtain wf₅ : WF c s.mem s₅.mem := wf₄.trans (by
    rw [m₅]; exact WF.of (copy2Mem_frame _ _ _) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by decide))
  obtain v₅ : bytesAt s₅.mem (c.W + BitVec.ofNat 64 0) 16 = bytesAt s.mem c.V 16 := by
    rw [BitVec.add_zero, m₅, copy2Mem_bytes]
    exact Proof.Cmac.bytesAt_frame wf₄ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.v_w) (by decide)
  obtain a₅ : bytesAt s₅.mem (c.W + BitVec.ofNat 64 dO) 16 = bytesAt s₄.mem (c.W + BitVec.ofNat 64 dO) 16 := by
    rw [m₅]
    exact Proof.Cmac.bytesAt_frame (copy2Mem_frame _ _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (Lay.w0_w (c := c) (n := 16) (d := dO) (k := 16) (by decide) (by decide)).symm) (by decide)
  -- CTR.
  refine WP.seq (WP.mono (ctr_wp L E₅ (src := 0) (by decide) (by decide)) fun s₆ ⟨pk₆, f₆, d₆⟩ => ?_)
  obtain E₆ := E₅.of_pk pk₆
  obtain v₆ : bytesAt s₆.mem (c.W + BitVec.ofNat 64 0) 16 = bytesAt s₅.mem (c.W + BitVec.ofNat 64 0) 16 :=
    Proof.Cmac.bytesAt_frame f₆ (ctrR_W0 L) (by decide)
  obtain a₆ : bytesAt s₆.mem (c.W + BitVec.ofNat 64 dO) 16 = bytesAt s₅.mem (c.W + BitVec.ofNat 64 dO) 16 :=
    Proof.Cmac.bytesAt_frame f₆ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (L.d_w' (by decide)).symm
      · exact L.w_w (.inr (by decide)) (by decide) (by decide)) (by decide)
  obtain mac₆ : Spec.Siv.ctxMac s₆.mem c.C c.R = Spec.Siv.ctxMac s.mem c.C c.R := by
    rw [ctxMac_frame f₆ (ctrR_c L) L.rb, wf₅.ctxMac L]
  -- The plaintext as S2V's string, and S2V's end.
  refine WP.seq (wp_mv fun s₇ u₇ => wp_mv fun s₈ u₈ => WP.block_nil ?_)
  obtain pk₈ : PK s₆ s₈ := (PK.ofUpd u₇).trans (PK.ofUpd u₈)
  obtain E₈ := E₆.of_pk pk₈
  obtain m₈ : s₈.mem = s₆.mem := by rw [u₈.mem, u₇.mem]
  refine WP.seq (WP.mono (finish_wp L E₈ (L.bufD E₈.perm) (by rw [u₈.other _ (by decide), u₇.gpr, E₆.r22])
    (by rw [u₈.gpr, u₇.other _ (by decide), E₆.r23]) (out := tO) (.inr rfl)) fun s₉ ⟨pk₉, f₉, t₉⟩ => ?_)
  obtain E₉ := E₈.of_pk pk₉
  obtain v₉ : bytesAt s₉.mem c.W 16 = bytesAt s₈.mem c.W 16 := by
    have := Proof.Cmac.bytesAt_frame f₉ (fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact L.w_w (.inl (by decide)) (by decide) (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact L.w_w (.inl (by decide)) (by decide) (by decide)
        · exact L.w_w (.inl (by decide)) (by decide) (by decide)) (p := c.W + BitVec.ofNat 64 0) (n := 16)
      (by decide)
    rwa [BitVec.add_zero] at this
  obtain wf₉ : WF c s₈.mem s₉.mem := WF.of f₉ (oR_sub (by decide))
  -- The comparison and the mask.
  refine WP.seq (WP.mono (compare_wp E₉) fun s₁₀ ⟨pk₁₀, m₁₀, r25₁₀⟩ => ?_)
  obtain E₁₀ := E₉.of_pk pk₁₀
  refine WP.seq (WP.mono (mask_wp L E₁₀ r25₁₀) fun s₁₁ ⟨pk₁₁, r25₁₁, m₁₁⟩ => ?_)
  obtain E₁₁ := E₁₀.of_pk pk₁₁
  refine WP.block_append_iff.mpr (wp_mv fun s₁₂ u₁₂ => WP.block_nil ?_)
  obtain E₁₂ := E₁₁.of_pk (PK.ofUpd u₁₂)
  obtain pk₁₂ : PK s₁ s₁₂ := S.inv.pk.trans (pk₅.trans (pk₆.trans (pk₈.trans (pk₉.trans (pk₁₀.trans (pk₁₁.trans
    (PK.ofUpd u₁₂)))))))
  -- Our caller's registers, in their slots.
  obtain fd : Frame [⟨c.D, c.n⟩] s₁₀.mem s₁₁.mem := by
    rw [m₁₁]
    exact writeBytes_frame _ _ _ (by
      rw [List.length_map, Proof.Cmac.bytesAt_length]; exact Region.contains_self _ _)
  obtain f₄₅ : Frame (mutR c) s₄.mem s₅.mem := by
    rw [m₅]
    refine (copy2Mem_frame _ _ _).sub fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨c.W, 128⟩, by simp, Region.sub_prefix (by decide)⟩
  obtain f₆₉ : Frame (mutR c) s₆.mem s₉.mem := by rw [← m₈]; exact f₉.sub (mutR_oR (by decide))
  obtain f₉₁₁ : Frame (mutR c) s₉.mem s₁₁.mem := by
    rw [← m₁₀]
    refine fd.sub fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr; exact sub_data
  obtain fm : Frame (mutR c) s₁.mem s₁₂.mem := by
    rw [u₁₂.mem]
    exact ((((S.inv.frame.sub mutR_wR).trans f₄₅).trans (f₆.sub mutR_ctrR)).trans f₆₉).trans f₉₁₁
  refine WP.mono (exit_wp E₁₂ (saved_mut L fm S.en.saved) (by rw [pk₁₂.sp, S.en.sp]) fun r hr => by
      rw [pk₁₂.gpr r (other_keep r hr), S.en.others r hr]) fun s₁₃ ⟨ab, m₁₃, r3₁₃⟩ => ⟨ab, ?_⟩
  -- The IVs, the plaintext and the result.
  obtain hV : bytesAt s₉.mem c.W 16 = bytesAt s.mem c.V 16 := by
    have := v₆.trans v₅
    rw [BitVec.add_zero] at this
    rw [v₉, m₈, this]
  obtain hP : bytesAt s₉.mem c.D c.n = Spec.Siv.ctr (Spec.Siv.ctxCiph s.mem c.C c.R)
      (Spec.Siv.counter (bytesAt s.mem c.V 16)) (bytesAt s.mem c.D c.n) := by
    rw [wf₉.data L, m₈, d₆, v₅, wf₅.ctxCiph L, wf₅.data L]
  obtain hT : bytesAt s₉.mem (c.W + BitVec.ofNat 64 tO) 16 = Spec.Siv.s2vFinish (Spec.Siv.ctxMac s.mem c.C c.R)
      (Spec.Siv.s2vAcc (Spec.Siv.ctxMac s.mem c.C c.R) (Spec.Siv.components 64 s.mem c.A c.N))
      (Spec.Siv.ctr (Spec.Siv.ctxCiph s.mem c.C c.R) (Spec.Siv.counter (bytesAt s.mem c.V 16))
        (bytesAt s.mem c.D c.n)) := by
    rw [t₉, m₈, mac₆, a₆, a₅, acc₄, ← hP, wf₉.data L, m₈]
  refine ⟨?_, ?_⟩
  · rw [r3₁₃, u₁₂.gpr, r25₁₁, r25₁₀, hV, hT]
  · rw [m₁₃, u₁₂.mem, m₁₁, m₁₀, hV, hT, hP]
    obtain key : ∀ xs : List Byte, xs.length = c.n → bytesAt (writeBytes s₉.mem c.D xs) c.D c.n = xs := by
      intro xs hx
      have := Proof.AesCcm.bytesAt_writeBytes_base s₉.mem c.D xs (n := c.n) (by omega_using [hx]) hn
      rwa [hx, List.drop_eq_nil_of_le (by rw [Proof.Cmac.bytesAt_length]), List.append_nil] at this
    exact key _ (by rw [List.length_map, ← hP, Proof.Cmac.bytesAt_length])

end VG.Proof.AesSiv.PPC64LE

end

/-!
# AES-SIV on PPC64LE: CTR in two runs

Untrusted: everything here is checked by Lean. `ctrWhole`, a block of the
rest (`ctrBody`) and the whole of `ctr src`, run from two states in the same
environment, leak the same: the code between calls by the taint analysis
(`rel_env`), from the environment's registers and the data pointer and
length left, `r19` and `r20`, which are public in both runs, and each call of
`vg_aes_ctr32` by its proof (`rel_ctr`). The counter `Q` is the IV's and
differs between the runs, but only its bytes in memory, never an address or
a branch. The loop of blocks relates two runs after the same number of
blocks, which the correctness proofs describe (`CInv`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.PPC64LE

open VG VG.Impl.AesSiv.PPC64LE
open VG.PPC64LE hiding wp_add wp_addi wp_and wp_ld wp_li wp_lsl wp_lsr wp_lwz wp_std wp_stw wp_sub wp_subi
  wp_xor Upd Mupd
open VG.Proof.ChaCha20Poly1305.PPC64LE (Upd Mupd wp_addi wp_li)
open VG.Proof.AesCcm.PPC64LE (wp_mv Runs Runs.of_wp rel_seqR rel_of_eq2 rel_post)
open VG.Proof.AesCtr.PPC64LE (CtrCallF ctr_callF)
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_ite eval_zero eval_nonzero)
open VG.Spec.Aes (bytesAt)

/-- `ctrPre`: the arguments of `vg_aes_ctr32` for the keystream block. -/
theorem ctrPre_wp {c : Cx} (L : Lay c) {s : State} (E : Env c s) :
    WP isa (.block ctrPre) s fun s' => PK s s' ∧ s'.gpr .r19 = s.gpr .r19 ∧ s'.gpr .r20 = s.gpr .r20 ∧
      CtrCallF s' (c.C + BitVec.ofNat 64 272) (c.W + BitVec.ofNat 64 cbO) (c.W + BitVec.ofNat 64 ksO)
        c.R 1 := by
  unfold ctrPre
  simp only [List.append_assoc]
  refine zero16_wp E (d := ksO) (by decide) (by decide) fun s₁ pk₁ g₁ _ => ?_
  have E₁ := E.of_pk pk₁
  refine copy16_wp E₁ (by decide) (by decide) (by decide) (by decide) (by decide) fun s₂ pk₂ g₂ _ => ?_
  unfold ctrArgs
  simp only [List.cons_append, List.nil_append]
  refine wp_addi (by decide) (by decide) fun s₃ u₃ => wp_mv fun s₄ u₄ => wp_addi (by decide) (by decide)
    fun s₅ u₅ => wp_addi (by decide) (by decide) fun s₇ u₇ =>
    wp_li (by decide) fun s₈ u₈ => WP.block_nil ?_
  have pk₈ : PK s₂ s₈ := (PK.ofUpd u₃).trans ((PK.ofUpd u₄).trans ((PK.ofUpd u₅).trans
    ((PK.ofUpd u₇).trans (PK.ofUpd u₈))))
  have E₈ := E.of_pk (pk₁.trans (pk₂.trans pk₈))
  refine ⟨pk₁.trans (pk₂.trans pk₈),
    by simp (disch := decide) only [u₈.other, u₇.other, u₅.other, u₄.other, u₃.other, g₂, g₁],
    by simp (disch := decide) only [u₈.other, u₇.other, u₅.other, u₄.other, u₃.other, g₂, g₁], ?_⟩
  exact cargs L E₈ (E₈.perm.wC (by decide)) (by rw [L.wrapW (by decide)]; have := L.ww; simp only [ksO]; omega_arith)
    (L.c_w' (by decide) (by decide)) (L.w_w (.inr (by decide)) (by decide) (by decide))
    (by simp (disch := decide) only [u₈.other, u₇.other, u₅.other, u₄.other, u₃.gpr, g₂, g₁, E.r15])
    (by simp (disch := decide) only [u₈.other, u₇.other, u₅.other, u₄.gpr, u₃.other, g₂, g₁, E.r16])
    (by simp (disch := decide) only [u₈.other, u₇.other, u₅.gpr, u₄.other, u₃.other, g₂, g₁, E.r14])
    (by simp (disch := decide) only [u₈.other, u₇.gpr, u₅.other, u₄.other, u₃.other, g₂, g₁, E.r14])
    (by simp (disch := decide) only [u₈.gpr])

/-- What a call of `vg_aes_ctr32` keeps. -/
theorem ctrCall_keep {s : State} {K C D : Addr} {R n : Nat} (h : CtrCallF s K C D R n) :
    Runs Impl.AesCtr.PPC64LE.ctrCall s fun t => PK s t ∧ t.gpr .r19 = s.gpr .r19 ∧ t.gpr .r20 = s.gpr .r20 :=
  Runs.of_wp (WP.mono (ctr_callF h) fun _ h' =>
    ⟨PK.ofSaved h'.rd h'.wr h'.sp h'.saved, h'.saved _ (by decide), h'.saved _ (by decide)⟩)

/-- What a block of CTR leaves, from block `i`. -/
theorem ctrBody_runs {c : Cx} (L : Lay c) {s₀ s : State} {q : List Byte} {i : Nat} (E₀ : Env c s₀)
    (hlow64 : Spec.Siv.beNat q % 2 ^ 64 < 2 ^ 63) (I : CInv c s₀ q i s) (hi : 16 * i < c.n) :
    Runs ctrBody s (Stepped c s₀ q i s) :=
  Runs.of_wp (by unfold ctrBody; exact ctrHead_wp L I hi E₀ fun _ H => ctrTail_wp L I hi E₀ hlow64 H)

/-! ## Two runs -/

section
variable {c : Cx} (L : Lay c) {σ₁ σ₂ : State} (E₁ : Env c σ₁) (E₂ : Env c σ₂) (hsp : σ₁.sp = σ₂.sp)
include L E₁ E₂ hsp

/-- `ctrWhole`: the whole blocks by one call. -/
theorem ctrWhole_rel : RelCT isa (Eq2 σ₁ σ₂) ctrWhole TT := by
  unfold ctrWhole
  refine rel_seqR (rel_env [] E₁ E₂ hsp agree_nil ⟨_, by taint_decide⟩) (Runs.of_wp (wholePre_wp L E₁))
    (Runs.of_wp (wholePre_wp L E₂)) fun τ₁ τ₂ ⟨pk₁, r19₁, r20₁, _, C₁⟩ ⟨pk₂, r19₂, r20₂, _, C₂⟩ => ?_
  have hspτ : τ₁.sp = τ₂.sp := by rw [pk₁.sp, pk₂.sp, hsp]
  refine rel_seqR (rel_ctr C₁ C₂ hspτ) (ctrCall_keep C₁) (ctrCall_keep C₂)
    fun ρ₁ ρ₂ ⟨k₁, a19₁, a20₁⟩ ⟨k₂, a19₂, a20₂⟩ => ?_
  exact rel_env [.r19, .r20] (E₁.of_pk (pk₁.trans k₁)) (E₂.of_pk (pk₂.trans k₂)) (by rw [k₁.sp, k₂.sp, hspτ])
    (agree_cons (by rw [a19₁, a19₂, r19₁, r19₂]) (agree_cons (by rw [a20₁, a20₂, r20₁, r20₂]) agree_nil))
    ⟨_, by taint_decide⟩

/-- A block of CTR, from two states that agree on the data pointer and the
length left. -/
theorem ctrBody_rel (h19 : σ₁.gpr .r19 = σ₂.gpr .r19) (h20 : σ₁.gpr .r20 = σ₂.gpr .r20) :
    RelCT isa (Eq2 σ₁ σ₂) ctrBody TT := by
  unfold ctrBody
  refine rel_seqR (rel_env [] E₁ E₂ hsp agree_nil ⟨_, by taint_decide⟩) (Runs.of_wp (ctrPre_wp L E₁))
    (Runs.of_wp (ctrPre_wp L E₂)) fun τ₁ τ₂ ⟨pk₁, r19₁, r20₁, C₁⟩ ⟨pk₂, r19₂, r20₂, C₂⟩ => ?_
  have hspτ : τ₁.sp = τ₂.sp := by rw [pk₁.sp, pk₂.sp, hsp]
  refine rel_seqR (rel_ctr C₁ C₂ hspτ) (ctrCall_keep C₁) (ctrCall_keep C₂)
    fun ρ₁ ρ₂ ⟨k₁, a19₁, a20₁⟩ ⟨k₂, a19₂, a20₂⟩ => ?_
  exact rel_env [.r19, .r20] (E₁.of_pk (pk₁.trans k₁)) (E₂.of_pk (pk₂.trans k₂)) (by rw [k₁.sp, k₂.sp, hspτ])
    (agree_cons (by rw [a19₁, a19₂, r19₁, r19₂, h19]) (agree_cons (by rw [a20₁, a20₂, r20₁, r20₂, h20]) agree_nil))
    ⟨_, by taint_decide⟩

/-- `ctr src`: CTR from the counter of the IV at `W + src`. -/
theorem ctr_rel {src : Nat} (hsrc : src + 16 ≤ cntO) (hsrc8 : src % 8 = 0) : RelCT isa (Eq2 σ₁ σ₂) (ctr src) TT := by
  have hn := L.n_lt
  have hk := wholeOf_le c.n
  have t : ∃ h, (taint.check (Taint.ofRegs (envRegs ++ [])) (.block (counter src)) h).isSome = true := by
    have : src = 0 ∨ src = 8 ∨ src = 16 ∨ src = 24 ∨ src = 32 ∨ src = 40 ∨ src = 48 := by
      simp only [cntO] at hsrc; omega_arith
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  -- The counter `Q`, in each run.
  have start : ∀ {σ : State}, Env c σ → Runs (.block (counter src)) σ fun τ => PK σ τ ∧ ∃ q : List Byte,
      q.length = 16 ∧ Spec.Siv.beNat q % 2 ^ 32 < 2 ^ 31 ∧ Spec.Siv.beNat q % 2 ^ 64 < 2 ^ 63 ∧
        CntAt τ.mem c.W q 0 := fun E =>
    Runs.of_wp (by
      rw [← List.append_nil (counter src)]
      exact counter_wp E hsrc hsrc8 fun _ pk _ hq =>
        WP.block_nil ⟨pk, _, length_counter _, counter_low _, counter_low64 _, cnt_init hq⟩)
  unfold ctr
  refine rel_seqR (rel_env [] E₁ E₂ hsp agree_nil t) (start E₁) (start E₂)
    fun τ₁ τ₂ ⟨pk₁, Q₁, hl₁, lo₁, hi₁, q₁⟩ ⟨pk₂, Q₂, hl₂, lo₂, hi₂, q₂⟩ => ?_
  have F₁ := E₁.of_pk pk₁
  have F₂ := E₂.of_pk pk₂
  have hspτ : τ₁.sp = τ₂.sp := by rw [pk₁.sp, pk₂.sp, hsp]
  refine rel_seqR (ctrWhole_rel L F₁ F₂ hspτ) (Runs.of_wp (ctrWhole_wp L F₁ hl₁ lo₁ hi₁ q₁))
    (Runs.of_wp (ctrWhole_wp L F₂ hl₂ lo₂ hi₂ q₂)) fun ρ₁ ρ₂ I₁ I₂ => ?_
  refine rel_ite (eval_zero I₁.r20 (by omega_arith)) (eval_zero I₂.r20 (by omega_arith)) (fun _ => ?_) (fun hf => ?_)
  · exact rel_env [] (F₁.of_pk I₁.pk) (F₂.of_pk I₂.pk) (by rw [I₁.pk.sp, I₂.pk.sp, hspτ]) agree_nil
      ⟨_, by taint_decide⟩
  have h0 : 16 * wholeOf c.n < c.n := by
    have : c.n - 16 * wholeOf c.n ≠ 0 := by simpa using hf
    omega_arith
  refine (RelCT.loop (Q := TT) (fun m (a b : State) => ∃ i, m = c.n - 16 * i ∧ 16 * i < c.n ∧
      CInv c τ₁ Q₁ i a ∧ CInv c τ₂ Q₂ i b) (fun m => ?_) (c.n - 16 * wholeOf c.n)).mono
    (fun a b hab => by
      obtain ⟨rfl, rfl⟩ := hab
      exact ⟨wholeOf c.n, rfl, h0, I₁, I₂⟩) fun _ _ h => h
  refine rel_of_eq2 fun a b ⟨i, hm, hi, J₁, J₂⟩ => ?_
  refine (rel_post (ctrBody_rel L (F₁.of_pk J₁.pk) (F₂.of_pk J₂.pk) (by rw [J₁.pk.sp, J₂.pk.sp, hspτ])
      (by rw [J₁.r19, J₂.r19]) (by rw [J₁.r20, J₂.r20]))
    (ctrBody_runs L F₁ hi₁ J₁ hi) (ctrBody_runs L F₂ hi₂ J₂ hi)).mono (fun _ _ h => h) fun a' b' ⟨S₁, S₂⟩ => ?_
  have ev₁ := eval_nonzero S₁.r20 (by omega_arith)
  have ev₂ := eval_nonzero S₂.r20 (by omega_arith)
  refine ⟨by rw [ev₁, ev₂], fun _ => trivial, fun ht => ?_⟩
  rw [ev₁] at ht
  have hgt : 16 < c.n - 16 * i := by simp at ht; omega_arith
  have mk : ∀ {τ u u' : State} {q : List Byte}, CInv c τ q i u → Stepped c τ q i u u' →
      CInv c τ q (i + 1) u' := fun J S =>
    ⟨J.pk.trans S.pk, S.r19, by rw [S.r20]; congr 1; omega_arith, by omega_arith, S.cnt, by rw [S.data]; congr 1; omega_arith,
      S.frame⟩
  exact ⟨c.n - 16 * (i + 1), by omega_arith, i + 1, rfl, by omega_arith, mk J₁ S₁, mk J₂ S₂⟩

end

end VG.Proof.AesSiv.PPC64LE

end

/-!
# AES-SIV on PPC64LE: constant time of `encrypt` and `decrypt`

Untrusted: everything here is checked by Lean. Two runs from the same public
arguments (`Args c`) with the same descriptors (`DescAgree`) leak the same:
the entry and the code between the pieces by the taint analysis, the pieces
by `MacCT.lean` and `CtrCT.lean`, each from what the correctness proofs
establish of both runs (`rel_seqR`, `Runs.of_wp`). `decrypt` compares the
IVs and masks the data without a branch, so its result is not leaked.
-/

@[expose] public section

namespace VG.Proof.AesSiv.PPC64LE

open VG VG.Impl.AesSiv.PPC64LE
open VG.PPC64LE hiding wp_add wp_addi wp_and wp_ld wp_li wp_lsl wp_lsr wp_lwz wp_std wp_stw wp_sub wp_subi
  wp_xor Upd Mupd
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_taint)
open VG.Proof.AesCcm.PPC64LE (Runs Runs.of_wp rel_seqR)
open VG.Proof.CmacAes.Stream.PPC64LE (FArgs)
open VG.Spec.Aes (bytesAt)

/-- The entry, S2V's first state and its call. -/
theorem entryStart_wp {c : Cx} {s : State} (Ar : Args c s) (hA : Ads c s.mem s) :
    WP isa (.seq (.block (entry ++ startPre)) Impl.CmacAes.Stream.PPC64LE.finCall) s fun s₂ =>
      ∃ s₁, Entered c s s₁ ∧ AInv c s₁ 0 s₂ := by
  have L := Ar.lay
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (entry_wp Ar) fun s₁ En => ?_))
  have E₁ := En.env
  refine WP.mono (WP.seq_iff.mp (start_wp L E₁)) fun s₂' h => WP.mono h fun s₂ ⟨K₂, f₂, d₂⟩ => ⟨s₁, En, ?_⟩
  have wf₁ : WF c s.mem s₁.mem := WF.of En.frame fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Lay.wSub (by decide)
  exact { env := E₁.of_pk K₂.pk
          pk := K₂.pk
          ads := (wf₁.ads L hA).of_eq (by rw [K₂.pk.rd, En.rd]) (by rw [K₂.pk.wr, En.wr])
          r17 := by rw [K₂.r17, En.r17, Nat.mul_zero, BitVec.add_zero]
          r18 := by rw [K₂.r18, En.r18, Nat.sub_zero]
          frame := f₂
          acc := by rw [d₂, List.take_zero, Spec.Siv.s2vAcc, List.foldl_nil] }

/-- The entry and S2V's first state in two runs. -/
theorem entryStart_rel {c : Cx} (L : Lay c) {σ₁ σ₂ : State} (A₁ : Args c σ₁) (A₂ : Args c σ₂)
    (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) (.seq (.block (entry ++ startPre)) Impl.CmacAes.Stream.PPC64LE.finCall) TT := by
  have W {σ : State} (A : Args c σ) : WP isa (.block (entry ++ startPre)) σ fun s =>
      ∃ s₁, Entered c σ s₁ ∧ s.sp = σ.sp ∧
        FArgs s c.C (c.W + BitVec.ofNat 64 dO) (c.W + BitVec.ofNat 64 zO) (c.W + BitVec.ofNat 64 384) 16 c.R :=
    WP.block_append_iff.mpr (WP.mono (entry_wp A) fun s₁ En => WP.mono (startPre_wp L En.env)
      fun s ⟨K, _, F⟩ => ⟨s₁, En, by rw [K.pk.sp, En.sp], F⟩)
  have hb : RelCT isa (Eq2 σ₁ σ₂) (.block (entry ++ startPre)) TT := by
    refine RelCT.block_append (rel_seqR (rel_taint [.r10] hsp (agree_cons (by rw [A₁.r10, A₂.r10]) agree_nil)
      (by taint_decide)) (Runs.of_wp (entry_wp A₁)) (Runs.of_wp (entry_wp A₂)) fun τ₁ τ₂ En En' => ?_)
    exact rel_env [] En.env En'.env (by rw [En.sp, En'.sp, hsp]) agree_nil ⟨_, by taint_decide⟩
  exact rel_seqR hb (Runs.of_wp (W A₁)) (Runs.of_wp (W A₂)) fun τ₁ τ₂ ⟨_, _, h₁, F₁⟩ ⟨_, _, h₂, F₂⟩ =>
    rel_fin F₁ F₂ (by rw [h₁, h₂, hsp])

/-- `encS2v` in two runs. -/
theorem encS2v_rel {c : Cx} (L : Lay c) {σ₁ σ₂ : State} (A₁ : Args c σ₁) (A₂ : Args c σ₂)
    (hA₁ : Ads c σ₁.mem σ₁) (hA₂ : Ads c σ₂.mem σ₂) (hd : DescAgree c σ₁.mem σ₂.mem) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) encS2v TT := by
  unfold encS2v
  refine RelCT.assoc (rel_seqR (entryStart_rel L A₁ A₂ hsp) (Runs.of_wp (entryStart_wp A₁ hA₁))
    (Runs.of_wp (entryStart_wp A₂ hA₂)) fun τ₁ τ₂ ⟨s₁, En, I⟩ ⟨s₁', En', I'⟩ => ?_)
  have wf : WF c σ₁.mem s₁.mem := WF.of En.frame fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Lay.wSub (by decide)
  have wf' : WF c σ₂.mem s₁'.mem := WF.of En'.frame fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Lay.wSub (by decide)
  have hd₁ : DescAgree c s₁.mem s₁'.mem := fun i hi => by
    rw [wf.descW L hi (by decide), wf.descW L hi (by decide), wf'.descW L hi (by decide),
      wf'.descW L hi (by decide)]
    exact hd i hi
  have hsp₁ : τ₁.sp = τ₂.sp := by rw [I.pk.sp, I'.pk.sp, En.sp, En'.sp, hsp]
  refine rel_seqR (s2vAds_rel L I I' hsp₁ hd₁) (Runs.of_wp (s2vAds_wp L I)) (Runs.of_wp (s2vAds_wp L I'))
    fun τ₃ τ₄ I₃ I₄ => ?_
  exact rel_env [] I₃.env I₄.env (by rw [I₃.pk.sp, I₄.pk.sp, En.sp, En'.sp, hsp]) agree_nil ⟨_, by taint_decide⟩

/-- What `encS2v` leaves. -/
theorem encS2v_runs {c : Cx} {s : State} (Ar : Args c s) (hA : Ads c s.mem s) :
    Runs encS2v s fun s' => ∃ s₁, S2vDone c s s₁ s' ∧ s'.gpr .r19 = c.D ∧ s'.gpr .r20 = BitVec.ofNat 64 c.n := by
  have h := encS2v_wp (rest := .block []) (Q := fun s' => ∃ s₁, S2vDone c s s₁ s' ∧ s'.gpr .r19 = c.D ∧
    s'.gpr .r20 = BitVec.ofNat 64 c.n) Ar hA fun s₁ s' S h19 h20 => WP.block_nil ⟨s₁, S, h19, h20⟩
  exact Runs.of_wp (WP.mono (WP.seq_iff.mp h) fun _ h => WP.block_nil_iff.mp h)

/-- `vg_aes_siv_encrypt` in two runs. -/
theorem encrypt_rel {c : Cx} {σ₁ σ₂ : State} (A₁ : Args c σ₁) (A₂ : Args c σ₂)
    (hA₁ : Ads c σ₁.mem σ₁) (hA₂ : Ads c σ₂.mem σ₂) (hd : DescAgree c σ₁.mem σ₂.mem) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) encrypt TT := by
  have L := A₁.lay
  unfold encrypt
  refine rel_seqR (encS2v_rel L A₁ A₂ hA₁ hA₂ hd hsp) (encS2v_runs A₁ hA₁) (encS2v_runs A₂ hA₂)
    fun s₄ t₄ ⟨_, S, r19, r20⟩ ⟨_, S', r19', r20'⟩ => ?_
  have E₄ := S.inv.env
  have E₄' := S'.inv.env
  have h₄ : s₄.sp = t₄.sp := by rw [S.inv.pk.sp, S'.inv.pk.sp, S.en.sp, S'.en.sp, hsp]
  refine rel_seqR (finish_rel L E₄ E₄' h₄ (L.bufD E₄.perm) (L.bufD E₄'.perm) r19 r19' r20 r20' (.inl rfl))
    (Runs.of_wp (finish_wp L E₄ (L.bufD E₄.perm) r19 r20 (out := 0) (.inl rfl)))
    (Runs.of_wp (finish_wp L E₄' (L.bufD E₄'.perm) r19' r20' (out := 0) (.inl rfl))) fun s₅ t₅ F F' => ?_
  have E₅ := E₄.of_pk F.1
  have E₅' := E₄'.of_pk F'.1
  have h₅ : s₅.sp = t₅.sp := by rw [F.1.sp, F'.1.sp, h₄]
  refine rel_seqR (ctr_rel L E₅ E₅' h₅ (src := 0) (by decide) (by decide))
    (Runs.of_wp (ctr_wp L E₅ (src := 0) (by decide) (by decide)))
    (Runs.of_wp (ctr_wp L E₅' (src := 0) (by decide) (by decide))) fun s₆ t₆ C C' => ?_
  exact rel_env [] (E₅.of_pk C.1) (E₅'.of_pk C'.1) (by rw [C.1.sp, C'.1.sp, h₅]) agree_nil ⟨_, by taint_decide⟩

/-- `vg_aes_siv_decrypt` in two runs. -/
theorem decrypt_rel {c : Cx} {σ₁ σ₂ : State} (A₁ : Args c σ₁) (A₂ : Args c σ₂)
    (hA₁ : Ads c σ₁.mem σ₁) (hA₂ : Ads c σ₂.mem σ₂) (hd : DescAgree c σ₁.mem σ₂.mem) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) decrypt TT := by
  have L := A₁.lay
  unfold decrypt
  refine rel_seqR (encS2v_rel L A₁ A₂ hA₁ hA₂ hd hsp) (encS2v_runs A₁ hA₁) (encS2v_runs A₂ hA₂)
    fun s₄ t₄ ⟨_, S, _, _⟩ ⟨_, S', _, _⟩ => ?_
  have E₄ := S.inv.env
  have E₄' := S'.inv.env
  have h₄ : s₄.sp = t₄.sp := by rw [S.inv.pk.sp, S'.inv.pk.sp, S.en.sp, S'.en.sp, hsp]
  refine rel_seqR (rel_env [] E₄ E₄' h₄ agree_nil ⟨_, by taint_decide⟩) (Runs.of_wp (sivIn_wp L E₄))
    (Runs.of_wp (sivIn_wp L E₄')) fun s₅ t₅ ⟨pk₅, _⟩ ⟨pk₅', _⟩ => ?_
  have E₅ := E₄.of_pk pk₅
  have E₅' := E₄'.of_pk pk₅'
  have h₅ : s₅.sp = t₅.sp := by rw [pk₅.sp, pk₅'.sp, h₄]
  refine rel_seqR (ctr_rel L E₅ E₅' h₅ (src := 0) (by decide) (by decide))
    (Runs.of_wp (ctr_wp L E₅ (src := 0) (by decide) (by decide)))
    (Runs.of_wp (ctr_wp L E₅' (src := 0) (by decide) (by decide))) fun s₆ t₆ C C' => ?_
  have E₆ := E₅.of_pk C.1
  have E₆' := E₅'.of_pk C'.1
  have h₆ : s₆.sp = t₆.sp := by rw [C.1.sp, C'.1.sp, h₅]
  have D (σ : State) (E : Env c σ) : WP isa (.block dataStr) σ fun s => Env c s ∧ s.sp = σ.sp ∧
      s.gpr .r19 = c.D ∧ s.gpr .r20 = BitVec.ofNat 64 c.n :=
    VG.Proof.AesCcm.PPC64LE.wp_mv fun s₁ u₁ => VG.Proof.AesCcm.PPC64LE.wp_mv fun s₂ u₂ => WP.block_nil
      ⟨E.of_pk ((PK.ofUpd u₁).trans (PK.ofUpd u₂)), by rw [u₂.sp, u₁.sp],
        by rw [u₂.other _ (by decide), u₁.gpr, E.r22], by rw [u₂.gpr, u₁.other _ (by decide), E.r23]⟩
  refine rel_seqR (rel_env [] E₆ E₆' h₆ agree_nil ⟨_, by taint_decide⟩) (Runs.of_wp (D _ E₆))
    (Runs.of_wp (D _ E₆')) fun s₇ t₇ ⟨E₇, sp₇, r19, r20⟩ ⟨E₇', sp₇', r19', r20'⟩ => ?_
  have h₇ : s₇.sp = t₇.sp := by rw [sp₇, sp₇', h₆]
  refine rel_seqR (finish_rel L E₇ E₇' h₇ (L.bufD E₇.perm) (L.bufD E₇'.perm) r19 r19' r20 r20' (.inr rfl))
    (Runs.of_wp (finish_wp L E₇ (L.bufD E₇.perm) r19 r20 (out := tO) (.inr rfl)))
    (Runs.of_wp (finish_wp L E₇' (L.bufD E₇'.perm) r19' r20' (out := tO) (.inr rfl))) fun s₈ t₈ F F' => ?_
  exact rel_env [] (E₇.of_pk F.1) (E₇'.of_pk F'.1) (by rw [F.1.sp, F'.1.sp, h₇]) agree_nil ⟨_, by taint_decide⟩

end VG.Proof.AesSiv.PPC64LE

end

/-! ## AesSiv.PPC64LE.Verified -/

@[expose] public section

namespace VG.Proof.AesSiv.PPC64LE

open VG VG.PPC64LE

theorem filter_true' (l : List Region) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr (by simp)

theorem filter_false' (l : List Region) : l.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)

theorem filterMap_some' {β : Type} (f : Region → β) (l : List Region) :
    l.filterMap (fun x => some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem filterMap_none' {β : Type} (l : List Region) : l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem cov_mem {r : Region} {ts : List Region} (h : r ∈ ts) : Covers [r] ts := by
  intro a n ⟨x, hx, hc⟩
  simp only [List.mem_singleton] at hx; subst hx; exact ⟨x, h, hc⟩

/-- Component `i`'s region, as the descriptors list it. -/
theorem listed_mem (m : Mem) (A : Addr) {N i : Nat} (hi : i < N) :
    (⟨descW m A i 0, (descW m A i 1).toNat⟩ : Region) ∈ Sig.listed 64 m .u8 A N :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, listed_eq m A i⟩

/-- The public values of `encrypt` and `decrypt`, in their registers. -/
def cxOf (s : State) : Cx :=
  ⟨s.gpr .r3, s.gpr .r10, s.gpr .r5, s.gpr .r7, s.gpr .r9, (s.gpr .r4).toNat, (s.gpr .r6).toNat,
    (s.gpr .r8).toNat⟩

set_option linter.unusedSimpArgs false in
/-- The precondition of `encrypt`'s shared contract gives the proofs': the
arguments, the components, and `siv` writable. -/
theorem encPre_of {s : State} (h : (Proof.AesSiv.encryptScratchContract PPC64LE.abi 0 56).pre s) :
    Args (cxOf s) s ∧ Ads (cxOf s) s.mem s ∧ Covers [⟨(cxOf s).V, 16⟩] s.wr := by
  sig_pre [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, Spec.Siv.encryptPre, PPC64LE.abi,
    PPC64LE.argRegs, List.getD] at h
  sig_split h
  simp only [List.filter_map, List.map_map, List.filterMap_map, List.map_nil, Function.comp_def,
    Bool.not_false, filter_true', filter_false', filterMap_some',
    filterMap_none', List.map_id', Sig.conj_cons, Sig.conj_append, Sig.conj_map, Bool.cond_false,
    List.nil_append, Sig.conj, List.filter_append, List.filter_cons, List.map_append,
    List.filterMap_append, List.filterMap_cons, ite_true, Bool.false_eq_true, ite_false, List.filter_nil,
    List.filterMap_nil, List.map_cons, List.append_nil, List.append_eq] at *
  rename_i cd cv fc fd fv fw hrd hwr pw fl
  obtain ⟨cW, dV, dW, dA, -, vW, -, -, wA, wL, -⟩ := pw
  obtain ⟨fA, fL⟩ := fl
  have inRd {r : Region} (hr : r ∈ s.rd) : r ∈ s.rd ++ s.wr := List.mem_append_left _ hr
  have inWr {r : Region} (hr : r ∈ s.wr) : r ∈ s.rd ++ s.wr := List.mem_append_right _ hr
  have mC : (⟨s.gpr .r3, 512⟩ : Region) ∈ s.rd := by rw [hrd]; exact List.mem_cons_self
  have mA : (⟨s.gpr .r5, 16 * (s.gpr .r6).toNat⟩ : Region) ∈ s.rd := by
    rw [hrd, Nat.mul_comm]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mD : (⟨s.gpr .r7, (s.gpr .r8).toNat⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_self
  have mV : (⟨s.gpr .r9, 16⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mW : (⟨s.gpr .r10, 448⟩ : Region) ∈ s.wr := by
    rw [hwr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have L : Lay (cxOf s) :=
    ⟨fc, fw, by rw [Nat.mul_comm]; exact fA, fd, fv, cW, cd, by rw [Nat.mul_comm]; exact wA.symm,
      by rw [Nat.mul_comm]; exact dA.symm, dW, vW, dV.symm, h, BitVec.isLt _⟩
  refine ⟨⟨L, rfl, by simp [cxOf], rfl, by simp [cxOf], rfl, by simp [cxOf], rfl, rfl,
    ⟨cov_mem (inRd mC), cov_mem mW, cov_mem (inRd mA), cov_mem mD, cov_mem (inWr mV)⟩⟩, fun i hi => ?_, cov_mem mV⟩
  have hm := listed_mem s.mem (s.gpr .r5) hi
  have mP : (⟨descW s.mem (s.gpr .r5) i 0, (descW s.mem (s.gpr .r5) i 1).toNat⟩ : Region) ∈ s.rd := by
    rw [hrd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  exact ⟨cov_mem (inRd mP), BitVec.isLt _, fL _ hm, (wL _ hm).symm⟩

set_option linter.unusedSimpArgs false in
/-- The precondition of `decrypt`'s shared contract gives the proofs': the
arguments and the components. -/
theorem decPre_of {s : State} (h : (Proof.AesSiv.decryptScratchContract PPC64LE.abi 0 56).pre s) :
    Args (cxOf s) s ∧ Ads (cxOf s) s.mem s := by
  sig_pre [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Spec.Siv.decryptPre, PPC64LE.abi,
    PPC64LE.argRegs, List.getD] at h
  sig_split h
  simp only [List.filter_map, List.map_map, List.filterMap_map, List.map_nil, Function.comp_def,
    Bool.not_false, filter_true', filter_false', filterMap_some',
    filterMap_none', List.map_id', Sig.conj_cons, Sig.conj_append, Sig.conj_map, Bool.cond_false,
    List.nil_append, Sig.conj, List.filter_append, List.filter_cons, List.map_append,
    List.filterMap_append, List.filterMap_cons, ite_true, Bool.false_eq_true, ite_false, List.filter_nil,
    List.filterMap_nil, List.map_cons, List.append_nil, List.append_eq] at *
  rename_i cd fc fd fv fw hrd hwr pw fl
  obtain ⟨cW, dV, dW, dA, -, vW, wA, wL, -⟩ := pw
  obtain ⟨fA, fL⟩ := fl
  have inRd {r : Region} (hr : r ∈ s.rd) : r ∈ s.rd ++ s.wr := List.mem_append_left _ hr
  have mC : (⟨s.gpr .r3, 512⟩ : Region) ∈ s.rd := by rw [hrd]; exact List.mem_cons_self
  have mV : (⟨s.gpr .r9, 16⟩ : Region) ∈ s.rd := by rw [hrd]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mA : (⟨s.gpr .r5, 16 * (s.gpr .r6).toNat⟩ : Region) ∈ s.rd := by
    rw [hrd, Nat.mul_comm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have mD : (⟨s.gpr .r7, (s.gpr .r8).toNat⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_self
  have mW : (⟨s.gpr .r10, 448⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have L : Lay (cxOf s) :=
    ⟨fc, fw, by rw [Nat.mul_comm]; exact fA, fd, fv, cW, cd, by rw [Nat.mul_comm]; exact wA.symm,
      by rw [Nat.mul_comm]; exact dA.symm, dW, vW, dV.symm, h, BitVec.isLt _⟩
  refine ⟨⟨L, rfl, by simp [cxOf], rfl, by simp [cxOf], rfl, by simp [cxOf], rfl, rfl,
    ⟨cov_mem (inRd mC), cov_mem mW, cov_mem (inRd mA), cov_mem mD, cov_mem (inRd mV)⟩⟩, fun i hi => ?_⟩
  have hm := listed_mem s.mem (s.gpr .r5) hi
  have mP : (⟨descW s.mem (s.gpr .r5) i 0, (descW s.mem (s.gpr .r5) i 1).toNat⟩ : Region) ∈ s.rd := by
    rw [hrd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  exact ⟨cov_mem (inRd mP), BitVec.isLt _, fL _ hm, (wL _ hm).symm⟩

/-! ## Correctness -/

theorem encrypt_correct (s : State) (hs : (Proof.AesSiv.encryptScratchContract PPC64LE.abi 0 56).pre s) :
    ∃ t s', Exec isa Impl.AesSiv.PPC64LE.encrypt s t s' ∧ abiPreserved s s' ∧
      (Proof.AesSiv.encryptScratchContract PPC64LE.abi 0 56).post s s' := by
  obtain ⟨Ar, hA, hV⟩ := encPre_of hs
  obtain ⟨t, s', he, hab, hq⟩ := encrypt_wp Ar hA hV
  refine ⟨t, s', he, hab, ?_⟩
  sig_post [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, Proof.AesSiv.encryptRoundsPost,
    PPC64LE.abi, PPC64LE.argRegs, List.getD]
  exact fun _ => hq

theorem decrypt_correct (s : State) (hs : (Proof.AesSiv.decryptScratchContract PPC64LE.abi 0 56).pre s) :
    ∃ t s', Exec isa Impl.AesSiv.PPC64LE.decrypt s t s' ∧ abiPreserved s s' ∧
      (Proof.AesSiv.decryptScratchContract PPC64LE.abi 0 56).post s s' := by
  obtain ⟨Ar, hA⟩ := decPre_of hs
  obtain ⟨t, s', he, hab, hr, hd⟩ := decrypt_wp Ar hA
  refine ⟨t, s', he, hab, ?_⟩
  sig_post [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Proof.AesSiv.decryptRoundsPost,
    PPC64LE.abi, PPC64LE.argRegs, List.getD]
  intro _
  simp only [cxOf] at hr hd
  rw [Spec.Siv.decryptWith_eq]; dsimp only [Spec.Siv.openWith]
  have hl : ∀ x : List Byte, x.length = (s.gpr .r8).toNat → x.map (fun _ => (0 : Byte)) =
      Spec.Siv.zeros (s.gpr .r8).toNat := fun x hx => by
    rw [List.map_const', hx]; rfl
  split
  · rename_i pt heq
    split at heq
    · rename_i hT
      obtain rfl := Option.some.inj heq
      simp only [eq_true hT.symm, ite_true, List.map_id'] at hr hd
      exact ⟨by rw [hr]; rfl, hd⟩
    · cases heq
  · rename_i heq
    split at heq
    · cases heq
    · rename_i hT
      simp only [eq_false (Ne.symm hT), ite_false] at hr hd
      refine ⟨by rw [hr]; rfl, ?_⟩
      rw [hd]
      exact hl _ (by rw [Proof.Siv.length_ctr (Spec.Siv.ctxCiph s.mem (s.gpr .r3) (s.gpr .r4).toNat) (fun y => Proof.Cmac.aesWith_length _ _ y),
        Proof.Cmac.bytesAt_length])

/-! ## `vg_aes_siv_init` -/

/-- A state satisfying `vg_aes_siv_init`'s precondition: a 32-byte key at
`0x1000`, the context at `0x2000` and the scratch buffer at `0x3000`. -/
def initSat : State where
  gpr r := match r with | .r3 => 0x1000 | .r4 => 32 | .r5 => 0x2000 | .r6 => 0x3000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 32⟩]
  wr := [⟨0x2000, 512⟩, ⟨0x3000, 112⟩]

theorem init_verified : Verified PPC64LE.target Impl.AesSiv.PPC64LE.init
    (Proof.AesSiv.initScratchContract PPC64LE.abi 0 14) :=
  Verified.of_correct init_correct init_ct (by
    sig_implies [Proof.AesSiv.initScratchContract, Proof.AesSiv.initScratchSig, Spec.Siv.initPre,
      Spec.Siv.initPost, initPPC64LE, PPC64LE.abi, PPC64LE.argRegs, List.getD] [initSat] using initSat)

/-- `initSat` without the scratch buffer. -/
def initFrameSat : State := { initSat with wr := [⟨0x2000, 512⟩] }

theorem initFrameSat_pre : ∃ s, (Spec.Siv.initContract PPC64LE.abi 144).pre s := by
  implies_sat [Spec.Siv.initContract, Spec.Siv.initSig, Spec.Siv.initPre, Spec.Siv.initPost,
    PPC64LE.abi, PPC64LE.argRegs, List.getD] [initFrameSat, initSat] using initFrameSat

/-- `init` with its scratch buffer in a frame of 144 bytes. -/
theorem init_framed : Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 144 .r6
    Impl.AesSiv.PPC64LE.init) (Spec.Siv.initContract PPC64LE.abi 144) :=
  Verified.stackScratch (sig := Spec.Siv.initSig) (nm := "scratch") (e := .u64) (n := 14)
    (pre := Spec.Siv.initPre PPC64LE.abi.ptrBits) (post := Spec.Siv.initPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 0) (bytes := 144) init_verified (by decide) (by decide)
    (Proof.AesSiv.initPre_local _) (Proof.AesSiv.initPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.AesSiv.initPostOut_local _ vs m m₁ m₂ r hl) initFrameSat_pre

/-! ## Satisfiable preconditions -/

/-- A state satisfying the precondition of `vg_aes_siv_encrypt` and
`vg_aes_siv_decrypt`, with no associated data and no data: the context at
`0x1000`, `siv` at `0x5000` and the working space at `0x4000`. -/
def encSat (rd wr : List Region) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 10 | .r5 => 0x2000 | .r7 => 0x3000 | .r9 => 0x5000 | .r10 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := rd
  wr := wr

theorem encSat_pre : ∃ s, (Proof.AesSiv.encryptScratchContract PPC64LE.abi 0 56).pre s := by
  sig_implies_sat [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, Spec.Siv.encryptPre,
    PPC64LE.abi, PPC64LE.argRegs, List.getD] [encSat, Mem.readW, Mem.read]
    using encSat [⟨0x1000, 512⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩, ⟨0x5000, 16⟩, ⟨0x4000, 448⟩]

theorem decSat_pre : ∃ s, (Proof.AesSiv.decryptScratchContract PPC64LE.abi 0 56).pre s := by
  sig_implies_sat [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Spec.Siv.decryptPre,
    Spec.Siv.decryptLeak, PPC64LE.abi, PPC64LE.argRegs, List.getD] [encSat, Mem.readW, Mem.read]
    using encSat [⟨0x1000, 512⟩, ⟨0x5000, 16⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩, ⟨0x4000, 448⟩]

theorem encFrameSat_pre : ∃ s, (Proof.AesSiv.encryptRoundsContract PPC64LE.abi 480).pre s := by
  implies_sat [Proof.AesSiv.encryptRoundsContract, Spec.Siv.encryptSig, Spec.Siv.encryptPre, Proof.AesSiv.encryptRoundsPost,
    PPC64LE.abi, PPC64LE.argRegs, List.getD] [encSat, Mem.readW, Mem.read]
    using encSat [⟨0x1000, 512⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩, ⟨0x5000, 16⟩]

theorem decFrameSat_pre : ∃ s, (Proof.AesSiv.decryptRoundsContract PPC64LE.abi 480).pre s := by
  implies_sat [Proof.AesSiv.decryptRoundsContract, Spec.Siv.decryptSig, Spec.Siv.decryptPre, Proof.AesSiv.decryptRoundsPost,
    Spec.Siv.decryptLeak, PPC64LE.abi, PPC64LE.argRegs, List.getD] [encSat, Mem.readW, Mem.read]
    using encSat [⟨0x1000, 512⟩, ⟨0x5000, 16⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩]

/-! ## Constant time -/

/-- Descriptors whose bytes are the same in two memories have the same words. -/
theorem descW_eq {m m' : Mem} {A : Addr} {N : Nat}
    (h : ∀ k < N * 16, m (A + BitVec.ofNat 64 k) = m' (A + BitVec.ofNat 64 k))
    {i j : Nat} (hi : i < N) (hj : j < 2) : descW m A i j = descW m' A i j := by
  have e := Mem.read_congr (m := m) (m' := m') (a := A + BitVec.ofNat 64 (16 * i + 8 * j))
    (n := 64 / 8) fun k hk => by rw [Offset.add_add]; exact h _ (by omega_using [hi, hj, hk])
  simp only [descW, Mem.readW, e]

/-- Two runs from the same public arguments: both from the public values of
the first, with the same descriptors. -/
theorem enc_two {s₁ s₂ : State} (A₂ : Args (cxOf s₂) s₂) (hA₂ : Ads (cxOf s₂) s₂.mem s₂)
    (hp : s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
      s₁.gpr .r10 = s₂.gpr .r10 ∧ ∀ i, i < (s₁.gpr .r6).toNat * 16 →
        s₁.mem (s₁.gpr .r5 + BitVec.ofNat 64 i) = s₂.mem (s₁.gpr .r5 + BitVec.ofNat 64 i)) :
    Args (cxOf s₁) s₂ ∧ Ads (cxOf s₁) s₂.mem s₂ ∧ DescAgree (cxOf s₁) s₁.mem s₂.mem := by
  obtain ⟨-, q3, q4, q5, q6, q7, q8, q9, q10, hd⟩ := hp
  have hcx : cxOf s₂ = cxOf s₁ := by simp only [cxOf, q3, q4, q5, q6, q7, q8, q9, q10]
  rw [hcx] at A₂ hA₂
  exact ⟨A₂, hA₂, fun i hi => ⟨descW_eq hd hi (by decide), descW_eq hd hi (by decide)⟩⟩

theorem encrypt_verified : Verified PPC64LE.target Impl.AesSiv.PPC64LE.encrypt
    (Proof.AesSiv.encryptScratchContract PPC64LE.abi 0 56) := by
  refine ⟨encrypt_correct, VG.Proof.Gather.PPC64LE.ct_of fun s₁ s₂ h₁ h₂ hp => ?_, encSat_pre⟩
  sig_pub [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, PPC64LE.abi, PPC64LE.argRegs,
    List.getD] at hp
  obtain ⟨A₁, hA₁, -⟩ := encPre_of h₁
  obtain ⟨A₂, hA₂, -⟩ := encPre_of h₂
  obtain ⟨A₂', hA₂', hd⟩ := enc_two A₂ hA₂ hp
  exact encrypt_rel A₁ A₂' hA₁ hA₂' hd hp.1

theorem decrypt_verified : Verified PPC64LE.target Impl.AesSiv.PPC64LE.decrypt
    (Proof.AesSiv.decryptScratchContract PPC64LE.abi 0 56) := by
  refine ⟨decrypt_correct, VG.Proof.Gather.PPC64LE.ct_of fun s₁ s₂ h₁ h₂ hp => ?_, decSat_pre⟩
  sig_pub [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Spec.Siv.decryptLeak,
    PPC64LE.abi, PPC64LE.argRegs, List.getD] at hp
  obtain ⟨hsp, -, hr⟩ := hp
  obtain ⟨A₁, hA₁⟩ := decPre_of h₁
  obtain ⟨A₂, hA₂⟩ := decPre_of h₂
  obtain ⟨A₂', hA₂', hd⟩ := enc_two A₂ hA₂ ⟨hsp, hr⟩
  exact decrypt_rel A₁ A₂' hA₁ hA₂' hd hsp

/-! ## The working space on the stack -/

/-- `encrypt` with its working space in a frame of 480 bytes. -/
theorem encrypt_framed : Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 480 .r10
    Impl.AesSiv.PPC64LE.encrypt) (Proof.AesSiv.encryptRoundsContract PPC64LE.abi 480) :=
  Verified.stackScratchLists (sig := Spec.Siv.encryptSig) (nm := "work") (e := .u64) (n := 56)
    (pre := Spec.Siv.encryptPre PPC64LE.abi.ptrBits) (post := Proof.AesSiv.encryptRoundsPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 0) (bytes := 480) encrypt_verified (by decide) (by decide)
    (Proof.AesSiv.encryptPre_local _) (Proof.AesSiv.encryptPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.AesSiv.encryptPostOut_local _ vs m m₁ m₂ r hl) encFrameSat_pre

/-- `decrypt` with its working space in a frame of 480 bytes. -/
theorem decrypt_framed : Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 480 .r10
    Impl.AesSiv.PPC64LE.decrypt) (Proof.AesSiv.decryptRoundsContract PPC64LE.abi 480) :=
  Verified.stackScratchLists (sig := Spec.Siv.decryptSig) (nm := "work") (e := .u64) (n := 56)
    (pre := Spec.Siv.decryptPre PPC64LE.abi.ptrBits) (post := Proof.AesSiv.decryptRoundsPost PPC64LE.abi.ptrBits)
    (wa := true) (stack := 0) (bytes := 480) (leak := some (Spec.Siv.decryptLeak PPC64LE.abi.ptrBits))
    decrypt_verified (by decide) (by decide)
    (Proof.AesSiv.decryptPre_local _) (Proof.AesSiv.decryptPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.AesSiv.decryptPostOut_local _ vs m m₁ m₂ r hl) decFrameSat_pre
    (hleak := Proof.AesSiv.decryptLeak_local _)

end VG.Proof.AesSiv.PPC64LE

end

/-!
# AES-SIV on PPC64LE, without secret residue

`vg_aes_siv_init`, `vg_aes_siv_encrypt` and `vg_aes_siv_decrypt`, each
followed by `Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which
clears the volatile registers they may write and the whole frame
(`withStackScratch`: 144 bytes for `init`, 480 for the others) that holds
their working space, the key schedules and their callees' working space
among it, which they do not wipe themselves. Their postconditions read the
memory on return only within the context, the data and `siv`, as on
AArch64 (`Proof/AesSiv/AArch64/Frame.lean`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Postconditions -/

theorem initOut (stack : Nat) :
    PostOut (Spec.Siv.initContract PPC64LE.abi stack) (Spec.Siv.initSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.AesSiv.initPostOut_local _)

theorem encryptOut (stack : Nat) :
    PostOut (Spec.Siv.encryptContract PPC64LE.abi stack) (Spec.Siv.encryptSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ctx, rd, ads, cnt, data, len, siv], _ =>
      simp only [Spec.Siv.encryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr] (Spec.Siv.encryptPost 64) _ m m₁ r at h
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr] (Spec.Siv.encryptPost 64) _ m m₂ r
      dsimp only [Curry.apply, Spec.Siv.encryptPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
      intro key hk
      rw [h key hk, Proof.AesSiv.bytesAt_congr fun i hi => Proof.AesSiv.agree_of hb.2.2 i (by omega),
        Proof.AesSiv.bytesAt_congr fun i hi => Proof.AesSiv.agree_of hb.2.1 i (by simpa using hi)]

theorem decryptOut (stack : Nat) :
    PostOut (Spec.Siv.decryptContract PPC64LE.abi stack) (Spec.Siv.decryptSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ctx, rd, ads, cnt, data, len, siv], _ =>
      simp only [Spec.Siv.decryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr] (Spec.Siv.decryptPost 64) _ m m₁ r at h
      change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.addr,
        ArgWord.int 64, ArgWord.addr] (Spec.Siv.decryptPost 64) _ m m₂ r
      dsimp only [Curry.apply, Spec.Siv.decryptPost, ArgWord.ofRaw, IntTy.bits] at h ⊢
      intro key hk
      have e := Proof.AesSiv.bytesAt_congr (n := (BitVec.setWidth 64 len).toNat) fun i hi =>
        Proof.AesSiv.agree_of hb.2.1 i (by simpa using hi)
      rw [e]
      exact h key hk

/-! ## The functions as emitted -/

/-- `vg_aes_siv_init` as emitted (`Impl.AesSiv.PPC64LE.Fn.init`) meets its
contract in constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesSiv.PPC64LE.Fn.init
      (Spec.Siv.initContract PPC64LE.abi (144 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Siv.initApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 144 .r6 Impl.AesSiv.PPC64LE.init
      verified := Proof.AesSiv.PPC64LE.init_framed }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v19], []⟩
    (initOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 32])

/-- `vg_aes_siv_encrypt` as emitted (`Impl.AesSiv.PPC64LE.Fn.encrypt`) meets its
contract in constant time and returns without secret residue. -/
theorem encrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesSiv.PPC64LE.Fn.encrypt
      (Spec.Siv.encryptContract PPC64LE.abi (480 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Siv.encryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.encrypt
      verified := Proof.AesSiv.encrypt_keyed Proof.AesSiv.PPC64LE.encrypt_framed }
    480 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v19], []⟩
    (encryptOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 10])

/-- `vg_aes_siv_decrypt` as emitted (`Impl.AesSiv.PPC64LE.Fn.decrypt`) meets its
contract in constant time and returns without secret residue. -/
theorem decrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesSiv.PPC64LE.Fn.decrypt
      (Spec.Siv.decryptContract PPC64LE.abi (480 + 56)) 32 :=
  framedScrubbedAll (api := Spec.Siv.decryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.decrypt
      verified := Proof.AesSiv.decrypt_keyed Proof.AesSiv.PPC64LE.decrypt_framed }
    480 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v19], []⟩
    (decryptOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 10])

end VG.Proof.AesSiv.PPC64LE.Scrub
