module

public import VerifiedGarbage.Impl.AesSiv.PPC64LE
public import VerifiedGarbage.Impl.AesSiv.PPC64LE.Fn
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.AesCcm.PPC64LE.Rel
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.Enc
public import VerifiedGarbage.Proof.AesSiv.PPC64LE.Entry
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
import VerifiedGarbage.Proof.AesCcm.PPC64LE.Wp
import VerifiedGarbage.Proof.AesSiv.PPC64LE.CtrCT
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Dec
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Fn
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Init
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Long
import VerifiedGarbage.Proof.AesSiv.PPC64LE.Rel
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
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.CtrCT
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Dec
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Enc
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Fn
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Long
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.MacCT
meta import VerifiedGarbage.Proof.AesSiv.PPC64LE.Rel
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Gather.PPC64LE.LoopCT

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
    match vs, hlen with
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
    match vs, hlen with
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
      (Spec.Siv.initContract PPC64LE.abi 144) 0 :=
  verifiedScrubbedAll (api := Spec.Siv.initApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 144 .r6 Impl.AesSiv.PPC64LE.init
      verified := Proof.AesSiv.PPC64LE.init_framed }
    144 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v19], []⟩
    (initOut _)
    (by dsimp only; lit_decide)

/-- `vg_aes_siv_encrypt` as emitted (`Impl.AesSiv.PPC64LE.Fn.encrypt`) meets its
contract in constant time and returns without secret residue. -/
theorem encrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesSiv.PPC64LE.Fn.encrypt
      (Spec.Siv.encryptContract PPC64LE.abi 480) 0 :=
  verifiedScrubbedAll (api := Spec.Siv.encryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.encrypt
      verified := Proof.AesSiv.encrypt_keyed Proof.AesSiv.PPC64LE.encrypt_framed }
    480 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v19], []⟩
    (encryptOut _)
    (by dsimp only; lit_decide)

/-- `vg_aes_siv_decrypt` as emitted (`Impl.AesSiv.PPC64LE.Fn.decrypt`) meets its
contract in constant time and returns without secret residue. -/
theorem decrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesSiv.PPC64LE.Fn.decrypt
      (Spec.Siv.decryptContract PPC64LE.abi 480) 32 :=
  verifiedScrubbedAll (api := Spec.Siv.decryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.decrypt
      verified := Proof.AesSiv.decrypt_keyed Proof.AesSiv.PPC64LE.decrypt_framed }
    480 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v19], []⟩
    (decryptOut _)
    (by dsimp only; lit_decide)

end VG.Proof.AesSiv.PPC64LE.Scrub
