module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.DirectGather
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.Fn
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Blocks
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTAbsorb
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTBase
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTFin
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOpen
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Bind
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Bulk
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Finish
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Loop
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Return
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Frame
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.OpenTo.CT
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealEntry
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Verified
public import VerifiedGarbage.Proof.AesGcm.RoundsTo
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Gather.PPC64LE.LoopCT
public import VerifiedGarbage.Proof.Gcm.PPC64LE.Ghash
public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
import VerifiedGarbage.Proof.AesGcm.Local
import VerifiedGarbage.Proof.Aes.PPC64LE.CodeLit
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Absorb
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Blocks.Lit
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOne
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTSeal
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTVerify
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Compare
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CryptOk
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Fn
import VerifiedGarbage.Proof.AesGcm.PPC64LE.GatherSplit.Contract
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Seal
import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealFused
import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.CT
import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Lit
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamCrypt
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamVerify
import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Alloc
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Gcm.PPC64LE.Vpmsum.Lit
meta import VerifiedGarbage.Impl.AesGcm.PPC64LE
meta import VerifiedGarbage.Impl.AesGcm.PPC64LE.DirectGather
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Absorb
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTAbsorb
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTBase
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTFin
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOpen
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTSeal
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTVerify
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Compare
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.CryptOk
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Bind
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Finish
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Fn
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.OpenTo.CT
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.Seal
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealFused
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.CT
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Verified
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamCrypt
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamVerify
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
meta import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.SigEval

/-! ### `AesGcm.PPC64LE.OpenTo.SplitCT`, which only this module used -/

section

/-! ### `AesGcm.PPC64LE.OpenTo.PassCT`, which only this module used -/

section

/-!
# AES-GCM on PPC64LE: `vg_aes_gcm_open_split`'s data pass is constant time

Untrusted: everything here is checked by Lean. From states whose arguments
are the same (`PI`): `wholeArgs` by the taint analysis, the call of
`vg_aes_gcm_decrypt_blocks_to` with the same arguments in both runs
(`RelCT.callEx`), the last bytes by `open`'s tail (`cryptTailWith_ct`),
`absorb` and `finTag` (`pass_ct`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE.Pass

open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE VG.Impl.AesGcm.PPC64LE.OpenTo
open VG.Spec.Gcm (blockAt)

/-- Before the data's pass, with the arguments of both runs. -/
def PI (c st w sp : Addr) (R : Nat) (A S N : BitVec 64) (D : Addr) (s : State) : Prop :=
  ∃ V : Reg → BitVec 64, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r22 = A ∧ V .r27 = S ∧ V .r23 = N ∧
    WholeIn V sp R D s

/-- After `wholeArgs`. -/
def AI (c st w sp : Addr) (R : Nat) (A S N : BitVec 64) (D : Addr) (t : State) : Prop :=
  ∃ V s, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r22 = A ∧ V .r27 = S ∧ V .r23 = N ∧
    WholeIn V sp R D s ∧ ArgsOut V R D s t

/-- After `whole`. -/
def QI (c st w sp : Addr) (R : Nat) (A S N : BitVec 64) (D : Addr) (t : State) : Prop :=
  ∃ V s, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r22 = A ∧ V .r27 = S ∧ V .r23 = N ∧
    WholeIn V sp R D s ∧ WholeOut V sp R D s t

/-- After `partArgs`. -/
def P2 (c st w sp : Addr) (R : Nat) (A S N : BitVec 64) (D : Addr) (t : State) : Prop :=
  ∃ V s s₁, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r22 = A ∧ V .r27 = S ∧ V .r23 = N ∧
    WholeIn V sp R D s ∧ WholeOut V sp R D s s₁ ∧ PartOut V D s₁ t

/-- After the last bytes: the source still to absorb. -/
def EI (c st w sp : Addr) (R : Nat) (A S N : BitVec 64) (t : State) : Prop :=
  ∃ V : Reg → BitVec 64, V .r29 = c ∧ V .r30 = st ∧ V .r31 = w ∧ V .r28 = BitVec.ofNat 64 R ∧ V .r22 = A ∧
    V .r27 = S ∧ V .r23 = N ∧ Env V sp t ∧ DataOk st w t S N.toNat

section
variable {c st w sp : Addr} {R : Nat} {A S N : BitVec 64} {D : Addr}

theorem wholeArgs_taint : ∃ h, (VG.Taint.check VG.PPC64LE.taint
    (Taint.ofRegs [.r23, .r27, .r28, .r29, .r30, .r31]) (.block wholeArgs) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem partArgs_taint : ∃ h, (VG.Taint.check VG.PPC64LE.taint
    (Taint.ofRegs [.r23, .r26, .r27]) (.block partArgs) h).isSome = true := ⟨_, by taint_decide⟩

theorem tailSetup_taint : ∃ h, (VG.Taint.check VG.PPC64LE.taint
    (Taint.ofRegs [.r23, .r27]) (.block SealFused.tailSetup) h).isSome = true := ⟨_, by taint_decide⟩

theorem whole_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]
    (L : Lay c st w) : CT (PI c st w sp R A S N D) whole := by
  obtain ⟨_, hc⟩ := wholeArgs_taint
  refine CT.seq (J := AI c st w sp R A S N D) ?_
    (fun s ⟨V, a, b, d, e, f, g, h⟩ => WP.mono (argsOut h) fun t ht => ⟨V, s, a, b, d, e, f, g, h, ht⟩) ?_
  · refine CT.taint _ (fun s₁ s₂ ⟨V₁, a₁, b₁, d₁, _, f₁, g₁, h₁⟩ ⟨V₂, a₂, b₂, d₂, _, f₂, g₂, h₂⟩ =>
      ⟨h₁.env.sp.trans h₂.env.sp.symm, fun r hr => ?_⟩) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h₁.env.fr .r23 (by decide), h₂.env.fr .r23 (by decide), g₁, g₂]
    · rw [h₁.env.fr .r27 (by decide), h₂.env.fr .r27 (by decide), f₁, f₂]
    · rw [h₁.env.fr .r28 (by decide), h₂.env.fr .r28 (by decide), h₁.r28, h₂.r28]
    · rw [h₁.env.r29, h₂.env.r29, a₁, a₂]
    · rw [h₁.env.r30, h₂.env.r30, b₁, b₂]
    · rw [h₁.env.r31, h₂.env.r31, d₁, d₂]
  · refine RelCT.callEx SplitBlocks.decryptTo_correct SplitBlocks.decryptTo_ct
      fun t₁ t₂ ⟨⟨V₁, s₁, a₁, b₁, d₁, _, f₁, g₁, h₁, o₁⟩, ⟨V₂, s₂, a₂, b₂, d₂, _, f₂, g₂, h₂, o₂⟩⟩ => ?_
    obtain ⟨p₁, r₁, w₁⟩ := whole_call (L.v a₁ b₁ d₁) h₁ o₁
    obtain ⟨p₂, r₂, w₂⟩ := whole_call (L.v a₂ b₂ d₂) h₂ o₂
    refine ⟨callRd V₁, callWr V₁ D, callRd V₂, callWr V₂ D, p₁, p₂, ?_, r₁, w₁, r₂, w₂⟩
    have sp₁ : t₁.sp = sp := o₁.keeps.sp.trans h₁.env.sp
    have sp₂ : t₂.sp = sp := o₂.keeps.sp.trans h₂.env.sp
    sig_eval [Proof.Gcm.decryptBlocksToContract, Proof.Gcm.decryptBlocksToSig, PPC64LE.abi, PPC64LE.argRegs]
    simp only [o₁.r3, o₁.r4, o₁.r5, o₁.r6, o₁.r7, o₁.r8, o₁.r9, o₁.r10,
      o₂.r3, o₂.r4, o₂.r5, o₂.r6, o₂.r7, o₂.r8, o₂.r9, o₂.r10, a₁, a₂, b₁, b₂, d₁, d₂, f₁, f₂,
      Q, g₁, g₂, sp₁, sp₂]
    trivial

theorem whole_qi [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] (L : Lay c st w)
    {s : State} (hs : PI c st w sp R A S N D s) : WP isa whole s (QI c st w sp R A S N D) := by
  obtain ⟨V, a, b, d, e, f, g, h⟩ := hs
  exact WP.mono (whole_ok (L.v a b d) h) fun t ht => ⟨V, s, a, b, d, e, f, g, h, ht⟩

theorem partArgs_p2 {s : State} (hs : QI c st w sp R A S N D s) :
    WP isa (.block partArgs) s (P2 c st w sp R A S N D) := by
  obtain ⟨V, s₀, a, b, d, e, f, g, h, hw⟩ := hs
  exact WP.mono (partArgs_ok hw.env hw.r26) fun t ⟨a24, a25, a26, g₂, k₂⟩ =>
    ⟨V, s₀, s, a, b, d, e, f, g, h, hw, ⟨a24, a25, a26, g₂, k₂⟩⟩

theorem p2_tail (L : Lay c st w) {s : State} (hs : P2 c st w sp R A S N D s) :
    TailI true c st w sp R (S + BitVec.ofNat 64 (16 * (N.toNat / 16)))
      (D + BitVec.ofNat 64 (16 * (N.toNat / 16))) (N.toNat - 16 * (N.toNat / 16)) s := by
  obtain ⟨V, s₀, s₁, a, b, d, _, f, g, h, hw, p⟩ := hs
  have t := tail_in (L.v a b d) h hw p
  simp only [Q, f, g] at t
  exact ⟨V, _, _, _, _, a, b, d, t⟩

theorem tail_ei (L : Lay c st w) {s : State} (hs : P2 c st w sp R A S N D s) :
    WP isa (cryptTailWith true) s (EI c st w sp R A S N) := by
  obtain ⟨V, s₀, s₁, a, b, d, e, f, g, h, hw, p⟩ := hs
  have hk : (V .r23).toNat - 16 * Q V < 16 := by show _ - 16 * ((V .r23).toNat / 16) < 16; omega_using []
  refine WP.mono (WP.with_rdwr (cryptTailWith_ok (L.v a b d) (tail_in (L.v a b d) h hw p) hk))
    fun t ⟨o, rd, wr, _⟩ => ⟨V, a, b, d, h.r28, e, f, g, o.env, ?_⟩
  rw [← b, ← d, ← f, ← g]
  exact h.src.of_eq (rd.trans (p.keeps.rd.trans hw.rd)) (wr.trans (p.keeps.wr.trans hw.wr))

theorem tailSetup_abs {s : State} (hs : EI c st w sp R A S N s) :
    WP isa (.block SealFused.tailSetup) s fun t =>
      AbsI c st w sp 16 (S + BitVec.ofNat 64 (16 * (N.toNat / 16))) (N.toNat % 16) 0 t ∧
      EI c st w sp R A S N t := by
  obtain ⟨V, a, b, d, e, f, g, i, he, hd⟩ := hs
  refine WP.mono (SealFused.tailSetup_ok he) fun t ⟨h24, h25, h26, hg, hk⟩ => ?_
  have het := he.keep (fun r hr => hg r (by revert r; decide) (by revert r; decide)
    (by revert r; decide) (by revert r; decide) (by revert r; decide)) hk.sp hk.rd hk.wr
  have hds := hd.drop (j := 16 * (N.toNat / 16)) (by omega_using [])
  rw [show N.toNat - 16 * (N.toNat / 16) = N.toNat % 16 by omega_using []] at hds
  refine ⟨⟨V, blockAt t.mem (V .r29 + BitVec.ofNat 64 240), [], a, b, d, rfl,
    ⟨het, by rw [h24, g, i], by rw [h25, i], h26, by rw [b, d]; exact hds.of_eq hk.rd hk.wr, rfl⟩⟩,
    ⟨V, a, b, d, e, f, g, i, het, hd.of_eq hk.rd hk.wr⟩⟩

theorem abs_fti [VG.Proof.Gcm.PPC64LE.GhashLaw] (L : Lay c st w) {s : State}
    (hs : AbsI c st w sp 16 (S + BitVec.ofNat 64 (16 * (N.toNat / 16))) (N.toNat % 16) 0 s ∧
      EI c st w sp R A S N s) :
    WP isa (absorb 16) s (FTI c st w sp R A N) := by
  obtain ⟨⟨V', H, x, a', b', d', _, ai⟩, ⟨V, a, b, d, e, f, g, i, he, _⟩⟩ := hs
  refine WP.mono (absorb_ok (L.v a' b' d') (.inr rfl) ai) fun t ab => ⟨V, a, b, d, e, f, i, ?_⟩
  have hV : ∀ r ∈ frozen, V r = V' r := fun r hr => (he.fr r hr).symm.trans (ai.env.fr r hr)
  exact ⟨fun r hr => (ab.env.fr r hr).trans (hV r hr).symm, ab.env.sp,
    by rw [hV .r29 (by decide), hV .r30 (by decide), hV .r31 (by decide)]; exact ab.env.perm⟩

theorem passData_wp [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] (L : Lay c st w)
    {s : State} (hs : PI c st w sp R A S N D s) : WP isa passData s (FTI c st w sp R A N) :=
  WP.seq (WP.mono (whole_qi L hs) fun _ ht => WP.seq (WP.seq (WP.mono (partArgs_p2 ht) fun _ hu =>
    WP.mono (tail_ei L hu) fun _ hv => WP.seq (WP.mono (tailSetup_abs hv) fun _ hx => abs_fti L hx))))

theorem pass_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] (L : Lay c st w)
    (hv : R = 10 ∨ R = 12 ∨ R = 14) : CT (PI c st w sp R A S N D) (.seq passData (finTag 112)) := by
  refine CT.seq (J := FTI c st w sp R A N) ?_ (fun s hs => passData_wp L hs) (finTag_ct L (.inr rfl) hv)
  refine CT.seq (J := QI c st w sp R A S N D) (whole_ct L) (fun s hs => whole_qi L hs) ?_
  refine CT.seq (J := EI c st w sp R A S N) ?_
    (fun s hs => WP.seq (WP.mono (partArgs_p2 hs) fun t ht => tail_ei L ht)) ?_
  · refine CT.seq (J := P2 c st w sp R A S N D) ?_ (fun s hs => partArgs_p2 hs)
      ((cryptTailWith_ct L).mono fun s hs => p2_tail L hs)
    obtain ⟨_, hc⟩ := partArgs_taint
    refine CT.taint _ (fun s₁ s₂ ⟨V₁, _, _, _, _, _, f₁, g₁, _, hw₁⟩ ⟨V₂, _, _, _, _, _, f₂, g₂, _, hw₂⟩ =>
      ⟨hw₁.env.sp.trans hw₂.env.sp.symm, fun r hr => ?_⟩) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hw₁.env.fr .r23 (by decide), hw₂.env.fr .r23 (by decide), g₁, g₂]
    · rw [hw₁.r26, hw₂.r26]
    · rw [hw₁.env.fr .r27 (by decide), hw₂.env.fr .r27 (by decide), f₁, f₂]
  · refine CT.seq (J := fun s => AbsI c st w sp 16 (S + BitVec.ofNat 64 (16 * (N.toNat / 16))) (N.toNat % 16) 0 s ∧
      EI c st w sp R A S N s) ?_ (fun s hs => tailSetup_abs hs)
      ((absorb_ct L (.inr rfl) (q := 0) (by decide)).mono fun s hs => hs.1)
    obtain ⟨_, hc⟩ := tailSetup_taint
    refine CT.taint _ (fun s₁ s₂ ⟨V₁, _, _, _, _, _, g₁, i₁, he₁, _⟩ ⟨V₂, _, _, _, _, _, g₂, i₂, he₂, _⟩ =>
      ⟨he₁.sp.trans he₂.sp.symm, fun r hr => ?_⟩) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [he₁.fr .r23 (by decide), he₂.fr .r23 (by decide), i₁, i₂]
    · rw [he₁.fr .r27 (by decide), he₂.fr .r27 (by decide), g₁, g₂]

end

end VG.Proof.AesGcm.PPC64LE.Pass

end

end

/-!
# AES-GCM on PPC64LE: `vg_aes_gcm_open_split` is constant time

Untrusted: everything here is checked by Lean. `vg_aes_gcm_open_split`
branches on the tag length, which is public, and on the data's length; it
does not branch on whether the tags are equal. Its entry and the tag
length are `open`'s (`CTOpen.lean`); after them, `oneAad` and `recv` are
`open`'s, the data's pass is `pass_ct` (`PassCT.lean`), from what the entry
leaves of the destination (`DstX`), and `cmp 112` is checked by the taint
analysis (`passRest_ct`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE

open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE VG.Impl.AesGcm.PPC64LE.OpenTo
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt zeros padLen)
open VG.Proof.Gcm (Absorbed)

/-- What the data's pass needs of the destination `Dst` (at `sp + 120`). -/
def DstX (c W sp : Addr) (S Ln : BitVec 64) (Dst : Addr) (s : State) : Prop :=
  DataW c (W + BitVec.ofNat 64 16) W s Dst Ln.toNat ∧ (⟨S, Ln.toNat⟩ : Region).Disjoint ⟨Dst, Ln.toNat⟩ ∧
    InRegions (s.rd ++ s.wr) (sp + BitVec.ofNat 64 120) 8 ∧ s.mem.readW (sp + BitVec.ofNat 64 120) 64 = Dst ∧
    (⟨sp + BitVec.ofNat 64 120, 8⟩ : Region).Disjoint ⟨W, 1152⟩ ∧
    W.toNat + 1152 ≤ 2 ^ 64 ∧ (⟨c, 256⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 448, 704⟩ ∧
    (⟨S, Ln.toNat⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 448, 704⟩ ∧ (⟨Dst, Ln.toNat⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 448, 704⟩ ∧
    Covers [⟨W + BitVec.ofNat 64 448, 704⟩] s.wr

abbrev DOk : Addr → Addr → Addr → State → Addr → Nat → Prop := fun _ st w s D n => DataOk st w s D n

theorem DstX.frame {c W sp : Addr} {S Ln : BitVec 64} {Dst : Addr} {s t : State} (h : DstX c W sp S Ln Dst s)
    (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) {rs : List Region} (hf : Frame rs s.mem t.mem)
    (hW : ∀ r ∈ rs, ∃ r' ∈ [(⟨W, 1152⟩ : Region)], Region.Sub r r') : DstX c W sp S Ln Dst t := by
  obtain ⟨hd, hsd, hi, hv, hA, k₁, k₂, k₃, k₄, k₅⟩ := h
  refine ⟨hd.of_eq hrd hwr, hsd, by rw [hrd, hwr]; exact hi, ?_, hA, k₁, k₂, k₃, k₄, by rw [hwr]; exact k₅⟩
  rw [Frame.readW hf (Region.contains_self _ _) (fun r hr => by
    obtain ⟨r', hr', hs⟩ := hW r hr
    simp only [List.mem_singleton] at hr'; subst hr'
    exact hA.sub_right hs) (by decide)]
  exact hv

section
variable {c W sp : Addr} {R : Nat} {Np : Addr} {n : Nat} {Ad A S Ln T TL : BitVec 64} {Dst : Addr}
  (L : Lay c (W + BitVec.ofNat 64 16) W) (hR : R = 10 ∨ R = 12 ∨ R = 14)
  (hTd : (⟨T, TL.toNat⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 256, 16⟩) (t1 : 1 ≤ TL.toNat) (t16 : TL.toNat ≤ 16)
include L hR hTd t1 t16

/-- `vg_aes_gcm_open_split` from `oneAad` on, once the tag length is allowed. -/
theorem passRest_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    CT (fun s => (OneOP DOk c W sp R Np n Ad A S Ln T TL s ∧ s.gpr .r24 = Np ∧
      s.gpr .r25 = BitVec.ofNat 64 n) ∧ DstX c W sp S Ln Dst s)
    (.seq oneAad (.seq recv (.seq (.ite (.zero .d .r23) (oneTag 112) (.seq passData (finTag 112)))
      (cmp 112)))) := by
  have hP := dataOk_ok
  let J₁ : State → Prop := fun s => OneOP DOk c W sp R Np n Ad A S Ln T TL s ∧ OneAbs c W A s ∧
    DstX c W sp S Ln Dst s
  -- `oneAad`
  refine CT.seq (J := J₁) ((oneAad_ctP L hP).mono fun s h => ⟨h.1.1.1, h.1.2⟩) (fun s ⟨⟨hT, h24, h25⟩, hX⟩ => ?_) ?_
  · obtain ⟨V, a, b, d, e, f, g, i, j, k, he, hN, hA, hD⟩ := hT.1
    refine WP.mono (WP.with_rdwr (oneAad_ok (L.v a b d) he rfl h24 h25 f (by rw [b, d]; exact hN)
      (by rw [b, d, g, i]; exact hA))) fun s' ⟨oa, rd, wr, _⟩ => ⟨OneOP.keep hP hT (fun r hr => (he.fr r hr).symm)
        oa.env rd wr, ⟨blockAt s.mem (V .r29 + BitVec.ofNat 64 240), bytesAt s.mem (V .r21) (V .r22).toNat,
        by rw [← a]; exact oa.hH, by rw [i, length_bytesAt], by rw [← b]; exact oa.abs⟩, hX.frame rd wr oa.frame ?_⟩
    rw [b, d]; exact inW_j0
  -- `recv`
  refine CT.seq (J := J₁) ?_ (fun s ⟨hT, hab, hX⟩ => ?_) ?_
  · obtain ⟨_, hc⟩ := recv_taint
    refine CT.taint _ (fun s₁ s₂ ⟨⟨⟨_, _, _, d₁, _, _, _, _, _, _, h₁, _⟩, a₁, b₁, _⟩, _⟩
      ⟨⟨⟨_, _, _, d₂, _, _, _, _, _, _, h₂, _⟩, a₂, b₂, _⟩, _⟩ => ⟨h₁.sp.trans h₂.sp.symm, fun r hr => ?_⟩) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [b₁, b₂]
    · rw [a₁, a₂]
    · rw [h₁.r31, h₂.r31, d₁, d₂]
  · obtain ⟨V, a, b, d, e, f, g, i, j, k, he, hN, hA, hD⟩ := hT.1
    have h19 : V .r19 = BitVec.ofNat 64 TL.toNat := by rw [← he.fr _ (by decide), hT.2.2.1]; simp
    have h20 : V .r20 = T := by rw [← he.fr _ (by decide), hT.2.1]
    refine WP.mono (recv_ok he h19 t1 t16 (by rw [h20]; exact hT.2.2.2) (by rw [h20, d]; exact hTd))
      fun s' ⟨_, hf, g', k'⟩ => ?_
    have he' := he.keep (fun r hr => g' r (by revert r; decide) (by revert r; decide) (by revert r; decide)
      (by revert r; decide) (by revert r; decide)) k'.sp k'.rd k'.wr
    rw [d] at hf
    obtain ⟨H, x, hH, hl, hx⟩ := hab
    have hst : ∀ {e k : Nat}, e + k ≤ 80 → ∀ r ∈ [(⟨W + BitVec.ofNat 64 256, 16⟩ : Region)],
        (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 e, k⟩ : Region).Disjoint r := by
      intro e k hek r hr; simp only [List.mem_singleton] at hr; subst hr
      exact L.st_w hek (.inr ⟨by decide, by decide⟩)
    refine ⟨OneOP.keep hP hT (fun r hr => (he.fr r hr).symm) he' k'.rd k'.wr, ⟨H, x, ?_, hl, ?_⟩,
      hX.frame k'.rd k'.wr hf (inW_at (d := 256) (by decide))⟩
    · rw [blockAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (L.cw'.sub_left (Lay.ctxSub (by decide))).sub_right (Lay.wSub (by decide)))]
      exact hH
    · refine hx.congr (blockAt_frame hf (hst (by decide))) (bytesAt_frame hf (hst ?_) (by omega_using []))
      have := Nat.mod_lt (x ++ zeros (padLen x.length)).length (by decide : 0 < 16)
      omega_using []
  -- the data and its tag
  refine CT.seq (J := OneOP DOk c W sp R Np n Ad A S Ln T TL) ?_ (fun s ⟨hT, hab, hX⟩ => ?_) ?_
  · have ev : ∀ s, J₁ s → isa.eval (.zero .d .r23) s = some (decide (Ln.toNat = 0)) :=
      fun s ⟨⟨⟨_, _, _, _, _, _, _, _, _, k, he, _⟩, _⟩, _⟩ =>
        eval_zero (by rw [he.ofNat (r := .r23) (by decide), k]) Ln.isLt
    refine CT.ite _ ev (fun _ => (oneTag_ctP L hP (.inr rfl) hR).mono fun s h => h.1.1)
      (fun _ => (Pass.pass_ct (sp := sp) (A := A) (S := S) (N := Ln) (D := Dst) L hR).mono fun s ⟨hT, _, hX⟩ => ?_)
    obtain ⟨V, a, b, d, e, f, g, i, j, k, he, hN, hA, hD⟩ := hT.1
    obtain ⟨hd, hsd, hi, hv, _, k₁, k₂, k₃, k₄, k₅⟩ := hX
    exact ⟨V, a, b, d, i, j, k, ⟨he, e, hR, by rw [b, d, j, k]; exact hD, by rw [a, b, d, k]; exact hd,
      by rw [j, k]; exact hsd, hi, hv, by rw [d]; exact k₁, by rw [a, d]; exact k₂,
      by rw [b, d]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide),
      by rw [j, k, d]; exact k₃, by rw [k, d]; exact k₄, by rw [d]; exact k₅⟩⟩
  · obtain ⟨V, a, b, d, e, f, g, i, j, k, he, hN, hA, hD⟩ := hT.1
    obtain ⟨H, x, hH, hl, hx⟩ := hab
    refine WP.ite _ (eval_zero (by rw [he.ofNat (r := .r23) (by decide), k]) Ln.isLt) (fun _ => ?_) (fun hb => ?_)
    · exact WP.mono (WP.with_rdwr (oneTag_ok (L.v a b d) (o := 112) (.inr rfl) (H := H) (a := x) he e hR
        (by rw [a]; exact hH) (by rw [i]; exact hl) (by rw [b]; exact hx) (by rw [b, d, j, k]; exact hD)))
        fun s' ⟨ot, rd, wr, _⟩ => OneOP.keep hP hT (fun r hr => (he.fr r hr).symm) ot.env rd wr
    · have hpos : 0 < (V .r23).toNat := by rw [k]; have := of_decide_eq_false hb; omega_using [this]
      obtain ⟨hd, hsd, hi, hv, _, k₁, k₂, k₃, k₄, k₅⟩ := hX
      have wi : Pass.WholeIn V sp R Dst s :=
        ⟨he, e, hR, by rw [b, d, j, k]; exact hD, by rw [a, b, d, k]; exact hd, by rw [j, k]; exact hsd, hi, hv,
          by rw [d]; exact k₁, by rw [a, d]; exact k₂,
          by rw [b, d]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide),
          by rw [j, k, d]; exact k₃, by rw [k, d]; exact k₄, by rw [d]; exact k₅⟩
      refine WP.mono (Pass.pass_ok (L.v a b d) wi (by rw [i]; exact hl) hpos ?_) fun s' po =>
        OneOP.keep hP hT (fun r hr => (he.fr r hr).symm) po.env po.rd po.wr
      rw [ctxH_eq, a, b]; exact hH ▸ hx
  -- `cmp 112`
  obtain ⟨_, hc⟩ := cmp112_taint
  refine CT.taint _ (fun s₁ s₂ ⟨⟨_, _, _, d₁, _, _, _, _, _, _, h₁, _⟩, _, b₁, _⟩
    ⟨⟨_, _, _, d₂, _, _, _, _, _, _, h₂, _⟩, _, b₂, _⟩ => ⟨h₁.sp.trans h₂.sp.symm, fun r hr => ?_⟩) hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [b₁, b₂]
  · rw [h₁.r31, h₂.r31, d₁, d₂]

end

/-- After the entry (and `r25` restored), what the pieces up to the
comparison of the tags need. -/
theorem split_one {t₀ s : State} (h : splitPre t₀) (h1 : SO1 (stackArg t₀ 2) (stackArg t₀ 0) t₀ s)
    (h19 : s.gpr .r19 = stackArg t₀ 1) :
    OneOP DOk (t₀.gpr .r3) (stackArg t₀ 2) t₀.sp (t₀.gpr .r4).toNat
      (t₀.gpr .r5) (t₀.gpr .r6).toNat (t₀.gpr .r7) (t₀.gpr .r8) (t₀.gpr .r9) (t₀.gpr .r10) (stackArg t₀ 0)
      (stackArg t₀ 1) s := by
  have hp := HeadPre.of_split h
  have hk₁ := h1.en.keeps
  have toN : ∀ {x : BitVec 64}, x = BitVec.ofNat 64 x.toNat := fun {x} => by simp
  refine ⟨⟨s.gpr, h1.r29, h1.r30, h1.r31, by rw [h1.r28]; exact toN, by rw [h1.r18]; exact toN, h1.r21,
    h1.r22, h1.r27, h1.r23, one_env h1 hp.ctx hp.w, ?_, ?_, ?_⟩, h1.r20, h19, ?_⟩
  · exact ⟨by rw [hk₁.rd, hk₁.wr]; exact hp.nonce, (t₀.gpr .r6).isLt, hp.fn,
      hp.dnW.sub_right (Offset.sub_base _ (by decide)), hp.dnW.sub_right (Region.sub_prefix (by decide))⟩
  · exact ⟨by rw [hk₁.rd, hk₁.wr]; exact hp.aad, (t₀.gpr .r8).isLt, hp.fa,
      hp.daW.sub_right (Offset.sub_base _ (by decide)), hp.daW.sub_right (Region.sub_prefix (by decide))⟩
  · exact ⟨by rw [hk₁.rd, hk₁.wr]; exact hp.data, (t₀.gpr .r10).isLt, hp.fd,
      hp.ddW.sub_right (Offset.sub_base _ (by decide)), hp.ddW.sub_right (Region.sub_prefix (by decide))⟩
  · rw [hk₁.rd, hk₁.wr]; exact hp.tag

/-- After the entry, what the data's pass needs of the destination. -/
theorem split_dstx {t₀ s : State} (h : splitPre t₀) (h1 : SO1 (stackArg t₀ 2) (stackArg t₀ 0) t₀ s) :
    DstX (t₀.gpr .r3) (stackArg t₀ 2) t₀.sp (t₀.gpr .r9) (t₀.gpr .r10) (stackArg t₀ 3) s := by
  have hh := h
  obtain ⟨hrd, hwr, dcW, _, _, dsW, _, dWA, dcD, dsD, dDW, _, _, _, _, _, fW, fD, _, _⟩ := hh
  have hk₁ := h1.en.keeps
  have hw : Covers [⟨stackArg t₀ 3, (t₀.gpr .r10).toNat⟩] s.wr := by rw [hk₁.wr, hwr]; exact covers_mem (by simp)
  have hA : Covers [args t₀ 4] (t₀.rd ++ t₀.wr) := covers_mem (List.mem_append_left _ (by rw [hrd]; simp))
  have hc : Region.Sub ⟨t₀.sp + BitVec.ofNat 64 120, 8⟩ (args t₀ 4) := by
    have := Offset.sub_base (stackArgAddr t₀ 0) (d := 24) (n := 8) (k := 8 * 4) (by decide)
    rwa [stackArgAddr_0, add_ofNat_assoc] at this
  refine ⟨⟨⟨covers_left hw, (t₀.gpr .r10).isLt, fD, dDW.sub_right (Offset.sub_base _ (by decide)), dDW.sub_right (Region.sub_prefix (by decide))⟩, hw, dcD⟩, dsD,
    ?_, dst_at h (h1.en.frame.sub inW_saved), fun x hx₁ hx₂ => dWA x hx₂ (hc x hx₁), fW,
    dcW.sub_right (Offset.sub_base _ (by decide)), dsW.sub_right (Offset.sub_base _ (by decide)),
    dDW.sub_right (Offset.sub_base _ (by decide)), ?_⟩
  · rw [hk₁.rd, hk₁.wr]
    have := in_off hA (d := 24) (n := 8) (by decide) (by decide)
    rwa [stackArgAddr_0, add_ofNat_assoc] at this
  · rw [hk₁.wr, hwr]
    exact covers_off (p := stackArg t₀ 2) (k := 1152) (covers_mem (by simp)) (by decide) (by decide)

theorem split_ct [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    ConstantTime isa splitPPC64LE.pre splitPPC64LE.pub openSplit := by
  refine ct_of fun σ₁ σ₂ h₁ h₂ hq => ?_
  obtain ⟨⟨q3, q4, q5, q6, q7, q8, q9, q10, qsp, qa⟩, qres⟩ := hq
  have h₁' : splitPre σ₁ := h₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR⟩ := h₁'
  let I₀ : State → Prop := fun s => splitPre s ∧ s.gpr .r3 = σ₁.gpr .r3 ∧ s.gpr .r4 = σ₁.gpr .r4 ∧
    s.gpr .r5 = σ₁.gpr .r5 ∧ s.gpr .r6 = σ₁.gpr .r6 ∧ s.gpr .r7 = σ₁.gpr .r7 ∧ s.gpr .r8 = σ₁.gpr .r8 ∧
    s.gpr .r9 = σ₁.gpr .r9 ∧ s.gpr .r10 = σ₁.gpr .r10 ∧ s.sp = σ₁.sp ∧ stackArg s 0 = stackArg σ₁ 0 ∧
    stackArg s 1 = stackArg σ₁ 1 ∧ stackArg s 2 = stackArg σ₁ 2 ∧ (openRes s).isSome = (openRes σ₁).isSome ∧
    stackArg s 3 = stackArg σ₁ 3
  have i₁ : I₀ σ₁ := ⟨h₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨I₀, i₁, ⟨h₂, q3.symm, q4.symm, q5.symm, q6.symm, q7.symm, q8.symm, q9.symm, q10.symm, qsp.symm,
    (qa 0 (by decide)).symm, (qa 1 (by decide)).symm, (qa 2 (by decide)).symm, (qres hR).symm,
    (qa 3 (by decide)).symm⟩, ?_⟩
  clear q3 q4 q5 q6 q7 q8 q9 q10 qsp qa qres
  have hσ₁ := i₁
  have h0 : ∀ s, I₀ s → HeadPre s ∧ s.gpr .r3 = σ₁.gpr .r3 ∧ s.gpr .r4 = σ₁.gpr .r4 ∧ s.gpr .r5 = σ₁.gpr .r5 ∧
      s.gpr .r6 = σ₁.gpr .r6 ∧ s.gpr .r7 = σ₁.gpr .r7 ∧ s.gpr .r8 = σ₁.gpr .r8 ∧ s.gpr .r9 = σ₁.gpr .r9 ∧
      s.gpr .r10 = σ₁.gpr .r10 ∧ s.sp = σ₁.sp ∧ stackArg s 0 = stackArg σ₁ 0 ∧ stackArg s 1 = stackArg σ₁ 1 ∧
      stackArg s 2 = stackArg σ₁ 2 ∧ (openRes s).isSome = (openRes σ₁).isSome :=
    fun s ⟨hp, e3, e4, e5, e6, e7, e8, e9, e10, esp, ea0, ea1, ea2, eres, _⟩ =>
      ⟨HeadPre.of_split hp, e3, e4, e5, e6, e7, e8, e9, e10, esp, ea0, ea1, ea2, eres⟩
  unfold openSplit
  -- the entry: its head loads `W` from a public address, the rest saves through it
  let J₁ : State → Prop := fun s => ∃ t₀, I₀ t₀ ∧ SO1 (stackArg t₀ 2) (stackArg t₀ 0) t₀ s ∧
    s.gpr .r19 = stackArg t₀ 1
  refine CT.seq (J := J₁) ?_ (fun s hs => WP.mono (openEntry_wp (h0 s hs).1) fun s' ⟨a, b⟩ => ⟨s, hs, a, b⟩) ?_
  · let v : Reg → BitVec 64 := fun r => if r = .r12 then stackArg σ₁ 2 else σ₁.gpr r
    have hl : openEntry = [.addSp .r12 0, .load .d .r12 .r12 112] ++ (save .r12 ++
        (([mov .r29 .r3, mov .r28 .r4, .addi .r30 .r31 16, mov .r24 .r5, mov .r25 .r6, mov .r18 .r6,
          mov .r21 .r7, mov .r22 .r8, mov .r27 .r9, mov .r23 .r10, .addSp .r12 0, .load .d .r20 .r12 96] :
          List Instr) ++ ([.load .d .r19 .r12 104] : List Instr))) := by
      rw [openEntry, oneEntry, List.append_assoc, List.append_assoc]
    rw [hl]
    refine RelCT.block_append (CT.seq (J := fun s => s.sp = σ₁.sp ∧
      ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12], s.gpr r = v r) ?_ ?_ ?_)
    · obtain ⟨_, hc⟩ := openHead_taint
      exact CT.taintEq _ σ₁.gpr σ₁.sp (fun s hs => ⟨(h0 s hs).2.2.2.2.2.2.2.2.2.1, by simp⟩) hc
    · intro s hs
      obtain ⟨hp, e3, e4, e5, e6, e7, e8, e9, e10, esp, _, _, ea2, _⟩ := h0 s hs
      refine WP.mono (oneA_ok (W := stackArg s 2) (.inr rfl) (args_in hp.stk (by decide) (i := 2) (by decide)) rfl)
        fun sA ⟨a12, gA, kA⟩ => ⟨kA.sp.trans esp, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [v, a12, ea2, e3, e4, e5, e6, e7, e8, e9, e10, gA]
    · obtain ⟨_, hc⟩ := openRest_taint
      exact CT.taintEq _ v σ₁.sp (fun s h => h) hc
  -- the tag length
  let ok := Spec.Gcm.tagLenOk (stackArg σ₁ 1).toNat
  let J₂ : State → Prop := fun s => ∃ t₀ s₂, I₀ t₀ ∧ SO1 (stackArg t₀ 2) (stackArg t₀ 0) t₀ s₂ ∧
    s₂.gpr .r19 = stackArg t₀ 1 ∧ (∀ r, r ≠ .r0 → r ≠ .r25 → s.gpr r = s₂.gpr r) ∧ Keeps s₂ s ∧
    s.gpr .r25 = BitVec.ofNat 64 (if ok then 1 else 0)
  refine CT.seq (J := J₂) ?_ (fun s ⟨t₀, ht, h1, h19⟩ => ?_) ?_
  · obtain ⟨_, hc⟩ := tagLenOk_taint'
    exact CT.taintEq _ (fun _ => stackArg σ₁ 1) σ₁.sp (fun s ⟨t₀, ht, h1, h19⟩ =>
      ⟨h1.en.keeps.sp.trans (h0 t₀ ht).2.2.2.2.2.2.2.2.2.1, by simp [h19, (h0 t₀ ht).2.2.2.2.2.2.2.2.2.2.2.1]⟩) hc
  · have h19' : s.gpr .r19 = BitVec.ofNat 64 (stackArg t₀ 1).toNat := by rw [h19]; simp
    refine WP.mono (tagLenOk_ok h19' (stackArg t₀ 1).isLt) fun s' ⟨h25, g, k⟩ =>
      ⟨t₀, s, ht, h1, h19, g, k, ?_⟩
    rw [h25, (h0 t₀ ht).2.2.2.2.2.2.2.2.2.2.2.1]
  -- the two branches, then `restore`
  have ev : ∀ s, J₂ s → isa.eval (.zero .d .r25) s = some (decide ((if ok then 1 else 0) = 0)) :=
    fun s ⟨_, _, _, _, _, _, _, h25⟩ => eval_zero h25 (by split <;> decide)
  have hpσ₁ := (h0 σ₁ hσ₁).1
  have L₀ := oneLay hpσ₁.fc hpσ₁.fW hpσ₁.dcW
  refine CT.seq (J := fun s => s.gpr .r31 = stackArg σ₁ 2 ∧ s.sp = σ₁.sp) (CT.ite _ ev (fun _ => ?_) (fun hb => ?_))
    (fun s hs => ?_) ?_
  · obtain ⟨_, hc⟩ := nil_taint [.li .r3 0] (.inl rfl)
    exact CT.taintEq _ (fun _ => 0) σ₁.sp (fun s ⟨t₀, s₂, ht, h1, _, _, k, _⟩ =>
      ⟨k.sp.trans (h1.en.keeps.sp.trans (h0 t₀ ht).2.2.2.2.2.2.2.2.2.1), by simp⟩) hc
  · have hok : ok = true := by
      cases e : ok
      · simp [e] at hb
      · rfl
    obtain ⟨t1, t16⟩ := tagLenOk_bounds hok
    unfold openPass
    refine CT.seq ?_ (fun s ⟨t₀, s₂, ht, h1, h19, g, k, _⟩ => ?_)
      (passRest_ct (sp := σ₁.sp) (Np := σ₁.gpr .r5) (n := (σ₁.gpr .r6).toNat) (Ad := σ₁.gpr .r7)
        (A := σ₁.gpr .r8) (S := σ₁.gpr .r9) (Ln := σ₁.gpr .r10) (T := stackArg σ₁ 0) (TL := stackArg σ₁ 1)
        (Dst := stackArg σ₁ 3) L₀ hpσ₁.hR (hpσ₁.dtW.sub_right (Offset.sub_base _ (by decide))) t1 t16)
    · obtain ⟨_, hc⟩ := nil_taint [mov .r25 .r18] (.inr (.inl rfl))
      exact CT.taintEq _ (fun _ => 0) σ₁.sp (fun s ⟨t₀, s₂, ht, h1, _, _, k, _⟩ =>
        ⟨k.sp.trans (h1.en.keeps.sp.trans (h0 t₀ ht).2.2.2.2.2.2.2.2.2.1), by simp⟩) hc
    · obtain ⟨hpre, e3, e4, e5, e6, e7, e8, e9, e10, esp, ea0, ea1, ea2, eres⟩ := h0 t₀ ht
      refine WP.of_runBlock ⟨_, rfl, ?_⟩
      obtain ⟨h4, h19₄⟩ := mov25_so1 h1 g k
      have o := split_one ht.1 h4 (h19₄.trans h19)
      have x := split_dstx ht.1 h4
      rw [e3, e4, e5, e6, e7, e8, e9, e10, ea0, ea1, ea2, esp] at o
      obtain ⟨_, _, _, _, _, _, _, e9', e10', esp', _, _, ea2', _, ea3'⟩ := ht
      rw [e3, e9', e10', ea2', ea3', esp'] at x
      refine ⟨⟨o, ?_, ?_⟩, x⟩
      · rw [h4.r24, e5]
      · rw [h4.r25, e6]; simp
  · obtain ⟨t₀, s₂, ht, h1, h19, g, k, h25⟩ := hs
    obtain ⟨hpre, e3, e4, e5, e6, e7, e8, e9, e10, esp, ea0, ea1, ea2, eres⟩ := h0 t₀ ht
    refine WP.ite _ (ev s ⟨t₀, s₂, ht, h1, h19, g, k, h25⟩) (fun ht' => ?_) (fun hf => ?_)
    · have h₀ : WP isa (.block [.li .r3 0]) s fun s' => (∀ r, r ≠ .r3 → s'.gpr r = s.gpr r) ∧ Keeps s s' := by
        crun []
        exact ⟨fun r a => by simp [a], ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      exact WP.mono h₀ fun s' ⟨g', k'⟩ => ⟨by rw [g' _ (by decide), g _ (by decide) (by decide), h1.r31, ea2],
        by rw [k'.sp, k.sp, h1.en.keeps.sp, esp]⟩
    · have hok : ok = true := by
        cases e : ok
        · simp [e] at hf
        · rfl
      have hok₀ : Spec.Gcm.tagLenOk (stackArg t₀ 1).toNat = true := by rw [ea1]; exact hok
      unfold openPass
      refine WP.seq (WP.of_runBlock ⟨_, rfl, ?_⟩)
      obtain ⟨h4, h19₄⟩ := mov25_so1 h1 g k
      exact WP.mono (pass_good ht.1 h4 (h19₄.trans h19) hok₀) fun s' oo =>
        ⟨by rw [oo.r31, ea2], by rw [oo.sp, esp]⟩
  · obtain ⟨_, hc⟩ := restore_taint
    exact CT.taintEq _ (fun _ => stackArg σ₁ 2) σ₁.sp (fun s ⟨e31, esp⟩ => ⟨esp, by simp [e31]⟩) hc

end VG.Proof.AesGcm.PPC64LE

end

end

/-!
# AES-GCM decryption out of place, in one pass, PPC64LE: `Verified`

Untrusted: everything here is checked by Lean. The shared contract of
`vg_aes_gcm_open_to`, with the 1312 bytes of stack below the stack pointer
that its frame uses (`Proof.AesGcm.openToRoundsContract`), implies the one
the proof is written against (`toK`, `to_implies`), and so the code, calling
`vg_aes_gcm_open_split` by its contract (`split_correct`, `split_ct`), is
`Verified` against it (`openTo_verified`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.PPC64LE.OpenTo

open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.OpenTo

/-- `vg_aes_gcm_open_split` satisfies its contract. -/
theorem split_correct [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] : SplitOk := fun _ hs => split_wp hs

theorem openTo_correct (hv : SplitOk) (s : State) (hs : toK.pre s) :
    ∃ t s', Exec isa openTo s t s' ∧ abiPreserved s s' ∧ toK.post s s' := by
  obtain ⟨t, s', he, ha, hp⟩ := openTo_wp hv hs
  exact ⟨t, s', he, ha, hp⟩

theorem toPre_of_spec {s : State} (h : (Proof.AesGcm.openToRoundsContract PPC64LE.abi 1312).pre s) : ToPre s := by
  sig_pre [Proof.AesGcm.openToRoundsContract, Spec.Gcm.openToSig, Spec.Gcm.openToPre, PPC64LE.abi, PPC64LE.argRegs,
    List.getD, List.range, List.range.loop] at h
  obtain ⟨w₁, w₂, rd, wr, kd, nd, ad, sd, dt, da, bk, bn, ba, bs, bd, bt, barg, -, -, -, -, -, -, -, ok, on, oa, os,
    od, ot, hR, dl⟩ := h
  rw [dl] at wr kd nd ad sd dt da bd od
  exact ⟨w₁, w₂, rd, wr, kd, nd, ad, sd, dt, da, bk, bn, ba, bs, bd, bt, barg, ok, on, oa, os, od, ot, hR, dl⟩

theorem toPost_of {s s' : State} (h : toPost s s') :
    (Proof.AesGcm.openToRoundsContract PPC64LE.abi 1312).post s s' := by
  sig_post [Proof.AesGcm.openToRoundsContract, Spec.Gcm.openToSig, Proof.AesGcm.openToRoundsPost, PPC64LE.abi,
    PPC64LE.argRegs, List.range, List.range.loop]
  intro _
  exact h

theorem toPub_of {s₁ s₂ : State} (hp : (Proof.AesGcm.openToRoundsContract PPC64LE.abi 1312).pub s₁ s₂) :
    toPub s₁ s₂ := by
  sig_pub [Proof.AesGcm.openToRoundsContract, Spec.Gcm.openToSig, Spec.Gcm.openToLeak, PPC64LE.abi,
    PPC64LE.argRegs, List.range, List.range.loop] at hp
  obtain ⟨qsp, ql, q3, q4, q5, q6, q7, q8, q9, q10, a0, a1, a2, a3⟩ := hp
  refine ⟨qsp, ql, q3, q4, q5, q6, q7, q8, q9, q10, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega_using [hi]) with rfl | rfl | rfl | rfl
  exacts [a0, a1, a2, a3]

/-- A state satisfying the precondition of `vg_aes_gcm_open_to`: no nonce,
additional data, text or tag, and all four stack arguments 0. -/
def toSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 10 | .r5 => 0x2000 | .r7 => 0x3000 | .r9 => 0x4000 | _ => 0
  lr := 0
  sp := 0x9000
  mem _ := 0
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0, 0⟩, ⟨0x9060, 32⟩]
  wr := [⟨0, 0⟩]

theorem toSat_pre : ∃ s, (Proof.AesGcm.openToRoundsContract PPC64LE.abi 1312).pre s := by
  implies_sat [Proof.AesGcm.openToRoundsContract, Spec.Gcm.openToSig, Spec.Gcm.openToPre,
    Proof.AesGcm.openToRoundsPost, Spec.Gcm.openToLeak, PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr,
    List.getD, List.range, List.range.loop]
    [toSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using toSat

theorem to_implies : toK.Implies (Proof.AesGcm.openToRoundsContract PPC64LE.abi 1312) :=
  ⟨fun _ h => toPre_of_spec h, fun _ _ _ h => toPost_of h, fun _ _ _ _ h => toPub_of h, toSat_pre⟩

/-- `vg_aes_gcm_open_to`, calling `vg_aes_gcm_open_split` by its contract. -/
theorem openTo_verified [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    Verified PPC64LE.target openTo (Proof.AesGcm.openToRoundsContract PPC64LE.abi 1312) :=
  Verified.of_correct (k := toK) (openTo_correct split_correct) (openTo_ct split_correct split_ct)
    to_implies

end VG.Proof.AesGcm.PPC64LE.OpenTo

end

/-! # Public addresses and loop bounds for direct POWER8 fragment encryption -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_taint)

def piecePublic : List Reg := [.r21,.r24,.r25,.r27,.r28,.r29,.r30,.r31]

theorem piece_certificate : ∃ h, (vectorTaint.check (Taint.ofRegs piecePublic) piece h).isSome=true :=
  ⟨_,by taint_decide⟩

theorem piece_rel {s t : State} (sp : s.sp=t.sp) (agree : ∀ r ∈ piecePublic, s.gpr r=t.gpr r) :
    RelCT isa (Eq2 s t) piece TT := by
  obtain ⟨_,hc⟩ := piece_certificate
  exact RelCT.taint (A := vectorTaint) (Taint.ofRegs piecePublic) (fun a b ⟨rfl,rfl⟩ =>
    ⟨sp,fun r hr => agree r (Taint.mem_ofRegs.mp hr)⟩) hc

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # Trace of the fused POWER8 helper and its caller's memory accesses -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq rel_taint rel_ite)
open VG.Proof.AesGcm.PPC64LE.SealSplit.Call (reads writes)

structure SharedRegs (V₁ V₂ : Reg → Addr) : Prop where
  data : V₁ .r27=V₂ .r27
  rounds : V₁ .r28=V₂ .r28
  key : V₁ .r29=V₂ .r29
  state : V₁ .r30=V₂ .r30
  work : V₁ .r31=V₂ .r31

theorem addresses_agree {V₁ V₂ : Reg → Addr} {E sp : Addr} {s t : State} (h : SharedRegs V₁ V₂)
    (e : Env (cursors V₁ E) sp s) (f : Env (cursors V₂ E) sp t)
    (ptr : s.gpr .r24=t.gpr .r24) (len : s.gpr .r25=t.gpr .r25) :
    ∀ r ∈ piecePublic, s.gpr r=t.gpr r := by
  intro r hr
  simp only [piecePublic,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (e.fr _ (by decide)).trans (f.fr .r21 (by decide)).symm
  · exact ptr
  · exact len
  · exact (e.fr _ (by decide)).trans (h.data.trans (f.fr .r27 (by decide)).symm)
  · exact e.r28.trans (h.rounds.trans f.r28.symm)
  · exact e.r29.trans (h.key.trans f.r29.symm)
  · exact e.r30.trans (h.state.trans f.r30.symm)
  · exact e.r31.trans (h.work.trans f.r31.symm)

theorem bulkRun_certificate : ∃ cert, (VG.Taint.check vectorTaint (Taint.ofRegs piecePublic) bulkRun cert).isSome=true :=
  ⟨_,by taint_decide⟩

theorem bulkRun_rel [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]
    {V₁ V₂ : Reg → Addr} {sp S E : Addr} {R n : Nat} {s t : State} (pub : SharedRegs V₁ V₂)
    (env : Env (cursors V₁ E) sp s) (env' : Env (cursors V₂ E) sp t)
    (_w : V₁ .r31=sp+128) (_st : V₁ .r30=sp+144)
    (p : s.gpr .r24=S) (p' : t.gpr .r24=S) (l : s.gpr .r25=BitVec.ofNat 64 n) (l' : t.gpr .r25=BitVec.ofNat 64 n)
    (_hn : n<2^64) (_hR : (V₁ .r28).toNat=R) (_rounds : R=10 ∨ R=12 ∨ R=14)
    (_space : BulkSpace sp (V₁ .r29) S E n s) (_space' : BulkSpace sp (V₂ .r29) S E n t) :
    RelCT isa (Eq2 s t) bulkRun TT := by
  obtain ⟨_,cert⟩ := bulkRun_certificate
  refine RelCT.taint (A := vectorTaint) (Taint.ofRegs piecePublic) (fun _ _ ⟨rfl,rfl⟩ => ?_) cert
  exact ⟨env.sp.trans env'.sp.symm,fun r hr => addresses_agree pub env env' (p.trans p'.symm) (l.trans l'.symm)
    r (Taint.mem_ofRegs.mp hr)⟩

theorem bulkTest (s : State) {n : Nat} (h : s.gpr .r25=BitVec.ofNat 64 n) (fit : n<2^64) :
    WP isa (.block [.lsr .d .r12 .r25 9]) s (· = s.write .r12 (BitVec.ofNat 64 (n/512))) := by
  have sh : s.gpr .r25 >>> 9=BitVec.ofNat 64 (n/512) := by rw [h]; exact shrNat 9 fit
  crun [sh]

theorem bulk_rel [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]
    {V₁ V₂ : Reg → Addr} {sp S E : Addr} {R n : Nat} {s t : State} (pub : SharedRegs V₁ V₂)
    (env : Env (cursors V₁ E) sp s) (env' : Env (cursors V₂ E) sp t)
    (w : V₁ .r31=sp+128) (st : V₁ .r30=sp+144)
    (p : s.gpr .r24=S) (p' : t.gpr .r24=S) (l : s.gpr .r25=BitVec.ofNat 64 n) (l' : t.gpr .r25=BitVec.ofNat 64 n)
    (hn : n<2^64) (hR : (V₁ .r28).toNat=R) (rounds : R=10 ∨ R=12 ∨ R=14)
    (space : BulkSpace sp (V₁ .r29) S E n s) (space' : BulkSpace sp (V₂ .r29) S E n t) :
    RelCT isa (Eq2 s t) bulk TT := by
  have th : ∃ hint, (taint.check (Taint.ofRegs [.r25]) (.block [.lsr .d .r12 .r25 9]) hint).isSome=true :=
    ⟨_,by taint_decide⟩
  obtain ⟨_,cert⟩ := th
  refine rel_seq (rel_taint [.r25] (env.sp.trans env'.sp.symm) (by simpa using l.trans l'.symm) cert)
    (bulkTest s l hn) (bulkTest t l' hn) (fun u v hu hv => ?_)
  subst u; subst v
  have e {V : Reg → Addr} {st' : State} (e0 : Env (cursors V E) sp st') :
      Env (cursors V E) sp (st'.write .r12 (BitVec.ofNat 64 (n/512))) :=
    e0.keep (fun r hr => by
      have h12 : r≠.r12 := by revert r; decide
      simp [State.write,h12]) rfl rfl rfl
  have z (u : State) : isa.eval (.zero .d .r12) (u.write .r12 (BitVec.ofNat 64 (n/512))) = some (decide (n/512=0)) :=
    eval_zero (by simp [State.write]) (by omega_using [hn])
  refine rel_ite (z s) (z t) (fun _ => ?_) (fun _ => ?_)
  · exact rel_taint [] (env.sp.trans env'.sp.symm) (by simp) (by taint_decide)
  · exact bulkRun_rel pub (e env) (e env') w st p p' l l' hn hR rounds (space.sub (Nat.le_refl _) rfl rfl)
      (space'.sub (Nat.le_refl _) rfl rfl)

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # Public control flow and addresses across the gather descriptor loop -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq rel_ite rel_taint gl_mono gl_agree sb_agree sl_agree)

structure LoopPublic (a d : LoopArgs) (e f : State) : Prop where
  sp : a.sp=d.sp
  desc : a.desc=d.desc
  count : a.count=d.count
  regs : SharedRegs a.V d.V
  mem : ∀ j<a.count*16, e.mem (a.desc+BitVec.ofNat 64 j)=f.mem (a.desc+BitVec.ofNat 64 j)

variable {a d : LoopArgs} {e f s t u v : State} {i b c : Nat}

theorem LoopPublic.pos (p : LoopPublic a d e f) (hi : i≤a.count) : a.pos e i=d.pos f i := by
  simpa only [LoopArgs.pos,←p.desc] using gl_agree p.mem hi

theorem LoopPublic.base (p : LoopPublic a d e f) (hi : i<a.count) : a.base e i=d.base f i := by
  simpa only [LoopArgs.base,←p.desc] using sb_agree p.mem hi

theorem LoopPublic.len (p : LoopPublic a d e f) (hi : i<a.count) : a.len e i=d.len f i := by
  simpa only [LoopArgs.len,←p.desc] using sl_agree p.mem hi

theorem LoopPublic.hashed (p : LoopPublic a d e f) (hi : i≤a.count) : a.hashed e i=d.hashed f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i<a.count := hi
    simp only [LoopArgs.hashed,p.pos (Nat.le_of_lt lt),p.len lt,ih (Nat.le_of_lt lt)]

theorem LoopPublic.atRegs (p : LoopPublic a d e f) (j : Nat) : SharedRegs (a.regs j) (d.regs j) :=
  ⟨p.regs.data,p.regs.rounds,p.regs.key,p.regs.state,p.regs.work⟩

def LoopArgs.skip (a : LoopArgs) (e : State) (i : Nat) :=
  if a.pos e i=0 then prefixLen (a.len e i) else 0

structure PieceStart (a : LoopArgs) (e : State) (i : Nat) (s : State) : Prop where
  env : Env (cursors (a.regs (i+1)) ((a.O+BitVec.ofNat 64 (a.pos e i))+BitVec.ofNat 64 (a.skip e i))) a.sp s
  ptr : s.gpr .r24=a.base e i+BitVec.ofNat 64 (a.skip e i)
  left : s.gpr .r25=BitVec.ofNat 64 (a.len e i-a.skip e i)

variable [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]

theorem prefix_wp (h : LoopInput a e) (prev : LoopAt a e i b s) (r : Read a e s i u) (hi : i<a.count) :
    WP isa (.ite (.zero .d .r11) bulk (.block [])) u (PieceStart a e i) := by
  have fit := Nat.lt_of_le_of_lt (gl_mono e.mem a.desc prev.idx) h.totalFit
  refine WP.ite (decide (a.pos e i=0)) (eval_zero r.offset fit) (fun yes => ?_) (fun no => ?_)
  · have z : a.pos e i=0 := by simpa using yes
    have env := r.env
    rw [z,add_ofNat_zero] at env
    have b0 : b=0 := by have bound := prev.hashLe; rw [z] at bound; omega_using [bound]
    have slot : u.mem.readW (a.sp+240) 64=0 := by rw [r.keeps.mem,prev.hashed,b0]; rfl
    exact WP.mono (bulk_wp env h.work h.state r.ptr r.left (e.mem.readW _ 64).isLt h.roundReg h.rounds
      ((prev.space h hi z).sub (Nat.le_refl _) r.keeps.rd r.keeps.wr) slot) fun _ q => by
        constructor
        · simpa only [LoopArgs.skip,z,ite_true,add_ofNat_zero] using q.env
        · simpa only [LoopArgs.skip,z,ite_true] using q.ptr
        · simpa only [LoopArgs.skip,z,ite_true] using q.left
  · have nz : a.pos e i≠0 := by simpa using no
    refine WP.block_nil ⟨?_,?_,?_⟩
    all_goals simp only [LoopArgs.skip,ite_eq_right nz,add_ofNat_zero,Nat.sub_zero]
    exact r.env
    exact r.ptr
    exact r.left

theorem iteration_rel (p : LoopPublic a d e f) (h : LoopInput a e) (g : LoopInput d f)
    (x : LoopAt a e i b s) (y : LoopAt d f i c t) (hi : i<a.count) :
    RelCT isa (Eq2 s t) (.seq (.block (next ++ ([.sub .r11 .r21 .r27] : List Instr))) (.seq (.ite (.zero .d .r11) bulk (.block [])) piece)) TT := by
  have hd : i<d.count := p.count ▸ hi
  have hsp := p.sp
  have dst := p.regs.data
  change a.O=d.O at dst
  have pos := p.pos x.idx
  have src := p.base hi
  have len := p.len hi
  have leftSp := x.env.sp.trans (p.sp.trans y.env.sp.symm)
  have reg : s.gpr .r19=t.gpr .r19 := by
    have a19 : s.gpr .r19=a.dp i := x.env.fr _ (by decide)
    have d19 : t.gpr .r19=d.dp i := y.env.fr _ (by decide)
    rw [a19,d19,LoopArgs.dp,LoopArgs.dp,p.desc]
  refine rel_seq (rel_taint [.r19] leftSp (by simpa using reg) (by taint_decide))
    (read_at h x hi) (read_at g y hd) (fun u v r q => ?_)
  have fit := Nat.lt_of_le_of_lt (gl_mono e.mem a.desc x.idx) h.totalFit
  have eqeval := eval_zero q.offset (Nat.lt_of_le_of_lt (gl_mono f.mem d.desc y.idx) g.totalFit)
  rw [←pos] at eqeval
  refine rel_seq (rel_ite (eval_zero r.offset fit) eqeval (fun yes => ?_) (fun _ => ?_))
    (prefix_wp h x r hi) (prefix_wp g y q hd) (fun u v l m => ?_)
  · have z : a.pos e i=0 := by simpa using yes
    have z' := pos.symm.trans z
    have en := r.env
    have en' := q.env
    rw [z,add_ofNat_zero] at en
    rw [z',add_ofNat_zero,←dst,←hsp] at en'
    have space := (y.space g hd z').sub (Nat.le_refl _) q.keeps.rd q.keeps.wr
    rw [←hsp,←dst,←len,←src] at space
    exact bulk_rel (p.atRegs (i+1)) en en' h.work h.state r.ptr (q.ptr.trans src.symm) r.left
      (by rw [q.left,len]) (e.mem.readW _ 64).isLt h.roundReg h.rounds
      ((x.space h hi z).sub (Nat.le_refl _) r.keeps.rd r.keeps.wr) space
  · exact rel_taint [] (r.env.sp.trans (hsp.trans q.env.sp.symm)) (by simp) (by taint_decide)
  · have skip : a.skip e i=d.skip f i := by simp only [LoopArgs.skip,pos,len]
    have en := m.env
    rw [←hsp,←dst,←pos,←skip] at en
    exact piece_rel (l.env.sp.trans en.sp.symm) (addresses_agree (p.atRegs _) l.env en
      (by rw [l.ptr,m.ptr,src,skip]) (by rw [l.left,m.left,len,skip]))

theorem pieces_rel (p : LoopPublic a d e f) (h : LoopInput a e) (g : LoopInput d f)
    (x : LoopAt a e 0 0 s) (y : LoopAt d f 0 0 t) : RelCT isa (Eq2 s t) pieces TT := by
  have fit := h.countFit
  have r18 : s.gpr .r18=BitVec.ofNat 64 a.count := x.env.fr _ (by decide)
  have l18 : t.gpr .r18=BitVec.ofNat 64 d.count := y.env.fr _ (by decide)
  rw [←p.count] at l18
  refine rel_ite (eval_zero r18 (by omega_using [fit])) (eval_zero l18 (by omega_using [fit]))
    (fun _ => by exact rel_taint [] (x.env.sp.trans (p.sp.trans y.env.sp.symm)) (by simp) (by taint_decide)) (fun nonempty => ?_)
  have nz : a.count≠0 := by simpa using nonempty
  refine (RelCT.loop (Q := TT) (fun m u v => ∃ i, m=a.count-i ∧ i<a.count ∧
      LoopAt a e i (a.hashed e i) u ∧ LoopAt d f i (d.hashed f i) v) (fun m => ?_) a.count).mono
    (fun u v ⟨hu,hv⟩ => by subst u v; exact ⟨0,rfl,Nat.pos_of_ne_zero nz,x,y⟩) fun _ _ h => h
  refine RelCT.exists_ fun i => ?_
  by_cases bounds : m=a.count-i ∧ i<a.count
  · obtain ⟨rfl,hi⟩ := bounds
    have step : RelCT isa (fun u v => LoopAt a e i (a.hashed e i) u ∧ LoopAt d f i (d.hashed f i) v)
        (.seq (.block (next ++ ([.sub .r11 .r21 .r27] : List Instr))) (.seq (.ite (.zero .d .r11) bulk (.block [])) piece)) TT :=
      fun u v _ _ _ _ q => iteration_rel p h g q.1 q.2 hi u v _ _ _ _ ⟨rfl,rfl⟩
    refine (step.wp fun _ _ q => ⟨iteration_wp h q.1 hi,iteration_wp g q.2 (p.count ▸ hi)⟩).mono
      (fun _ _ q => q.2.2) ?_
    rintro u v ⟨_,l,r⟩
    have l18 : u.gpr .r18=BitVec.ofNat 64 (a.count-(i+1)) := l.env.fr _ (by decide)
    have r18 : v.gpr .r18=BitVec.ofNat 64 (d.count-(i+1)) := r.env.fr _ (by decide)
    rw [←p.count] at r18
    have left := VG.Proof.Gather.PPC64LE.eval_nonzero l18 (by omega_using [fit])
    have right := VG.Proof.Gather.PPC64LE.eval_nonzero r18 (by omega_using [fit])
    refine ⟨by rw [left,right],fun _ => trivial,fun again => ?_⟩
    rw [left] at again
    have lt : i+1<a.count := by simp at again; omega_using [again]
    exact ⟨a.count-(i+1),by omega_using [hi],i+1,rfl,lt,l,r⟩
  · exact RelCT.of_false fun _ _ q => bounds ⟨q.1,q.2.1⟩

end VG.Proof.AesGcm.PPC64LE.DirectGather

end

/-! # Public suffix length, GHASH padding and tag computation -/
@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq rel_taint)
open VG.Spec.Gcm (blockAt)

theorem ct_at {s t : State} {I : State → Prop} {c : Prog isa} (ct : CT I c) (x : I s) (y : I t) :
    RelCT isa (Eq2 s t) c TT :=
  RelCT.mono ct (fun _ _ ⟨rfl,rfl⟩ => ⟨x,y⟩) fun _ _ h => h

theorem padTag_ct [Proof.Gcm.PPC64LE.GhashLaw] {C S W sp : Addr} {R : Nat} {A T : Addr}
    (L : Lay C S W) (rounds : R=10 ∨ R=12 ∨ R=14) : CT (FTI C S W sp R A T) padTag := by
  let J : State → Prop := fun s => FTI C S W sp R A T s ∧ s.gpr .r26=BitVec.ofNat 64 (T.toNat%16)
  refine CT.seq (J:=J) ?_ (fun s ⟨V,hC,hS,hW,hR,hA,hT,env⟩ =>
    WP.mono (padPrep_wp env) fun _ ⟨r26,e,_⟩ => ⟨⟨V,hC,hS,hW,hR,hA,hT,e⟩,hT ▸ r26⟩) ?_
  · obtain ⟨_,cert⟩ : ∃ hint, (taint.check (Taint.ofRegs []) (.block padPrep) hint).isSome=true := ⟨_,by taint_decide⟩
    exact CT.taint _ (fun _ _ ⟨_,_,_,_,_,_,_,x⟩ ⟨_,_,_,_,_,_,_,y⟩ =>
      ⟨x.sp.trans y.sp.symm,fun _ hr => by simp at hr⟩) cert
  refine CT.seq (J:=FTI C S W sp R A T)
    ((flush_ct L (yo:=16) (.inr rfl) (Nat.mod_lt T.toNat (by decide : 0<16))).mono
      fun _ ⟨⟨V,hC,hS,hW,_,_,_,env⟩,r26⟩ => ⟨⟨V,hC,hS,hW,env⟩,r26⟩)
    (fun s ⟨⟨V,hC,hS,hW,hR,hA,hT,env⟩,r26⟩ =>
      WP.mono (flush_ok (L.v hC hS hW) (yo:=16) (.inr rfl) (x:=List.replicate (T.toNat%16) 0)
        ⟨env,rfl⟩ (by simpa using r26)) fun _ fl => ⟨V,hC,hS,hW,hR,hA,hT,fl.env⟩) ?_
  refine CT.seq (J:=EnvR C S W sp R) ?_
    (fun _ ⟨V,hC,hS,hW,hR,_,_,env⟩ => WP.mono (tagLengths_wp env) fun _ ⟨_,_,e,_⟩ => ⟨V,hC,hS,hW,hR,e⟩)
    (tag_ct L (.inl rfl) rounds)
  obtain ⟨_,cert⟩ : ∃ hint, (taint.check (Taint.ofRegs []) (.block tagLengths) hint).isSome=true := ⟨_,by taint_decide⟩
  exact CT.taint _ (fun _ _ ⟨_,_,_,_,_,_,_,x⟩ ⟨_,_,_,_,_,_,_,y⟩ =>
    ⟨x.sp.trans y.sp.symm,fun _ hr => by simp at hr⟩) cert

theorem finish_rel [Proof.Gcm.PPC64LE.GhashLaw] {a d : LoopArgs} {e f s t : State} {b : Nat}
    (pub : LoopPublic a d e f) (h : LoopInput a e) (g : LoopInput d f)
    (x : LoopAt a e a.count b s) (y : LoopAt d f d.count b t) (aad : a.V .r22=d.V .r22)
    (tx : (a.V .r23).toNat=a.pos e a.count) (ty : (d.V .r23).toNat=d.pos f d.count) :
    RelCT isa (Eq2 s t) Impl.AesGcm.PPC64LE.DirectGather.finish TT := by
  have sp := pub.sp
  have key := pub.regs.key
  have st := pub.regs.state
  have work := pub.regs.work
  have dst := pub.regs.data
  change a.O=d.O at dst
  have n : a.pos e a.count=d.pos f d.count := (pub.pos (Nat.le_refl _)).trans (by rw [pub.count])
  have text : a.V .r23=d.V .r23 := BitVec.eq_of_toNat_eq (tx.trans (n.trans ty.symm))
  have r28 : a.V .r28=BitVec.ofNat 64 a.rounds := by rw [←h.roundReg,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have w31 : s.gpr .r31=t.gpr .r31 := x.env.r31.trans (work.trans y.env.r31.symm)
  refine rel_seq (rel_taint [.r31] (x.env.sp.trans (sp.trans y.env.sp.symm)) (by simpa using w31) (by taint_decide))
    (finishPrep_wp h x tx) (finishPrep_wp g y ty) (fun u v ⟨s24,s25,s26,es,ks⟩ ⟨t24,t25,t26,et,kt⟩ => ?_)
  have ai : AbsIn (a.finalV e) a.sp 16 (Spec.Gcm.ctxH e.mem a.C) [] (a.O+BitVec.ofNat 64 (16*b)) (a.pos e a.count-16*b) u :=
    ⟨es,s24,s25,s26,((finishData h x).drop x.hashLe).of_eq ks.rd ks.wr,ks.mem ▸ x.keyH h⟩
  have bi : AbsIn (d.finalV f) d.sp 16 (Spec.Gcm.ctxH f.mem d.C) [] (d.O+BitVec.ofNat 64 (16*b)) (d.pos f d.count-16*b) v :=
    ⟨et,t24,t25,t26,((finishData g y).drop y.hashLe).of_eq kt.rd kt.wr,kt.mem ▸ y.keyH g⟩
  have first : AbsI a.C (a.V .r30) (a.V .r31) a.sp 16 (a.O+BitVec.ofNat 64 (16*b)) (a.pos e a.count-16*b) 0 u :=
    ⟨a.finalV e,_,[],rfl,rfl,rfl,rfl,ai⟩
  have second : AbsI a.C (a.V .r30) (a.V .r31) a.sp 16 (a.O+BitVec.ofNat 64 (16*b)) (a.pos e a.count-16*b) 0 v := by
    change a.C=d.C at key
    rw [key,st,work,sp,dst,n]; exact ⟨d.finalV f,_,[],rfl,rfl,rfl,rfl,bi⟩
  refine rel_seq (ct_at (absorb_ct h.layout (.inr rfl) (by decide : 0<16)) first second)
    (absorb_ok (V:=a.finalV e) h.layout (.inr rfl) ai) (absorb_ok (V:=d.finalV f) g.layout (.inr rfl) bi) (fun u v au bv => ?_)
  exact ct_at (padTag_ct h.layout h.rounds)
    (show FTI a.C (a.V .r30) (a.V .r31) a.sp a.rounds (a.V .r22) (a.V .r23) u from
      ⟨a.finalV e,rfl,rfl,rfl,r28,rfl,rfl,au.env⟩)
    (by
      change a.C=d.C at key
      rw [key,st,work,sp,aad,text]
      exact ⟨d.finalV f,rfl,rfl,rfl,pub.regs.rounds.symm.trans r28,rfl,rfl,bv.env⟩)

end VG.Proof.AesGcm.PPC64LE.DirectGather

end

/-! # Public accesses of the gather prologue and AAD computation -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Proof.AesGcm.PPC64LE.Gather
open VG.Impl.AesGcm.PPC64LE (oneEntry oneAad)
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_taint rel_seq)

variable {s d e f t u : State}

theorem entry_rel (pub : gatherPub s d) (p : Args s e) (q : Args d f) :
    RelCT isa (Eq2 e f) (.block (oneEntry 120)) TT := by
  obtain ⟨_,_,_,_,_,_,_,_,sp,_⟩ := pub
  have baseEq : base s=base d := congrArg (· - 1280) sp
  have workEq : work s=work d := congrArg (· + 128) baseEq
  have hsp := p.sp.trans (baseEq.trans q.sp.symm)
  have head {s e : State} (r : Args s e) :
      WP isa (.block [.addSp .r12 0,.load .d .r12 .r12 120]) e fun v =>
        v.gpr .r12=work s ∧ (∀ k,k≠.r12 → v.gpr k=e.gpr k) ∧ Keeps e v := by
    apply oneA_at (by decide) (by decide)
    · rw [r.sp,r.wr]; exact (Covers.right (Covers.refl _)) _ _ (slot_write (j:=3) (by decide))
    · rw [r.sp]; exact r.buf
  rw [oneEntry,List.append_assoc]
  refine RelCT.block_append (rel_seq (rel_taint [] hsp (by simp) (by taint_decide)) (head p) (head q) ?_)
  rintro u v ⟨r,_,ku⟩ ⟨l,_,kv⟩
  exact rel_taint [.r12] (ku.sp.trans (hsp.trans kv.sp.symm)) (by simpa using r.trans (workEq.trans l.symm)) (by taint_decide)

theorem loadArgs_rel (sp : t.sp=u.sp) (work : t.gpr .r31=u.gpr .r31) :
    RelCT isa (Eq2 t u) (.block loadArgs) TT :=
  rel_taint [.r31] sp (by simpa using work) (by taint_decide)

private abbrev AadPublic (s t : State) :=
  OneIP (fun _ st w state D n => DataOk st w state D n) (C s) (work s) (base s) (Rn s)
    (Nn s) (NL s) (Ad s) (s.gpr .r8) (Src s) (s.gpr .r10) t ∧
  t.gpr .r24=Nn s ∧ t.gpr .r25=BitVec.ofNat 64 (NL s)

private theorem aadPublic (h : GatherSplit.Layout s) (p : Args s e) (q : SO1 (work s) (Dst s) e t) :
    AadPublic s t := by
  have hp := bounds h
  have key := p.regs .r3 (by decide) (by decide)
  have round := p.regs .r4 (by decide) (by decide)
  have nonce := p.regs .r5 (by decide) (by decide)
  have nlen := p.regs .r6 (by decide) (by decide)
  have ap := p.regs .r7 (by decide) (by decide)
  have al := p.regs .r8 (by decide) (by decide)
  have dp := p.regs .r9 (by decide) (by decide)
  have dl := p.regs .r10 (by decide) (by decide)
  have en := one_env q (by rw [key]; exact p.read h (r:=cR s) (by simp)) p.workWrite
  rw [p.sp] at en
  have D {r : Region} (mem : r∈[cR s,nR s,aR s,dsR s]++lsR s++[argR s])
      (sep : (stack s).Disjoint r) (fit : r.base.toNat+r.len≤2^64) (lt : r.len<2^64) :
      DataOk (work s+16) (work s) t r.base r.len := by
    have apart := sep.symm.sub_right (work_sub s)
    exact ⟨by rw [q.en.keeps.rd,q.en.keeps.wr]; exact p.read h mem,lt,fit,
      apart.sub_right (Offset.sub_base _ (by decide)),apart.sub_right (Region.sub_prefix (by decide))⟩
  have d := D (r:=dsR s) (by simp) (stack_disjoint h (by simp)) h.base.ods (count_lt h)
  have short : DataOk (work s+16) (work s) t (Src s) (Cnt s) := by
    have le : Cnt s≤Cnt s*16 := by omega
    refine ⟨?_,(s.gpr .r10).isLt,by have fit:=h.base.ods; omega_using [fit,le],
      d.st.sub_left (Region.sub_prefix le),d.w.sub_left (Region.sub_prefix le)⟩
    intro a n ⟨r,hr,cap⟩
    rcases List.mem_singleton.mp hr with rfl
    exact d.rd a n ⟨_,List.mem_singleton_self _,Nat.le_trans cap le⟩
  have b25 : t.gpr .r25=BitVec.ofNat 64 (NL s) := by rw [q.r25,nlen]; simp [NL]
  exact ⟨⟨t.gpr,q.r29.trans key,q.r30,q.r31,by rw [q.r28,round]; simp [Rn],
    by rw [q.r18,nlen]; simp [NL],q.r21.trans ap,q.r22.trans al,q.r27.trans dp,q.r23.trans dl,en,
    D (r:=nR s) (by simp) (stack_disjoint h (by simp)) hp.nonce (s.gpr .r6).isLt,
    D (r:=aR s) (by simp) (stack_disjoint h (by simp)) hp.aad (s.gpr .r8).isLt,short⟩,q.r24.trans nonce,b25⟩

theorem aad_rel [Proof.Gcm.PPC64LE.GhashLaw] (pub : gatherPub s d) (h : GatherSplit.Layout s)
    (g : GatherSplit.Layout d) (p : Args s e) (r : Args d f) (x : SO1 (work s) (Dst s) e t)
    (y : SO1 (work d) (Dst d) f u) : RelCT isa (Eq2 t u) oneAad TT := by
  have left := aadPublic h p x
  have right := aadPublic g r y
  obtain ⟨key,rounds,np,nl,ad,al,dp,dl,sp,_⟩ := pub
  have L := oneLay (bounds h).key (work_fit h) ((stack_disjoint h (r:=cR s) (by simp)).symm.sub_right (work_sub s))
  refine RelCT.mono (oneAad_ctP (sp:=base s) (R:=Rn s) (Np:=Nn s) (n:=NL s) (Ad:=Ad s)
    (A:=s.gpr .r8) (D:=Src s) (Ln:=s.gpr .r10) L dataOk_ok) ?_ (fun _ _ _ => trivial)
  rintro a b ⟨rfl,rfl⟩
  refine ⟨left,?_⟩
  simpa only [AadPublic,C,work,base,Rn,Nn,NL,Ad,Src,sp,key,rounds,np,nl,ad,al,dp,dl] using right

end VG.Proof.AesGcm.PPC64LE.DirectGather

end

/-! # The direct gather entry meets its ciphertext, tag and ABI obligations -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Proof.AesGcm.PPC64LE.Gather
open VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Impl.StackScratch.PPC64LE

theorem release {s e y : State} (h : GatherSplit.Layout s) (p : Args s e) (abi : abiPreserved e y)
    (post : gatherPost s y) (m : Mem) (us : Nat → BitVec 64) (fl : Frame [stack s] y.mem m) :
    abiPreserved s { freed 1280 y with mem:=m,unknowns:=us } ∧ gatherPost s { freed 1280 y with mem:=m,unknowns:=us } := by
  have keep : ∀ r∈preserved,r≠Reg.r0 ∧ r≠Reg.r12 := by decide
  constructor
  · apply abiPreserved_lost
    simp only [abiPreserved,freed_gpr_eq,freed_sp_eq,freed_lr_eq]
    obtain ⟨gpr,sp,lr⟩ := abi
    refine ⟨fun r hr => (gpr r hr).trans (p.regs r (keep r hr).1 (keep r hr).2),?_,lr.trans p.lr⟩
    rw [sp,p.sp]; exact base_old s
  · have same {r : Region} (dis : r.Disjoint (stack s)) :
        VG.Spec.Aes.bytesAt m r.base r.len=VG.Spec.Aes.bytesAt y.mem r.base r.len :=
      List.map_congr_left fun i hi => lost_byte fl dis (List.mem_range.mp hi)
    have d := same (stack_disjoint h (r:=dR s) (by simp)).symm
    have t := same (stack_disjoint h (r:=tgR s) (by simp)).symm
    show _=(VG.Spec.Aes.bytesAt m (Dst s) (L s),VG.Spec.Aes.bytesAt m (Tg s) 16)
    change VG.Spec.Aes.bytesAt m (Dst s) (L s)=_ at d
    change VG.Spec.Aes.bytesAt m (Tg s) 16=_ at t
    rw [d,t]; exact post

theorem code_wp [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] {s : State}
    (h : GatherSplit.Layout s) : WP isa code s (fun y => abiPreserved s y ∧ gatherPost s y) := by
  obtain ⟨run,pp⟩ := args_run h
  unfold code withStackScratchArgs
  refine WP.alloc ⟨by decide,by decide,by decide⟩ (by omega_using [h.space]) ?_
  refine WP.seq (WP.mono (show WP isa (.block (setArgs 1280 3)) (allocated 1280 s) (Args s) from
    ⟨_,_,.block run,pp⟩) fun e p => ?_)
  unfold body
  refine WP.seq (WP.mono p.one fun t q => ?_)
  refine WP.seq (WP.mono (WP.with_rdwr (aad_wp h p q)) fun v ⟨oa,rd,wr,_⟩ => ?_)
  refine WP.seq (WP.mono (loadArgs_wp p q oa wr) fun u b => ?_)
  obtain init := start h p q oa rd wr b
  refine WP.seq (WP.mono (pieces_exact init.input init.atZero) fun z loop => ?_)
  refine WP.seq (WP.mono (init.finish h loop) fun x done => ?_)
  refine WP.mono (prepared h p init loop done) fun _ ⟨abi,post⟩ => release h p abi post

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # The timing contract of the direct gather implementation -/
@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Proof.AesGcm.PPC64LE.Gather
open VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Impl.StackScratch.PPC64LE
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq ct_of)

variable {s d e f u v z t : State}

theorem startPublic (hp : gatherPub s d) (p : Start s e u) (q : Start d f v) :
    LoopPublic (argsFor s u) (argsFor d v) u v := by
  obtain ⟨key,rnds,_,_,_,_,desc,n,sp,dst,_,_,mem⟩ := hp
  have bases : base s=base d := congrArg (· - 1280) sp
  refine ⟨bases,desc,congrArg BitVec.toNat n,⟨p.dst.trans (dst.trans q.dst.symm),
    p.r28.trans (rnds.trans q.r28.symm),p.r29.trans (key.trans q.r29.symm),
    p.r30.trans ((congrArg (· + 144) bases).trans q.r30.symm),
    p.r31.trans ((congrArg (· + 128) bases).trans q.r31.symm)⟩,?_⟩
  intro j hj
  change j<Cnt s*16 at hj
  change u.mem (Src s+BitVec.ofNat 64 j)=v.mem (Src s+BitVec.ofNat 64 j)
  have inside {s e u : State} (r : Start s e u) (hj : j<Cnt s*16) :
      s.mem (Src s+BitVec.ofNat 64 j)=u.mem (Src s+BitVec.ofNat 64 j) := by
    apply r.agree _ (List.mem_cons_self ..)
    exact Offset.contains_base _ (by omega_using [hj]) (by have f:=r.input.countFit; change Cnt s*16<2^64 at f; omega_using [f,hj])
  have hj' : j<Cnt d*16 := by simpa only [Cnt,n] using hj
  have ddesc : Src s=Src d := desc
  exact (inside p hj).symm.trans ((mem j hj).trans (by rw [ddesc]; exact inside q hj'))

theorem Start.returnI {b : Nat} (h : GatherSplit.Layout s) (p : Start s e u)
    (q : LoopAt (argsFor s u) u (Cnt s) b z) (f : Finished (argsFor s u) u z (iv s) (aad s) t) :
    SealEntry.ReturnI (work s) (Tg s) (base s) t := by
  refine ⟨(argsFor s u).finalV u,p.r31,p.tag,f.env,?_⟩
  rw [f.wr,q.wr,p.wr,h.base.pre.2.1]; exact Covers.of_mem (by simp)

variable [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]

theorem fromStart_rel (hp : gatherPub s d) (h : GatherSplit.Layout s) (g : GatherSplit.Layout d)
    (p : Start s e u) (q : Start d f v) :
    RelCT isa (Eq2 u v) (.seq pieces (.seq finish (.seq (.block Impl.AesGcm.PPC64LE.tagOut)
      (.block Impl.AesGcm.PPC64LE.restore)))) TT := by
  have pub := startPublic hp p q
  obtain ⟨_,_,_,_,_,aad,_,_,sp,_,_,tag,_⟩ := hp
  have count := pub.count
  have hash := (pub.hashed (Nat.le_refl _)).trans (congrArg ((argsFor d v).hashed v) count)
  refine rel_seq (pieces_rel pub p.input q.input p.atZero q.atZero) (pieces_exact p.input p.atZero)
    (pieces_exact q.input q.atZero) (fun z t x y => ?_)
  have y' := y
  rw [←hash] at y'
  have len {s e u : State} (h : GatherSplit.Layout s) (p : Start s e u) :
      ((argsFor s u).V .r23).toNat=(argsFor s u).pos u (Cnt s) := by
    change (u.gpr .r23).toNat=_; rw [p.len,p.total h]
  refine rel_seq (finish_rel pub p.input q.input x y' (p.r22.trans (aad.trans q.r22.symm)) (len h p) (len g q))
    (p.finish h x) (q.finish g y) (fun a b x' y' => ?_)
  have apart := (stack_disjoint h (r:=tgR s) (by simp)).symm
  have ret := q.returnI g y y'
  exact ct_at (SealEntry.return_ct (W:=work s) (T:=Tg s) (sp:=base s) (apart.sub_right (Offset.sub_base _ (by decide : 128+16≤1280))))
    (p.returnI h x x') (by simpa only [work,base,Tg,sp,tag] using ret)

theorem body_rel (hp : gatherPub s d) (h : GatherSplit.Layout s) (g : GatherSplit.Layout d) (p : Args s e) (q : Args d f) :
    RelCT isa (Eq2 e f) body TT := by
  have sp := hp.2.2.2.2.2.2.2.2.1
  have bs : base s=base d := congrArg (· - 1280) sp
  refine rel_seq (entry_rel hp p q) p.one q.one (fun t u x y => ?_)
  refine rel_seq (aad_rel hp h g p q x y) (WP.with_rdwr (aad_wp h p x)) (WP.with_rdwr (aad_wp g q y))
    (fun b c ⟨a,ar,aw,_⟩ ⟨j,jr,jw,_⟩ => ?_)
  have workEq : work s=work d := congrArg (· + 128) bs
  refine rel_seq (loadArgs_rel (a.env.sp.trans (p.sp.trans (bs.trans (q.sp.symm.trans j.env.sp.symm))))
    (a.env.r31.trans (x.r31.trans (workEq.trans (y.r31.symm.trans j.env.r31.symm)))))
    (loadArgs_wp p x a aw) (loadArgs_wp q y j jw) (fun v w b c => ?_)
  exact fromStart_rel hp h g (start h p x a ar aw b) (start g q y j jr jw c)

theorem timing : ConstantTime isa GatherSplit.contract.pre GatherSplit.contract.pub code := by
  refine VG.Proof.Gather.PPC64LE.ct_of fun s d hs hd hp => ?_
  have h := GatherSplit.layout_pre hs
  have g := GatherSplit.layout_pre hd
  have pub := Gather.gatherPub_of hp
  have sp := pub.2.2.2.2.2.2.2.2.1
  have bs : base s=base d := congrArg (· - 1280) sp
  refine (RelCT.alloc (bytes:=1280) (body:=.seq (.block (setArgs 1280 3)) body) (P:=Eq2 s d) (R:=TT) (fun a b ⟨rfl,rfl⟩ => sp)
    ((?_ : RelCT isa (Eq2 (allocated 1280 s) (allocated 1280 d)) _ TT).mono
      (fun a b ⟨s',d',⟨hs,hd⟩,ha,hb⟩ => by subst s' d'; exact ⟨ha,hb⟩) fun _ _ h => h)).mono
    (fun _ _ h => h) fun _ _ _ => trivial
  obtain ⟨one,ea⟩ := args_run h
  obtain ⟨two,eb⟩ := args_run g
  refine rel_seq ?_ (WP.block ⟨_,one,ea⟩) (WP.block ⟨_,two,eb⟩)
    (fun _ _ p q => body_rel pub h g p q)
  rintro _ _ ta tb sa sb ⟨rfl,rfl⟩ ra rb
  rw [Exec.block_iff,one] at ra
  rw [Exec.block_iff,two] at rb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ra)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj rb)
  exact ⟨congrArg (fun ptr => setArgsTrace 1280 ptr 3) bs,trivial⟩

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # Direct POWER8 AES-GCM gather seal -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE

theorem verified [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    Verified PPC64LE.target Impl.AesGcm.PPC64LE.DirectGather.code GatherSplit.contract := by
  refine ⟨?_,timing,GatherSplit.sat_pre⟩
  intro s hs
  obtain ⟨t,z,ex,abi,post⟩ := code_wp (GatherSplit.layout_pre hs)
  exact ⟨t,z,ex,abi,Gather.gatherPost_of post⟩

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-!
# AES-GCM on PPC64LE, without secret residue

`vg_aes_gcm_init`, `vg_aes_gcm_seal`, `vg_aes_gcm_seal_gather`,
`vg_aes_gcm_open`, `vg_aes_gcm_open_to` and the streaming functions
`vg_aes_gcm_stream_init`, `_aad`, `_encrypt`, `_decrypt`, `_finish` and
`_verify`, each followed by `Impl.Scrub.PPC64LE.scrubTail`
(`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the volatile registers and the
stack its frames used: each keeps its working space (the padded blocks,
the saved registers and the tags compared) in a frame it does not wipe
itself (`withStackScratch`, `withStackScratchArgs`, and the frames of
`vg_aes_gcm_seal_split` and `vg_aes_gcm_open_split`), which the tail wipes
whole. The functions they call need no working space, so `init` and the
streaming functions keep only 288 bytes, in a frame of 320; `seal`, `open`,
`seal_gather` and `open_to` keep their bulk helper's working space as well,
704 bytes at `W + 448` (its 640-byte kernel uses 624 of them), in frames of
1264 to 1552 bytes. Every one
may write every volatile register but CA (and `vg_aes_gcm_init` none of
`v12`–`v18`), so the tail clears them all. The functions they call
(`vg_aes_ctr32`, `vg_ghash`, `vg_aes_expand_key_scratch` and the split
blocks) are internal, and keep their code.

Their postconditions read the memory on return only within their buffers
(`PPC64LE.Scrub.PostOut`): the key context, the streaming state, the data,
the output and the tag, as the postconditions in terms of the key context
do (`Proof/AesGcm/Scratch.lean`), for every key whose context it is.
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Proof.AesGcm.PPC64LE
open VG.Proof.AesGcm (agree_of bytesAt_congr streamRepr_congr)

/-! ## Reading memory only within the buffers -/

/-- `postOut_of_local`, for a postcondition that reads the memory on return
only within the buffers when the precondition holds (as RSA's,
`Rsa.PPC64LE.Scrub.postOut_of_local_pre`). -/
theorem postOut_of_local_pre {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -, -, -, hpre⟩ := hs
    have hpre' : Curry.apply (sig.words A.ptrBits) pre (vals s) (A.mem s) := by
      cases hal : A.alignsBufs
      · rw [hal] at hpre; exact hpre
      · rw [hal] at hpre; exact hpre.1
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hA.mem] at hpre'
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) hpre' (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

/-- The `n` bytes at `p`, of a buffer of at least `n` bytes there on which
the memories agree. -/
theorem bytesAt_of {m₁ m₂ : Mem} {p : Addr} {L n : Nat} (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a)
    (hn : n ≤ L) : Spec.Aes.bytesAt m₂ p n = Spec.Aes.bytesAt m₁ p n :=
  bytesAt_congr fun i hi => agree_of h i (by omega_using [hn, hi])

theorem len_le (x : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat ≤ x.toNat := Nat.le_refl _

/-! ## Postconditions -/

theorem initOut (stack : Nat) :
    PostOut (Spec.Gcm.initContract PPC64LE.abi stack) (Spec.Gcm.initSig.retBits 64) :=
  postOut_of_local_pre ScrubAbi.plain (Proof.AesGcm.initPostOut_local _)

theorem streamInitOut (stack : Nat) :
    PostOut (Spec.Gcm.streamInitContract PPC64LE.abi stack) (Spec.Gcm.streamInitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.AesGcm.streamInitPostOut_local _)

theorem streamAadOut (stack : Nat) :
    PostOut (Spec.Gcm.streamAadContract PPC64LE.abi stack) (Spec.Gcm.streamAadSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.AesGcm.streamAadPostOut_local _)

theorem streamEncryptOut (stack : Nat) :
    PostOut (Spec.Gcm.streamEncryptContract PPC64LE.abi stack) (Spec.Gcm.streamCryptSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ctx, rounds, st, al, tl, data, len], _ =>
      simp only [Spec.Gcm.streamCryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk _ _ iv a p hr hA hT _
      obtain ⟨g₁, g₂⟩ := h key hk iv a p hr hA hT
      exact ⟨streamRepr_congr (fun i hi => agree_of hb.2.1 i (by omega_using [hi])) g₁,
        (bytesAt_of hb.2.2 (len_le len)).trans g₂⟩

theorem streamDecryptOut (stack : Nat) :
    PostOut (Spec.Gcm.streamDecryptContract PPC64LE.abi stack) (Spec.Gcm.streamCryptSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ctx, rounds, st, al, tl, data, len], _ =>
      simp only [Spec.Gcm.streamCryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk _ _ iv a c hr hA hT _
      obtain ⟨g₁, g₂⟩ := h key hk iv a c hr hA hT
      exact ⟨streamRepr_congr (fun i hi => agree_of hb.2.1 i (by omega_using [hi])) g₁,
        (bytesAt_of hb.2.2 (len_le len)).trans g₂⟩

theorem streamFinishOut (stack : Nat) :
    PostOut (Spec.Gcm.streamFinishContract PPC64LE.abi stack) (Spec.Gcm.streamFinishSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ctx, rounds, st, al, tl, tag], _ =>
      simp only [Spec.Gcm.streamFinishSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk _ _ iv a c hr hA hT
      exact (bytesAt_of hb.2.2 (Nat.le_refl _)).trans (h key hk iv a c hr hA hT)

theorem streamVerifyOut (stack : Nat) :
    PostOut (Spec.Gcm.streamVerifyContract PPC64LE.abi stack) (Spec.Gcm.streamVerifySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [ctx, rounds, st, al, tl, tag, tagLen], _ => exact h

theorem openOut (stack : Nat) :
    PostOut (Spec.Gcm.openContract PPC64LE.abi stack) (Spec.Gcm.openSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ctx, rounds, nonce, nl, aad, al, data, len, tag, tagLen], _ =>
      simp only [Spec.Gcm.openSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      have h' := h key hk
      rw [show Spec.Aes.bytesAt m₂ (ArgWord.addr.ofRaw data) ((ArgWord.int abi.ptrBits).ofRaw len).toNat =
          Spec.Aes.bytesAt m₁ (ArgWord.addr.ofRaw data) ((ArgWord.int abi.ptrBits).ofRaw len).toNat from
        bytesAt_of hb.2.2.2.1 (len_le len)]
      exact h'

theorem sealGatherOut (stack : Nat) :
    PostOut (Spec.Gcm.sealGatherContract PPC64LE.abi stack) (Spec.Gcm.sealGatherSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [ctx, rounds, nonce, nl, aad, al, src, sc, dst, len, tag], _ =>
      simp only [Spec.Gcm.sealGatherSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk hl
      exact (h key hk hl).trans (Prod.ext (bytesAt_of hb.2.2.2.1 (len_le len)).symm
        (bytesAt_of hb.2.2.2.2 (Nat.le_refl _)).symm)

theorem openToOut (stack : Nat) :
    PostOut (Spec.Gcm.openToContract PPC64LE.abi stack) (Spec.Gcm.openToSig.retBits 64) :=
  postOut_of_local_pre ScrubAbi.plain fun vs m m₁ m₂ r hlen hpre hb h => by
    match_len vs, hlen with
    | [ctx, rounds, nonce, nl, aad, al, src, len, dst, dl, tag, tagLen], _ =>
      simp only [Spec.Gcm.openToSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨-, hd⟩ := hpre
      have hd' : ((ArgWord.int abi.ptrBits).ofRaw len).toNat ≤ dl.toNat := by
        rw [← hd]; exact len_le dl
      intro key hk
      have h' := h key hk
      rw [show Spec.Aes.bytesAt m₂ (ArgWord.addr.ofRaw dst) ((ArgWord.int abi.ptrBits).ofRaw len).toNat =
          Spec.Aes.bytesAt m₁ (ArgWord.addr.ofRaw dst) ((ArgWord.int abi.ptrBits).ofRaw len).toNat from
        bytesAt_of hb.2.2.2.2.1 hd']
      exact h'

/-! ## The registrations

Over the laws of `vg_ghash` (`Gcm.PPC64LE.GhashLaw`, `Gcm.PPC64LE.Vpmsum.FoldLaw`), which the registration
file gives, so that this module does not import their algebra. -/

variable [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]

/-- The volatile registers all but CA: what every function here may write. -/
def clearAll : Impl.Scrub.PPC64LE.Clear :=
  ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
    [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
      .v18, .v19], []⟩

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_init` as emitted (`Impl.AesGcm.PPC64LE.Fn.init`) meets its
contract in constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.init
      (Spec.Gcm.initContract PPC64LE.abi (320 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Gcm.initApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r6 Impl.AesGcm.PPC64LE.init
      verified := init_framed }
    320 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v19], []⟩
    (initOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 16])

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_init` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamInit`)
meets its contract in constant time and returns without secret residue. -/
theorem streamInit_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamInit
      (Spec.Gcm.streamInitContract PPC64LE.abi (320 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Gcm.streamInitApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r7 Impl.AesGcm.PPC64LE.streamInit
      verified := streamInit_framed }
    320 clearAll
    (streamInitOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_aad` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamAad`) meets
its contract in constant time and returns without secret residue. -/
theorem streamAad_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamAad
      (Spec.Gcm.streamAadContract PPC64LE.abi (320 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Gcm.streamAadApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r8 Impl.AesGcm.PPC64LE.streamAad
      verified := streamAad_framed }
    320 clearAll
    (streamAadOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_encrypt` as emitted
(`Impl.AesGcm.PPC64LE.Fn.streamEncrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem streamEncrypt_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamEncrypt
      (Spec.Gcm.streamEncryptContract PPC64LE.abi (320 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Gcm.streamEncryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamEncrypt
      verified := Proof.AesGcm.streamEncrypt_keyed streamEncrypt_framed }
    320 clearAll
    (streamEncryptOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 10])

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_decrypt` as emitted
(`Impl.AesGcm.PPC64LE.Fn.streamDecrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem streamDecrypt_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamDecrypt
      (Spec.Gcm.streamDecryptContract PPC64LE.abi (320 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Gcm.streamDecryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamDecrypt
      verified := Proof.AesGcm.streamDecrypt_keyed streamDecrypt_framed }
    320 clearAll
    (streamDecryptOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 10])

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_finish` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamFinish`)
meets its contract in constant time and returns without secret residue. -/
theorem streamFinish_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamFinish
      (Spec.Gcm.streamFinishContract PPC64LE.abi (320 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Gcm.streamFinishApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 Impl.AesGcm.PPC64LE.streamFinish
      verified := Proof.AesGcm.streamFinish_keyed streamFinish_framed }
    320 clearAll
    (streamFinishOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 10])

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_verify` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamVerify`)
meets its contract in constant time and returns without secret residue. -/
theorem streamVerify_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamVerify
      (Spec.Gcm.streamVerifyContract PPC64LE.abi (320 + 56)) 32 :=
  framedScrubbedAll (api := Spec.Gcm.streamVerifyApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamVerify
      verified := Proof.AesGcm.streamVerify_keyed streamVerify_framed }
    320 clearAll
    (streamVerifyOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 10])

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- A state that meets `vg_aes_gcm_open`'s contract with the stack its frame record and the copies
of its stack arguments take (`framedArgs`). -/
theorem openArgsSat : ∃ s, (Spec.Gcm.openContract PPC64LE.abi 1448).pre s := by
  implies_sat [Spec.Gcm.openContract, Spec.Gcm.openSig, Spec.Gcm.openPre, Spec.Gcm.openLeak,
    PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
    [openFrameSat, openSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openFrameSat

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- A state that meets `vg_aes_gcm_seal_gather`'s contract with the stack its frame record and the
copies of its stack arguments take (`framedArgs`). -/
theorem sealGatherArgsSat : ∃ s, (Spec.Gcm.sealGatherContract PPC64LE.abi 1736).pre s := by
  sig_implies_sat [Spec.Gcm.sealGatherContract, Spec.Gcm.sealGatherSig, Spec.Gcm.sealGatherPre, PPC64LE.abi,
    PPC64LE.argRegs, Gather.stackArgs_three, List.append_eq]
    [Gather.gatherSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Gather.gatherSat

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- A state that meets `vg_aes_gcm_open_to`'s contract with the stack its frame record and the
copies of its stack arguments take (`framedArgs`). -/
theorem openToArgsSat : ∃ s, (Spec.Gcm.openToContract PPC64LE.abi 1496).pre s := by
  implies_sat [Spec.Gcm.openToContract, Spec.Gcm.openToSig, Spec.Gcm.openToPre, Spec.Gcm.openToLeak,
    PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
    [OpenTo.toSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using OpenTo.toSat

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_open` as emitted (`Impl.AesGcm.PPC64LE.Fn.open`) meets its
contract in constant time and returns without secret residue. -/
theorem open_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.open
      (Spec.Gcm.openContract PPC64LE.abi 1448) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.AesGcm.open_local PPC64LE.abi)
    (verifiedScrubbedAll   (api := Spec.Gcm.openApi) {
        code := Impl.StackScratch.PPC64LE.withStackScratchArgs 1280 2 Impl.AesGcm.PPC64LE.open
        verified := Proof.AesGcm.open_keyed open_framed }
      1280 clearAll
      (openOut _) hs)
    hs openArgsSat)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_seal_gather` as emitted (`Impl.AesGcm.PPC64LE.Fn.sealGather`)
meets its contract in constant time and returns without secret residue. -/
theorem sealGather_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.sealGather
      (Spec.Gcm.sealGatherContract PPC64LE.abi 1736) 0 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.AesGcm.sealGather_local PPC64LE.abi)
    (verifiedScrubbedAll   (api := Spec.Gcm.sealGatherApi) {
        code := Impl.AesGcm.PPC64LE.DirectGather.code
        verified := Proof.AesGcm.sealGather_keyed DirectGather.verified }
      1280 clearAll
      (sealGatherOut _) hs)
    hs sealGatherArgsSat)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_open_to` as emitted (`Impl.AesGcm.PPC64LE.Fn.openTo`) meets its
contract in constant time and returns without secret residue. -/
theorem openTo_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.openTo
      (Spec.Gcm.openToContract PPC64LE.abi 1496) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.AesGcm.openTo_local PPC64LE.abi)
    (verifiedScrubbedAll   (api := Spec.Gcm.openToApi) {
        code := Impl.AesGcm.PPC64LE.OpenTo.openTo
        verified := Proof.AesGcm.openTo_keyed OpenTo.openTo_verified }
      1312 clearAll
      (openToOut _) hs)
    hs openToArgsSat)
    (by dsimp only; lit_decide)

end VG.Proof.AesGcm.PPC64LE.Scrub
