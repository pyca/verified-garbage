module

public import VerifiedGarbage.Proof.AesOfb.Spec
public import VerifiedGarbage.Proof.AesCbc.X86.CT
public import VerifiedGarbage.Impl.AesOfb.X86
public import VerifiedGarbage.Proof.AesOfb.Rounds
public import VerifiedGarbage.Proof.AesCbc.X86.Chain
import VerifiedGarbage.Proof.CmacAes.X86.UpdateLoop
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.AesCbc.X86.Decrypt
import VerifiedGarbage.Proof.AesCbc.X86.Verified
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.SpTest
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.AesOfb.Spec
meta import VerifiedGarbage.Proof.AesCbc.X86.CT
meta import VerifiedGarbage.Impl.AesOfb.X86
meta import VerifiedGarbage.Proof.CmacAes.X86.UpdateLoop
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.AesOfb.Rounds
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.AesCbc.X86.Decrypt
meta import VerifiedGarbage.Proof.AesCbc.X86.Verified
meta import VerifiedGarbage.Proof.AesCbc.X86.Chain
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Reduce
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.SpTest
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Contract

/-!
# AES-OFB on x86: one block, and constant time

`body_ok`: one run of `body` takes the loop invariant AES-CBC's proofs
share (`Proof/AesCbc/X86/Body.lean`) from `k` blocks to `k + 1`, for
`ofbMode`, for any implementation of the block functions (`BlocksImpl`).
`body_ct`: it is constant time, by the shared framework, with the call on
the block at `iv`.

Around a chain (`Chained`): `Impl.AesOfb.X86.cryptChain`, which keeps the
output block in a register and calls nothing, meets the contract that the code
around a block function meets (`modeX86 ofbMode`), as any serial mode's code
does (`Proof/AesCbc/X86/Chain.lean`).
-/

@[expose] public section

namespace VG.Proof.AesOfb.X86

open VG VG.X86 VG.Impl.AesOfb.X86
open VG.Impl.CmacAes.X86 (argOp advance xor4)
open VG.Impl.AesCbc.X86 (whole blkCall)
open VG.Proof.CmacAes.X86 (wp_arg xor4_ok add0 arg_ofNat)
open VG.Proof.MdStream.X86 (Upd wp_mov wp_movi)
open VG.Proof.AesCbc
open VG.Proof.AesCbc.X86
open VG.Spec.Aes (bytesAt)
open VG.Proof.Aes.X86 (BlocksImpl)

/-- The arguments of a call on the block at `iv`, with the working space at
the start of the scratch buffer. -/
theorem blkPreIv {s₀ : State} (hp : UPre s₀) {s : State}
    (eax : s.gpr .eax = W s₀) (ecx : s.gpr .ecx = arg s₀ 1) (ebx : s.gpr .ebx = Iv s₀)
    (edi : s.gpr .edi = 1) (edx : s.gpr .edx = S s₀) (esp : s.gpr .esp = E s₀)
    (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    BlkPre s (W s₀) (Iv s₀) (S s₀) (R s₀) .edx := by
  obtain hb : below (s.gpr .esp) 24 = stkR s₀ := by rw [esp]; exact hp.below_eq
  refine ⟨eax, by rw [ecx]; exact arg_ofNat s₀ 1, ebx, edi, edx, hp.rounds, by rw [esp]; exact hp.esp24,
    hp.sch_iv, hp.sch_scr.sub_right (Region.sub_prefix (by decide)),
    hp.iv_scr.sub_right (Region.sub_prefix (by decide)), by rw [hb]; exact hp.b_sch, by rw [hb]; exact hp.b_iv,
    by rw [hb]; exact hp.b_scr.sub_right (Region.sub_prefix (by decide)), hp.sch_fit, hp.iv_fit,
    by have := hp.scr_fit; omega_using [this], ?_, ?_⟩
  · rw [hrd, hwr, hp.rd, hp.wr]
    exact Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨schR s₀, by simp, 0, by simp, by simp⟩
  · rw [hwr, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨ivR s₀, by simp, 0, by simp, by simp⟩
    · exact ⟨scrR s₀, by simp, 0, by simp, by simp⟩

/-- What the code before the call leaves. -/
structure IvA (s₀ : State) (s s₁ : State) : Prop where
  pre : BlkPre s₁ (W s₀) (Iv s₀) (S s₀) (R s₀) .edx
  esi : s₁.gpr .esi = s.gpr .esi
  esp : s₁.gpr .esp = s.gpr .esp
  mem : s₁.mem = s.mem
  rd : s₁.rd = s.rd
  wr : s₁.wr = s.wr

theorem ivArgs_eq : ivArgs = [.mov .eax (argOp 0), .mov .ecx (argOp 1), .mov .ebx (argOp 2),
    .mov .edi (.imm 1), .mov .edx (argOp 5)] := rfl

theorem ivA_wp {M : Mode} {s₀ : State} (hp : UPre s₀) {k : Nat} {s : State} (h : LInv M s₀ k s) :
    WP isa (.block ivArgs) s (IvA s₀ s) := by
  obtain hrw : s.rd ++ s.wr = s₀.rd ++ s₀.wr := by rw [h.rd, h.wr]
  obtain hargs := hp.args_of (UPre.big_of h.frame)
  have hesp := h.esp
  rw [ivArgs_eq]
  refine wp_arg (s₀ := s₀) hesp (by rw [hrw]; exact hp.arg_in (by decide)) (hargs 0 (by decide)) fun s₁ u₁ => ?_
  refine wp_arg (s₀ := s₀) (by rw [u₁.other _ (by decide), hesp]) (by rw [u₁.rd, u₁.wr, hrw]; exact hp.arg_in (by decide))
    (by rw [u₁.mem]; exact hargs 1 (by decide)) fun s₂ u₂ => ?_
  refine wp_arg (s₀ := s₀) (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hesp])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, hrw]; exact hp.arg_in (by decide))
    (by rw [u₂.mem, u₁.mem]; exact hargs 2 (by decide)) fun s₃ u₃ => wp_movi fun s₄ u₄ => ?_
  refine wp_arg (s₀ := s₀)
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hesp])
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr, hrw]; exact hp.arg_in (by decide))
    (by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact hargs 5 (by decide)) fun s₅ u₅ => WP.block_nil ?_
  obtain keep : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .ebx → r ≠ .edi → r ≠ .edx → s₅.gpr r = s.gpr r :=
    fun r ha hc hb hd hp' => by
      rw [u₅.other _ hp', u₄.other _ hd, u₃.other _ hb, u₂.other _ hc, u₁.other _ ha]
  obtain rd₅ : s₅.rd = s.rd := by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  obtain wr₅ : s₅.wr = s.wr := by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  obtain esp₅ : s₅.gpr .esp = E s₀ := by rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide), hesp]
  refine ⟨blkPreIv hp ?_ ?_ ?_ ?_ u₅.gpr esp₅ (by rw [rd₅, h.rd]) (by rw [wr₅, h.wr]),
    keep _ (by decide) (by decide) (by decide) (by decide) (by decide), by rw [esp₅, hesp],
    by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem], rd₅, wr₅⟩
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr]
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr]
  · rw [u₅.other _ (by decide), u₄.gpr]

theorem post_eq : post = .mov .ebx (argOp 2) :: (xor4 .esi .ebx .esi 0 0 0 ++ advance) := rfl

/-- No instruction of the body, or of the block function, writes `ebp`. -/
theorem body_fp (v : BlocksImpl) : noFp (body v.enc) = true := by
  have h : v.enc.code.all (fun i => !Taint.clobbers i .ebp) = true := v.encFp
  simp only [noFp, body, blkCall, Code.all, h, Bool.and_true]
  decide

theorem body_ok (v : BlocksImpl) : BodyOk ofbMode (body v.enc) := by
  intro s₀ hp k hk s h
  obtain hd := hp.d32 hk
  obtain qN := hp.dataN hk
  have hdf := hp.data_fit
  have hiv := hp.iv_fit
  refine WP.seq (WP.mono (ivA_wp hp h) fun s₁ a => ?_)
  refine WP.seq (WP.mono (blk_call v.encOk v.encNosp v.encStack a.pre) fun s₂ c => ?_)
  obtain esp₁ : s₁.gpr .esp = E s₀ := by rw [a.esp, h.esp]
  obtain hb : below (s₁.gpr .esp) 24 = stkR s₀ := by rw [esp₁]; exact hp.below_eq
  -- Memory so far.
  obtain f₂ : Frame [ivR s₀, ⟨(S s₀).setWidth 64, 2048⟩, stkR s₀] s.mem s₂.mem := by
    obtain fr := c.frame; rw [hb, a.mem] at fr; exact fr
  obtain fs₂ : Frame [⟨blk s₀ k, 16⟩, ivR s₀, ⟨(S s₀).setWidth 64, 2064⟩, stkR s₀] s.mem s₂.mem :=
    f₂.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact stepIn (.inr (.inl rfl))
      · exact stepIn (.inr (.inr (.inl (Region.sub_prefix (by decide)))))
      · exact stepIn (.inr (.inr (.inr rfl)))
  obtain bigOf : ∀ {m : Mem}, Frame [⟨blk s₀ k, 16⟩, ivR s₀, ⟨(S s₀).setWidth 64, 2064⟩, stkR s₀] s.mem m →
      Frame (Big s₀) s₀.mem m := fun hf => (UPre.big_of h.frame).trans ((stepFrame hk hf).sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨ivR s₀, by simp, fun _ h => h⟩
    · exact ⟨dataR s₀, by simp, fun _ h => h⟩
    · exact ⟨scrR s₀, by simp, Region.sub_prefix (by decide)⟩
    · exact ⟨stkR s₀, by simp, fun _ h => h⟩)
  obtain big₂ := bigOf fs₂
  obtain esi₂ : s₂.gpr .esi = D32 s₀ k := by rw [c.saved .esi (by simp [calleeSaved]), a.esi, h.esi]
  obtain esp₂ : s₂.gpr .esp = E s₀ := by rw [c.saved .esp (by simp [calleeSaved]), esp₁]
  obtain rw₂ : s₂.rd ++ s₂.wr = s₀.rd ++ s₀.wr := by rw [c.rd, c.wr, a.rd, a.wr, h.rd, h.wr]
  obtain rwl : s₂.rd ++ s₂.wr = [schR s₀, argsR s₀, ivR s₀, dataR s₀, scrR s₀] := by
    rw [rw₂, hp.rd, hp.wr]; rfl
  obtain w₂ : s₂.wr = [ivR s₀, dataR s₀, scrR s₀] := by rw [c.wr, a.wr, h.wr, hp.wr]
  rw [post_eq]
  refine wp_arg (s₀ := s₀) esp₂ (by rw [rw₂]; exact hp.arg_in (by decide)) (hp.args_of big₂ 2 (by decide))
    fun s₃ u₃ => ?_
  have b₃ : s₃.gpr .ebx = Iv s₀ := u₃.gpr
  obtain i₃ : s₃.gpr .esi = D32 s₀ k := by rw [u₃.other _ (by decide), esi₂]
  refine xor4_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [i₃, qN]; omega_using [hk, hdf]) (by rw [b₃]; omega_using [hiv]) (by rw [i₃, qN]; omega_using [hk, hdf])
    (by rw [i₃, add0, hd, u₃.rd, u₃.wr, rwl]; exact covBlk hk (by simp))
    (by rw [b₃, add0, u₃.rd, u₃.wr, rwl]; exact covIv (by simp))
    (by rw [i₃, add0, hd, u₃.wr, w₂]; exact covBlk hk (by simp)) fun s₄ g₄ => ?_
  obtain m₄ : s₄.mem = Proof.Cmac.xor4Mem s₂.mem (blk s₀ k) (blk s₀ k) ((Iv s₀).setWidth 64) := by
    rw [g₄.mem, i₃, b₃, add0, add0, hd, u₃.mem]
  obtain f₄ : Frame [⟨blk s₀ k, 16⟩] s₂.mem s₄.mem := by rw [m₄]; exact Proof.Cmac.xor4Mem_frame _ _ _ _
  obtain fStep : Frame [⟨blk s₀ k, 16⟩, ivR s₀, ⟨(S s₀).setWidth 64, 2064⟩, stkR s₀] s.mem s₄.mem :=
    fs₂.trans (f₄.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact stepIn (.inl rfl))
  obtain esp₄ : s₄.gpr .esp = E s₀ := by rw [g₄.gpr _ (by decide) (by decide), u₃.other _ (by decide), esp₂]
  refine WP.mono (advance_wp hp hk (by rw [g₄.gpr _ (by decide) (by decide), i₃]) esp₄
    (hp.args_of (bigOf fStep)) (by rw [g₄.rd, g₄.wr, u₃.rd, u₃.wr, rw₂]))
    fun s₅ ⟨esi₅, esp₅, _, mem₅, rd₅, wr₅, zf₅⟩ => ⟨?_, zf₅⟩
  obtain hblk := h.block hk
  obtain big : Frame (Big s₀) s₀.mem s.mem := UPre.big_of h.frame
  obtain newIv : bytesAt s₅.mem ((Iv s₀).setWidth 64) 16 =
      Spec.Cbc.aesWith (R s₀) (wK s₀) (chainK ofbMode s₀ k) := by
    rw [mem₅, m₄, Proof.Cmac.bytesAt_frame (Proof.Cmac.xor4Mem_frame _ _ _ _) (one (hp.blk_iv hk).symm)
        (by decide),
      c.out, a.mem, UPre.sched_bytes hp big, ← aesWith_state, h.iv]
  obtain newBlk : bytesAt s₅.mem (blk s₀ k) 16 =
      Spec.Cbc.xor ((blks s₀)[k]'(by simp [Spec.Cbc.blocksAt]; exact hk))
        (bytesAt s₅.mem ((Iv s₀).setWidth 64) 16) := by
    rw [mem₅, m₄, xorIn4_bytes _ (hp.blk_iv hk), ← hblk,
      Proof.Cmac.bytesAt_frame f₂ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hp.blk_iv hk
        · exact (hp.data_scr.sub_left (UPre.data_sub hk)).sub_right (Region.sub_prefix (by decide))
        · exact hp.b_data.symm.sub_left (UPre.data_sub hk)) (by decide),
      Proof.Cmac.bytesAt_frame (Proof.Cmac.xor4Mem_frame _ _ _ _) (one (hp.blk_iv hk).symm) (by decide)]
  obtain hl : ((blks s₀).take k).length = k := by simp [Spec.Cbc.blocksAt]; omega_using [hk]
  obtain outSucc : outK ofbMode s₀ (k + 1) = outK ofbMode s₀ k ++ [bytesAt s₅.mem (blk s₀ k) 16] := by
    rw [newBlk, newIv]
    simp only [outK, chainK, ofbMode_out, ofbMode_chain, take_succ_blks s₀ hk, crypt_snoc, hl]
  obtain hl' : (outK ofbMode s₀ k).length = k := by rw [outK, Mode.length_out, hl]
  refine ⟨esi₅, esp₅, by rw [rd₅, g₄.rd, u₃.rd, c.rd, a.rd, h.rd],
    by rw [wr₅, g₄.wr, u₃.wr, c.wr, a.wr, h.wr], by rw [mem₅]; exact h.frame.trans (stepFrame hk fStep),
    ?_, ?_⟩
  · rw [mem₅, hp.blocksAt_step hk fStep, h.data, ← mem₅, outSucc,
      set_prefix _ _ _ hl' (by simp [Spec.Cbc.blocksAt]; exact hk)]
  · rw [newIv]
    simp only [chainK, ofbMode_chain, take_succ_blks s₀ hk, List.length_append, List.length_singleton, hl,
      next_succ]

/-! ## Constant time -/

theorem pre_taint : ∃ h, (taint.check (argTaint [.esi] (4 + 4 * 6)) (.block ivArgs) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem post_taint : ∃ h, (taint.check (argTaint [.esi] (4 + 4 * 6)) (.block post) h).isSome = true :=
  ⟨_, by taint_decide⟩

/-- What the code before the call leaves, as `Mid`. -/
theorem mid_of {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k < N s₀) {s s₁ : State}
    {M : Mode} (h : LInv M s₀ k s) (a : IvA s₀ s s₁) : Mid s₀ k (Iv s₀) s₁ .edx :=
  ⟨hk, a.pre, ⟨ivR s₀, by simp, fun _ h => h⟩, by rw [a.esi, h.esi],
    ⟨by rw [a.esp, h.esp], by rw [a.wr, h.wr], fun _ hi => by rw [a.mem]; exact hp.arg_keep (UPre.big_of h.frame) hi⟩,
    by rw [a.mem]; exact UPre.big_of h.frame⟩

theorem body_ct (v : BlocksImpl) : BodyCt ofbMode (body v.enc) :=
  fun hp hp' hq k => VG.Proof.AesCbc.X86.body_ct (D := fun s₀ _ => Iv s₀) (fun hq _ => pub_arg hq (by decide))
    v.encOk v.encCt v.encNosp v.encStack pre_taint post_taint
    (@fun _ hp _ hk _ h => WP.mono (ivA_wp hp h) fun _ a => mid_of hp hk h a) hp hp' hq k

end VG.Proof.AesOfb.X86

namespace VG.Proof.AesOfb.X86.Chained

open VG VG.X86
open VG.Impl.Aes.X86 (Chain)
open VG.Impl.AesOfb.X86 (cryptChain)
open VG.Proof.Aes.X86.Chain (of_ok of_cases pxor ofb_ok)
open VG.Proof.AesCbc
open VG.Proof.AesCbc.X86
open VG.Proof.AesCbc.X86.Chain (StepOk chain_wp st_xor)

/-- A block's step is AES-OFB's (§6.4): `Oⱼ = CIPH_K(Oⱼ₋₁)`, XORed with `Pⱼ`. -/
theorem step : StepOk ofbMode (fun x _ => x) (fun e _ => e) (fun e d => pxor d e) := fun {s₀ k} hk {x d e} hx hd he => by
  have hl : ((blks s₀).take k).length = k := by simp [Spec.Cbc.blocksAt]; omega_using [hk]
  rw [st_xor, hd, he, hx]
  constructor
  · simp only [outK, chainK, ofbMode_out, ofbMode_chain, take_succ_blks s₀ hk, crypt_snoc, hl]
  · simp only [chainK, ofbMode_chain, take_succ_blks s₀ hk, List.length_append, List.length_singleton, hl, next_succ]

-- The code around each chain, as literals for the kernel's evaluation.
materialize_code aesNi := cryptChain Chain.aesNi
materialize_code ssse3 := cryptChain Chain.ssse3

section
variable {name : String} {c : Chain} (h : Chain.of name = some c)
include h

/-- It runs to the contract's postcondition, as the code around a block
function does (`whole_wp`). -/
theorem correct (s : State) (hs : (modeX86 ofbMode).pre s) :
    ∃ t s', Exec isa (cryptChain c) s t s' ∧ abiPreserved s s' ∧ (modeX86 ofbMode).post s s' :=
  (chain_wp (of_ok h) (Proof.Aes.X86.Chain.mid_fp h (by lit_decide) (by lit_decide)) ofb_ok step hs).mono fun _ h => ⟨h.1, h.2.1⟩

theorem ct : ConstantTime isa (modeX86 ofbMode).pre (modeX86 ofbMode).pub (cryptChain c) := by
  rcases of_cases h with rfl | rfl <;>
    exact VG.Taint.constantTime (A := sseTaint) Decrypt.τ₀
      (fun _ _ h₁ h₂ hp => Decrypt.agree₀ (UPre.of h₁) (UPre.of h₂) hp) (by taint_decide)

/-- It writes `esp` nowhere: it has no frame and no call. -/
theorem noSp : NoSp (cryptChain c) := by
  rcases of_cases h with rfl | rfl <;> exact NoSp.of_all (by lit_decide)

theorem stack : stackUse (cryptChain c) = 0 := by rcases of_cases h with rfl | rfl <;> lit_decide

/-- No instruction of it writes `ebp`. -/
theorem fp : noFp (cryptChain c) = true := by rcases of_cases h with rfl | rfl <;> lit_decide

theorem spSafe : (cryptChain c).all (fun i => !isa.writesSp i) = true := by
  rcases of_cases h with rfl | rfl <;> exact Code.all_of_spTest (by lit_decide)

end

end VG.Proof.AesOfb.X86.Chained
