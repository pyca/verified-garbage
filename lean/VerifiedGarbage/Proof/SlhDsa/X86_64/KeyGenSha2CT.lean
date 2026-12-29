module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2
public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenCT
public import VerifiedGarbage.Proof.Framework.X86_64.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenCT
public meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
public meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
public meta import VerifiedGarbage.Proof.Framework.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# SLH-DSA (SHA2) on x86-64: key generation is constant time, and `Verified`

Its three blocks by the taint analysis, with the pointers public, and the
calls of the compression function and of `xmssTree` by their contracts
(`RelCT.call`), whose public data are pointers too (`keyGen_ct`); the
parameter set is SLH-DSA-SHA2-128s.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.KeyGenSha2

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.Sha2 (oMid oBlk oCScr kgPro kgTree)
open VG.Proof.SlhDsa.X86_64.KeyGen (KPro KG kgK After call_pre call_after tailCode kgSat kg_implies)
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk compressK)

theorem famOk_128s : FamOk sha2_128s := by
  have e : famOf sha2_128s = sha2Fam := famOf_sha2 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact Proof.SlhDsa.sha2Th_ok rfl rfl (by decide)
  all_goals exact ⟨by decide, by decide⟩

theorem sz_128s : Wots4.Sz sha2_128s := ⟨by decide, by decide, by decide, famOk_128s⟩

theorem hps_128s : XmssTree.Hps sha2_128s.hp := by decide

section
variable {P : State → State → Prop}

theorem ct_pro (hr : ∀ x y, P x y → ∀ r ∈ [Reg.rdi, .rcx, .rsp], x.gpr r = y.gpr r) :
    RelCT isa P (kgPro sha2_128s) fun _ _ => True :=
  Levels.taintR _ hr (by taint_decide)

theorem ct_tree (hr : ∀ x y, P x y → ∀ r ∈ [Reg.rbx, .rsp], x.gpr r = y.gpr r) :
    RelCT isa P (kgTree sha2_128s) fun _ _ => True :=
  Levels.taintR _ hr (by taint_decide)

theorem ct_tail (hr : ∀ x y, P x y → ∀ r ∈ [Reg.rbx, .r12, .r13], x.gpr r = y.gpr r) :
    RelCT isa P (.block (tailCode sha2_128s)) fun _ _ => True :=
  Levels.taintR _ hr (by taint_decide)

end

/-- After the prologue, in one run. -/
abbrev Pro1 (σ : State) (S : Addr) (u : State) : Prop :=
  KMid sha2_128s σ S (σ.gpr .rdi) u ∧ u.gpr .rdi = at' S oMid ∧
    u.gpr .rsi = at' S oBlk ∧ u.gpr .rdx = 1 ∧ u.gpr .rcx = at' S oCScr ∧
    Thash4Sha2.Cont u.mem (at' S oMid) h0Byte 32 ∧
    Thash4Sha2.Cont u.mem (at' S oBlk) (blkByte (bytesAt σ.mem (σ.gpr .rdi + BitVec.ofNat 64 (16 * 2)) 16)) 64

/-- After the call of the compression function, in one run. -/
abbrev Mid1 (σ : State) (S : Addr) (u : State) : Prop :=
  KMid sha2_128s σ S (σ.gpr .rdi) u ∧
    MidTable (bytesAt σ.mem (σ.gpr .rdi + BitVec.ofNat 64 (16 * 2)) 16) u.mem S

theorem call1 {stack : Nat} {so : Nat} (hso : so ≤ 560) {name : String} {code : Prog isa}
    (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    (hs8 : 8 ≤ stack) (hs63 : stack < 2 ^ 63) {σ : State} (hK : KG sha2_128s stack σ) {S : Addr} (hS : σ.gpr .rcx = S) {u : State}
    (hu : Pro1 σ S u) : WP isa (.call name code) u (Mid1 σ S) := by
  obtain ⟨hk, hdi, hsi, hdx, hcx, c0, cb⟩ := hu
  have hw : (⟨S, 2 ^ 16⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp [scratchLen]
  have dS8 : (below (σ.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩ := by
    rw [← hS]; exact hK.stk_scr.sub_left (below_sub (by omega) (by omega))
  exact midCall_ok hso hc (by rw [hk.wr]; exact hw) (by rw [hk.sp]; exact dS8) hdi hsi hdx hcx
    (by simp [bytesAt]) c0 cb fun u' r' w' cs' f' mt' => ⟨KMid.of_call rfl hso hk r' w' cs' f' dS8, mt'⟩

/-- `Sha2.keyGen` is constant time: its timing depends only on the pointers. -/
theorem keyGen_ct (T : Thash4Impl sha2_128s.family sha2_128s.n) {f : Impl.SlhDsa.X86_64.Sha2.Fns}
    (ht : f.t4 = T.code) (W : Wots4.WotsFn sha2_128s T f.wots) {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
    {stack : Nat} (hst : T.stack + 32 ≤ stack) (hs63 : stack < 2 ^ 63) :
    ConstantTime isa (kgK sha2_128s stack).pre (kgK sha2_128s stack).pub (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s f) := by
  have hz := sz_128s
  have hh := hps_128s
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨p1, p2, p3, p4, p5⟩ := hpub
  have hK₁ : KG sha2_128s stack s₁ := h₁
  have hK₂ : KG sha2_128s stack s₂ := h₂
  obtain ⟨S, hS₁⟩ : ∃ S, s₁.gpr .rcx = S := ⟨_, rfl⟩
  have hS₂ : s₂.gpr .rcx = S := by rw [← p4, hS₁]
  have hcode : Impl.SlhDsa.X86_64.Shake.xmssCode sha2_128s f.toFns =
      Impl.SlhDsa.X86_64.Xmss.xmssTree (Wots4.L sha2_128s) sha2_128s.hp f.t4name f.wotsName f.levelsName f.wots T.code := by
    rw [Impl.SlhDsa.X86_64.Shake.xmssCode, ht]; rfl
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s f) fun _ _ => True := by
    unfold Impl.SlhDsa.X86_64.Sha2.keyGen
    rw [hcode]
    refine Levels.relSeq (ct_pro fun x y ⟨hx, hy⟩ r hr => ?_)
      (fun x hx => by rw [hx]; exact pro1_ok rfl hz (by omega) hs63 hK₁ hS₁ rfl)
      (fun y hy => by rw [hy]; exact pro1_ok rfl hz (by omega) hs63 hK₂ hS₂ rfl) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hx, hy, p1]
      · rw [hx, hy, p4]
      · rw [hx, hy, p5]
    refine Levels.relSeq (RelCT.call hc.verified hc.ct [⟨at' S oBlk, 64 * 1⟩] [⟨at' S oMid, 32⟩, ⟨at' S oCScr, so⟩]
      fun x y ⟨hx, hy⟩ => ?_)
      (fun x hx => call1 hso hc (by omega) hs63 hK₁ hS₁ hx) (fun y hy => call1 hso hc (by omega) hs63 hK₂ hS₂ hy) ?_
    · have hw₁ : (⟨S, 2 ^ 16⟩ : Region) ∈ s₁.wr := by rw [hK₁.wr, hS₁]; simp [scratchLen]
      have hw₂ : (⟨S, 2 ^ 16⟩ : Region) ∈ s₂.wr := by rw [hK₂.wr, hS₂]; simp [scratchLen]
      have d₁ : (below (s₁.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩ := by
        rw [← hS₁]; exact hK₁.stk_scr.sub_left (below_sub (by omega) (by omega))
      have d₂ : (below (s₂.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩ := by
        rw [← hS₂]; exact hK₂.stk_scr.sub_left (below_sub (by omega) (by omega))
      obtain ⟨k₁, di₁, si₁, dx₁, cx₁, -, -⟩ := hx
      obtain ⟨k₂, di₂, si₂, dx₂, cx₂, -, -⟩ := hy
      obtain ⟨q₁, c₁, w₁⟩ := midCall_pre hso (by rw [k₁.wr]; exact hw₁) (by rw [k₁.sp]; exact d₁) di₁ si₁ dx₁ cx₁
      obtain ⟨q₂, c₂, w₂⟩ := midCall_pre hso (by rw [k₂.wr]; exact hw₂) (by rw [k₂.sp]; exact d₂) di₂ si₂ dx₂ cx₂
      refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂, by rw [k₁.sp, k₂.sp, p5]⟩
      simp only [compressK, State.withRegions_gpr]
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), di₁, di₂, si₁, si₂, dx₁, dx₂, cx₁, cx₂]
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine Levels.relSeq (ct_tree fun x y ⟨hx, hy⟩ r hr => ?_)
      (fun x hx => tree_ok rfl rfl (by decide) (by rw [hK₁.wr, hS₁]; simp [scratchLen]) (hK₁.clear (by omega) hs63) hx.1 hx.2)
      (fun y hy => tree_ok rfl rfl (by decide) (by rw [hK₂.wr, hS₂]; simp [scratchLen]) (hK₂.clear (by omega) hs63) hy.1 hy.2) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hx.1.bx, hy.1.bx]
      · rw [hx.1.sp, hy.1.sp, p5]
    refine Levels.relSeq (RelCT.call (XmssTree.xmss_correct hz T W f.t4name f.wotsName f.levelsName (stack := stack - 8)
        (by omega) (by omega) (by decide) (by decide))
      (XmssTree.xmss_ct hz T W f.t4name f.wotsName f.levelsName (stack := stack - 8) (by omega) (by omega) hh)
      [] (KeyGen.callW sha2_128s S) fun x y ⟨hx, hy⟩ => ?_)
      (fun x hx => call_after hz hh T W _ _ _ _ hst hs63 hK₁ hS₁ hx)
      (fun y hy => call_after hz hh T W _ _ _ _ hst hs63 hK₂ hS₂ hy) (ct_tail fun x y ⟨hx, hy⟩ r hr => ?_)
    · obtain ⟨q₁, c₁, w₁⟩ := call_pre hz hh (by omega) hs63 hK₁ hS₁ hx
      obtain ⟨q₂, c₂, w₂⟩ := call_pre hz hh (by omega) hs63 hK₂ hS₂ hy
      refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂, by rw [hx.sp, hy.sp, p5]⟩
      simp only [xmssContract, State.withRegions_gpr]
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        State.callEntry_gpr _ (by decide), State.callEntry_rsp, State.callEntry_rsp, hx.rdi, hy.rdi, hx.rdx, hy.rdx,
        hx.sp, hy.sp, p5]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hx.bx, hy.bx]
      · rw [hx.r12, hy.r12, p2]
      · rw [hx.r13, hy.r13, p3]
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- `vg_slhdsa_sha2_128s_keygen` for any implementation `T` of `thash4`
and compression function `f.cCode` meets `keyGenContract` in constant time. -/
theorem keyGen_verified (T : Thash4Impl sha2_128s.family sha2_128s.n) {f : Impl.SlhDsa.X86_64.Sha2.Fns}
    (ht : f.t4 = T.code) (W : Wots4.WotsFn sha2_128s T f.wots) {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
    (hcm : f.cCode.allInstrs (fun i => !loadsMxcsr i) = true) {stack : Nat} (hst : T.stack + 32 ≤ stack)
    (hs63 : stack < 2 ^ 63) :
    Verified X86_64.target (Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s f)
      (Spec.SlhDsa.keyGenContract sha2_128s X86_64.abi stack) := by
  obtain ⟨n, rfl⟩ : ∃ n, stack = n + 1 := ⟨stack - 1, by omega⟩
  exact Verified.of_correct (fun s h => keyGen_wp rfl rfl sz_128s hps_128s (by decide) T ht W hso hc hcm hst hs63 h)
    (keyGen_ct T ht W hso hc hst hs63) (kg_implies sz_128s n hs63)

end VG.Proof.SlhDsa.X86_64.KeyGenSha2
