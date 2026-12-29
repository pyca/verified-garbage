module

-- separate module: forsPk's assembled theorems, which verification's top level uses apart from xmssPk's

public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsMain
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsTaint
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
import VerifiedGarbage.Proof.Framework.RelCTAssoc
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsPk` is constant time, and `Verified`

Two runs of `forsPk` from states of its precondition that agree on its
public data, which include the digest and so the FORS indices, leak the
same trace (`forsPk_ct`). Each run keeps the facts of its own correctness
proof (`VerifyForsTree`, `VerifyForsMain`), with the indices of the first
run, which are the second's too; the registers the taint analysis of the
blocks needs public (`VerifyForsTaint`) hold the same values in both runs,
functions of the indices and of the counters: so do the conditions of the
branches and loops. The calls of `thash4` are related by its contract
(`tcall_ct`). Then `Verified` (`forsPk_verified`), a call of it
(`forsPkcall_ok`, by `WP.callCalls`), and what the cleanup of its callers
needs: it has no frames (`forsPk_noFrames`) and calls nothing indirectly
(`forsPk_codeOk`), given the same of `thash4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyFors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.X25519.Arm (Rest)
open VG.Arm.Scrub (CodeOk)

variable {p : Params}

/-- A block the taint analysis proves constant time from the registers `rs`. -/
theorem taintC {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

/-- The first height's invariant, after a tree's leaf. -/
theorem hl0 (hP : VP p) {σ : State} {pk a : List Byte} {I : Nat → Nat} {t : Nat} {v : State}
    (hv : HI p σ pk a I t 0 v) : WP isa (.block [.mov .r8 (.imm 0)]) v (HL p σ pk a I t p.a) := by
  refine wp_mov (eval_imm (by decide)) fun v₁ u₁ => WP.block_nil ?_
  refine ⟨hP.a1, Nat.le_refl _, ?_, by rw [u₁.gpr, Nat.sub_self]; rfl⟩
  rw [Nat.sub_self]
  have fr : Frame ([] : List Region) v.mem v₁.mem := by rw [u₁.mem]; exact Frame.refl _ _
  exact ⟨hv.ti.mono hP u₁.sp u₁.rd u₁.wr (fun r hr => u₁.other r (by
      rcases hr with h | h | h | h | h | h <;> subst h <;> decide)) fr (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil), hv.lt, hv.za,
    by rw [u₁.other _ (by decide), hv.r9], by rw [u₁.mem, hv.f16], by rw [u₁.mem, hv.f20], by rw [u₁.mem, hv.nd]⟩

section
variable (hP : VP p) (hV : VSet p) {σ₁ σ₂ : State} (c₁ : Ctx p σ₁) (c₂ : Ctx p σ₂)
  {pk₁ a₁ pk₂ a₂ : List Byte} {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a)
  (hsp : σ₁.sp = σ₂.sp) (h0 : σ₁.gpr .r0 = σ₂.gpr .r0) (h1 : σ₁.gpr .r1 = σ₂.gpr .r1)
  (h2 : σ₁.gpr .r2 = σ₂.gpr .r2) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
  (ht4 : f.t4 = T.code)

theorem fb_r4 {σ : State} {pk a : List Byte} {I : Nat → Nat} {u x : State} {ws : List Reg} (hw : .r4 ∉ ws)
    (hu : FB p σ pk a I u) (hr : Rest ws u x) : x.gpr .r4 = σ.gpr .r0 := by
  rw [hr.gpr _ hw, hu.r4]

theorem fb_scr {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat} {u x : State} {ws : List Reg}
    (hu : FB p σ pk a I u) (hr : Rest ws u x) : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ x.wr := by
  rw [hr.wr, hu.wr]; exact c.scr

include hP hV c₁ c₂ hIa hsp h0 h1 ht4

/-! ## A height -/

theorem up_rel {t : Nat} (m : Nat) :
    RelCT isa (fun a b => HL p σ₁ pk₁ a₁ I t m a ∧ HL p σ₂ pk₂ a₂ I t m b) (Impl.SlhDsa.Arm.Verify.forsUp p f)
      fun _ _ => True := by
  have hn := hP.n32
  have hfit := c₁.fit
  unfold Impl.SlhDsa.Arm.Verify.forsUp
  refine RelCT.assoc (RelCT.assoc ?_)
  show RelCT isa _ (.seq (upU p) _) _
  refine relSeqK [.r0, .r2, .r9, .r12] (wo_upU hV) rfl (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_upU hV))
    (fun a ha => WP.assoc' (WP.assoc' (up_step hP c₁ hIa T ht4 m a ha)))
    (fun b hb => WP.assoc' (WP.assoc' (up_step hP c₂ hIa T ht4 m b hb))) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hx.2.2.1.ti.fb.r4, hy.2.2.1.ti.fb.r4, h0]
    · rw [hx.2.2.1.ti.r6, hy.2.2.1.ti.r6, h1]
    · rw [hx.2.2.2, hy.2.2.2]
    · rw [hx.2.2.1.r9, hy.2.2.1.r9]
  rw [ht4]
  refine relSeq (B₁ := fun _ => True) (B₂ := fun _ => True) ?_ (fun x ⟨_, _, _, hw⟩ => WP.mono (WP.seq_iff.mp hw)
    fun _ _ => trivial) (fun y ⟨_, _, _, hw⟩ => WP.mono (WP.seq_iff.mp hw) fun _ _ => trivial)
    (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (ck_upE hV))
  have hlen : (3 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
  exact tcall_ct (S := σ₁.gpr .r0) (o := Layout.oA) (st := Layout.strideA) (len := 3 * p.n + 32) (by lay) (by lay)
    (by omega) hlen (by lay) (by lay) hP.fam.lenH hfit T f.t4name
    (fun x ⟨a, ha, hr, _⟩ => ⟨fb_r4 (by decide) ha.2.2.1.ti.fb hr, fb_scr c₁ ha.2.2.1.ti.fb hr⟩)
    (fun y ⟨b, hb, hr, _⟩ => ⟨by rw [h0]; exact fb_r4 (by decide) hb.2.2.1.ti.fb hr,
      by rw [h0]; exact fb_scr c₂ hb.2.2.1.ti.fb hr⟩)
    (fun x y ⟨a, ha, hra, _⟩ ⟨b, hb, hrb, _⟩ => by
      rw [hra.sp, hrb.sp, ha.2.2.1.ti.fb.sp, hb.2.2.1.ti.fb.sp, hsp])

/-! ## A tree -/

include h2 in
theorem tree_rel (m : Nat) :
    RelCT isa (fun a b => TL p σ₁ pk₁ a₁ I m a ∧ TL p σ₂ pk₂ a₂ I m b) (Impl.SlhDsa.Arm.Verify.forsTree p f)
      fun _ _ => True := by
  have hn := hP.n32
  have hfit := c₁.fit
  by_cases hm : 1 ≤ m ∧ m ≤ p.k
  swap
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hm ⟨h.1, h.2.1⟩
  have ht : p.k - m < p.k := by omega
  unfold Impl.SlhDsa.Arm.Verify.forsTree
  refine relSeq (B₁ := HI p σ₁ pk₁ a₁ I (p.k - m) 0) (B₂ := HI p σ₂ pk₂ a₂ I (p.k - m) 0) ?_
    (fun a ha => forsLeaf_ok hP c₁ hIa T ht4 ht ha.2.2) (fun b hb => forsLeaf_ok hP c₂ hIa T ht4 ht hb.2.2) ?_
  · unfold Impl.SlhDsa.Arm.Verify.forsLeaf
    show RelCT isa _ (.seq (.block (leafB p)) _) _
    refine relSeqK [.r0, .r9, .r12] (wo_leafB hV) rfl (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_leafB hV))
      (fun a ha => forsLeaf_ok hP c₁ hIa T ht4 ht ha.2.2) (fun b hb => forsLeaf_ok hP c₂ hIa T ht4 ht hb.2.2) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hx.2.2.fb.r4, hy.2.2.fb.r4, h0]
      · rw [hx.2.2.fb.r5, hy.2.2.fb.r5, h2]
      · rw [hx.2.2.r6, hy.2.2.r6, h1]
      · rw [hx.2.2.r7, hy.2.2.r7]
      · rw [hx.2.2.r10, hy.2.2.r10]
    rw [ht4]
    have hlen : (2 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
    exact tcall_ct (S := σ₁.gpr .r0) (o := Layout.oA) (st := Layout.strideA) (len := 2 * p.n + 32) (by lay)
      (by lay) (by omega) hlen (by lay) (by lay) hP.fam.lenF hfit T f.t4name
      (fun x ⟨a, ha, hr, _⟩ => ⟨fb_r4 (by decide) ha.2.2.fb hr, fb_scr c₁ ha.2.2.fb hr⟩)
      (fun y ⟨b, hb, hr, _⟩ => ⟨by rw [h0]; exact fb_r4 (by decide) hb.2.2.fb hr,
        by rw [h0]; exact fb_scr c₂ hb.2.2.fb hr⟩)
      (fun x y ⟨a, ha, hra, _⟩ ⟨b, hb, hrb, _⟩ => by rw [hra.sp, hrb.sp, ha.2.2.fb.sp, hb.2.2.fb.sp, hsp])
  refine relSeq (B₁ := HL p σ₁ pk₁ a₁ I (p.k - m) p.a) (B₂ := HL p σ₂ pk₂ a₂ I (p.k - m) p.a)
    (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_mov8) (fun _ h => hl0 hP h) (fun _ h => hl0 hP h) ?_
  refine relSeq (B₁ := HI p σ₁ pk₁ a₁ I (p.k - m) p.a) (B₂ := HI p σ₂ pk₂ a₂ I (p.k - m) p.a)
    (RelCT.mono (relLoop (fun m => decide (m ≠ 1)) (· - 1) (up_rel hP hV c₁ c₂ hIa hsp h0 h1 T ht4)
      (up_step hP c₁ hIa T ht4) (up_step hP c₂ hIa T ht4) p.a) (fun _ _ h => h) fun _ _ _ => trivial)
    (fun _ h => wpLoop _ _ (up_step hP c₁ hIa T ht4) _ h) (fun _ h => wpLoop _ _ (up_step hP c₂ hIa T ht4) _ h) ?_
  show RelCT isa _ (.block (treeE p)) _
  refine taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_treeE hV)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [hx.ti.fb.r4, hy.ti.fb.r4, h0]
  · rw [hx.ti.r6, hy.ti.r6, h1]
  · rw [hx.ti.r7, hy.ti.r7]
  · rw [hx.ti.r10, hy.ti.r10]

end

/-! ## `T_k` and the restores -/

theorem pkfin_rel (hP : VP p) (hV : VSet p) {σ₁ σ₂ : State} (c₁ : Ctx p σ₁) (c₂ : Ctx p σ₂)
    {pk₁ a₁ pk₂ a₂ : List Byte} {I : Nat → Nat} (hsp : σ₁.sp = σ₂.sp) (h0 : σ₁.gpr .r0 = σ₂.gpr .r0)
    (h2 : σ₁.gpr .r2 = σ₂.gpr .r2) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    RelCT isa (fun a b => TI p σ₁ pk₁ a₁ I p.k a ∧ TI p σ₂ pk₂ a₂ I p.k b)
      (.seq (Impl.SlhDsa.Arm.Fors.pkFors (Impl.SlhDsa.Arm.Shake.layout p) p.k f.t4name f.t4)
        (.block (Impl.SlhDsa.Arm.restoreRegs 2 fsaved))) fun _ _ => True := by
  have hn := hP.n32
  have hk := hP.k
  have hfit := c₁.fit
  rw [ht4]
  refine relSeq (B₁ := fun w => FB p σ₁ pk₁ a₁ I w ∧ _) (B₂ := fun w => FB p σ₂ pk₂ a₂ I w ∧ _) ?_
    (fun a ha => pk_ok hP c₁ T f.t4name ha) (fun b hb => pk_ok hP c₂ T f.t4name hb)
    (taintC [.r4] (fun x y ⟨hx, hy⟩ r hr => by
      rw [List.mem_singleton.mp hr, hx.1.r4, hy.1.r4, h0]) ck_frestore)
  unfold Impl.SlhDsa.Arm.Fors.pkFors
  show RelCT isa _ (.seq (.block (pkF p)) (.seq _ (.block (pkC p)))) _
  have hlen : (p.n + 32 + p.k * p.n) % 8 = 0 := by rcases hP.n with e | e <;> rw [e] <;> omega
  have hkn : p.k * p.n ≤ 33 * 32 := Nat.mul_le_mul hk hn
  have hlB : p.n + 32 + p.k * p.n ≤ Layout.strideB := by lay
  refine relSeqK [.r1, .r12] (wo_pkF hV) rfl (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_pkF hV))
    (fun a ha => pk_ok hP c₁ T f.t4name ha) (fun b hb => pk_ok hP c₂ T f.t4name hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx.fb.r4, hy.fb.r4, h0]
    · rw [hx.fb.r5, hy.fb.r5, h2]
  refine relSeqT (K₁ := TKeep) (K₂ := TKeep) ?_ (fun x ⟨_, _, _, hw⟩ => hw) (fun y ⟨_, _, _, hw⟩ => hw)
    (fun x ⟨a, ha, hr, _⟩ => tcall_keep (S := σ₁.gpr .r0) (by lay) (by lay) (by omega) hlen hlB (by lay)
      hP.fam.lenK hfit T f.t4name (fb_r4 (by decide) ha.fb hr) (fb_scr c₁ ha.fb hr))
    (fun y ⟨b, hb, hr, _⟩ => tcall_keep (S := σ₂.gpr .r0) (by lay) (by lay) (by omega) hlen hlB (by lay)
      hP.fam.lenK c₂.fit T f.t4name (fb_r4 (by decide) hb.fb hr) (fb_scr c₂ hb.fb hr))
    (taintC [.r4] (fun x y ⟨⟨x₀, ⟨a, ha, hra, _⟩, kx, _⟩, ⟨y₀, ⟨b, hb, hrb, _⟩, ky, _⟩⟩ r hr => by
      rw [List.mem_singleton.mp hr, kx.2.2.2 _ (by decide) (by decide), ky.2.2.2 _ (by decide) (by decide),
        fb_r4 (by decide) ha.fb hra, fb_r4 (by decide) hb.fb hrb, h0]) (ck_pkC hV))
  exact tcall_ct (S := σ₁.gpr .r0) (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n) (by lay)
    (by lay) (by omega) hlen hlB (by lay) hP.fam.lenK hfit T f.t4name
    (fun x ⟨a, ha, hr, _⟩ => ⟨fb_r4 (by decide) ha.fb hr, fb_scr c₁ ha.fb hr⟩)
    (fun y ⟨b, hb, hr, _⟩ => ⟨by rw [h0]; exact fb_r4 (by decide) hb.fb hr, by rw [h0]; exact fb_scr c₂ hb.fb hr⟩)
    (fun x y ⟨a, ha, hra, _⟩ ⟨b, hb, hrb, _⟩ => by rw [hra.sp, hrb.sp, ha.fb.sp, hb.fb.sp, hsp])

/-! ## Two runs of the whole function -/

/-- The digest's bytes give the indices. -/
theorem ix_pub {m₁ m₂ : Mem} {S₁ S₂ : BitVec 32}
    (h : bytesAt m₁ (at' S₁ Layout.oDigest) (p.mdLen + 2) = bytesAt m₂ (at' S₂ Layout.oDigest) (p.mdLen + 2)) :
    Ix p m₁ S₁ = Ix p m₂ S₂ := by
  have e : mdAt p m₁ S₁ = mdAt p m₂ S₂ := by
    rw [bytesAt_add, bytesAt_add m₂] at h
    exact (List.append_inj h (by rw [bytesAt_length, bytesAt_length])).1
  funext i
  simp only [Ix, e]

theorem forsPk_ct (hV : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    ConstantTime isa (forsPkContract p).pre (forsPkContract p).pub (Impl.SlhDsa.Arm.Verify.forsPk p f) := by
  have hP := VP.of hV
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp₁ hp₂ hpub e₁ e₂
  obtain ⟨h0, h1, h2, hsp, -, hdg⟩ := hpub
  obtain ⟨R₁, ⟨pk₁, a₁, E₁⟩⟩ := hp₁
  obtain ⟨R₂, ⟨pk₂, a₂, E₂⟩⟩ := hp₂
  have c₁ : Ctx p s₁ := ⟨R₁⟩
  have c₂ : Ctx p s₂ := ⟨R₂⟩
  have hI : Ix p s₂.mem (s₂.gpr .r0) = Ix p s₁.mem (s₁.gpr .r0) := (ix_pub hdg).symm
  let I := Ix p s₁.mem (s₁.gpr .r0)
  have hIa : ∀ i < p.k, I i < 2 ^ p.a := fun i _ => ix_lt _ _ _ _
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.Arm.Verify.forsPk p f) fun _ _ => True := by
    unfold Impl.SlhDsa.Arm.Verify.forsPk
    refine relSeq (B₁ := TL p s₁ pk₁ a₁ I p.k) (B₂ := TL p s₂ pk₂ a₂ I p.k)
      (taintC _ (fun x y ⟨hx, hy⟩ r hr => by
        rw [hx, hy]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2) (ck_entry hV))
      (fun x hx => by
        rw [hx]; exact WP.mono (entry_ok hP c₁ E₁) fun t h => ⟨hP.k1, Nat.le_refl _, by rw [Nat.sub_self]; exact h⟩)
      (fun y hy => by
        rw [hy]; exact WP.mono (entry_ok hP c₂ E₂) fun t h => ⟨hP.k1, Nat.le_refl _, by
          rw [Nat.sub_self]; rw [hI] at h; exact h⟩) ?_
    refine relSeq (B₁ := TI p s₁ pk₁ a₁ I p.k) (B₂ := TI p s₂ pk₂ a₂ I p.k)
      (RelCT.mono (relLoop (fun m => decide (m ≠ 1)) (· - 1)
        (tree_rel hP hV c₁ c₂ hIa hsp h0 h1 h2 T ht4) (tree_step hP c₁ hIa T ht4) (tree_step hP c₂ hIa T ht4) p.k)
        (fun _ _ h => h) fun _ _ _ => trivial)
      (fun _ h => wpLoop _ _ (tree_step hP c₁ hIa T ht4) _ h) (fun _ h => wpLoop _ _ (tree_step hP c₂ hIa T ht4) _ h)
      (pkfin_rel hP hV c₁ c₂ hsp h0 h2 T ht4)
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## A state satisfying the precondition -/

/-- The witness: zeros everywhere; `scratch` at `0x100000`, the signature at
`0x200000`. -/
def fsat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x100000 | .r1 => 0x200000 | _ => 0
  sp := 0x400000
  n := false
  z := false
  c := false
  v := false
  mem := satMem 0x100000 p.n
  rd := [⟨State.addr 0x200000, p.forsSigLen⟩]
  wr := [⟨State.addr 0x100000, scratchLen⟩, ⟨State.addr 0x100000, 0⟩]

theorem bytesAt_zero (a : Addr) (l : Nat) : bytesAt (fun _ => 0) a l = List.replicate l 0 := by
  refine List.eq_replicate_iff.mpr ⟨by simp [bytesAt], fun b hb => ?_⟩
  simp only [bytesAt, List.mem_map, List.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  rfl

theorem forsSigLen_le (hP : VP p) : p.forsSigLen ≤ 33 * 15 * 32 := by
  simp only [Params.forsSigLen]
  exact Nat.mul_le_mul (Nat.mul_le_mul hP.k (by have := hP.a; omega)) hP.n32

theorem fsat_pre (hP : VP p) : (forsPkContract p).pre (fsat p) := by
  have hsl := forsSigLen_le hP
  have hS : (State.addr (0x100000 : BitVec 32)).toNat = 0x100000 := rfl
  have hG : (State.addr (0x200000 : BitVec 32)).toNat = 0x200000 := rfl
  refine ⟨⟨rfl, rfl, by show (0x100000 : BitVec 32).toNat + scratchLen ≤ _; decide,
      by show (State.addr (0x100000 : BitVec 32)).toNat + 0 ≤ _; rw [hS]; decide,
      Offset.disjoint_of_le (by show (State.addr (0x100000 : BitVec 32)).toNat + 0 ≤
          (State.addr (0x100000 : BitVec 32)).toNat; omega)
        (by show (State.addr (0x100000 : BitVec 32)).toNat + Layout.oSigTmp ≤ _; rw [hS]; decide),
      fun r hr => ?_, fun r hr => ?_⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, satEnv p hP.n32 0x100000⟩⟩
  · simp only [List.mem_singleton] at hr; subst hr
    show (State.addr (0x200000 : BitVec 32)).toNat + p.forsSigLen ≤ _; rw [hG]; omega
  · simp only [List.mem_singleton] at hr; subst hr
    exact (Offset.disjoint_of_le (r₁ := ⟨State.addr (0x100000 : BitVec 32), scratchLen⟩)
      (r₂ := ⟨State.addr (0x200000 : BitVec 32), p.forsSigLen⟩)
      (by show (State.addr (0x100000 : BitVec 32)).toNat + 65536 ≤ (State.addr (0x200000 : BitVec 32)).toNat
          rw [hS, hG]; decide)
      (by show (State.addr (0x200000 : BitVec 32)).toNat + p.forsSigLen ≤ _; rw [hG]; omega)).symm

/-! ## `Verified`, frames, indirect calls, and calls of `forsPk` -/

/-- `forsPk` meets `forsPkContract`, for the parameter sets of the ARMv7 code
and every implementation of `thash4` of the parameter set's family. -/
theorem forsPk_verified (hV : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    Verified Arm.target (Impl.SlhDsa.Arm.Verify.forsPk p f) (forsPkContract p) :=
  ⟨forsPk_correct (VP.of hV) T ht4, forsPk_ct hV T ht4, ⟨fsat p, fsat_pre (VP.of hV)⟩⟩

/-- `forsPk` has no frames, as `thash4`. -/
theorem forsPk_noFrames (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : f.t4.noFrames = true) :
    (Impl.SlhDsa.Arm.Verify.forsPk p f).noFrames = true := by
  simp [Impl.SlhDsa.Arm.Verify.forsPk, Impl.SlhDsa.Arm.Verify.forsTree, Impl.SlhDsa.Arm.Verify.forsLeaf,
    Impl.SlhDsa.Arm.Verify.forsUp, Impl.SlhDsa.Arm.Fors.pkFors, Impl.SlhDsa.Arm.Fors.indices, thashCall, Code.noFrames, h]

/-- `forsPk` writes `r11` only if `thash4` does. -/
theorem forsPk_fp (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : noFp f.t4 = true) :
    noFp (Impl.SlhDsa.Arm.Verify.forsPk p f) = true := by
  code_fp

/-- What the cleanup of its callers needs of `forsPk`: no frame and no
indirect call, given the same of `thash4`. -/
theorem forsPk_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    CodeOk (Impl.SlhDsa.Arm.Verify.forsPk p f) 0 := by
  have hcl : ∀ o st len, CodeOk (thashCall f.t4name f.t4 o st len 1) 0 := fun _ _ _ =>
    CodeOk.seq (CodeOk.block _) (CodeOk.call h)
  have up : CodeOk (Impl.SlhDsa.Arm.Verify.forsUp p f) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.ite (CodeOk.block _) (CodeOk.block _))
      (CodeOk.seq (CodeOk.block _) (CodeOk.seq (hcl _ _ _) (CodeOk.block _))))
  have tree : CodeOk (Impl.SlhDsa.Arm.Verify.forsTree p f) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.block _) (hcl _ _ _))
      (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop up) (CodeOk.block _)))
  exact CodeOk.seq
    (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _)))
    (CodeOk.seq (CodeOk.loop tree)
    (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (hcl _ _ _) (CodeOk.block _))) (CodeOk.block _)))

/-- A call of `forsPk`, given its precondition at the call's entry (narrowed
to the regions `rd` and `wr`): it calls `thash4`, and has no frames
(`WP.callCalls`). -/
theorem forsPkcall_ok (hV : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) (fn : String) {s : State} {rd wr : List Region}
    (hpre : (forsPkContract p).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) →
      (forsPkContract p).post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call fn (Impl.SlhDsa.Arm.Verify.forsPk p f)) s Q :=
  WP.callCalls (forsPk_correct (VP.of hV) T ht4) hpre hc hw (fun s' h₁ h₂ h₃ h₄ h₅ _ h₇ => hQ s' h₁ h₂ h₃ h₄ h₅ h₇)
    (forsPk_noFrames p f (by rw [ht4]; exact T.noFrames))

end VG.Proof.SlhDsa.Arm.VerifyFors
