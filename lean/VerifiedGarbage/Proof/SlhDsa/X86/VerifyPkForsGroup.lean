module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkForsUp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `forsPk`: a group of trees

A group of four trees (`forsGroup`): the leaves, the `a` heights, each
lane's root to lane 0 of `B` at `t·n` (`rootOut_piece`), and the next group
(`forsGroup_piece`).
-/

-- separate module: one stage of the proof of `forsPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords mulN)
open VG.Proof.SlhDsa (adrsOf path)

/-! ## A root to lane 0 of `B` -/

def rootBody (p : Params) (k' : Nat) : List Instr :=
  [.mov .edx (.reg .ecx)] ++ (mulN p.n .edx ++ ([.alu .add .edx (.reg .ebx)] ++
    copyWords .edx (Layout.laneB 0 + (p.n + 32)) .ebx (Layout.laneA k' + (p.n + 32)) (p.n / 4)))

theorem rootOut_eq (p : Params) (k' : Nat) :
    Impl.SlhDsa.X86.Verify.rootOut p k' = .seq (Impl.SlhDsa.X86.Verify.treeOf p k') (.block (rootBody p k')) := rfl

/-- The taint after `edx ← ecx·n + ebx`. -/
def τroot : VG.X86.Taint.T := { regs := .ofList [.ebx, .ecx, .edx], flags := true }

theorem rootHead_taint (p : Params) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .ecx]) (([.mov .edx (.reg .ecx)] : List Instr) ++ (mulN p.n .edx ++
      ([.alu .add .edx (.reg .ebx)] : List Instr))) = some τroot := by
  kernel_rfl

theorem copy_ebx_edx (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock τroot
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .ebx d₁)), .store (Impl.MlKem.X86.at_ .edx d₂) .eax] = some τroot := by
  kernel_rfl

theorem copy_ebx_edx_x (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock τroot
      [.movdquLoad .xmm1 (Impl.MlKem.X86.at_ .ebx d₁), .movdquStore (Impl.MlKem.X86.at_ .edx d₂) .xmm1] = some τroot := by
  kernel_rfl

theorem rootBody_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx]) (.block (rootBody p k')) (.block [] 1)).isSome = true := by
  rw [check_block]
  have e : rootBody p k' = ([.mov .edx (.reg .ecx)] ++ (mulN p.n .edx ++ [.alu .add .edx (.reg .ebx)])) ++
      (copyWords .edx (Layout.laneB 0 + (p.n + 32)) .ebx (Layout.laneA k' + (p.n + 32)) (p.n / 4) ++ []) := by
    simp only [rootBody, List.append_assoc, List.append_nil]
  rw [e]
  exact congrArg Option.isSome ((checkBlock_app (A := VG.X86.sseTaint) (rootHead_taint p) _).trans
    (checkBlock_copy copy_ebx_edx copy_ebx_edx_x _ _ _ []))

/-- The root's block: lane `k'`'s node to lane 0 of `B` at `t·n`. -/
theorem rootBlk_ok {p : Params} {stk4 : Nat} (hp : FP p) {s₀ s : State} (h : Base p stk4 p.forsSigLen s₀)
    (hb : Body p stk4 s₀ s) {k' t : Nat} (hk' : k' < 4) (ht : t < p.k) (hecx : s.gpr .ecx = BitVec.ofNat 32 t) :
    WP isa (.block (rootBody p k')) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + t * p.n)) p.n =
        bytesAt s.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) p.n ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneB 0 + p.n + 32 + t * p.n ∨ Layout.laneB 0 + p.n + 32 + t * p.n + p.n ≤ x))) := by
  have hn := hp.n32; have hk := hp.k
  have htn : t * p.n ≤ 35 * 32 := Nat.mul_le_mul (by omega) hn
  have htn' : (t + 1) * p.n ≤ 35 * 32 := Nat.mul_le_mul (by omega) hn
  rw [Nat.succ_mul] at htn'
  have eA := laneA_eq k'
  simp only [rootBody, mulN, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_imul3 fun s₂ u₂ => wp_add fun s₃ u₃ _ => ?_
  have e₃ : s₃.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (t * p.n) := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide), hecx, hb.ebx, BitVec.add_comm,
      BitVec.ofNat_mul_ofNat]
  have b₃ : Body p stk4 s₀ s₃ := hb.regs (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₃.mem, u₂.mem, u₁.mem])
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
  have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  refine WP.mono (copyWords_ok (t := .edx) (src := .ebx) (by decide) (by decide) (s := s₃)
    (D := at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + t * p.n))
    (S := at' (scrA s₀) (Layout.laneA k' + (p.n + 32)))
    (fun j hj => by rw [addr_scr h e₃ (by lo), at', at', ofNat_add']; congr 2; omega)
    (fun j hj => by rw [addr_ebx h b₃ (by lo), at', at', ofNat_add'])
    (by exact inS h b₃ (by lo))
    (by exact inS' h b₃ (by lo))
    (Offset.disjoint _ (by lo) (by lo) (by lo)) (by omega)) fun s' c => ?_
  rw [n4 hp] at c
  refine ⟨b₃.write c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by lo) (by lo), ?_, ?_⟩
  · rw [c.bytes, m₃, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega]
  · have := agree_frame1 c.frame (by lo)
    rw [m₃] at this; exact this

/-- The roots before lane `j` of the group are written. -/
def RootS (p : Params) (s₀ : State) (m : Mem) (g j : Nat) : Prop :=
  UpS p s₀ m g p.a 0 ∧ ∀ i < j, bytesAt m (at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + tk p (4 * g) i * p.n)) p.n =
    nodeF p s₀ (tk p (4 * g) i) p.a

theorem rootOut_piece {p : Params} {stk4 : Nat} (hp : FP p) (g k' : Nat) (hk' : k' < 4) (hg : 4 * g < p.k) :
    Piece (FPre p stk4) (FPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ RootS p s₀ s.mem g k')
      (fun s₀ s => Body p stk4 s₀ s ∧ RootS p s₀ s.mem g (k' + 1))
      (Impl.SlhDsa.X86.Verify.rootOut p k') := by
  have hn := hp.n32; have hk := hp.k
  have ht := tk_lt hp (4 * g) k'
  have htg : 4 * g ≤ tk p (4 * g) k' := by simp only [tk]; omega
  rw [rootOut_eq]
  refine Piece.seq (treeOf_piece hp k' hk' (4 * g) hg (fun s₀ m => RootS p s₀ m g k') (fun _ _ _ hm => hm.1.1.1)) ?_
  refine pieceSse [.ebx, .ecx] (fun s₀ s h₀ ⟨hb, ⟨hu, hr⟩, he, _⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, he, _⟩ ⟨hb', _, he', _⟩ r hr => ?_) (rootBody_taint p k')
  · have htn : tk p (4 * g) k' * p.n ≤ 35 * 32 := Nat.mul_le_mul (by omega) hn
    refine (rootBlk_ok hp h₀.base hb hk' ht he).mono fun s' ⟨hb', hroot, ha⟩ => ⟨hb', ?_, fun i hi => ?_⟩
    · obtain ⟨⟨hv0, hfx, hro⟩, hv1, _, hlo⟩ := hu
      have hR := rootsN hp g
      refine ⟨⟨by rw [V2, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hv0,
        fun t ht' => by rw [ha.word fun i hi => ⟨by lo, by lo⟩]; exact hfx t ht', fun t ht' => ?_⟩,
        by rw [V2, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hv1, fun j hj => absurd hj (Nat.not_lt_zero _),
        fun j _ hj => (hlo j (Nat.zero_le _) hj).agree ha (fun i hi => ⟨by lo, by lo⟩)
          (fun i hi => ⟨by lo, by lo⟩) (fun i hi => ⟨by lo, by lo⟩)⟩
      have : t + 1 ≤ 4 * g := by omega
      have : (t + 1) * p.n ≤ tk p (4 * g) k' * p.n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact hro t ht'
    · by_cases e : tk p (4 * g) i = tk p (4 * g) k'
      · rw [e, hroot]; exact (hu.2.2.2 k' (Nat.zero_le _) hk').2.2
      · have hik : i ≠ k' := fun h' => e (by rw [h'])
        have hti := tk_lt hp (4 * g) i
        have : tk p (4 * g) i + 1 ≤ tk p (4 * g) k' ∨ tk p (4 * g) k' + 1 ≤ tk p (4 * g) i := by omega
        have h₁ : (tk p (4 * g) i + 1) * p.n ≤ 35 * 32 := Nat.mul_le_mul (by omega) hn
        rcases this with h' | h'
        · have : (tk p (4 * g) i + 1) * p.n ≤ tk p (4 * g) k' * p.n := Nat.mul_le_mul_right _ h'
          rw [Nat.succ_mul] at this h₁
          rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact hr i (by omega)
        · have : (tk p (4 * g) k' + 1) * p.n ≤ tk p (4 * g) i * p.n := Nat.mul_le_mul_right _ h'
          rw [Nat.succ_mul] at this h₁
          rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact hr i (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ag_ebx hpb hb hb'
    · rw [he, he']


/-! ## A group -/

theorem zero1_taint :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.imm 0), .store (Impl.SlhDsa.X86.Fors.var 1) .eax])
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem groupEnd_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Fors.var 0)), .alu .add .eax (.imm 4),
      .store (Impl.SlhDsa.X86.Fors.var 0) .eax, .alu .cmp .eax (.imm (BitVec.ofNat 32 p.k))]) (.block [] 1)).isSome =
      true := by
  kernel_rfl

/-- The number of groups. -/
def nGroups (p : Params) : Nat := (p.k + 3) / 4

theorem forsGroup_piece {p : Params} {stk4 : Nat} (hp : FP p) {f : Impl.SlhDsa.X86.Shake.Fns} (ht4 : T4 p stk4 f.t4)
    (g : Nat) (hg : 4 * g < p.k) :
    Piece (FPre p stk4) (FPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ GOk p s₀ s.mem g)
      (fun s₀ s => (Body p stk4 s₀ s ∧ GOk p s₀ s.mem (g + 1)) ∧ isa.eval .b s = some (decide (g + 1 < nGroups p)))
      (Impl.SlhDsa.X86.Verify.forsGroup p f) := by
  have hn := hp.n32; have hk := hp.k; have ha := hp.a1
  refine Piece.seq ((forsLeaves_piece hp ht4 g hg).mono (fun _ _ _ ⟨hb, hg'⟩ =>
    ⟨hb, hg', fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun _ _ _ h => h) ?_
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ UpS p s₀ s.mem g 0 0)
    (pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hg', hl⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact ag_ebx hpb hb hb') zero1_taint) ?_
  · have h := h₀.base
    refine wp_movi fun s₁ u₁ => wp_stm rfl (by rw [u₁.wr, u₁.other _ (by decide), addr_ebx h hb (by lo)]; exact inS h hb (by lo))
      fun s₂ u₂ => WP.block_nil ?_
    rw [u₁.other _ (by decide), addr_ebx h hb (by lo), u₁.gpr, u₁.mem] at u₂
    have fr : Frame [⟨at' (scrA s₀) (Layout.oVar 2 1), 4⟩] s.mem s₂.mem := by
      rw [u₂.mem]; exact frame_writeW (w := 32) _ _ _
    have a₂ := agree_frame1 fr (by lo)
    refine ⟨hb.write (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.gpr, u₁.other _ (by decide)])
      (by rw [u₂.gpr, u₁.other _ (by decide)]) fr fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
      hg'.far hp a₂ fun x hx => by simp only [Far] at hx; lo,
      by rw [V2, u₂.mem, Mem.readW_writeW_self32]; rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j _ hj => (hl j hj).agree a₂ (fun i hi => ⟨by lo, by lo⟩) (fun i hi => ⟨by lo, by lo⟩)
        (fun i hi => ⟨by lo, by lo⟩)⟩
  refine Piece.seq (Piece.loop (fun z s₀ s => Body p stk4 s₀ s ∧ UpS p s₀ s.mem g z 0) (N := p.a) (by omega)
    fun z hz => forsUp_piece hp ht4 g z hg hz) ?_
  refine Piece.seq ((rootOut_piece hp g 0 (by decide) hg).mono (fun _ _ _ ⟨hb, hu⟩ =>
    ⟨hb, hu, fun i hi => absurd hi (Nat.not_lt_zero _)⟩) fun _ _ _ h => h) ?_
  refine Piece.seq (rootOut_piece hp g 1 (by decide) hg) (Piece.seq (rootOut_piece hp g 2 (by decide) hg)
    (Piece.seq (rootOut_piece hp g 3 (by decide) hg) ?_))
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, ⟨⟨hv0, hfx, hro⟩, _⟩, hr⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact ag_ebx hpb hb hb') (groupEnd_taint p)
  refine (counter_ok h₀.base hb (o := Layout.oVar 2 0) (c := 4 * g) (d := 4) (N := p.k) (by lo) (by lo) hv0
    (by omega) (by omega)).mono fun s' ⟨hb', hv', ha', _, hcf⟩ => ⟨⟨hb', ?_, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [V2, hv']; congr 1
  · exact fun t ht => by rw [ha'.word fun i hi => ⟨by lo, by lo⟩]; exact hfx t ht
  · have hR := rootsN hp (g + 1)
    have h₁ : (t + 1) * p.n ≤ 35 * 32 := Nat.mul_le_mul (by omega) hn
    rw [Nat.succ_mul] at h₁
    rw [ha'.bytes fun i hi => ⟨by lo, by lo⟩]
    by_cases ht' : t < min (4 * g) p.k
    · exact hro t ht'
    · have e : tk p (4 * g) (t - 4 * g) = t := by simp only [tk]; omega
      have := hr (t - 4 * g) (by omega)
      rwa [e] at this
  · show s'.cf = _
    rw [hcf, nGroups]
    congr 1
    exact decide_eq_decide.mpr (by omega)

end VG.Proof.SlhDsa.X86.VerifyPk
