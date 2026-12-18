module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkXmssStep
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `xmssPk`: a group of chains

After its steps, each lane of a group holds its chain's end (`laneV_end`),
which `endOut` copies to lane 0 of `B` at `c·n` (`endOut_piece`); a group
(`chainGroup_piece`) and the groups (`chains_piece`) leave the ends of all
the chains there.
-/

-- separate module: one stage of the proof of `xmssPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords mulN)
open VG.Proof.SlhDsa (adrsOf)

/-- A lane after the steps from `t ≤ d` to 14 holds its chain's end. -/
theorem laneV_end (p : Params) (s₀ : State) {c t : Nat} (ht : t ≤ Dg p s₀ c) (hd : Dg p s₀ c ≤ 15) :
    laneV p s₀ c t 15 = chainEnd p s₀ c := by
  rw [chainEnd, ← Proof.SlhDsa.chain_restore p _ _ _ ht hd, Proof.SlhDsa.restoreRun, laneV]
  simp only [chAdrs, Proof.SlhDsa.setHashAddress_adrsOf (a16S_length p s₀)]

/-- Chain `c`'s end, in lane 0 of `B`. -/
abbrev EndAt (p : Params) (s₀ : State) (m : Mem) (c : Nat) : Prop :=
  bytesAt m (at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + c * p.n)) p.n = chainEnd p s₀ c

theorem end_keep {p : Params} (hx : XP p) {s₀ : State} {m m' : Mem} {c c' : Nat} (hc : c < p.len) (hc' : c' < p.len)
    (ha : SAgree (scrA s₀) m m' (fun x => x < 2 ^ 32 ∧
      (x + 1 ≤ Layout.laneB 0 + p.n + 32 + c' * p.n ∨ Layout.laneB 0 + p.n + 32 + c' * p.n + p.n ≤ x)))
    (hnew : EndAt p s₀ m' c') (hold : EndAt p s₀ m c) : EndAt p s₀ m' c := by
  have hn := hx.n32
  have e₁ := end_off hx hc; have e₂ := end_off hx hc'
  by_cases e : c = c'
  · subst e; exact hnew
  · rw [EndAt]
    rcases Nat.lt_or_gt_of_ne e with h' | h'
    · have : (c + 1) * p.n ≤ c' * p.n := Nat.mul_le_mul_right _ h'
      rw [Nat.succ_mul] at this
      rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact hold
    · have : (c' + 1) * p.n ≤ c * p.n := Nat.mul_le_mul_right _ h'
      rw [Nat.succ_mul] at this
      rw [ha.bytes fun i hi => ⟨by lo, by lo⟩]; exact hold

theorem EndsOk.keep {p : Params} (hx : XP p) {s₀ : State} {m m' : Mem} {G c' : Nat} (hc' : c' < p.len)
    (h : EndsOk p s₀ m G)
    (ha : SAgree (scrA s₀) m m' (fun x => x < 2 ^ 32 ∧
      (x + 1 ≤ Layout.laneB 0 + p.n + 32 + c' * p.n ∨ Layout.laneB 0 + p.n + 32 + c' * p.n + p.n ≤ x)))
    (hnew : EndAt p s₀ m' c') : EndsOk p s₀ m' G := fun c hc hi => end_keep hx hc hc' ha hnew (h c hc hi)

/-! ## A lane's end: `endOut` -/

def eoBody (p : Params) (k' : Nat) : List Instr :=
  [.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx), .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] ++
    ([.mov .edx (.reg .ecx)] ++ (mulN p.n .edx ++ ([.alu .add .edx (.reg .ebx)] ++
      copyWords .edx (Layout.laneB 0 + (p.n + 32)) .ebx (Layout.laneA k' + (p.n + 32)) (p.n / 4))))

theorem endOut_eq (p : Params) (k' : Nat) : Impl.SlhDsa.X86.Verify.endOut p k' =
    ([.mov .ecx (.mem (Impl.SlhDsa.X86.Verify.xv (4 + k')))] : List Instr) ++ eoBody p k' := rfl

/-- The taint after `edx ← ecx·n + ebx`. -/
def τend : VG.X86.Taint.T := { regs := .ofList [.ebx, .ecx, .edx], flags := true }

theorem eoHead_taint (p : Params) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .ecx]) (([.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx),
      .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] : List Instr) ++ (([.mov .edx (.reg .ecx)] : List Instr) ++ (mulN p.n .edx ++
      ([.alu .add .edx (.reg .ebx)] : List Instr)))) = some τend := by
  kernel_rfl

theorem copy_ebx_edxX (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock τend
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .ebx d₁)), .store (Impl.MlKem.X86.at_ .edx d₂) .eax] = some τend := by
  kernel_rfl

theorem copy_ebx_edxX_x (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock τend
      [.movdquLoad .xmm1 (Impl.MlKem.X86.at_ .ebx d₁), .movdquStore (Impl.MlKem.X86.at_ .edx d₂) .xmm1] = some τend := by
  kernel_rfl

theorem eoBody_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx]) (.block (eoBody p k')) (.block [] 1)).isSome = true := by
  rw [check_block]
  have e : eoBody p k' = ([.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx),
      .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] ++ ([.mov .edx (.reg .ecx)] ++ (mulN p.n .edx ++
      [.alu .add .edx (.reg .ebx)]))) ++
      (copyWords .edx (Layout.laneB 0 + (p.n + 32)) .ebx (Layout.laneA k' + (p.n + 32)) (p.n / 4) ++ []) := by
    simp only [eoBody, List.append_assoc, List.append_nil]
  rw [e]
  exact congrArg Option.isSome ((checkBlock_app (A := VG.X86.sseTaint) (eoHead_taint p) _).trans
    (checkBlock_copy copy_ebx_edxX copy_ebx_edxX_x _ _ _ []))

/-- The end's block: lane `k'`'s message to lane 0 of `B` at `c·n`. -/
theorem eoBody_ok {p : Params} {stk4 : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 p.xmssSigLen s₀)
    (hb : Body p stk4 s₀ s) {k' c : Nat} (hk' : k' < 4) (hc : c < p.len) (hd : DigOk p s₀ s.mem)
    (hecx : s.gpr .ecx = BitVec.ofNat 32 c) :
    WP isa (.block (eoBody p k')) s (fun s' => Body p stk4 s₀ s' ∧
      bytesAt s'.mem (at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + c * p.n)) p.n =
        bytesAt s.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) p.n ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneB 0 + p.n + 32 + c * p.n ∨ Layout.laneB 0 + p.n + 32 + c * p.n + p.n ≤ x))) := by
  have hn := hx.n32; have hn4 : 4 * (p.n / 4) = p.n := by have := hx.n; omega
  have htn := end_off hx hc
  have eA := laneA_eq k'
  rw [eoBody]
  refine digOf_ok hx h hb hc hd hecx fun s₀' u₀ => ?_
  simp only [mulN, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_imul3 fun s₂ u₂ => wp_add fun s₃ u₃ _ => ?_
  have e₃ : s₃.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (c * p.n) := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide), u₀.other _ (by decide), hecx,
      u₀.other _ (by decide), hb.ebx, BitVec.add_comm, BitVec.ofNat_mul_ofNat]
  have b₃ : Body p stk4 s₀ s₃ := hb.regs (by rw [u₃.rd, u₂.rd, u₁.rd, u₀.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr, u₀.wr])
    (by rw [u₃.mem, u₂.mem, u₁.mem, u₀.mem])
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), u₀.other _ (by decide)])
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), u₀.other _ (by decide)])
  have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem, u₀.mem]
  refine WP.mono (copyWords_ok (t := .edx) (src := .ebx) (by decide) (by decide) (s := s₃)
    (D := at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + c * p.n))
    (S := at' (scrA s₀) (Layout.laneA k' + (p.n + 32)))
    (fun j hj => by rw [addr_scr h e₃ (by lo), at', at', ofNat_add']; congr 2; omega)
    (fun j hj => by rw [addr_ebx h b₃ (by lo), at', at', ofNat_add'])
    (by exact inS h b₃ (by lo))
    (by exact inS' h b₃ (by lo))
    (Offset.disjoint _ (by lo) (by lo) (by lo)) (by omega)) fun s' cp => ?_
  rw [hn4] at cp
  refine ⟨b₃.write cp.rd cp.wr (cp.gpr _ (by decide)) (cp.gpr _ (by decide)) cp.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneB _ (k := 0) (by decide) (by lo) (by lo), ?_, ?_⟩
  · rw [cp.bytes, m₃, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega]
  · have := agree_frame1 cp.frame (by lo)
    rw [m₃] at this; exact this

/-- Lane `k'`s with their ends, and the ends of lanes below `q` written. -/
def EOS (p : Params) (s₀ : State) (m : Mem) (g q : Nat) : Prop :=
  GX p s₀ m g ∧ VC p s₀ m g ∧ (∀ k' < 4, LaneM p s₀ m k' (chainEnd p s₀ (grpC p s₀ g k'))) ∧
    ∀ k' < q, EndAt p s₀ m (grpC p s₀ g k')

theorem endOut_piece {p : Params} {stk4 : Nat} (hx : XP p) (g k' : Nat) (hk' : k' < 4) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ EOS p s₀ s.mem g k')
      (fun s₀ s => Body p stk4 s₀ s ∧ EOS p s₀ s.mem g (k' + 1))
      (.block (Impl.SlhDsa.X86.Verify.endOut p k')) := by
  have hn := hx.n32
  have eA := laneA_eq k'
  rw [endOut_eq]
  refine Piece.blockApp (Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ EOS p s₀ s.mem g k' ∧
    s.gpr .ecx = BitVec.ofNat 32 (grpC p s₀ g k')) ?_ ?_)
  · refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, he⟩ => ?_) (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (ldv_taint (4 + k'))
    have h := h₀.base
    refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo)) fun s₁ u₁ => WP.block_nil
      ⟨hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)), by rw [u₁.mem]; exact he, ?_⟩
    rw [u₁.gpr, addr_ebx h hb (by lo)]; exact he.2.1 k' hk'
  refine pieceSse [.ebx, .ecx] (fun s₀ s h₀ ⟨hb, he, hc⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, he⟩ ⟨hb', _, he'⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact xg_ebx hpb hb hb'
      · rw [he, he', grpC_pub hpb]) (eoBody_taint p k')
  have hcl := grpC_lt hx s₀ g k'
  have htn := end_off hx hcl
  obtain ⟨hg, hv, hl, ho⟩ := he
  refine (eoBody_ok hx h₀.base hb hk' hcl hg.1 hc).mono fun s' ⟨hb', hnew, ha⟩ => ⟨hb', ?_⟩
  have hnew' : EndAt p s₀ s'.mem (grpC p s₀ g k') := by rw [EndAt, hnew]; exact hl k' hk'
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, ?_, hg.2.2.2.keep hx hcl ha hnew'⟩,
    hv.agree ha fun j hj i hi => ⟨by lo, by lo⟩, fun j hj => (hl j hj).agree ha fun i hi => ⟨by lo, by lo⟩,
    fun j hj => ?_⟩
  · have := hx.len67; rw [ha _ ⟨by lo, by lo⟩]; exact hg.1 i hi
  · have := hx.len67; rw [permL_length hx] at hi; rw [ha _ ⟨by lx, by lx⟩]
    exact hg.2.1 i (by rw [permL_length hx]; exact hi)
  · rw [V1, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hg.2.2.1
  · by_cases e : j = k'
    · subst e; exact hnew'
    · exact end_keep hx (grpC_lt hx s₀ g j) hcl ha hnew' (ho j (by omega))

/-! ## A group, and the groups -/

theorem groupEnd_eq (p : Params) (C : List Instr) :
    (List.range 4).flatMap (Impl.SlhDsa.X86.Verify.endOut p) ++ C =
      Impl.SlhDsa.X86.Verify.endOut p 0 ++ (Impl.SlhDsa.X86.Verify.endOut p 1 ++
        (Impl.SlhDsa.X86.Verify.endOut p 2 ++ (Impl.SlhDsa.X86.Verify.endOut p 3 ++ C))) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc]

theorem st15_taint :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.imm 15), .store (Impl.SlhDsa.X86.Verify.xv 2) .eax])
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem chainsEnd_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 0)), .alu .add .eax (.imm 4),
      .store (Impl.SlhDsa.X86.Verify.xv 0) .eax, .alu .cmp .eax (.imm (BitVec.ofNat 32 p.len))])
      (.block [] 1)).isSome = true := by
  kernel_rfl

/-- The number of groups. -/
def xGroups (p : Params) : Nat := (p.len + 3) / 4

theorem chainGroup_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (ht4 : T4 p stk4 f.t4) (g : Nat) (hg : 4 * g < p.len) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ GX p s₀ s.mem g)
      (fun s₀ s => (Body p stk4 s₀ s ∧ GX p s₀ s.mem (g + 1)) ∧ isa.eval .b s = some (decide (g + 1 < xGroups p)))
      (Impl.SlhDsa.X86.Verify.chainGroup p f) := by
  have hn := hx.n32; have hl := hx.len67
  refine Piece.seq ((groupChain_piece hx g 0 (by decide) hg).mono (fun _ _ _ ⟨hb, hg'⟩ =>
    ⟨hb, hg', fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun _ _ _ h => h) ?_
  refine Piece.seq (groupChain_piece hx g 1 (by decide) hg) (Piece.seq (groupChain_piece hx g 2 (by decide) hg)
    (Piece.seq (groupChain_piece hx g 3 (by decide) hg) ?_))
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ CB p s₀ s.mem g 0)
    (pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hg', hv⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') st15_taint) ?_
  · have h := h₀.base
    refine wp_movi fun s₁ u₁ => wp_stm rfl (by rw [u₁.wr, u₁.other _ (by decide), addr_ebx h hb (by lo)]; exact inS h hb (by lo))
      fun s₂ u₂ => WP.block_nil ?_
    rw [u₁.other _ (by decide), addr_ebx h hb (by lo), u₁.gpr, u₁.mem] at u₂
    have fr : Frame [⟨at' (scrA s₀) (Layout.oVar 1 2), 4⟩] s.mem s₂.mem := by
      rw [u₂.mem]; exact frame_writeW (w := 32) _ _ _
    have a₂ := agree_frame1 fr (by lo)
    refine ⟨hb.write (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.gpr, u₁.other _ (by decide)])
      (by rw [u₂.gpr, u₁.other _ (by decide)]) fr fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
      ⟨hg'.agree hx a₂ (fun x hx' => ⟨hx'.1, by simp only [GB] at hx'; lo⟩) (fun x h₁ h₂ => ⟨by lo, by lo⟩),
        fun j hj => by rw [V1, a₂.word fun i hi => ⟨by lo, by lo⟩]; exact hv j hj,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩, by rw [V1, u₂.mem, Mem.readW_writeW_self32]; rfl⟩
  refine Piece.seq (chainLane_piece hx g 0 (by decide)) (Piece.seq (chainLane_piece hx g 1 (by decide))
    (Piece.seq (chainLane_piece hx g 2 (by decide)) (Piece.seq (chainLane_piece hx g 3 (by decide)) ?_)))
  refine Piece.seq (stepsHead_piece hx g) (Piece.seq (stepsLoop_piece hx ht4 g) ?_)
  rw [groupEnd_eq]
  refine Piece.blockApp (Piece.seq ((endOut_piece hx g 0 (by decide)).mono ?_ fun _ _ _ h => h) ?_)
  · rintro s₀ s h₀ ⟨hb, hg', hv, h1, hl'⟩
    exact ⟨hb, hg', hv, fun k' hk' => by
      have := (hl' k' hk').2
      rwa [laneV_end p s₀ (tminK_le_dg p s₀ g 4 k' hk') (by have := Dg_lt hx s₀ (grpC p s₀ g k'); omega)] at this,
      fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  refine Piece.blockApp (Piece.seq (endOut_piece hx g 1 (by decide)) (Piece.blockApp (Piece.seq
    (endOut_piece hx g 2 (by decide)) (Piece.blockApp (Piece.seq (endOut_piece hx g 3 (by decide)) ?_)))))
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, ⟨hd, ht, hv0, he⟩, hv, hlm, ho⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (chainsEnd_taint p)
  refine (counter_ok h₀.base hb (o := Layout.oVar 1 0) (c := 4 * g) (d := 4) (N := p.len) (by lo) (by lo) hv0
    (by omega) (by omega)).mono fun s' ⟨hb', hv', ha', _, hcf⟩ => ⟨⟨hb', fun i hi => ?_, fun i hi => ?_, ?_,
      fun c hc hi => ?_⟩, ?_⟩
  · rw [ha' _ ⟨by lo, by lo⟩]; exact hd i hi
  · rw [permL_length hx] at hi; rw [ha' _ ⟨by lx, by lx⟩]; exact ht i (by rw [permL_length hx]; exact hi)
  · rw [V1, hv']; congr 1
  · have := end_off hx hc
    show bytesAt _ _ _ = _
    rw [ha'.bytes fun i hi => ⟨by lo, by lo⟩]
    obtain ⟨i, hi, rfl⟩ := hi
    by_cases hi' : i < min (4 * g) p.len
    · exact he _ hc ⟨i, hi', rfl⟩
    · have e : grpC p s₀ g (i - 4 * g) = permAt p s₀ i := by simp only [grpC]; congr 1; omega
      have := ho (i - 4 * g) (by omega)
      rwa [e] at this
  · show s'.cf = _
    rw [hcf, xGroups]
    congr 1
    exact decide_eq_decide.mpr (by omega)

/-- The groups: the ends of all the chains. -/
theorem chains_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns} (ht4 : T4 p stk4 f.t4) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ GX p s₀ s.mem 0)
      (fun s₀ s => Body p stk4 s₀ s ∧ DigOk p s₀ s.mem ∧ ∀ c < p.len, EndAt p s₀ s.mem c)
      (.loop (Impl.SlhDsa.X86.Verify.chainGroup p f) .b) := by
  have hl := hx.len
  refine (Piece.loop (fun g s₀ s => Body p stk4 s₀ s ∧ GX p s₀ s.mem g) (N := xGroups p) (by simp only [xGroups]; omega)
    fun g hg => chainGroup_piece hx ht4 g (by simp only [xGroups] at hg; omega)).mono (fun _ _ _ h => h)
    fun s₀ s _ ⟨hb, hd, _, _, he⟩ => ⟨hb, hd, fun c hc => ?_⟩
  obtain ⟨i, hi, e⟩ := permAt_surj hx s₀ hc
  exact he c hc ⟨i, by simp only [xGroups]; omega, e⟩

end VG.Proof.SlhDsa.X86.VerifyPk
