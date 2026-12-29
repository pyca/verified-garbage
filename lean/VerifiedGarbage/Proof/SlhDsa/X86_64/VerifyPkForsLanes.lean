module

-- separate module: the loop over the lanes, apart from the proofs of what it runs for each

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChain
public import VerifiedGarbage.Proof.SlhDsa.X86_64.CountLoop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on x86-64, `forsPk`: the loop over the lanes

`Verify.overLanes` runs its code for each of the four lanes of a group, with
the lane's tree and address in registers (`LaneRegs`): from an invariant at
lane 0 to the same after lane 3 (`overLanes_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Spec.SlhDsa
open VG.Proof.Sha3.X86_64 (Upd wp_mov wp_movm wp_addi ea_at)
open VG.Proof.SlhDsa.X86_64.Levels (sx_ofNat add_add wp_sub in_scr')

/-- Lane `k`'s tree in the group from `t₀`. -/
abbrev tOf (p : Params) (t₀ k' : Nat) : Nat := min (t₀ + k') (p.k - 1)

/-- The registers of lane `K`. -/
structure LaneRegs (p : Params) (S : Addr) (t₀ K : Nat) (u : State) : Prop where
  bx : u.gpr .rbx = S
  r8 : u.gpr .r8 = BitVec.ofNat 64 (tOf p t₀ K)
  di : u.gpr .rdi = S + BitVec.ofNat 64 (128 * K)

theorem LaneRegs.keep {p : Params} {S : Addr} {t₀ K : Nat} {u u' : State} (h : LaneRegs p S t₀ K u)
    (h₁ : u'.gpr .rbx = u.gpr .rbx) (h₂ : u'.gpr .r8 = u.gpr .r8) (h₃ : u'.gpr .rdi = u.gpr .rdi) :
    LaneRegs p S t₀ K u' := ⟨h₁.trans h.bx, h₂.trans h.r8, h₃.trans h.di⟩

/-- A place in lane `K`, from the lane's register. -/
theorem lane_at1 (S : Addr) (K a : Nat) :
    S + BitVec.ofNat 64 (128 * K) + BitVec.ofNat 64 (Layout.laneA 0 + a) = S + BitVec.ofNat 64 (Layout.laneA K + a) := by
  rw [add_add]; congr 2; simp only [Layout.laneA, Layout.strideA]; omega

theorem lane_at2 (S : Addr) (K a b : Nat) :
    S + BitVec.ofNat 64 (128 * K) + BitVec.ofNat 64 (Layout.laneA 0 + a + b) =
      S + BitVec.ofNat 64 (Layout.laneA K + a + b) := by
  rw [Nat.add_assoc, lane_at1, Nat.add_assoc]

theorem lane_at3 (S : Addr) (K a b c : Nat) :
    S + BitVec.ofNat 64 (128 * K) + BitVec.ofNat 64 (Layout.laneA 0 + a + b + c) =
      S + BitVec.ofNat 64 (Layout.laneA K + a + b + c) := by
  rw [Nat.add_assoc _ b c, lane_at2, ← Nat.add_assoc]

/-- `adc r64, 0`. -/
theorem wp_adc0 {d : Reg} {c : Bool} {s : State} {is : List Instr} {Q : State → Prop} (hc : s.cf = some c)
    (k : ∀ s', Upd s s' d (s.gpr d + BitVec.ofNat 64 c.toNat) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .adc d (.imm 0) :: is)) s Q := by
  have e : s.gpr d + BitVec.signExtend 64 (0 : BitVec 32) + (BitVec.ofBool c).setWidth 64 =
      s.gpr d + BitVec.ofNat 64 c.toNat := by
    cases c <;> simp
  refine Proof.Sha3.X86_64.WP.cons (s' := _) (show execAlu .adc d (.imm 0) s = _ by
    simp only [execAlu, readSrc, Option.bind_some, hc, Option.map_some]; rfl) (k _ ?_)
  rw [← e]
  exact Proof.Sha3.X86_64.Upd.flags _ _ _ _ _ _

variable {p : Params} {S : Addr} {t₀ : Nat}

/-- From lane `K` to the next. -/
theorem laneNext_ok (hk1 : 1 ≤ p.k) (hk : p.k ≤ 35) (ht₀ : t₀ < p.k) {K : Nat} (hK : K < 4) {s : State}
    (h : LaneRegs p S t₀ K s) :
    WP isa (.block [.alu .cmp .r8 (.imm (BitVec.ofNat 32 (p.k - 1))), .alu .adc .r8 (.imm 0),
        .alu .add .rdi (.imm (BitVec.ofNat 32 Layout.strideA)), .mov .rax (.reg .rdi), .alu .sub .rax (.reg .rbx),
        .alu .cmp .rax (.imm (BitVec.ofNat 32 (4 * Layout.strideA)))]) s fun s' =>
      (LaneRegs p S t₀ (K + 1) s' ∧ s'.zf = some (decide (K + 1 = 4))) ∧
        (∀ g ∈ calleeSaved, s'.gpr g = s.gpr g) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine wp_cmpi_cf fun s₁ g₁ m₁ r₁ w₁ _ c₁ => wp_adc0 c₁ fun s₂ u₂ => wp_addi fun s₃ u₃ => wp_mov fun s₄ u₄ =>
    wp_sub fun s₅ u₅ => Levels.wp_cmpi fun s₆ g₆ m₆ r₆ w₆ z₆ => WP.block_nil ?_
  have hdi : s₃.gpr .rdi = S + BitVec.ofNat 64 (128 * (K + 1)) := by
    rw [u₃.gpr, u₂.other _ (by decide), g₁, h.di, sx_ofNat (by decide), add_add]; rfl
  have hbx : s₄.gpr .rbx = S := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), g₁, h.bx]
  have hax : s₅.gpr .rax = BitVec.ofNat 64 (128 * (K + 1)) := by
    rw [u₅.gpr, u₄.gpr, hdi, hbx, BitVec.add_comm, BitVec.add_sub_cancel]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, fun g hg => ?_, by rw [m₆, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁],
    by rw [r₆, u₅.rd, u₄.rd, u₃.rd, u₂.rd, r₁], by rw [w₆, u₅.wr, u₄.wr, u₃.wr, u₂.wr, w₁]⟩
  · rw [g₆, u₅.other _ (by decide), hbx]
  · rw [g₆, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, g₁, h.r8,
      sx_ofNat (by omega), ← BitVec.ofNat_add]
    simp only [BitVec.toNat_ofNat, tOf]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    congr 1
    by_cases hc : min (t₀ + K) (p.k - 1) < p.k - 1
    · rw [decide_eq_true hc]; simp only [Bool.toNat_true]; omega
    · rw [decide_eq_false hc]; simp only [Bool.toNat_false]; omega
  · rw [g₆, u₅.other _ (by decide), u₄.other _ (by decide), hdi]
  · rw [z₆, hax, sx_ofNat (by decide), cmp_eq (by omega) (by decide)]
    simp only [Layout.strideA]
    exact congrArg some (decide_eq_decide.mpr (by omega))
  · have hne : g ≠ .rax ∧ g ≠ .r8 ∧ g ≠ .rdi := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [g₆, u₅.other _ hne.1, u₄.other _ hne.1, u₃.other _ hne.2.2, u₂.other _ hne.2.1, g₁]

/-- The registers of lane 0. -/
theorem laneStart_ok (ht₀ : t₀ < p.k) {s : State} (hbx : s.gpr .rbx = S)
    (hv0 : s.mem.readW (at' S (Layout.oVar 2 0)) 64 = BitVec.ofNat 64 t₀) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr) :
    WP isa (.block [.mov .r8 (.mem (Impl.SlhDsa.X86_64.Fors.var 0)), .mov .rdi (.reg .rbx)]) s fun s' =>
      LaneRegs p S t₀ 0 s' ∧
        (∀ g ∈ calleeSaved, s'.gpr g = s.gpr g) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine wp_movm (a := at' S (Layout.oVar 2 0)) (by rw [Impl.SlhDsa.X86_64.Fors.var, ea_at, hbx])
    (in_scr' hw (by decide)) fun s₁ u₁ => wp_mov fun s₂ u₂ => WP.block_nil ?_
  refine ⟨⟨by rw [u₂.other _ (by decide), u₁.other _ (by decide), hbx], ?_, ?_⟩, fun g hg => ?_,
    by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr]⟩
  · rw [u₂.other _ (by decide), u₁.gpr, hv0, tOf, Nat.min_eq_left (by omega), Nat.add_zero]
  · rw [u₂.gpr, u₁.other _ (by decide), hbx]; simp
  · have hne : g ≠ .r8 ∧ g ≠ .rdi := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [u₂.other _ hne.2, u₁.other _ hne.1]

/-- What keeps an invariant of the lanes: the callee-saved registers, the
memory and the regions. -/
abbrev Stable (P : Nat → State → Prop) : Prop :=
  ∀ K u u', (∀ g ∈ calleeSaved, u'.gpr g = u.gpr g) → u'.mem = u.mem → u'.rd = u.rd → u'.wr = u.wr → P K u → P K u'

/-- One pass of the loop. -/
theorem lanePass_ok (hk1 : 1 ≤ p.k) (hk : p.k ≤ 35) (ht₀ : t₀ < p.k) {c : Prog isa} {P : Nat → State → Prop}
    (hP : Stable P)
    (hc : ∀ K < 4, ∀ u, P K u → LaneRegs p S t₀ K u → WP isa c u fun u' => P (K + 1) u' ∧ LaneRegs p S t₀ K u') :
    ∀ K < 4, ∀ u, P K u ∧ LaneRegs p S t₀ K u →
      WP isa (.seq c (.block [.alu .cmp .r8 (.imm (BitVec.ofNat 32 (p.k - 1))), .alu .adc .r8 (.imm 0),
        .alu .add .rdi (.imm (BitVec.ofNat 32 Layout.strideA)), .mov .rax (.reg .rdi), .alu .sub .rax (.reg .rbx),
        .alu .cmp .rax (.imm (BitVec.ofNat 32 (4 * Layout.strideA)))])) u fun u' =>
        (P (K + 1) u' ∧ LaneRegs p S t₀ (K + 1) u') ∧ u'.zf = some (decide (K + 1 = 4)) := fun K hK u ⟨hu, hr⟩ =>
  WP.seq (WP.mono (hc K hK u hu hr) fun _ ⟨hv, hl⟩ => WP.mono (laneNext_ok hk1 hk ht₀ hK hl)
    fun _ ⟨⟨hw, hz⟩, g, m, r, e⟩ => ⟨⟨hP _ _ _ g m r e hv, hw⟩, hz⟩)

/-- Code run for each of the four lanes. -/
theorem overLanes_ok (hk1 : 1 ≤ p.k) (hk : p.k ≤ 35) (ht₀ : t₀ < p.k) {c : Prog isa} {P : Nat → State → Prop}
    (hP : Stable P)
    (hc : ∀ K < 4, ∀ u, P K u → LaneRegs p S t₀ K u → WP isa c u fun u' => P (K + 1) u' ∧ LaneRegs p S t₀ K u')
    {s : State} (hbx : s.gpr .rbx = S)
    (hv0 : s.mem.readW (at' S (Layout.oVar 2 0)) 64 = BitVec.ofNat 64 t₀) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr)
    (h : P 0 s) : WP isa (Impl.SlhDsa.X86_64.Verify.overLanes p c) s (P 4) :=
  WP.seq (WP.mono (laneStart_ok ht₀ hbx hv0 hw) fun _ ⟨hr, g, m, r, e⟩ =>
    WP.mono (count_wp (lanePass_ok hk1 hk ht₀ hP hc) (by decide) ⟨hP _ _ _ g m r e h, hr⟩) fun _ h => h.1)

end VG.Proof.SlhDsa.X86_64
