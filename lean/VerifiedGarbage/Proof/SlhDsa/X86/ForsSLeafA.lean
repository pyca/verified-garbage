module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSInv
public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSCode
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the blocks of the leaves

The states of an iteration of the leaves' loop (`LI` before it, `P1` after
its first block, …), and the first block (`bL1_wp`): the four lanes' addresses
of the leaves' private key values and `SK.seed`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords)
open VG.Impl.SlhDsa.X86.Fors
open VG.Proof.MlKem.X86 (E0 P0 frameR)

local macro "ap_simp" : tactic => `(tactic| simp only [leafL, subL, treeL, lanesA, workL, stkP, List.forall_mem_append,
  List.forall_mem_cons, List.forall_mem_map, List.mem_range, Pt.apS, Pt.apG, Pt.Ok, List.not_mem_nil,
  false_implies, implies_true, and_true, true_and, laneA_eq, laneB_eq, oVar_eq, oFrame_eq, oN_eq, oRoots_eq, oFidx_eq,
  oKeccak_eq, nodeSlots_eq, oSigTmp_eq])

/-- Apartness from the parts of a level, closed by `omega` on each part. -/
local macro "ap_tac" : tactic => `(tactic| (ap_simp <;> and_intros <;> (try intro j hj) <;> omega_arith))

variable (p : Params) (stack : Nat) (s₀ : State)

/-- The registers every state of the body keeps. -/
structure RB (s : State) : Prop where
  esp : s.gpr .esp = Eb s₀
  ebx : s.gpr .ebx = Sb s₀
  rd : s.rd = s₀.rd
  wr : s.wr = (P0 s₀).wr

/-- The registers of the leaves' loop: the tree, the subtree's first leaf,
the group's first leaf. -/
structure LC (tt u j : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  edi : s.gpr .edi = BitVec.ofNat 32 (u * 2 ^ sA p)
  ebp : s.gpr .ebp = BitVec.ofNat 32 (4 * j)

/-- Lane `k'`'s address fields: the type `ty`, the key pair, the height 0,
the index `X + k'`. -/
def Lfield (ty X k' : Nat) (m : Mem) : Prop :=
  bytesAt m (at' (Sa s₀) (Layout.laneA k' + p.n + 16)) 16 =
    toByte ty 4 ++ (toByte (KP s₀) 4 ++ (toByte 0 4 ++ toByte (X + k') 4))

/-- Lane `k'`'s message. -/
def Lmsg (k' : Nat) (M : List Byte) (m : Mem) : Prop :=
  bytesAt m (at' (Sa s₀) (Layout.laneA k' + p.n + 32)) p.n = M

/-- The first leaf of group `j` of subtree `u` of tree `tt`, in the
sequence of all trees' leaves. -/
abbrev lx (tt u j : Nat) : Nat := tt * 2 ^ p.a + u * 2 ^ sA p + 4 * j

/-- Before group `j` of the leaves of subtree `u` of tree `tt`. -/
structure LI (tt u j : Nat) (s : State) : Prop extends LC p s₀ tt u j s where
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt (u * 2 ^ sA p + 4 * j) s.mem
  nodes : NodesF p s₀ tt (u * 2 ^ sA p) (4 * j) s.mem

/-- After the first block. -/
structure P1 (tt u j : Nat) (s : State) : Prop extends LC p s₀ tt u j s where
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt (u * 2 ^ sA p + 4 * j) s.mem
  nodes : NodesF p s₀ tt (u * 2 ^ sA p) (4 * j) s.mem
  ecx : s.gpr .ecx = BitVec.ofNat 32 (lx p tt u j)
  field : ∀ k' < 4, Lfield p s₀ 6 (lx p tt u j) k' s.mem
  msg : ∀ k' < 4, Lmsg p s₀ k' (skS p s₀) s.mem

section
variable {p stack s₀}

/-- `[esp + 20 + 4i]` in the body: argument `i`. -/
theorem addr_arg (i : Nat) : addr (Eb s₀) (20 + 4 * i) = argAddr s₀ i := by
  simp only [addr, argAddr, Eb, E0]
  congr 1
  rw [BitVec.ofNat_add, BitVec.ofNat_add, show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl]
  bv_omega

variable (h₀ : FP p stack s₀)
include h₀

theorem RB.scr {s : State} (h : RB s₀ s) : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := by
  rw [h.wr, Proof.MlKem.X86.P0_wr, h₀.R.wr_eq]; simp

theorem RB.sig {s : State} (h : RB s₀ s) : (⟨Ga s₀, p.forsSigLen⟩ : Region) ∈ s.wr := by
  rw [h.wr, Proof.MlKem.X86.P0_wr, h₀.R.wr_eq]; simp

theorem RB.argIn {s : State} (h : RB s₀ s) {i : Nat} (hi : i < 2) :
    InRegions (s.rd ++ s.wr) (addr (Eb s₀) (20 + 4 * i)) 4 := by
  rw [addr_arg, h.rd, h₀.R.rd_eq]
  exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), Proof.MlKem.X86.arg_contains hi h₀.R.sp'⟩

omit h₀ in
theorem lanesA_leafL {tt : Nat} {x : Pt} (hx : x ∈ lanesA p) : x ∈ leafL p stack s₀ tt :=
  List.mem_append_left _ (List.mem_append_left _ hx)

end

/-! ## The first block -/

section
variable {p stack s₀} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

omit hp hst h₀ in
theorem lx_lt {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p) :
    lx p tt u j + 4 ≤ p.k * 2 ^ p.a := by
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have h1 : u * 2 ^ sA p + 2 ^ sA p ≤ 2 ^ p.a := by
    rw [← Nat.succ_mul, ← e]; exact Nat.mul_le_mul_right _ hu
  have h2 : tt * 2 ^ p.a + 2 ^ p.a ≤ p.k * 2 ^ p.a := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  simp only [lx]; omega_using [h1, h2, hj]

theorem bL1_wp {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p) {s : State}
    (h : LI p stack s₀ tt u j s) : WP isa (.block (bL1 p)) s (P1 p stack s₀ tt u j) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hX := lx_lt htt hu hj
  have hk2 : p.k * 2 ^ p.a ≤ 2 ^ 19 := hp.k2a
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hokL := leafL_ok hp hst h₀ htt
  have hokA : ∀ x ∈ lanesA p, x.Ok (lay p stack s₀) := fun x hx => hokL x (lanesA_leafL hx)
  simp only [bL1, leafIdx, LL, Impl.SlhDsa.X86.Shake.layout, List.cons_append, List.nil_append]
  refine wp_mov fun u₁ e₁ => wp_imul3 fun u₂ e₂ => wp_add fun u₃ e₃ _ => wp_add fun u₄ e₄ _ => ?_
  have g₄ : ∀ r, r ≠ .ecx → u₄.gpr r = s.gpr r := fun r hr => by
    rw [e₄.other _ hr, e₃.other _ hr, e₂.other _ hr, e₁.other _ hr]
  have c₄ : u₄.gpr .ecx = BitVec.ofNat 32 (lx p tt u j) := by
    rw [e₄.gpr, e₃.gpr, e₂.gpr, e₁.gpr, e₃.other _ (by decide), e₂.other _ (by decide), e₁.other _ (by decide),
      e₂.other _ (by decide), e₁.other _ (by decide), h.esi, h.edi, h.ebp, BitVec.ofNat_mul_ofNat,
      BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  have m₄ : u₄.mem = s.mem := by rw [e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have r₄ : u₄.rd = s.rd := by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd]
  have w₄ : u₄.wr = s.wr := by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr]
  let P : Nat → State → Prop := fun k' v => (∀ r, r ≠ .eax → r ≠ .edx → v.gpr r = u₄.gpr r) ∧ v.rd = u₄.rd ∧
    v.wr = u₄.wr ∧ Frame ((lanesA p).map (Pt.reg (lay p stack s₀))) u₄.mem v.mem ∧
    ∀ k'' < k', Lfield p s₀ 6 (lx p tt u j) k'' v.mem ∧ Lmsg p s₀ k'' (skS p s₀) v.mem
  rw [← List.append_nil ((List.range 4).flatMap _)]
  refine flatMap_wp P 4 (fun k' hk' v is Q ⟨gv, rv, wv, fv, lv⟩ kv => ?_) u₄ [] _
    ⟨fun _ _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun v ⟨gv, rv, wv, fv, lv⟩ => WP.block_nil ?_
  · -- one lane
    rw [List.append_assoc]
    have hfv : Frame ((lanesA p).map (Pt.reg (lay p stack s₀))) s.mem v.mem := by rw [← m₄]; exact fv
    have hK : v.mem.readW (addr (Eb s₀) 24) 32 = arg s₀ 1 := by
      rw [show (24 : Nat) = 20 + 4 * 1 from rfl, addr_arg, ← h.kl.gf.arg hp hst h₀ (by decide : 1 < 2)]
      exact readW_of_bytes (keepA h₀.wf hfv hokA (Proof.MlKem.X86.arg_contains (by decide : 1 < 2) h₀.R.sp')
        (by decide))
    refine lane1_wp (n := p.n) (len := p.len) (X := lx p tt u j) hp.n hk' (by omega_using [hX, hk2, hk']) fit
      (by rw [gv _ (by decide) (by decide), g₄ _ (by decide), h.ebx])
      (by rw [gv _ (by decide) (by decide), g₄ _ (by decide), h.esp])
      (by rw [gv _ (by decide) (by decide), c₄])
      (by rw [wv, w₄]; exact h.scr h₀)
      (by rw [rv, wv, r₄, w₄, show (24 : Nat) = 20 + 4 * 1 from rfl]; exact h.argIn h₀ (by decide)) hK
      (by rw [show (24 : Nat) = 20 + 4 * 1 from rfl, addr_arg]
          exact h₀.R.args_scr.sub_left (Proof.MlKem.X86.sub_of_contains
            (Proof.MlKem.X86.arg_contains (by decide : 1 < 2) h₀.R.sp')))
      fun u' g' r' w' f' fl' ms' => kv u' ⟨fun r h₁ h₂ => by rw [g' r h₁ h₂, gv r h₁ h₂], by rw [r', rv],
        by rw [w', wv], ?_, fun k'' hk'' => ?_⟩
    · refine fv.trans (f'.sub fun r hr => ?_)
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨Pt.reg (lay p stack s₀) (.s (Layout.laneA k' + p.n + 16) (16 + 2 * p.n)),
        List.mem_map_of_mem (List.mem_map_of_mem (f := fun k => Pt.s (Layout.laneA k + p.n + 16) (16 + 2 * p.n))
          (List.mem_range.mpr hk')), Offset.sub _ (Nat.le_refl _) (by omega_using [])⟩
    · have hA : Layout.laneA k' = 3296 + 128 * k' := laneA_eq k'
      have hA' : Layout.laneA k'' = 3296 + 128 * k'' := laneA_eq k''
      by_cases e : k'' = k'
      · subst e
        refine ⟨fl', ?_⟩
        rw [Lmsg, ms']
        have := keepR h₀ hfv hokA (o := Layout.oSkSeed) (l := p.n) (by rw [oSkSeed_eq, oSigTmp_eq]; omega_using [hn32])
          (by rw [oSkSeed_eq]; ap_tac)
        rw [this]; exact h.kl.gf.sk hp hst h₀
      · have hlt : k'' < k' := by omega_using [hk'', e]
        obtain ⟨l₁, l₂⟩ := lv k'' hlt
        refine ⟨?_, ?_⟩
        · rw [Lfield, keep1 f' (.inl (by omega_using [hA, hA', hlt])) (by omega_using [hA, hk', hn32])
            (by omega_using [hA', hk'', hk', hn32])]
          exact l₁
        · rw [Lmsg, keep1 f' (.inl (by omega_using [hA, hA', hlt, hn32])) (by omega_using [hA, hk', hn32])
            (by omega_using [hA', hk'', hk', hn32])]
          exact l₂
  · -- after the four lanes
    have hfv : Frame ((lanesA p).map (Pt.reg (lay p stack s₀))) s.mem v.mem := by rw [← m₄]; exact fv
    have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
    have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
    have gs : ∀ r, r ≠ .eax → r ≠ .edx → r ≠ .ecx → v.gpr r = s.gpr r := fun r h₁ h₂ h₃ => by
      rw [gv r h₁ h₂, g₄ r h₃]
    refine ⟨⟨⟨by rw [gs _ (by decide) (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide) (by decide), h.ebx],
      by rw [rv, r₄, h.rd], by rw [wv, w₄, h.wr]⟩, by rw [gs _ (by decide) (by decide) (by decide), h.esi],
      by rw [gs _ (by decide) (by decide) (by decide), h.edi], by rw [gs _ (by decide) (by decide) (by decide), h.ebp]⟩,
      KL.frame h₀ hp hst htt (Nat.le_of_lt hu) h.kl (Frame.pts hfv fun x hx => ⟨x, lanesA_leafL hx, fun _ h => h⟩),
      ?_, ?_, by rw [gv _ (by decide) (by decide), c₄], fun k' hk' => (lv k' hk').1, fun k' hk' => (lv k' hk').2⟩
    · exact (keepRG h₀ hfv hokA (o := tt * D p + 0) (by omega_using [hD, hnD]) (by ap_tac)).trans h.sk
    · intro i hi
      have hi' : i * p.n + p.n ≤ 2 ^ sA p * p.n := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [hi, hj])
      have hs9 : 2 ^ sA p ≤ 512 := by
        have : sA p ≤ 9 := Nat.min_le_right _ _
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega_using [this]
      have h512 : 2 ^ sA p * p.n ≤ 512 * 32 := Nat.mul_le_mul hs9 hn32
      rw [keepR h₀ hfv hokA (by rw [oN_eq, oSigTmp_eq]; omega_using [hi', h512]) (by rw [oN_eq]; ap_tac)]
      exact h.nodes i hi

end

end VG.Proof.SlhDsa.X86.ForsS
