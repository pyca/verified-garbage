module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLeafA
public import VerifiedGarbage.Proof.SlhDsa.X86.ThashCall
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Fld

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, its calls of `thash4`

A call of `thash4` from a state of the body (`RB`): what it needs (`TC_of`),
what it changes as parts (`thP`, `thP_frame`), and its outputs; the values
of the leaves' lanes (`skv_eq`, `nd0_eq`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa (fld)

variable (p : Params) (stack : Nat) (s₀ : State)

/-- The parts a call of `thash4` on the lanes at `o`, `stride` bytes apart,
changes: the outputs, `thash4`'s work, and the stack below `esp`. -/
def thP (stk4 o stride : Nat) : List Pt :=
  (List.range 4).map (fun k => .s (o + k * stride + p.n + 32) p.n) ++
    [.s 0 1600, .s 2368 32, .s Layout.oKeccak 512, .k (below (Eb s₀) (20 + stk4))]

section
variable {p stack s₀} {stk4 : Nat} (hp : PF p) (hst : 36 + stk4 ≤ stack) (h₀ : FP p stack s₀)

include hp hst h₀ in
/-- What a call needs of a state of the body. -/
theorem TC_of {s : State} (h : RB s₀ s) (hG : GF p stack s₀ s.mem) : TC (famOf p) stk4 s := by
  have hE := h₀.E16 (by omega_using [hst])
  have hsp := h₀.R.sp
  have eE : (Eb s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hE
  refine ⟨by rw [h.ebx]; exact h.scr h₀, by rw [h.ebx]; exact h₀.R.scr_fit, ?_, ?_, ?_⟩
  · rw [h.esp, eE]; show 20 + stk4 ≤ (s₀.gpr .esp).toNat - 16; omega_using [hst, hsp]
  · rw [h.esp, h.ebx]
    exact h₀.R.stk_scr.sub_left (below_inner (by omega_using [hst]) hsp)
  · rw [h.ebx]; exact ⟨pkS p s₀, (hG.env hp (by omega_using [hst]) h₀).rc⟩

/-- What a call changes, as parts. -/
theorem thP_frame {s s' : State} (h : RB s₀ s) {o stride : Nat}
    (hf : Frame (thashChanges (s.gpr .ebx) p.n o stride stk4 (s.gpr .esp)) s.mem s'.mem) :
    Frame ((thP p s₀ stk4 o stride).map (Pt.reg (lay p stack s₀))) s.mem s'.mem := by
  rw [h.ebx, h.esp] at hf
  exact hf

include hst h₀ in
theorem thP_ok {o stride : Nat} (ho : o + 3 * stride + 2 * p.n + 32 ≤ Layout.oSigTmp) :
    ∀ x ∈ thP p s₀ stk4 o stride, x.Ok (lay p stack s₀) := by
  intro x hx
  simp only [thP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · simp only [Pt.Ok]
    have : k * stride ≤ 3 * stride := Nat.mul_le_mul_right _ (by omega_using [hk])
    omega_using [ho, this]
  · simp only [Pt.Ok, oSigTmp_eq]; omega_using []
  · simp only [Pt.Ok, oSigTmp_eq]; omega_using []
  · simp only [Pt.Ok, oSigTmp_eq, oKeccak_eq]; omega_using []
  · exact below_inner (by omega_using [hst]) h₀.R.sp

include hst h₀ in
/-- The parts of a call on the lanes `A`, among the leaves'. -/
theorem thP_leafL {tt : Nat} :
    ∀ x ∈ thP p s₀ stk4 Layout.oA Layout.strideA, ∃ y ∈ leafL p stack s₀ tt,
      Region.Sub (x.reg (lay p stack s₀)) (y.reg (lay p stack s₀)) := by
  have hE := h₀.E16 (by omega_using [hst])
  have eE : (Eb s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hE
  have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
  intro x hx
  simp only [thP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · refine ⟨.s (Layout.laneA k + p.n + 16) (16 + 2 * p.n), lanesA_leafL (List.mem_map_of_mem
      (f := fun k => Pt.s (Layout.laneA k + p.n + 16) (16 + 2 * p.n)) (List.mem_range.mpr hk)),
      Pt.sub_s _ (by rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using [])
        (by rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using [])⟩
  · exact ⟨_, by simp [leafL, workL], fun _ h => h⟩
  · exact ⟨_, by simp [leafL, workL], fun _ h => h⟩
  · exact ⟨_, by simp [leafL, workL], fun _ h => h⟩
  · exact ⟨stkP stack s₀, by simp [leafL], below_sub (by omega_using [hst]) (by rw [eE]; omega_using [hsp, hst])⟩

end

/-! ## The lanes' values -/

section
variable {p stack s₀} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)

omit hp hst h₀ in
/-- A lane: `PK.seed ‖ a16 ‖` its fields `‖` its message. -/
theorem lane_bytes {m : Mem} {S : Addr} {b n L : Nat} {pk a16 F M : List Byte}
    (h₁ : bytesAt m (at' S b) n = pk) (h₂ : bytesAt m (at' S (b + n)) 16 = a16)
    (h₃ : bytesAt m (at' S (b + n + 16)) 16 = F) (h₄ : bytesAt m (at' S (b + n + 32)) L = M) :
    bytesAt m (at' S b) (n + 32 + L) = pk ++ (a16 ++ F) ++ M := by
  rw [show n + 32 + L = n + (16 + (16 + L)) by omega_using [], Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add, Offset.add_add, Offset.add_add, Offset.add_add,
    show b + n + 16 + 16 = b + n + 32 by omega_using [], h₁, h₂, h₃, h₄, List.append_assoc, List.append_assoc]

omit h₀ in
theorem a16_length : (a16S p s₀).length = 16 := by
  rw [a16S]; exact Proof.MlKem.bytesAt_length _ _ _

omit h₀ in
theorem pk_length : (pkS p s₀).length = p.n := by
  rw [pkS]; exact Proof.MlKem.bytesAt_length _ _ _

omit h₀ in
/-- The private key value of leaf `x`. -/
theorem skv_eq (x : Nat) : skv p s₀ x = prf p (pkS p s₀) (skS p s₀) (fld (a16S p s₀) 6 (KP s₀) 0 x) := by
  rw [skv, forsSkGen, adS, X86_64.Fors.sk_adrs a16_length _ (arg s₀ 1).isLt]
  rfl

omit h₀ in
/-- Leaf `x`. -/
theorem nd0_eq (x : Nat) : nd p s₀ x 0 = F p (pkS p s₀) (fld (a16S p s₀) 3 (KP s₀) 0 x) (skv p s₀ x) := by
  rw [nd, forsNode_zero, adS, X86_64.Fors.node_adrs a16_length]
  rfl

end

end VG.Proof.SlhDsa.X86.ForsS
