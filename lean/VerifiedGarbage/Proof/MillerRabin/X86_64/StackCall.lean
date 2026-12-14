module

public import VerifiedGarbage.Proof.MillerRabin.X86_64.Stack
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.Offset

/-! # The Montgomery calls' return-address slot is outside the saved frame -/

@[expose] public section

namespace VG.Proof.MillerRabin.X86_64

open VG VG.X86_64

theorem entered_clear {s : State} {B : Addr} {Z : Nat} (hrd : s.rd = []) (hwr : s.wr = [⟨B, Z⟩])
    (hd : Region.Disjoint ⟨s.gpr .rsp - 128#64, 128⟩ ⟨B, Z⟩) :
    Clear (holeN ((entered s).gpr .rsp) 2) (entered s) := by
  intro r hr
  rw [entered_rsp]
  change r.Disjoint ⟨s.gpr .rsp - 112#64 - BitVec.ofNat 64 (8 * 2), 8 * 2⟩
  rw [show s.gpr .rsp - 112#64 - BitVec.ofNat 64 (8 * 2) = s.gpr .rsp - 128#64 by bv_omega]
  simp only [entered, pushed_rd, hrd, List.nil_append] at hr
  rw [← entered, entered_wr, hwr] at hr
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  have h112 : s.gpr .rsp - 112#64 = s.gpr .rsp - 128#64 + BitVec.ofNat 64 16 :=
    Offset.sub_ofNat_eq (s.gpr .rsp) (by decide : 112 ≤ 128)
  have h104 : s.gpr .rsp - 104#64 = s.gpr .rsp - 128#64 + BitVec.ofNat 64 24 :=
    Offset.sub_ofNat_eq (s.gpr .rsp) (by decide : 104 ≤ 128)
  rcases hr with rfl | rfl | rfl
  · rw [h112]
    exact Offset.disjoint_base _ (by decide) (by decide)
  · rw [h104]
    exact Offset.disjoint_base _ (by decide) (by decide)
  · exact (hd.sub_left (Offset.sub_below _ (by decide : 128 ≤ 128) (by decide : 128 - 128 + 16 ≤ 128))).symm

end VG.Proof.MillerRabin.X86_64
