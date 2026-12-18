module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Correct
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint

/-!
# SLH-DSA on RISC-V: SHA2's `thash` meets its contract

`Thash4Sha2.thash L` of one or four lanes, for outputs of 16 bytes: correct
(`Thash4Sha2.correct`), constant time (`Thash4Sha2.ct`), and with a state
satisfying its precondition (`thashSha2Sat`): `Verified` against
`thash4Contract sha2Fam L 16`. Neither it nor the compression function it
calls takes stack (`thashSha2_sdepth`).

`Thash4Sha2.prep_ct`: `prep .t3 .t4` takes a time that depends only on the
pointers in `t3` and `t4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64

open VG VG.RISCV64

namespace Thash4Sha2

theorem taint (L : Nat) (hL : L = 1 ∨ L = 4) :
    ∃ h, (VG.RISCV64.taint.check (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
      (Impl.SlhDsa.RISCV64.Thash4Sha2.thash L) h).isSome = true := by
  rcases hL with rfl | rfl
  · exact by taint_decide_sum [VG.Proof.Sha256.RISCV64.compressSum]
  · exact by taint_decide_sum [VG.Proof.Sha256.RISCV64.compressSum]

theorem ct (L : Nat) (hL : L = 1 ∨ L = 4) :
    ConstantTime isa (thash4Contract sha2Fam L 16).pre (thash4Contract sha2Fam L 16).pub
      (Impl.SlhDsa.RISCV64.Thash4Sha2.thash L) := by
  refine VG.Taint.constantTime_of_exists (A := VG.RISCV64.taint) (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
    (fun s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4, hsp⟩ => ⟨hsp, fun r hr => ?_⟩) (taint L hL)
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3, h4]

/-- `prep .t3 .t4` is constant time when the two pointers are public. -/
theorem prep_ct {P : State → State → Prop}
    (hp : ∀ s₁ s₂, P s₁ s₂ → s₁.sp = s₂.sp ∧ s₁.gpr .t3 = s₂.gpr .t3 ∧ s₁.gpr .t4 = s₂.gpr .t4) :
    RelCT isa P (Impl.SlhDsa.RISCV64.Thash4Sha2.prep .t3 .t4) fun _ _ => True := by
  obtain ⟨h, hc⟩ : ∃ h, (VG.RISCV64.taint.check (Taint.ofRegs [.t3, .t4])
      (Impl.SlhDsa.RISCV64.Thash4Sha2.prep .t3 .t4) h).isSome = true := by
    taint_decide_sum [VG.Proof.Sha256.RISCV64.compressSum]
  refine RelCT.taint (A := VG.RISCV64.taint) (Taint.ofRegs [.t3, .t4]) (fun s₁ s₂ hP => ?_) (hc := h) hc
  obtain ⟨hsp, h3, h4⟩ := hp s₁ s₂ hP
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  exacts [h3, h4]

end Thash4Sha2

/-- The memory of `thashSha2Sat`: `work[MID]` holds `midOf` of 16 zeros, and
every other byte is zero. -/
def thashSha2Mem : Mem := fun a =>
  if (a - 0x20580).toNat < 32 then
    ((midOf (Spec.Sha3.bytesAt (fun _ => 0) 0 16)).toList.getD ((a - 0x20580).toNat / 4) 0).extractLsb'
      (8 * ((a - 0x20580).toNat % 4)) 8
  else 0

/-- A state `thash`'s precondition holds in, for `L` lanes. -/
def thashSha2Sat (L : Nat) : State where
  gpr r := match r with
    | .a0 => 0x10000 | .a1 => 128 | .a2 => 64 | .a3 => 0x10030 | .a4 => 0x20000
    | _ => 0
  sp := 0x40000
  mem := thashSha2Mem
  rd := []
  wr := [⟨0x10000, L * 128⟩, ⟨0x20000, 1440⟩]

theorem thashSha2Mem_key : Spec.Sha3.bytesAt thashSha2Mem 0x10000 16 = Spec.Sha3.bytesAt (fun _ => 0) 0 16 := by
  decide

theorem thashSha2Sat_ready (L : Nat) :
    sha2Fam.Ready (thashSha2Sat L).mem 0x20000 (Spec.Sha3.bytesAt (thashSha2Sat L).mem 0x10000 16) := by
  show Spec.Sha256.stateAt thashSha2Mem (0x20000 + BitVec.ofNat 64 1408) =
    midOf (Spec.Sha3.bytesAt thashSha2Mem 0x10000 16)
  rw [thashSha2Mem_key]
  refine Thash4Sha2.stateAt_of_cont fun j hj => ?_
  have e : ((0x20000 : Addr) + BitVec.ofNat 64 1408 + BitVec.ofNat 64 j - 0x20580).toNat = j := by
    rw [show (0x20000 : Addr) + BitVec.ofNat 64 1408 = 0x20580 from rfl, Mem.sub_ofNat_toNat _ (by omega)]
  simp only [thashSha2Mem, e, hj, ↓reduceIte]
  rfl

theorem thashSha2Sat_pre (L : Nat) (hL : L = 1 ∨ L = 4) : Thash4Pre sha2Fam L 16 (thashSha2Sat L) := by
  rcases hL with rfl | rfl <;>
    exact ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), ⟨by decide, by decide⟩,
      thashSha2Sat_ready _⟩

/-- SHA2's `thash` of `L` lanes (1 or 4), for outputs of 16 bytes, meets its
contract. -/
theorem thashSha2_verified (L : Nat) (hL : L = 1 ∨ L = 4) :
    Verified RISCV64.target (Impl.SlhDsa.RISCV64.Thash4Sha2.thash L) (thash4Contract sha2Fam L 16) :=
  ⟨fun _ hs => Thash4Sha2.correct hs, Thash4Sha2.ct L hL, ⟨_, thashSha2Sat_pre L hL⟩⟩

/-- Neither `thash` nor the compression function takes stack. -/
theorem thashSha2_sdepth (L : Nat) (hL : L = 1 ∨ L = 4) :
    sdepth (Impl.SlhDsa.RISCV64.Thash4Sha2.thash L) = 0 := by
  rcases hL with rfl | rfl <;> lit_decide

end VG.Proof.SlhDsa.RISCV64
