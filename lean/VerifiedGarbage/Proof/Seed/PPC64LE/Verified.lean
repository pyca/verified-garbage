module

public import VerifiedGarbage.Proof.Seed.PPC64LE.Ecb
public import VerifiedGarbage.Proof.Seed.Scratch
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Spec.Seed.Contract
public import VerifiedGarbage.Proof.Seed.Contract
import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Seed.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Seed.PPC64LE.Ecb
meta import VerifiedGarbage.Proof.Seed.Scratch
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Spec.Seed.Contract
meta import VerifiedGarbage.Proof.Seed.Contract
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Seed.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.Spec.Seed
public import VerifiedGarbage.TCB.Artifact

/-!
# The ECB functions are correct, with the scratch buffer as an argument

`ecb_correct`: `blocks` is correct in the direction `d` (`blocks_ok`)
against `contract d`, which has `keyStart d` in `r7`, with a
working space at least as large as the code's scratch buffer.
`ecb_correct'` adds what the modes' core needs of the call beyond the
contract (`EcbPost`).
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE

/-- ECB with `n` bytes of working space at `r6`, of which the code uses the
first 256. -/
def contract (d : Spec.Seed.Direction) (n : Nat := 8 * Impl.Seed.PPC64LE.scratchSlots) : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, 128⟩
    let data : Region := ⟨s.gpr .r4, 16 * (s.gpr .r5).toNat⟩
    let buf : Region := ⟨s.gpr .r6, n⟩
    s.rd = [key] ∧ s.wr = [data, buf] ∧ key.Disjoint data ∧ key.Disjoint buf ∧
      data.Disjoint buf ∧ (s.gpr .r4).toNat + 16 * (s.gpr .r5).toNat ≤ 2 ^ 64 ∧
      s.gpr .r7 = BitVec.ofNat 64 (Impl.Seed.PPC64LE.keyStart d)
  post s s' :=
    Spec.Seed.blocksAt s'.mem (s.gpr .r4) (s.gpr .r5).toNat =
      Spec.Seed.ecb (Spec.Seed.scheduleAt s.mem (s.gpr .r3)) d
        (Spec.Seed.blocksAt s.mem (s.gpr .r4) (s.gpr .r5).toNat)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧
    s₁.gpr .r5 = s₂.gpr .r5 ∧ s₁.gpr .r6 = s₂.gpr .r6

theorem ecbPre_of {s : State} {d : Spec.Seed.Direction} {n : Nat} (hn : 8 * Impl.Seed.PPC64LE.scratchSlots ≤ n)
    (hs : (contract d n).pre s) : EcbPre s := by
  obtain ⟨rd, wr, kd, kb, db, fit, -⟩ := hs
  have sub : Region.Sub ⟨s.gpr .r6, 8 * Impl.Seed.PPC64LE.scratchSlots⟩ ⟨s.gpr .r6, n⟩ :=
    Region.sub_prefix hn
  exact { scratch := ⟨n, hn, by rw [wr]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
          dataIn := by rw [wr]; exact List.mem_cons_self
          keyIn := by rw [rd]; exact List.mem_cons_self
          keyData := kd
          keyBuf := kb.sub_right sub
          dataBuf := db.sub_right sub
          fit := by omega_using [fit] }

/-- The registers ECB writes. -/
def ecbWrites : List Reg := [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]

/-- ECB, with what its proof (`blocks_ok`) gives beyond the contract. -/
theorem ecb_correct' (d : Spec.Seed.Direction) {n : Nat} (hn : 8 * Impl.Seed.PPC64LE.scratchSlots ≤ n)
    (s : State) (hs : (contract d n).pre s) :
    ∃ t s', Exec isa Impl.Seed.PPC64LE.blocks s t s' ∧ abiPreserved s s' ∧ (contract d n).post s s' ∧
      EcbPost d s s' := by
  have hc : Impl.Seed.PPC64LE.blocks.noCalls = true := by lit_decide
  obtain ⟨t, s', he, hp, hk⟩ :=
    WP.keep ecbWrites (blocks_ok d (ecbPre_of hn hs) hs.2.2.2.2.2.2) (by lit_decide) hc
  exact ⟨t, s', he, ⟨fun r hr => hk.gpr ((by decide : ∀ r ∈ preserved, r ∉ ecbWrites) r hr), Exec.sp he, hp.lr⟩,
    ecb_blocks _ _ _ _ _ _ hp.done, hp⟩

theorem ecb_correct (d : Spec.Seed.Direction) {n : Nat} (hn : 8 * Impl.Seed.PPC64LE.scratchSlots ≤ n)
    (s : State) (hs : (contract d n).pre s) :
    ∃ t s', Exec isa Impl.Seed.PPC64LE.blocks s t s' ∧ abiPreserved s s' ∧ (contract d n).post s s' := by
  obtain ⟨t, s', he, ha, hp, -⟩ := ecb_correct' d hn s hs
  exact ⟨t, s', he, ha, hp⟩

end VG.Proof.Seed.PPC64LE
