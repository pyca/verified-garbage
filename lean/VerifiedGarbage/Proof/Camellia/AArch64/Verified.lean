module

public import VerifiedGarbage.Proof.Camellia.AArch64.Link
public import VerifiedGarbage.Proof.Camellia.Scratch
import VerifiedGarbage.Proof.Camellia.CtrCipher
import VerifiedGarbage.Proof.Modes.AArch64.Ecb
import VerifiedGarbage.Proof.Modes.AArch64.Steps
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
public import VerifiedGarbage.Impl.StackScratch.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Camellia.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Camellia.AArch64.Link
meta import VerifiedGarbage.Proof.Framework.RegSet
meta import VerifiedGarbage.Proof.Camellia.Scratch
meta import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
meta import VerifiedGarbage.Impl.StackScratch.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Camellia.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# Camellia ECB on AArch64 meets its contracts

`ecb_wp`: the modes' ECB (`Proof.Modes.AArch64.ecb_wp`) over Camellia's core
for each direction (`dirCoreSpec`), which calls the bitsliced code that CTR
and CBC decryption call. `ecb_verified`: `ecb dir` is correct and constant
time, by the taint analysis: the pointers, `rounds`, `n` and the stack pointer are
public, and so is everything the code computes from them, which it keeps
in registers. `ecb_framed` runs it with its working space on the stack:
3344 bytes, the 418 words of the scratch buffer, which its cleanup zeroes.
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64

open VG VG.AArch64 VG.Impl.Camellia.AArch64
open VG.Proof.Camellia (schedWords)

/-- ECB on AArch64 with its working space at `x4`. -/
def ecbAArch64 (dir : Dir) : Contract isa where
  pre s :=
    let sched : Region := ⟨s.gpr .x0, 272⟩
    let data : Region := ⟨s.gpr .x2, 16 * (s.gpr .x3).toNat⟩
    let scratch : Region := ⟨s.gpr .x4, 8 * (slots + 12)⟩
    s.rd = [sched] ∧ s.wr = [data, scratch] ∧ sched.Disjoint data ∧ sched.Disjoint scratch ∧
      data.Disjoint scratch ∧
      (s.gpr .x0).toNat + 272 ≤ 2 ^ 64 ∧ (s.gpr .x2).toNat + 16 * (s.gpr .x3).toNat ≤ 2 ^ 64 ∧
      (s.gpr .x4).toNat + 8 * (slots + 12) ≤ 2 ^ 64 ∧ ((s.gpr .x1).toNat = 18 ∨ (s.gpr .x1).toNat = 24)
  post s s' :=
    Spec.Camellia.blocksAt s'.mem (s.gpr .x2) (s.gpr .x3).toNat =
      Spec.Camellia.ecb (Spec.Camellia.subkeysAt s.mem (s.gpr .x0) (s.gpr .x1).toNat) (specDir dir)
        (Spec.Camellia.blocksAt s.mem (s.gpr .x2) (s.gpr .x3).toNat)
  pub s₁ s₂ :=
    s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
      s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp

theorem ecbTaint_agree (dir : Dir) (s₁ s₂ : State) (_ : (ecbAArch64 dir).pre s₁) (_ : (ecbAArch64 dir).pre s₂)
    (hp : (ecbAArch64 dir).pub s₁ s₂) : VG.AArch64.Taint.Agree (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]) s₁ s₂ := by
  obtain ⟨h1, h2, h3, h4, h5, hsp⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

/-- The core's cipher is the contract's, without unfolding it. -/
theorem ecbCipher_eq (dir : Dir) (m : Mem) (p : Addr) (R : Nat) :
    ((dirCoreSpec dir).toBlock rfl).cipher (R, schedWords m p R) = dirCipher dir (Spec.Camellia.subkeysAt m p R) :=
  rfl

/-- The modes' ECB of the blocks' bytes is the contract's of the blocks. -/
theorem ecb_of_blocks {K : Spec.Camellia.Subkeys} {dir : Dir} {m m' : Mem} {D : Addr} {n : Nat}
    (h : Proof.Modes.blocksOf 16 m' D n = (Proof.Modes.blocksOf 16 m D n).map (dirCipher dir K)) :
    Spec.Camellia.blocksAt m' D n = Spec.Camellia.ecb K (specDir dir) (Spec.Camellia.blocksAt m D n) := by
  have hb : ∀ j < n, Spec.Camellia.blockAt m' (D + BitVec.ofNat 64 (16 * j)) =
      Proof.Camellia.blockFn K (specDir dir) (Spec.Camellia.blockAt m (D + BitVec.ofNat 64 (16 * j))) := fun j hj => by
    have e := congrArg (fun l => l[j]?) h
    simp only [Proof.Modes.blocksOf, List.map_map, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Function.comp_apply, Option.some.injEq] at e
    rw [Proof.Camellia.bytesAt_eq_blockAt, dirCipher_bytes] at e
    exact Vector.toList_inj.mp e
  rw [Proof.Camellia.ecb_eq]
  simp only [Spec.Camellia.blocksAt, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  rw [Function.comp_apply, hb j (List.mem_range.mp hj)]

theorem ecb_wp (dir : Dir) {s₀ : State} (hp : (ecbAArch64 dir).pre s₀) :
    WP isa (ecb dir) s₀ fun s' => (∀ i < 10, s'.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19) =
      s₀.gpr (Impl.Modes.AArch64.Core.savedRegs.getD i .x19)) ∧ (ecbAArch64 dir).post s₀ s' := by
  obtain ⟨hrd, hwr, dSD, dSS, dDS, fitK, fitD, fitB, hR⟩ := hp
  have hwS : (⟨s₀.gpr .x4, 8 * (slots + 12)⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  refine WP.mono (Proof.Modes.AArch64.ecb_wp ((dirCoreSpec dir).toBlock rfl) (data := .x2) (nR := .x3) (scr := .x4)
    (by decide) (by decide) (by cases dir <;> decide)
    (B := s₀.gpr .x4) (D := s₀.gpr .x2) (n := (s₀.gpr .x3).toNat)
    (k := ((s₀.gpr .x1).toNat, schedWords s₀.mem (s₀.gpr .x0) (s₀.gpr .x1).toNat))
    rfl rfl rfl ⟨hwS, fitB⟩ (by rw [hwr]; exact List.mem_cons_self) dDS fitD
    ⟨s₀.gpr .x0, rfl, by apply BitVec.eq_of_toNat_eq; simp, hR, rfl, by rw [hrd]; simp, fitK, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact dSS⟩) fun s' ⟨hcs, hdata, _, _, _⟩ => ⟨hcs, ?_⟩
  rw [ecbCipher_eq] at hdata
  exact ecb_of_blocks hdata

theorem ecb_ct (dir : Dir) : ConstantTime isa (ecbAArch64 dir).pre (ecbAArch64 dir).pub (ecb dir) := by
  have ag : ∀ s₁ s₂, (ecbAArch64 dir).pre s₁ → (ecbAArch64 dir).pre s₂ → (ecbAArch64 dir).pub s₁ s₂ →
      VectorTaint.Agree (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4]) s₁ s₂ := fun s₁ s₂ h₁ h₂ hp =>
    ⟨ecbTaint_agree dir s₁ s₂ h₁ h₂ hp, fun v hv => by simp [VectorTaint.ofRegs, RegSet.mem_ofList] at hv⟩
  cases dir
  · exact VG.Taint.constantTime (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4]) ag (by taint_decide)
  · exact VG.Taint.constantTime (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4]) ag (by taint_decide)

theorem ecb_keeps_x30 (dir : Dir) : Proof.Modes.AArch64.KeepsReg .x30 (ecb dir) := by
  cases dir <;> camellia_keeps_x30

theorem ecb_correct (dir : Dir) (s : State) (hs : (ecbAArch64 dir).pre s) :
    ∃ t s', Exec isa (ecb dir) s t s' ∧ abiPreserved s s' ∧ (ecbAArch64 dir).post s s' := by
  obtain ⟨t, s', he, ⟨h₁, h₂⟩, h₃⟩ := WP.gprs' (ecb_keeps_x30 dir) (ecb_wp dir hs)
  exact ⟨t, s', he, ⟨Proof.Modes.AArch64.preserved_of h₁ h₃, Exec.sp he,
    Exec.preservedV he (by cases dir <;> lit_decide)⟩, h₂⟩

/-- A state satisfying the precondition (one block, 18 rounds). -/
def ecbSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 18 | .x2 => 0x3000 | .x3 => 1 | .x4 => 0x4000 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 8 * 418⟩]

theorem ecb_verified (dir : Dir) :
    Verified AArch64.target (ecb dir) (Proof.Camellia.ecbScratchContract AArch64.abi (specDir dir) (slots + 12)) :=
  Verified.of_correct (ecb_correct dir) (ecb_ct dir) (by
    cases dir <;>
    sig_implies [Proof.Camellia.ecbScratchContract, Proof.Camellia.ecbScratchSig, Spec.Camellia.ecbSig,
      Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk, ecbAArch64, specDir, AArch64.abi, AArch64.argRegs, slots,
      tailSlot, savedSlot, endSlot, keySlot] [ecbSat] using ecbSat)

/-- A state satisfying the ECB functions' precondition: the schedule at
`0x1000`, one block at `0x3000`, 18 rounds. -/
def ecbFrameSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 18 | .x2 => 0x3000 | .x3 => 1 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x3000, 16⟩]

theorem ecbFrameSat_pre (d : Spec.Camellia.Direction) :
    ∃ s, (Proof.Camellia.ecbContractSk AArch64.abi d 3344).pre s := by
  implies_sat [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre,
    Proof.Camellia.ecbPostSk, AArch64.abi, AArch64.argRegs] [ecbFrameSat] using ecbFrameSat

/-- ECB in the direction `dir`, with its working space on the stack. -/
theorem ecb_framed (dir : Dir) :
    Verified AArch64.target (Impl.StackScratch.AArch64.withStackScratch 3344 .x4 (ecb dir))
      (Proof.Camellia.ecbContractSk AArch64.abi (specDir dir) 3344) :=
  AArch64.Verified.stackScratch (sig := Spec.Camellia.ecbSig) (nm := "scratch") (e := .u64)
    (n := 418) (pre := Spec.Camellia.ecbPre AArch64.abi.ptrBits)
    (post := Proof.Camellia.ecbPostSk (specDir dir) AArch64.abi.ptrBits) (wa := false) (stack := 0)
    (bytes := 3344) (by rw [← Proof.Camellia.ecbScratchContract_eq]; exact ecb_verified dir)
    (by decide) (by decide)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Camellia.ecbPostOut_local _ _ vs m m₁ m₂ r hl hb h) (ecbFrameSat_pre _)

end VG.Proof.Camellia.AArch64
