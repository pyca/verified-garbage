module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Spec.Ecdsa.Verify.BrainpoolP512r1
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.CombGeneral
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.BrainpoolP512r1.HComb
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Front
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.BrainpoolP512r1.Lit
public import VerifiedGarbage.Impl.Ecdsa.Verify.BrainpoolP512r1.X86_64
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Lit
import VerifiedGarbage.Proof.Weierstrass.WinLay
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Verified
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Front
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.BrainpoolP512r1.Lit
meta import VerifiedGarbage.Impl.Ecdsa.Verify.BrainpoolP512r1.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Lit
meta import VerifiedGarbage.Proof.Weierstrass.WinLay
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86_64
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Sig
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP512r1
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86_64
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.TCB.Sig
meta import VerifiedGarbage.Spec.Ecdsa.BrainpoolP512r1
meta import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
meta import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.BrainpoolP512r1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchConsts

/-! ### `Ecdsa.Verify.X86_64.BrainpoolP512r1.Contract`, which only this module used -/

section

/-!
# ECDSA verification over brainpoolP512r1 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.verifyContract Spec.Ecdsa.BrainpoolP512r1.inst` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts brainpoolp512r1S.combConsts`),
by name: `vg_ecdsa_brainpoolp512r1_verify(public = rdi, digest = rsi, sig = rdx,
scratch = rcx)`, the result in `eax`, and the tables at the addresses of the
statics `VG_BRAINPOOLP512R1_COMB` and `VG_BRAINPOOLP512R1_COMB_TOP` (`TblHeld`: held there, not wrapping around,
and apart from the regions written). Only the pointers and the tables'
address are public here: the proof shows that nothing else affects timing,
although the contract would let the contents of the three buffers.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.BrainpoolP512r1

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64 (brainpoolp512r1S brainpoolp512r1Comb brainpoolp512r1Top)

/-- The words of the comb's tables: the full combs' and the top comb's. -/
abbrev bpW : List (BitVec 64) := brainpoolp512r1S.combWords brainpoolp512r1Comb
abbrev bpTW : List (BitVec 64) := Impl.Weierstrass.tcombWords brainpoolp512r1S.n brainpoolp512r1S.R brainpoolp512r1S.C.p [brainpoolp512r1Top.2]

theorem bp_combConsts : brainpoolp512r1S.combConsts = [("VG_BRAINPOOLP512R1_COMB", bpW), ("VG_BRAINPOOLP512R1_COMB_TOP", bpTW)] := rfl

/-- The comb's tables at the statics `VG_BRAINPOOLP512R1_COMB` and `VG_BRAINPOOLP512R1_COMB_TOP`, held, not
wrapping around, and apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < bpW.length, s.mem.readW (s.syms "VG_BRAINPOOLP512R1_COMB" + BitVec.ofNat 64 (8 * i)) 64 = bpW.getD i 0) ∧
  (s.syms "VG_BRAINPOOLP512R1_COMB").toNat + 8 * bpW.length ≤ 2 ^ 64 ∧
  (∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_BRAINPOOLP512R1_COMB", 8 * bpW.length⟩ r) ∧
  (∀ i < bpTW.length, s.mem.readW (s.syms "VG_BRAINPOOLP512R1_COMB_TOP" + BitVec.ofNat 64 (8 * i)) 64 = bpTW.getD i 0) ∧
  (s.syms "VG_BRAINPOOLP512R1_COMB_TOP").toNat + 8 * bpTW.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_BRAINPOOLP512R1_COMB_TOP", 8 * bpTW.length⟩ r

theorem bp_tbl_len : brainpoolp512r1Comb.tbl.length = 5 := by decide

/-- `bpW` has `5 · 64 · 16` words. -/
theorem bpW_length : bpW.length = 5120 :=
  (Proof.Weierstrass.tcombWords_length (n := brainpoolp512r1S.n) (R := brainpoolp512r1S.R) (p := brainpoolp512r1S.C.p)
    (H := 64) (tbl := brainpoolp512r1Comb.tbl) bp_tbl_len (by decide)).trans rfl

/-- `bpTW` has `128 · 16` words. -/
theorem bpTW_length : bpTW.length = 2048 :=
  (Proof.Weierstrass.tcombWords_length (n := brainpoolp512r1S.n) (R := brainpoolp512r1S.R) (p := brainpoolp512r1S.C.p)
    (H := 128) (J := 1) (tbl := [brainpoolp512r1Top.2]) rfl (by decide +kernel)).trans rfl

/-- The tables' regions at the statics' addresses. The proofs rewrite with this rather than
unfold `Abi.constRegions`: the kernel evaluates closed arithmetic such as `8 * bpW.length`
when it compares two forms of it, which would build the tables' words. -/
theorem bp_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_BRAINPOOLP512R1_COMB", bpW), ("VG_BRAINPOOLP512R1_COMB_TOP", bpTW)] =
      [⟨f "VG_BRAINPOOLP512R1_COMB", 40960⟩, ⟨f "VG_BRAINPOOLP512R1_COMB_TOP", 16384⟩] := by
  rw [Abi.constRegions_cons, Abi.constRegions_cons, Abi.constRegions_nil, bpW_length, bpTW_length]

/-- The memory of the contracts' witnesses: the full combs' table at `0x100000`, the top
comb's at `0x200000` (irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem2 0x100000 bpW 0x200000 bpTW

theorem satMem_held : ∀ i < bpW.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = bpW.getD i 0 := by
  unfold satMem
  exact constMem2_held₁ _ _ _ _ (by rw [bpW_length]; decide) (by rw [bpTW_length]; decide)

theorem satMem_heldT : ∀ i < bpTW.length,
    satMem.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = bpTW.getD i 0 := by
  unfold satMem
  exact constMem2_held₂ _ _ _ _ (by rw [bpTW_length]; decide)

/-- Whether the signature at `sig` of the hash at `digest` is valid for the
public key at `pk`, as the specification says. -/
abbrev vf (m : Mem) (pk digest sig : Addr) : Bool :=
  verify Spec.BrainpoolP512r1.curve (bytesAt m pk 129) (hashToInt Spec.BrainpoolP512r1.curve (bytesAt m digest 64)) (bytesAt m sig 128)

def verifyX86_64 : Contract X86_64.isa where
  pre s :=
    let pk : Region := ⟨s.gpr .rdi, 129⟩
    let digest : Region := ⟨s.gpr .rsi, 64⟩
    let sig : Region := ⟨s.gpr .rdx, 128⟩
    let scratch : Region := ⟨s.gpr .rcx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [pk, digest, sig, ⟨s.syms "VG_BRAINPOOLP512R1_COMB", 8 * bpW.length⟩,
      ⟨s.syms "VG_BRAINPOOLP512R1_COMB_TOP", 8 * bpTW.length⟩] ∧ s.wr = [scratch] ∧
      pk.Disjoint scratch ∧ digest.Disjoint scratch ∧ sig.Disjoint scratch ∧ ret.Disjoint scratch ∧
      (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [scratch, ret]
  post s s' := (s'.gpr .rax).setWidth 32 = if vf s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx) then 1 else 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.syms "VG_BRAINPOOLP512R1_COMB" = s₂.syms "VG_BRAINPOOLP512R1_COMB" ∧
    s₁.syms "VG_BRAINPOOLP512R1_COMB_TOP" = s₂.syms "VG_BRAINPOOLP512R1_COMB_TOP"

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem
  rd := [⟨0x1000, 129⟩, ⟨0x2000, 64⟩, ⟨0x3000, 128⟩, ⟨0x100000, 40960⟩, ⟨0x200000, 16384⟩]
  wr := [⟨0x8000, 8192⟩]
  syms n := if n = "VG_BRAINPOOLP512R1_COMB_TOP" then 0x200000 else 0x100000

/-- The shared contract's precondition, from its facts. -/
theorem spec_pre {s : State}
    (hrd : s.rd = [⟨s.gpr .rdi, 129⟩, ⟨s.gpr .rsi, 64⟩, ⟨s.gpr .rdx, 128⟩,
      ⟨s.syms "VG_BRAINPOOLP512R1_COMB", 8 * bpW.length⟩, ⟨s.syms "VG_BRAINPOOLP512R1_COMB_TOP", 8 * bpTW.length⟩])
    (hw : s.wr = [⟨s.gpr .rcx, 8192⟩])
    (h1 : Region.Disjoint ⟨s.gpr .rdi, 129⟩ ⟨s.gpr .rcx, 8192⟩)
    (h2 : Region.Disjoint ⟨s.gpr .rsi, 64⟩ ⟨s.gpr .rcx, 8192⟩)
    (h3 : Region.Disjoint ⟨s.gpr .rdx, 128⟩ ⟨s.gpr .rcx, 8192⟩)
    (r1 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, 129⟩) (r2 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, 64⟩)
    (r3 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdx, 128⟩) (r4 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rcx, 8192⟩)
    (f0 : (s.gpr .rdi).toNat + 129 ≤ 2 ^ 64) (f1 : (s.gpr .rsi).toNat + 64 ≤ 2 ^ 64)
    (f2 : (s.gpr .rdx).toNat + 128 ≤ 2 ^ 64) (f3 : (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64)
    (ht : TblHeld s [⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rsp, 8⟩])
    (hal : (s.syms "VG_BRAINPOOLP512R1_COMB").toNat % 64 = 0) (halT : (s.syms "VG_BRAINPOOLP512R1_COMB_TOP").toNat % 64 = 0) :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.BrainpoolP512r1.inst (X86_64.abi.withConsts brainpoolp512r1S.combConsts)).pre s := by
  sig_pre [Spec.Ecdsa.BrainpoolP512r1.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.BrainpoolP512r1.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, bp_combConsts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨held, fit, hdw, heldT, fitT, hdwT⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, heldT, fit, by rw [hw]; exact fun r hr => hdw r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; simp [hr]),
    hdw _ (by simp), fitT, by rw [hw]; exact fun r hr => hdwT r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; simp [hr]),
    hdwT _ (by simp), hal, halT, by rw [hrd]; rfl, hw, h1, h2, h3, r1, r2, r3, r4, f0, f1, f2, f3⟩

theorem sat_spec : (Proof.Ecdsa.verifyContract Spec.Ecdsa.BrainpoolP512r1.inst (X86_64.abi.withConsts brainpoolp512r1S.combConsts)).pre
    satState := by
  have hl := bpW_length
  have hlT := bpTW_length
  have held : ∀ i < bpW.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = bpW.getD i 0 := satMem_held
  have heldT : ∀ i < bpTW.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB_TOP" +
      BitVec.ofNat 64 (8 * i)) 64 = bpTW.getD i 0 := satMem_heldT
  refine spec_pre (by rw [hl, hlT]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (by decide) (by decide) (by decide) (by decide) ⟨held, ?_, ?_, heldT, ?_, ?_⟩ (by decide) (by decide)
  all_goals first
    | (rw [hl]; decide)
    | (rw [hlT]; decide)
    | (rw [hl]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro r (rfl | rfl) <;> exact Region.disjoint_of_sep (by decide))
    | (rw [hlT]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro r (rfl | rfl) <;> exact Region.disjoint_of_sep (by decide))

theorem implies :
    verifyX86_64.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.BrainpoolP512r1.inst (X86_64.abi.withConsts brainpoolp512r1S.combConsts)) where
  pre s h := by
    sig_pre [Spec.Ecdsa.BrainpoolP512r1.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.BrainpoolP512r1.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, bp_combConsts,
      Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hheldT, hfit, hdw, hdr, hfitT, hdwT, hdrT, -, -, ht, hw, h1, h2, h3, -, -, -, r4, -, -, -,
      f4⟩ := h
    refine ⟨?_, hw, h1, h2, h3, r4, f4, hheld, hfit, fun r hr => ?_, hheldT, hfitT, fun r hr => ?_⟩
    · rw [← List.take_append_drop (s.rd.length - 2) s.rd, ht, hd]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdw _ (by rw [hw]; simp)
      · exact hdr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdwT _ (by rw [hw]; simp)
      · exact hdrT
  post := by
    sig_implies_post [Spec.Ecdsa.BrainpoolP512r1.inst, Proof.Ecdsa.verifyContract,
      Proof.Ecdsa.verifySig, Spec.BrainpoolP512r1.curve, Spec.Ecdsa.scratchWords, X86_64.abi,
      X86_64.argRegs, bp_combConsts, Abi.withConsts, verifyX86_64, vf]
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.Ecdsa.BrainpoolP512r1.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.BrainpoolP512r1.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, bp_combConsts,
      Abi.withConsts] at h
    obtain ⟨h0, hs, hsT, -, h1, h2, h3, h4⟩ := h
    exact ⟨h0, h1, h2, h3, h4, hs, hsT⟩
  sat := ⟨satState, sat_spec⟩

end VG.Proof.Ecdsa.Verify.X86_64.BrainpoolP512r1

end

end

/-!
# ECDSA verification over brainpoolP512r1 on x86-64: `Verified`

brainpoolp512r1S is a curve the proof supports (`brainpoolp512r1S_ok`, and `Law` for its group law,
which the registration file supplies: `Proof.BrainpoolP512r1.law`), with the
signature's signed comb with a top comb (`brainpoolp512r1S_src`, its tables checked by
`Proof.BrainpoolP512r1.hcombTRows`), so `verifyGM_ok` gives the contract's
postcondition; the callee-saved registers are restored, `rsp` is never
written, and every store is to `scratch`, which the return address is apart
from (`abiPreserved`). Constant time by taint tracking: the only branches are
on loop counters, and every address is an argument, or the tables' address,
plus a constant or a counter (the comb's entries are scanned, as the
signature's are), so only the pointers affect timing (the contract would let
the key, the hash and the signature affect it too).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.BrainpoolP512r1

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.Verify.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.BrainpoolP512r1

theorem pre_of {s : State} (h : verifyX86_64.pre s) : VPre brainpoolp512r1S s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, hT⟩ := h
  -- the tables' words as variables: the kernel would evaluate their lengths
  obtain ⟨W, WT, hc, h1, held, fit, hdw, heldT, fitT, hdwT⟩ : ∃ W WT : List (BitVec 64),
      brainpoolp512r1S.combConsts = [("VG_BRAINPOOLP512R1_COMB", W), ("VG_BRAINPOOLP512R1_COMB_TOP", WT)] ∧
      s.rd = [⟨s.gpr .rdi, 129⟩, ⟨s.gpr .rsi, 64⟩, ⟨s.gpr .rdx, 128⟩, ⟨s.syms "VG_BRAINPOOLP512R1_COMB", 8 * W.length⟩,
        ⟨s.syms "VG_BRAINPOOLP512R1_COMB_TOP", 8 * WT.length⟩] ∧
      (∀ i < W.length, s.mem.readW (s.syms "VG_BRAINPOOLP512R1_COMB" + BitVec.ofNat 64 (8 * i)) 64 = W.getD i 0) ∧
      (s.syms "VG_BRAINPOOLP512R1_COMB").toNat + 8 * W.length ≤ 2 ^ 64 ∧
      (∀ r ∈ ([⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rsp, 8⟩] : List Region), Region.Disjoint ⟨s.syms "VG_BRAINPOOLP512R1_COMB", 8 * W.length⟩ r) ∧
      (∀ i < WT.length, s.mem.readW (s.syms "VG_BRAINPOOLP512R1_COMB_TOP" + BitVec.ofNat 64 (8 * i)) 64 = WT.getD i 0) ∧
      (s.syms "VG_BRAINPOOLP512R1_COMB_TOP").toNat + 8 * WT.length ≤ 2 ^ 64 ∧
      ∀ r ∈ ([⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rsp, 8⟩] : List Region), Region.Disjoint ⟨s.syms "VG_BRAINPOOLP512R1_COMB_TOP", 8 * WT.length⟩ r :=
    ⟨bpW, bpTW, bp_combConsts, h1, hT⟩
  refine ⟨by rw [h1, hc, show brainpoolp512r1S.C.len = 64 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], (by rw [h2]; simp), h3, h4, h5, h7, ?_⟩
  rw [TblsHeld, hc, Abi.constRegions_cons, Abi.constRegions_cons, Abi.constRegions_nil]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact held
    · exact heldT
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨fit, fun r hr => hdw r ?_⟩
      rw [h2] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      simp [hr]
    · refine ⟨fitT, fun r hr => hdwT r ?_⟩
      rw [h2] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      simp [hr]

/-- `verifyBrainpoolP512r1` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`), and its checks of every instruction
(`EraseChecks`). -/
def verifyBrainpoolP512r1Erased : Prog isa := Code.erase verifyBrainpoolP512r1

materialize_shared verifyBrainpoolP512r1Erased

theorem verify_checks : verifyBrainpoolP512r1.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested three deep (`vg_brainpoolp512r1_window` calls
`vg_brainpoolp512r1_add_complete`, which calls `vg_brainpoolp512r1_mul_p`). -/
theorem verify_inlineOk : verifyBrainpoolP512r1.InlineOkN 3 = true := Code.inlineOkN_of_B verify_checks

/-- The verification inlined at every depth is `verifyGW` with the comb
inline, the code the proofs run, but for its calls. -/
private theorem verify_inlineAll : verifyBrainpoolP512r1.joinCalls.inlineAll =
    (Impl.Ecdsa.Verify.X86_64.Cfg.verifyGW brainpoolp512r1S
      (.seq (brainpoolp512r1S.hPrepT brainpoolp512r1Comb 12 8 (brainpoolp512r1S.sl U) 1)
        (brainpoolp512r1S.gMulGTL brainpoolp512r1Comb 12 8 brainpoolp512r1Top.1))).inline := by kernel_rfl

theorem verify_x86 (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) (s : State) (hs : verifyX86_64.pre s) :
    ∃ t s', Exec isa verifyBrainpoolP512r1.inlineAll s t s' ∧ abiPreserved s s' ∧ verifyX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := verifyGM_ok (brainpoolp512r1S_ok hI) hL (by decide)
    (brainpoolp512r1S_src hI hL (src := U) (by decide) (by decide)) (pre_of hs) (by decide) (by decide)
  replace he := SameRuns.of_joinCalls verify_inlineAll _ _ _ he
  have hok := verify_inlineOk
  have hsp := Code.clobbers_rsp_of_inlineOkN hok
  have hmx : verifyBrainpoolP512r1.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    apply Code.allInstrs_inlineAll
    exact Code.allInstrs_of_erase (fun i => by rw [Instr.loadsMxcsr_erase])
      (show verifyBrainpoolP512r1Erased.allInstrs _ = true by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll hok)).2.2
  obtain ⟨-, hwr, -, -, -, hrs, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB verify_checks)))) he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r rfl
      exact hrs) (by decide)

theorem verify_ct : ConstantTime isa verifyX86_64.pre verifyX86_64.pub verifyBrainpoolP512r1 :=
  VG.Taint.constantTime_mapBlocks (c' := verifyBrainpoolP512r1Erased)
    (taintSym_eraseInv ["VG_BRAINPOOLP512R1_COMB", "VG_BRAINPOOLP512R1_COMB_TOP"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsy, hsyT⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h0, fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hsy
        · exact hsyT⟩)
    rfl (by taint_decide)

/-- `satState` satisfies the precondition with 24 bytes of stack. -/
theorem sat_spec24 :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.BrainpoolP512r1.inst
      (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 24).pre satState := by
  have held : ∀ i < bpW.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = bpW.getD i 0 := satMem_held
  have heldT : ∀ i < bpTW.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB_TOP" +
      BitVec.ofNat 64 (8 * i)) 64 = bpTW.getD i 0 := satMem_heldT
  sig_pre [Spec.Ecdsa.BrainpoolP512r1.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.BrainpoolP512r1.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, bp_combConsts,
    Abi.withConsts, bp_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals try simp only [String.reduceEq, ↓reduceIte]
  all_goals first
    | with_reducible exact satMem_held
    | with_reducible exact satMem_heldT
    | exact Region.disjoint_of_sep (by decide)
    | rfl
    | decide

/-- The contract with 24 bytes of stack, for the calls' return addresses
(`vg_brainpoolp512r1_window` calls `vg_brainpoolp512r1_add_complete`, which calls `vg_brainpoolp512r1_mul_p`). -/
theorem implies24 : verifyX86_64.Implies
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.BrainpoolP512r1.inst (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 24) :=
  ⟨fun s hs => implies.pre s (Sig.pre_stack0_le hs), fun s s' hs hp => implies.post s s' (Sig.pre_stack0_le hs) hp,
    fun s₁ s₂ h₁ h₂ hp => implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp, ⟨satState, sat_spec24⟩⟩

theorem verifyS_checks : verifyBrainpoolP512r1S.InlineOkNB 3 bSp = true := by lit_decide

theorem verifyS_inlineOk : verifyBrainpoolP512r1S.InlineOkN 3 = true := Code.inlineOkN_of_B verifyS_checks

theorem verify_verified (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target verifyBrainpoolP512r1S
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.BrainpoolP512r1.inst (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 24) :=
  Verified.outlined verify_inlineOk verifyS_inlineOk (Proof.BrainpoolP512r1.X86_64.Shared.same verifyBrainpoolP512r1) (by decide)
    (verify_x86 hL hI) verify_ct implies24
    (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) (fun _ _ _ _ _ hp => hp)
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1

/-- `vg_ecdsa_brainpoolp512r1_verify`, taking the hash function's output: the
verification above, run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target
      (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP512r1.inst.curve.len false verifyBrainpoolP512r1S)
      (Spec.Ecdsa.BrainpoolP512r1.inst.verifyHashContract (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 112) :=
  Proof.Ecdsa.Verify.X86_64.Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.brainpoolP512r1_len (by decide)
    (verify_verified hL hI) (Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB verifyS_checks)) (by lit_decide) (by taint_decide)
    (Proof.Ecdsa.Verify.X86_64.Hash.hashSat_cons (by decide) sat_spec24 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP512r1.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyBrainpoolP512r1S).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB verifyS_checks))

/-- `vg_ecdsa_brainpoolp512r1_verify` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHash_scrubbed.body (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash.body Spec.Ecdsa.BrainpoolP512r1.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyBrainpoolP512r1S 112) (Spec.Ecdsa.BrainpoolP512r1.verifyHashApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts) 112) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.BrainpoolP512r1.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP512r1.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyBrainpoolP512r1S
      stack := 112
      verified := verifyHash_verified hL hI
      spSafe := verifyHash_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 112 Spec.Ecdsa.BrainpoolP512r1.inst Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts)

/-- `verifyHash_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHash_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.BrainpoolP512r1.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyBrainpoolP512r1S 112)
      (Spec.Ecdsa.BrainpoolP512r1.verifyHashApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts) (112 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP512r1.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyBrainpoolP512r1S) (n := 112) (verifyHash_scrubbed.body hL hI)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 112 Spec.Ecdsa.BrainpoolP512r1.inst Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts)) (verifyHash_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_two (by decide) bpW_length bpTW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem verifyHash_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.BrainpoolP512r1.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyBrainpoolP512r1S 112).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end VG.Proof.Ecdsa.Verify.X86_64.BrainpoolP512r1
