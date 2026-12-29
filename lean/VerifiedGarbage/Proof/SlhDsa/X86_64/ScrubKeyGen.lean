module

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsTree
public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenCT
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# SLH-DSA (SHAKE) on x86-64: what key generation's cleanup needs

Key generation never writes `rsp` (`keyGen_nosp`). The entry that calls it
as shared code (`Proof/SlhDsa/X86_64/Shared.lean`) uses this.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.KeyGen

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.X86_64 (VecLevel)

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi, hn]

/-- An instruction that does not clobber `rsp` does not write it. -/
theorem writesSp_of_clobbers (i : Instr) (h : Taint.clobbers i .rsp = false) : isa.writesSp i = false := by
  rw [← Bool.not_eq_true', ← Taint.keepsSp_eq] at *
  cases i <;> simp_all [reduceClobbers, reduceDstOf, Taint.reduceKeepsSp, Taint.ctorIdx_beq]
  exact ⟨fun e => h.1 e.symm, fun e => h.2 e.symm⟩

theorem spSafe_of_nosp {c : Prog isa} (h : NoSp c) : c.all (fun i => !isa.writesSp i) = true := by
  refine Code.all_of_allInstrs ?_
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  rw [writesSp_of_clobbers i (h i hi)]; rfl

/-- Key generation never writes `rsp` itself. -/
theorem keyGen_nosp {p : Params} (hz : Wots4.Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.X86_64.Shake.Fns}
    (ht : f.t4 = T.code) (W : Wots4.WotsFn p T f.wots) : NoSp (Impl.SlhDsa.X86_64.Shake.keyGen p f) := by
  have hcode : Impl.SlhDsa.X86_64.Shake.xmssCode p f =
      Impl.SlhDsa.X86_64.Xmss.xmssTree (Wots4.L p) p.hp f.t4name f.wotsName f.levelsName f.wots T.code := by
    rw [Impl.SlhDsa.X86_64.Shake.xmssCode, ht]; rfl
  unfold Impl.SlhDsa.X86_64.Shake.keyGen Impl.SlhDsa.X86_64.Shake.keyGenPro
  rw [hcode]
  refine Levels.nosp_seq (Wots4.nospB ?_)
    (Levels.nosp_seq (fun i hi => ?_) (Levels.nosp_block ?_))
  · simp [Code.allInstrs_eq, instrs, Impl.SlhDsa.X86_64.Shake.seedCall, Impl.SlhDsa.X86_64.Shake.treeCall,
      Impl.SlhDsa.X86_64.Shake.kgSave, Impl.SlhDsa.X86_64.Shake.seedLanes, Impl.SlhDsa.X86_64.Shake.treeLanes,
      Impl.SlhDsa.X86_64.setField, Impl.SlhDsa.X86_64.setFieldR, Impl.SlhDsa.X86_64.copyWords, List.all_flatMap,
      List.all_map, reduceClobbers, reduceDstOf]
  · exact XmssTree.xmss_nosp hz f.t4name f.wotsName f.levelsName W.nosp T.nosp i hi
  · simp [Impl.SlhDsa.X86_64.Shake.writeKeys, Impl.SlhDsa.X86_64.Shake.kgRestore, Impl.SlhDsa.X86_64.copyWords, List.all_flatMap,
      List.all_map, reduceClobbers, reduceDstOf]
    decide

/-- The functions key generation over `T` calls, for the parameter set named `set`. -/
abbrev fnsOf {φ : Spec.SlhDsa.Family} {n : Nat} (p : Params) (T : Thash4Impl φ n) (set : String) : Impl.SlhDsa.X86_64.Shake.Fns :=
  Impl.SlhDsa.X86_64.Shake.Fns.ofVariant p T.sfx T.code set

end VG.Proof.SlhDsa.X86_64.KeyGen

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64 VG.X86_64.Scrub

/-- What the code that calls `thash4`, `wotsLeaves4` and the leaves of a
subtree of FORS may use of the stack
in each, by its name in a stub (`KeyGen.stubFns`). -/
def ShakeImpl.room (f : String) : Nat := if f = "w" ∨ f = "v" then 24 else 16

/-- An implementation of the functions of the SHAKE parameter set `p`: a
`thash4`, whose suffix and level are the functions', and a `wotsLeaves4` and
the leaves of a subtree of FORS over
it, with the names of the shared functions they are. -/
structure ShakeImpl (p : Spec.SlhDsa.Params) where
  T : Thash4Impl p.family p.n
  wotsName : String
  wots : Prog isa
  W : Wots4.WotsFn p T wots
  /-- What the cleanup of a function that calls it needs of its code. -/
  wside : calleeSide wots T.level.level (ShakeImpl.room "w") = true
  leavesName : String
  leaves : Prog isa
  Lv : Fors.LeavesFn p T leaves
  lside : calleeSide leaves T.level.level (ShakeImpl.room "v") = true

end VG.Proof.SlhDsa.X86_64
