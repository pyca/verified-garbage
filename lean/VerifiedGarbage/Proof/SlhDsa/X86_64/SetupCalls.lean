module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Verify
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
public import VerifiedGarbage.Proof.Framework.X86_64.CallFlat
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# SLH-DSA on x86-64: the setup code that is called

The code of key generation, signing and verification that calls the
functions that set up the lanes, the sponge and SHA2's block
(`Shake.seedCall`, `treeCall`, `zeroCall`, `Sha2.midCall`) runs as with them
in place: its calls can be inlined (`Code.InlineOk`), for `WP.of_straight`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Setup

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.Shake (seedCall treeCall zeroCall seedLanes treeLanes zeroState keyGenPro parseIdx kgSave stk
  fHdr fScr fKey fSig var oKgSave)
open VG.Impl.SlhDsa.X86_64.Sha2 (midCall midPrep kgPro kgTree signPro verifyPro)
open VG.Impl.SlhDsa.X86_64.Verify (vvar vParseIdx fVSig)

theorem seed_inl (p : Params) : (seedCall p).InlineOk = true := by
  simp [seedCall, Code.InlineOk, Code.noCalls, Code.allInstrs_eq, instrs, seedLanes, copyWords, List.all_flatMap,
    reduceRspFree, MemOp.noRsp, Src.noRsp, Impl.Sha3.X86_64.at_]

theorem tree_inl (p : Params) : (treeCall p).InlineOk = true := by
  simp [treeCall, Code.InlineOk, Code.noCalls, Code.allInstrs_eq, instrs, treeLanes, setField, setFieldR, List.all_flatMap,
    reduceRspFree, MemOp.noRsp, Src.noRsp, Impl.Sha3.X86_64.at_]

theorem zero_inl : zeroCall.InlineOk = true := by
  simp [zeroCall, Code.InlineOk, Code.noCalls, Code.allInstrs_eq, instrs, zeroState, List.all_map,
    reduceRspFree, MemOp.noRsp, Src.noRsp, Impl.Sha3.X86_64.at_]

theorem mid_inl (p : Params) : (midCall p).InlineOk = true := by
  simp [midCall, Code.InlineOk, Code.noCalls, Code.allInstrs_eq, instrs, midPrep, copyWords, List.all_flatMap, List.all_map,
    reduceRspFree, MemOp.noRsp, Src.noRsp, Impl.Sha3.X86_64.at_]

theorem block_inl {l : List Instr} (h : l.all (fun i => !Taint.clobbers i .rsp) = true) :
    (Code.block l : Prog isa).InlineOk = true := by
  simpa only [Code.InlineOk, KList.all_eq] using h

theorem seq_inl {a b : Prog isa} (ha : a.InlineOk = true) (hb : b.InlineOk = true) : (Code.seq a b).InlineOk = true := by
  simp only [Code.InlineOk, ha, hb, Bool.and_self]

/-! ## The blocks around the calls -/

theorem keyGenPro_inl (p : Params) : (keyGenPro p).InlineOk = true :=
  seq_inl (block_inl (by simp [kgSave, copyWords, List.all_flatMap, List.all_map, reduceClobbers, reduceDstOf]))
    (seq_inl (seed_inl p) (seq_inl (block_inl (by simp [reduceClobbers, reduceDstOf]))
      (seq_inl (tree_inl p) (block_inl (by simp [reduceClobbers, reduceDstOf])))))

theorem kgPro_inl (p : Params) : (kgPro p).InlineOk = true :=
  seq_inl (block_inl (by simp [kgSave, copyWords, List.all_flatMap, List.all_map, reduceClobbers, reduceDstOf]))
    (seq_inl (seed_inl p) (mid_inl p))

theorem kgTree_inl (p : Params) : (kgTree p).InlineOk = true :=
  seq_inl (block_inl (by simp [reduceClobbers, reduceDstOf]))
    (seq_inl (tree_inl p) (block_inl (by simp [reduceClobbers, reduceDstOf])))

/-- A call of `treeCall` between blocks. -/
theorem lanes_inl (p : Params) {l₁ l₂ : List Instr} (h₁ : l₁.all (fun i => !Taint.clobbers i .rsp) = true)
    (h₂ : l₂.all (fun i => !Taint.clobbers i .rsp) = true) :
    (Code.seq (.block l₁) (.seq (treeCall p) (.block l₂))).InlineOk = true :=
  seq_inl (block_inl h₁) (seq_inl (tree_inl p) (block_inl h₂))

theorem parse_nosp (p : Params) :
    (parseIdx p ++ ([.mov32 .r10 (.imm 0), .mov .r9 (.mem (var 0))] : List Instr)).all (fun i => !Taint.clobbers i .rsp) =
      true := by
  simp only [parseIdx, List.all_append, List.all_cons, List.all_nil]
  split <;> split <;> simp [reduceClobbers, reduceDstOf]

theorem vparse_nosp (p : Params) :
    (vParseIdx p ++ ([.mov32 .r10 (.imm 0), .mov .r9 (.mem (vvar 0))] : List Instr)).all
      (fun i => !Taint.clobbers i .rsp) = true := by
  simp only [vParseIdx, List.all_append, List.all_cons, List.all_nil]
  split <;> split <;> simp [reduceClobbers, reduceDstOf]

theorem signPro_inl (p : Params) : (signPro p).InlineOk = true :=
  seq_inl (block_inl (by simp [kgSave, copyWords, List.all_flatMap, List.all_map, reduceClobbers, reduceDstOf]))
    (seq_inl (seed_inl p) (mid_inl p))

theorem verifyPro_inl (p : Params) : (verifyPro p).InlineOk = true :=
  seq_inl (block_inl (by simp [kgSave, copyWords, List.all_flatMap, List.all_map, reduceClobbers, reduceDstOf]))
    (seq_inl (seed_inl p) (mid_inl p))

end VG.Proof.SlhDsa.X86_64.Setup
