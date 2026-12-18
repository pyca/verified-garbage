module

-- separate module: the taint checks of `forsSign`'s blocks, rebuilt only when its blocks change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsFront
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsCTSets
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsFront
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsCTSets
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public meta import VerifiedGarbage.Proof.Framework.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# SLH-DSA on PPC64LE: `forsSign` is constant time, its blocks

The taint analysis checks each block of `forsSign`
(`Impl/SlhDsa/PPC64LE/Fors.lean`) from the stack pointer and the registers
both runs agree on, for each of the six parameter sets (`Fors.As`): `r19`
(`scratch`), `r24` (the tree's signature) and the counters `r23`, `r25`,
`r26` and `r27`, as each block needs them. `kp` (`r20`) and the tree's
index (`r21`) are secret: they reach only stores and masks.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Fors

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE (Layout setField setFieldR copyWords zeroLoop mulN movV lea thashArgs)
open VG.Impl.SlhDsa.PPC64LE.Fors
open VG.Proof.SlhDsa.PPC64LE.TreeBase (taintR)

section
variable {P : State → State → Prop}

/-- What the checks need of two related states: the same stack pointer and
registers `rs`. -/
abbrev Agree (P : State → State → Prop) (rs : List Reg) : Prop :=
  ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r

/-- An empty block. -/
theorem ct_nil (hr : Agree P []) : RelCT isa P (.block []) fun _ _ => True :=
  taintR _ hr (by taint_decide)

/-- `r26 ← 0`. -/
theorem ct_j0 (hr : Agree P []) : RelCT isa P (.block [.li .r26 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

variable {p : Params} (hz : Sz p) (hA : As p)
include hz hA

omit hz in
/-- The prologue and the indices. -/
theorem ct_pro (hr : Agree P [.r3, .r4]) :
    RelCT isa P (.seq (.block pro) (.seq (indices p.a p.k) (.block ([.li .r23 0, .li .r27 0] : List Instr))))
      fun _ _ => True := by
  rcases hA with ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ <;>
    simp only [ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of a call of `thash4` on the lanes `A`. -/
theorem ct_argsA (hr : Agree P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (2 * p.n + 32))) fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of `pkFors`' call of `thash4` on the lanes `B`. -/
theorem ct_argsB (hr : Agree P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oB Layout.strideB (p.n + 32 + p.k * p.n)))
      fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ <;>
    simp only [hl, hn, hk] <;> exact taintR _ hr (by taint_decide)

/-- The lanes for the private key values. -/
theorem ct_lanes (hr : Agree P [.r19, .r25, .r26, .r27]) :
    RelCT isa P (.block (([.add .r10 .r27 .r25, .add .r10 .r10 .r26] : List Instr) ++
      (List.range 4).flatMap (fun k' => leafAdrs ⟨p.n, p.len⟩ 6 k' ++
        copyWords .r19 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff) .r19 Layout.oSkSeed
          ((⟨p.n, p.len⟩ : Layout).n / 8)))) fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The capture of the private key values, and the type of the leaves. -/
theorem ct_cap (hr : Agree P [.r19, .r24, .r25, .r26]) :
    RelCT isa P (.block (([.add .r11 .r25 .r26] : List Instr) ++
      (List.range 4).flatMap (captureSk ⟨p.n, p.len⟩) ++
      (List.range 4).flatMap (fun k' => setField .r19 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 3)))
      fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The leaves to the nodes, and the next four. -/
theorem ct_out (hr : Agree P [.r19, .r26]) :
    RelCT isa P (.block (([Impl.SlhDsa.PPC64LE.Thash4.mov .r10 .r26] : List Instr) ++
      mulN (⟨p.n, p.len⟩ : Layout).n .r10 .r11 ++ ([.add .r10 .r10 .r19] : List Instr) ++
      (List.range 4).flatMap (fun k' =>
        copyWords .r10 (Layout.oN + (⟨p.n, p.len⟩ : Layout).n * k') .r19
          (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff) ((⟨p.n, p.len⟩ : Layout).n / 8)) ++
      ([.addi .r26 .r26 4, .subi .r9 .r26 (2 ^ s p.a)] : List Instr))) fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hl, hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The parameters and arguments of `levels` for a subtree. -/
theorem ct_sb (hr : Agree P [.r19, .r24, .r25, .r27]) :
    RelCT isa P (.block (([.addi .r10 .r24 (⟨p.n, p.len⟩ : Layout).n, .add .r11 .r27 .r25] : List Instr) ++
      Impl.SlhDsa.PPC64LE.Tree.setParams (.reg .r25) (.reg .r11) (.imm 3) (.reg .r20) ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19] : List Instr) ++ lea .r4 .r19 Layout.oN ++
      movV .r5 (2 ^ s p.a) ++
      ([.li .r6 0, Impl.SlhDsa.PPC64LE.Thash4.mov .r7 .r10, Impl.SlhDsa.PPC64LE.Thash4.mov .r8 .r21] :
        List Instr))) fun _ _ => True := by
  rcases hA with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The subtree's root to the subtree roots. -/
theorem ct_root (hr : Agree P [.r19, .r25]) :
    RelCT isa P (.block (([.lsr .d .r10 .r25 (s p.a)] : List Instr) ++ mulN (⟨p.n, p.len⟩ : Layout).n .r10 .r11 ++
      ([.add .r10 .r10 .r19] : List Instr) ++
      copyWords .r10 Layout.oRoots .r19 Layout.oN ((⟨p.n, p.len⟩ : Layout).n / 8))) fun _ _ => True := by
  rcases hA with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The next subtree. -/
theorem ct_nextSub (hr : Agree P []) :
    RelCT isa P (.block (([.addi .r25 .r25 (2 ^ s p.a)] : List Instr) ++ movV .r10 (2 ^ p.a) ++
      ([.sub .r9 .r25 .r10] : List Instr))) fun _ _ => True := by
  rcases hA with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;>
    simp only [ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The tree's index, its signature zeroed, the first subtree. -/
theorem ct_tree0 (hr : Agree P [.r19, .r23, .r24]) :
    RelCT isa P (.seq (.block ([.lsl .r9 .r23 3, .add .r9 .r9 .r19, .load .d .r21 .r9 Layout.oFidx] : List Instr))
      (.seq (zeroLoop .r24 ((p.a + 1) * (⟨p.n, p.len⟩ : Layout).n / 8)) (.block ([.li .r25 0] : List Instr))))
      fun _ _ => True := by
  rcases hA with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The subtree roots to the nodes, and the parameters and arguments of
`levels` above the subtrees. -/
theorem ct_top (hr : Agree P [.r19, .r24, .r27]) :
    RelCT isa P (.block (copyWords .r19 Layout.oN .r19 Layout.oRoots (2 ^ (p.a - s p.a) * (⟨p.n, p.len⟩ : Layout).n / 8) ++
      ([.addi .r10 .r24 ((⟨p.n, p.len⟩ : Layout).n + s p.a * (⟨p.n, p.len⟩ : Layout).n)] : List Instr) ++
      Impl.SlhDsa.PPC64LE.Tree.setParams (.imm 0) (.reg .r27) (.imm 3) (.reg .r20) ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19] : List Instr) ++ lea .r4 .r19 Layout.oN ++
      movV .r5 (2 ^ (p.a - s p.a)) ++
      ([.li .r6 (s p.a), Impl.SlhDsa.PPC64LE.Thash4.mov .r7 .r10,
        Impl.SlhDsa.PPC64LE.Thash4.mov .r8 .r21] : List Instr))) fun _ _ => True := by
  rcases hA with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

/-- The tree's root to lane 0 of the lanes `B`. -/
theorem ct_rootB (hr : Agree P [.r19, .r23]) :
    RelCT isa P (.block (([Impl.SlhDsa.PPC64LE.Thash4.mov .r10 .r23] : List Instr) ++
      mulN (⟨p.n, p.len⟩ : Layout).n .r10 .r11 ++ ([.add .r10 .r10 .r19] : List Instr) ++
      copyWords .r10 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff) .r19 (rootOff p.a)
        ((⟨p.n, p.len⟩ : Layout).n / 8))) fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hl, hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The next tree. -/
theorem ct_nextTree (hr : Agree P []) :
    RelCT isa P (.block (([.addi .r24 .r24 ((p.a + 1) * (⟨p.n, p.len⟩ : Layout).n)] : List Instr) ++
      movV .r10 (2 ^ p.a) ++ ([.add .r27 .r27 .r10, .addi .r23 .r23 1, .subi .r9 .r23 p.k] : List Instr)))
      fun _ _ => True := by
  rcases hA with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn, ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- The fields of `T_k`'s address. -/
theorem ct_pkFields (hr : Agree P [.r19]) :
    RelCT isa P (.block (setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
      setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
      setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
      setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0)) fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The public key to `oMsg`. -/
theorem ct_pkCopy (hr : Agree P [.r19]) :
    RelCT isa P (.block (copyWords .r19 Layout.oMsg .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff)
      ((⟨p.n, p.len⟩ : Layout).n / 8))) fun _ _ => True := by
  have hl := hz.len
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

omit hz hA in
/-- The epilogue. -/
theorem ct_epi (hr : Agree P [.r19]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.restoreRegs 2 saved)) fun _ _ => True :=
  taintR _ hr (by taint_decide)

end

end VG.Proof.SlhDsa.PPC64LE.Fors
