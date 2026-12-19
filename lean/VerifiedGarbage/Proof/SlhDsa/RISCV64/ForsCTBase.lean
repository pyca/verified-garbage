module

-- separate module: the taint checks of `forsSign`'s blocks, rebuilt only when its blocks change

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsBase
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsBase
public meta import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# SLH-DSA on RISC-V: `forsSign` is constant time, its blocks

The taint analysis checks each block of `forsSign`
(`Impl/SlhDsa/RISCV64/Fors.lean`) from the stack pointer and the registers
both runs agree on, for each `(n, a, k)` of the parameter sets (`AsN`):
`s2` (`scratch`), `s6` (the tree's signature) and the counters `s5`, `s7`,
`s8` and `s9`, as each block needs them. `kp` (`s3`) and the tree's index
(`s4`) are secret: they reach only stores and masks.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsSign

open VG VG.RISCV64 VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.RISCV64

/-- `(n, a, k)` of the parameter sets (SLH-DSA-SHA2-128s's are SHAKE-128s's). -/
def AsN (p : Params) : Prop :=
  (p.n = 16 ∧ p.a = 12 ∧ p.k = 14) ∨ (p.n = 16 ∧ p.a = 6 ∧ p.k = 33) ∨
    (p.n = 24 ∧ p.a = 14 ∧ p.k = 17) ∨ (p.n = 24 ∧ p.a = 8 ∧ p.k = 33) ∨
    (p.n = 32 ∧ p.a = 14 ∧ p.k = 22) ∨ (p.n = 32 ∧ p.a = 9 ∧ p.k = 35)

theorem AsN.as {p : Params} (h : AsN p) : As p := by
  rcases h with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩
  exacts [.inl ⟨h₁, h₂⟩, .inr (.inl ⟨h₁, h₂⟩), .inr (.inr (.inl ⟨h₁, h₂⟩)), .inr (.inr (.inr (.inl ⟨h₁, h₂⟩))),
    .inr (.inr (.inr (.inr (.inl ⟨h₁, h₂⟩)))), .inr (.inr (.inr (.inr (.inr ⟨h₁, h₂⟩))))]

/-- What the checks need of two related states: the same stack pointer and
registers `rs`. -/
abbrev Agree (P : State → State → Prop) (rs : List Reg) : Prop :=
  ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r

section
variable {P : State → State → Prop}

/-- An empty block. -/
theorem ct_nil (hr : Agree P []) : RelCT isa P (.block []) fun _ _ => True :=
  taintR _ hr (by taint_decide)

/-- `s8 ← 0`. -/
theorem ct_li8 (hr : Agree P []) : RelCT isa P (.block [.li .s8 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

/-- The epilogue. -/
theorem ct_epi (hr : Agree P [.s2]) : RelCT isa P (.block (restoreRegs 2 Fors.saved)) fun _ _ => True :=
  taintR _ hr (by taint_decide)

variable {p : Params} (hz : Sz p) (hN : AsN p)
include hz hN

omit hz in
/-- The prologue and the indices. -/
theorem ct_pro (hr : Agree P [.a0, .a1]) :
    RelCT isa P (.seq (.block Fors.pro) (.seq (Fors.indices p.a p.k) (.block [.li .s5 0, .li .s9 0])))
      fun _ _ => True := by
  rcases hN with ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ <;>
    simp only [ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- The lanes for the private key values. -/
theorem ct_lanes (hr : Agree P [.s2, .s7, .s8, .s9]) :
    RelCT isa P (.block (([.add .t2 .s9 .s7, .add .t2 .t2 .s8] : List Instr) ++
      (List.range 4).flatMap (fun k' => Fors.leafAdrs ⟨p.n, p.len⟩ 6 k' ++
        copyWords .s2 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff) .s2 Layout.oSkSeed
          ((⟨p.n, p.len⟩ : Layout).n / 8)))) fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of a call of `thash4` on the lanes `A`. -/
theorem ct_argsA (hr : Agree P [.s2]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (2 * p.n + 32))) fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The capture of the private key values, and the type of the leaves. -/
theorem ct_cap (hr : Agree P [.s2, .s6, .s7, .s8]) :
    RelCT isa P (.block (([.add .t3 .s7 .s8] : List Instr) ++ (List.range 4).flatMap (Fors.captureSk ⟨p.n, p.len⟩) ++
      (List.range 4).flatMap (fun k' => setField .s2 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 3)))
      fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The leaves to the nodes, and the next four. -/
theorem ct_out (hr : Agree P [.s2, .s8]) :
    RelCT isa P (.block (([Thash4.mov .t2 .s8] : List Instr) ++ mulN (⟨p.n, p.len⟩ : Layout).n .t2 .t3 ++ ([.add .t2 .t2 .s2] : List Instr) ++
      lea .t3 .t2 Layout.oN ++
      (List.range 4).flatMap (fun k' =>
        copyWords .t3 ((⟨p.n, p.len⟩ : Layout).n * k') .s2 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff)
          ((⟨p.n, p.len⟩ : Layout).n / 8)) ++
      ([.addi .s8 .s8 4, .addi .t0 .s8 (-((2 ^ Fors.s p.a : Nat) : Int))] : List Instr))) fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hl, hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The parameters and arguments of `levels` for a subtree. -/
theorem ct_sb (hr : Agree P [.s2, .s6, .s7, .s9]) :
    RelCT isa P (.block (([.addi .t2 .s6 (⟨p.n, p.len⟩ : Layout).n, .add .t3 .s9 .s7] : List Instr) ++
      Tree.setParams (.reg .s7) (.reg .t3) (.imm 3) (.reg .s3) ++
      [Thash4.mov .a0 .s2] ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ Fors.s p.a) ++
      ([.li .a3 0, Thash4.mov .a4 .t2, Thash4.mov .a5 .s4] : List Instr))) fun _ _ => True := by
  rcases hN with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The subtree's root to the subtree roots. -/
theorem ct_rc (hr : Agree P [.s2, .s7]) :
    RelCT isa P (.block (([.shift .srl .d .t2 .s7 (Fors.s p.a)] : List Instr) ++ mulN (⟨p.n, p.len⟩ : Layout).n .t2 .t3 ++
      ([.add .t2 .t2 .s2] : List Instr) ++ lea .t3 .t2 Layout.oRoots ++ lea .t4 .s2 Layout.oN ++
      copyWords .t3 0 .t4 0 ((⟨p.n, p.len⟩ : Layout).n / 8))) fun _ _ => True := by
  rcases hN with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The next subtree. -/
theorem ct_subTail (hr : Agree P [.s7]) :
    RelCT isa P (.block (([.addi .s7 .s7 (2 ^ Fors.s p.a)] : List Instr) ++ movV .t2 (2 ^ p.a) ++ ([.sub .t0 .s7 .t2] : List Instr)))
      fun _ _ => True := by
  rcases hN with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;>
    simp only [ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The tree's index, its signature zeroed, the first subtree. -/
theorem ct_tree0 (hr : Agree P [.s2, .s5, .s6]) :
    RelCT isa P (.block (([.shift .sll .d .t0 .s5 3, .add .t0 .t0 .s2, .load .d .s4 .t0 Layout.oFidx] : List Instr) ++
      zeroBytesU .s6 0 ((p.a + 1) * (⟨p.n, p.len⟩ : Layout).n) ++ ([.li .s7 0] : List Instr))) fun _ _ => True := by
  rcases hN with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The subtree roots to the nodes, and the parameters and arguments of
`levels` above the subtrees. -/
theorem ct_top (hr : Agree P [.s2, .s6, .s9]) :
    RelCT isa P (.seq (.block (lea .t3 .s2 Layout.oN ++ lea .t4 .s2 Layout.oRoots ++
        lea .t5 .t3 (2 ^ (p.a - Fors.s p.a) * (⟨p.n, p.len⟩ : Layout).n)))
      (.seq Fors.copyLoopW (.block (([.addi .t2 .s6 ((⟨p.n, p.len⟩ : Layout).n +
          Fors.s p.a * (⟨p.n, p.len⟩ : Layout).n)] : List Instr) ++
        Tree.setParams (.imm 0) (.reg .s9) (.imm 3) (.reg .s3) ++
        [Thash4.mov .a0 .s2] ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ (p.a - Fors.s p.a)) ++
        ([.li .a3 (Fors.s p.a), Thash4.mov .a4 .t2, Thash4.mov .a5 .s4] : List Instr)))))
      fun _ _ => True := by
  rcases hN with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

/-- The tree's root to lane 0 of the lanes `B`. -/
theorem ct_rootB (hr : Agree P [.s2, .s5]) :
    RelCT isa P (.block (([Thash4.mov .t2 .s5] : List Instr) ++ mulN (⟨p.n, p.len⟩ : Layout).n .t2 .t3 ++ ([.add .t2 .t2 .s2] : List Instr) ++
      lea .t3 .t2 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff) ++ lea .t4 .s2 (Fors.rootOff p.a) ++
      copyWords .t3 0 .t4 0 ((⟨p.n, p.len⟩ : Layout).n / 8))) fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ | ⟨hn, ha, -⟩ <;>
    simp only [hl, hn, ha] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The next tree. -/
theorem ct_treeTail (hr : Agree P [.s5, .s6, .s9]) :
    RelCT isa P (.block (lea .t2 .s6 ((p.a + 1) * (⟨p.n, p.len⟩ : Layout).n) ++ [Thash4.mov .s6 .t2] ++
      movV .t2 (2 ^ p.a) ++ ([.add .s9 .s9 .t2, .addi .s5 .s5 1, .addi .t0 .s5 (-(p.k : Int))] : List Instr)))
      fun _ _ => True := by
  rcases hN with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn, ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- The fields of `T_k`'s address. -/
theorem ct_pkFields (hr : Agree P [.s2]) :
    RelCT isa P (.block (lea .t2 .s2 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff) ++ setField .t2 16 4 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0)) fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of `pkFors`' call of `thash` on lane 0 of `B`. -/
theorem ct_argsB (hr : Agree P [.s2]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oB Layout.strideB (p.n + 32 + p.k * p.n)))
      fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ <;>
    simp only [hl, hn, hk] <;> exact taintR _ hr (by taint_decide)

/-- The public key to `oMsg`. -/
theorem ct_pkCopy (hr : Agree P [.s2]) :
    RelCT isa P (.block (lea .t2 .s2 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff) ++
      copyWords .s2 Layout.oMsg .t2 0 ((⟨p.n, p.len⟩ : Layout).n / 8))) fun _ _ => True := by
  have hl := hz.len
  rcases hN with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

end

end VG.Proof.SlhDsa.RISCV64.ForsSign
