module

public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
public import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd

/-!
# Functions with the shared cleanup (PPC64LE)

`sharedScrubbedAll` is the theorem a registration binds for a function that
uses the stack: in a frame record (`Impl.Frame.PPC64LE.framed`), followed by
a call of the shared cleanup
(`Impl.Scrub.PPC64LE.scrubAllShared`): it clears every volatile register and
`n` bytes of stack, which may be more than the function's code uses, but not
more than its contract allows.

`clearAll_run` runs the shared function in its caller's frame, and
`clearTail_run` the frame around it, whose memory (`clearM`) is what
`Verified.scrubOfRun` needs it to be: unchanged outside the `n` bytes, and a
function of the stack pointer and the unknowns in all of them but the frame's
header.
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE VG.Impl.StackScratch.PPC64LE

namespace VG.PPC64LE.Scrub

theorem clearAll_wf : Clear.all.WF := ⟨fun _ => rfl, by decide⟩

/-! ## The shared function's run -/

/-- The trace of `clearAll`'s loop from `r12 = q + 64 j`, with `64 (k + 1)`
bytes left. -/
def clearLoopTr (q : Addr) (j : Nat) : Nat → List Leak
  | 0 => storesTr (q + BitVec.ofNat 64 (64 * j)) 0 8 ++ [.branch false]
  | k + 1 => storesTr (q + BitVec.ofNat 64 (64 * j)) 0 8 ++ .branch true :: clearLoopTr q (j + 1) k

/-- One turn of the loop zeroes 64 bytes. -/
theorem clearStep_run (q : Addr) (B : Nat) (hB : B < 2 ^ 15) (hqB : q.toNat + B ≤ 2 ^ 64) (j k : Nat) (u : State)
    (hj : 64 * j + 64 ≤ B) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = q + BitVec.ofNat 64 (64 * j))
    (h5 : u.gpr .r5 = BitVec.ofNat 64 (64 * (k + 1))) (hw : ⟨q, B⟩ ∈ u.wr) :
    execBlock isa clearStep u = some ({ u with
      gpr := fun r => if r = .r5 then BitVec.ofNat 64 (64 * k)
        else if r = .r12 then q + BitVec.ofNat 64 (64 * (j + 1)) else u.gpr r
      mem := zeroOn q (64 * j) (64 * (j + 1)) u.mem }, storesTr (q + BitVec.ofNat 64 (64 * j)) 0 8) := by
  have hm : zeroOn (q + BitVec.ofNat 64 (64 * j)) (8 * 0) (8 * (0 + 8)) u.mem =
      zeroOn q (64 * j) (64 * (j + 1)) u.mem := by
    funext x
    have e := off_lt x q (64 * j) 64 (by omega_using [hj, hB])
    simp only [zeroOn]
    generalize (x - (q + BitVec.ofNat 64 (64 * j))).toNat = r at e ⊢
    generalize (x - q).toNat = d at e ⊢
    repeat' split
    all_goals first | (exfalso; omega) | rfl
  rw [clearStep, execBlock_append, storesAt_run q (64 * j) B hB hqB 8 0 u (by omega_using [hj]) h0 h12 hw, hm]
  simp only [Option.bind_some, execBlock, isa, exec_addi (show Reg.r12 ≠ .r0 by decide) (show 64 < 2 ^ 15 by decide),
    exec_subi (show Reg.r5 ≠ .r0 by decide) (show 64 ≤ 2 ^ 15 by decide), Option.map_some, addrs, List.map_nil,
    List.append_nil]
  simp only [State.write, h12, h5, reduceCtorEq, ite_false, Option.some.injEq, Prod.mk.injEq, and_true]
  cases u
  simp only [State.mk.injEq, and_true]
  funext r
  by_cases h : r = .r5
  · simp only [h, ite_true]; bv_omega
  · by_cases h' : r = .r12
    · simp only [h', reduceCtorEq, ite_false, ite_true]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    · simp only [h, h', ite_false]

/-- `clearAll`'s loop zeroes the rest of the region at `q`. -/
theorem clearLoop_run (q : Addr) (B : Nat) (hB : B < 2 ^ 15) (hqB : q.toNat + B ≤ 2 ^ 64) :
    ∀ (k j : Nat) (u : State), 64 * (j + k + 1) ≤ B → u.gpr .r0 = 0 →
      u.gpr .r12 = q + BitVec.ofNat 64 (64 * j) → u.gpr .r5 = BitVec.ofNat 64 (64 * (k + 1)) → ⟨q, B⟩ ∈ u.wr →
      ∃ g : Reg → BitVec 64, (∀ r, r ≠ .r5 → r ≠ .r12 → g r = u.gpr r) ∧
        Exec isa (.loop (.block clearStep) (.nonzero .d .r5)) u (clearLoopTr q j k)
          { u with gpr := g, mem := zeroOn q (64 * j) (64 * (j + k + 1)) u.mem }
  | 0, j, u, hk, h0, h12, h5, hw => by
    have h := clearStep_run q B hB hqB j 0 u (by omega_using [hk]) h0 h12 h5 hw
    refine ⟨_, fun r h₁ h₂ => ?_, .loopExit (.block h) ?_⟩
    · simp only [h₁, h₂, ite_false]
    · simp only [eval, State.read, ite_true]; rfl
  | k + 1, j, u, hk, h0, h12, h5, hw => by
    have h := clearStep_run q B hB hqB j (k + 1) u (by omega_using [hk]) h0 h12 h5 hw
    generalize hu₁ : ({ u with
      gpr := fun r => if r = .r5 then BitVec.ofNat 64 (64 * (k + 1))
        else if r = .r12 then q + BitVec.ofNat 64 (64 * (j + 1)) else u.gpr r
      mem := zeroOn q (64 * j) (64 * (j + 1)) u.mem } : State) = u₁ at h
    have g5 : u₁.gpr .r5 = BitVec.ofNat 64 (64 * (k + 1)) := by rw [← hu₁]; rfl
    obtain ⟨g, hg, e⟩ := clearLoop_run q B hB hqB k (j + 1) u₁ (by omega_using [hk]) (by rw [← hu₁]; exact h0)
      (by rw [← hu₁]; rfl) g5 (by rw [← hu₁]; exact hw)
    have hc : isa.eval (.nonzero .d .r5) u₁ = some true := by
      simp only [eval, State.read, g5, Option.some.injEq, bne_iff_ne, ne_eq]
      intro h'
      have := congrArg BitVec.toNat h'
      rw [show Size.d.bits = 64 from rfl, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, hB])] at this
      simp at this
    refine ⟨g, fun r h₁ h₂ => ?_, ?_⟩
    · rw [hg r h₁ h₂, ← hu₁]; simp only [h₁, h₂, ite_false]
    · have e' := Exec.loopNext (.block h) hc e
      have hm : zeroOn q (64 * (j + 1)) (64 * (j + 1 + k + 1)) u₁.mem = zeroOn q (64 * j) (64 * (j + (k + 1) + 1)) u.mem := by
        rw [← hu₁]; funext x
        simp only [zeroOn]
        generalize (x - q).toNat = d
        repeat' split
        all_goals first | (exfalso; omega) | rfl
      rw [hm] at e'
      rw [← hu₁] at e'
      exact e'

/-- The trace of `clearBlocks`'s loop from `r12 = q + 128 j`, with `k + 1`
blocks left. -/
def clearBlockTr (q : Addr) (j : Nat) : Nat → List Leak
  | 0 => zeroBlocksTr q j 1 ++ [.branch false]
  | k + 1 => zeroBlocksTr q j 1 ++ .branch true :: clearBlockTr q (j + 1) k

/-- One turn of the loop zeroes one block. -/
theorem clearBlock_run (q : Addr) (B : Nat) (hB : B < 2 ^ 15) (hqB : q.toNat + B ≤ 2 ^ 64) (j k M : Nat) (u : State)
    (hj : 128 * (j + 1) + 128 ≤ B) (hM : 128 ≤ M) (h0 : u.gpr .r0 = 0)
    (h12 : u.gpr .r12 = q + BitVec.ofNat 64 (128 * j)) (h5 : u.gpr .r5 = BitVec.ofNat 64 M)
    (h6 : u.gpr .r6 = BitVec.ofNat 64 (k + 1)) (hw : ⟨q, B⟩ ∈ u.wr) :
    execBlock isa clearBlock u = some ({ u with
      gpr := fun r => if r = .r6 then BitVec.ofNat 64 k else if r = .r5 then BitVec.ofNat 64 (M - 128)
        else if r = .r12 then q + BitVec.ofNat 64 (128 * (j + 1)) else u.gpr r
      mem := zeroOn q (blockOff q 1 + 128 * j) (blockOff q 1 + 128 * (j + 1)) u.mem }, zeroBlocksTr q j 1) := by
  rw [clearBlock, execBlock_append, zeroBlocks_run q B hqB hB 1 j u hj h0 h12 hw]
  simp only [Option.bind_some, execBlock, isa, exec_subi (show Reg.r5 ≠ .r0 by decide) (show 128 ≤ 2 ^ 15 by decide),
    exec_subi (show Reg.r6 ≠ .r0 by decide) (show 1 ≤ 2 ^ 15 by decide), Option.map_some, addrs, List.map_nil,
    List.append_nil]
  simp only [State.write, h5, h6, reduceCtorEq, ite_false, Option.some.injEq, Prod.mk.injEq, and_true]
  cases u
  simp only [State.mk.injEq, and_true]
  funext r
  by_cases h : r = .r6
  · simp only [h, ite_true]; bv_omega
  · by_cases h' : r = .r5
    · simp only [h', reduceCtorEq, ite_false, ite_true]; bv_omega
    · simp only [h, h', ite_false]

/-- `clearBlocks`'s loop zeroes `k + 1` blocks. -/
theorem clearBlockLoop_run (q : Addr) (B : Nat) (hB : B < 2 ^ 15) (hqB : q.toNat + B ≤ 2 ^ 64) :
    ∀ (k j M : Nat) (u : State), 128 * (j + k + 1) + 128 ≤ B → 128 * (k + 1) ≤ M → u.gpr .r0 = 0 →
      u.gpr .r12 = q + BitVec.ofNat 64 (128 * j) → u.gpr .r5 = BitVec.ofNat 64 M →
      u.gpr .r6 = BitVec.ofNat 64 (k + 1) → ⟨q, B⟩ ∈ u.wr →
      ∃ g : Reg → BitVec 64, (∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r12 → g r = u.gpr r) ∧
        g .r12 = q + BitVec.ofNat 64 (128 * (j + k + 1)) ∧ g .r5 = BitVec.ofNat 64 (M - 128 * (k + 1)) ∧
        Exec isa (.loop (.block clearBlock) (.nonzero .d .r6)) u (clearBlockTr q j k)
          { u with
            gpr := g, mem := zeroOn q (blockOff q 1 + 128 * j) (blockOff q 1 + 128 * (j + k + 1)) u.mem }
  | 0, j, M, u, hk, hM, h0, h12, h5, h6, hw => by
    have h := clearBlock_run q B hB hqB j 0 M u (by omega_using [hk]) (by omega_using [hM]) h0 h12 h5 h6 hw
    refine ⟨_, fun r h₁ h₂ h₃ => ?_, ?_, ?_, .loopExit (.block h) ?_⟩
    · simp only [h₁, h₂, h₃, ite_false]
    · rfl
    · rfl
    · simp only [eval, State.read, ite_true]; rfl
  | k + 1, j, M, u, hk, hM, h0, h12, h5, h6, hw => by
    have h := clearBlock_run q B hB hqB j (k + 1) M u (by omega_using [hk]) (by omega_using [hM]) h0 h12 h5 h6 hw
    generalize hu₁ : ({ u with
      gpr := fun r => if r = .r6 then BitVec.ofNat 64 (k + 1) else if r = .r5 then BitVec.ofNat 64 (M - 128)
        else if r = .r12 then q + BitVec.ofNat 64 (128 * (j + 1)) else u.gpr r
      mem := zeroOn q (blockOff q 1 + 128 * j) (blockOff q 1 + 128 * (j + 1)) u.mem } : State) = u₁ at h
    have g6 : u₁.gpr .r6 = BitVec.ofNat 64 (k + 1) := by rw [← hu₁]; rfl
    obtain ⟨g, hg, g12, g5, e⟩ := clearBlockLoop_run q B hB hqB k (j + 1) (M - 128) u₁ (by omega_using [hk])
      (by omega_using [hM]) (by rw [← hu₁]; exact h0) (by rw [← hu₁]; rfl) (by rw [← hu₁]; rfl) g6
      (by rw [← hu₁]; exact hw)
    have hc : isa.eval (.nonzero .d .r6) u₁ = some true := by
      simp only [eval, State.read, g6, Option.some.injEq, bne_iff_ne, ne_eq]
      intro h'
      have := congrArg BitVec.toNat h'
      rw [show Size.d.bits = 64 from rfl, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, hB])] at this
      simp at this
    refine ⟨g, fun r h₁ h₂ h₃ => ?_, ?_, ?_, ?_⟩
    · rw [hg r h₁ h₂ h₃, ← hu₁]; simp only [h₁, h₂, h₃, ite_false]
    · rw [g12, show j + 1 + k + 1 = j + (k + 1) + 1 by omega_using []]
    · rw [g5, show M - 128 - 128 * (k + 1) = M - 128 * (k + 1 + 1) by omega_using []]
    · have e' := Exec.loopNext (.block h) hc e
      have hm : zeroOn q (blockOff q 1 + 128 * (j + 1)) (blockOff q 1 + 128 * (j + 1 + k + 1)) u₁.mem =
          zeroOn q (blockOff q 1 + 128 * j) (blockOff q 1 + 128 * (j + (k + 1) + 1)) u.mem := by
        rw [← hu₁]; funext x
        simp only [zeroOn]
        generalize (x - q).toNat = d
        repeat' split
        all_goals first | (exfalso; omega) | rfl
      rw [hm] at e'
      rw [← hu₁] at e'
      exact e'

/-- How many times 64 bytes `clearBlocks` moves `r12` on in a region of
`64 (k + 1)`. -/
def blocksEnd (k : Nat) : Nat := if 64 * (k + 1) < 512 then 0 else 2 * ((k + 1) / 2 - 1)

/-- The trace of `clearBlocks` in a region of `64 (k + 1)` bytes at `q`. -/
def clearBlocksTr (q : Addr) (k : Nat) : List Leak :=
  [] ++ if 64 * (k + 1) < 512 then .branch false :: []
    else .branch true :: (storesTr (q + BitVec.ofNat 64 0) 0 16 ++ clearBlockTr q 0 ((k + 1) / 2 - 2))

/-- `clearBlocks` leaves `64 (k + 1 - blocksEnd k)` bytes of the region to
zero, from `r12` on, and what it zeroed is all before them and none outside
the region: zeroing them too zeroes the region. -/
theorem clearBlocks_run (q : Addr) (k : Nat) (hB : 64 * (k + 1) < 2 ^ 15) (hqB : q.toNat + 64 * (k + 1) ≤ 2 ^ 64)
    (u : State) (h0 : u.gpr .r0 = 0) (h12 : u.gpr .r12 = q) (h5 : u.gpr .r5 = BitVec.ofNat 64 (64 * (k + 1)))
    (hw : ⟨q, 64 * (k + 1)⟩ ∈ u.wr) :
    blocksEnd k ≤ k ∧ ∃ (g : Reg → BitVec 64) (m : Mem), (∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r12 → g r = u.gpr r) ∧
      g .r12 = q + BitVec.ofNat 64 (64 * blocksEnd k) ∧
      g .r5 = BitVec.ofNat 64 (64 * (k - blocksEnd k + 1)) ∧
      zeroOn q (64 * blocksEnd k) (64 * (k + 1)) m = zeroOn q 0 (64 * (k + 1)) u.mem ∧
      Exec isa clearBlocks u (clearBlocksTr q k) { u with gpr := g, mem := m } := by
  have hq0 : q + BitVec.ofNat 64 0 = q := BitVec.add_zero q
  have hsh : ∀ i, i < 64 → (BitVec.ofNat 64 (64 * (k + 1))) >>> i = BitVec.ofNat 64 (64 * (k + 1) / 2 ^ i) := by
    intro i _
    apply BitVec.eq_of_toNat_eq
    have := Nat.div_le_self (64 * (k + 1)) (2 ^ i)
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega_using [hB]), Nat.mod_eq_of_lt (by omega_using [hB, this])]
  have b₁ : execBlock isa [.lsr .d .r6 .r5 9] u = some (u.write .r6 (BitVec.ofNat 64 (64 * (k + 1) / 2 ^ 9)), []) := by
    simp only [execBlock, isa, exec_lsr_d (show 9 < 64 by decide), h5, hsh 9 (by decide), Option.map_some, addrs,
      List.map_nil, List.append_nil]
  by_cases hs : 64 * (k + 1) < 512
  · simp only [blocksEnd, clearBlocksTr, hs, ite_true]
    refine ⟨Nat.zero_le _, _, u.mem, fun r _ h₂ _ => ?_, ?_, ?_, rfl, .seq (.block b₁) (.iteF ?_ (.block rfl))⟩
    · exact RegUpd.gpr_write_of_ne _ _ h₂
    · exact (RegUpd.gpr_write_of_ne u (BitVec.ofNat 64 (64 * (k + 1) / 2 ^ 9)) (show ¬ Reg.r12 = .r6 by decide)).trans (h12.trans hq0.symm)
    · exact (RegUpd.gpr_write_of_ne u (BitVec.ofNat 64 (64 * (k + 1) / 2 ^ 9)) (show ¬ Reg.r5 = .r6 by decide)).trans h5
    · rw [show 64 * (k + 1) / 2 ^ 9 = 0 by omega]
      simp only [eval, State.read, State.write, ite_true]; rfl
  · simp only [blocksEnd, clearBlocksTr, hs, ite_false]
    obtain ⟨K, hK⟩ : ∃ K, (k + 1) / 2 - 2 = K := ⟨_, rfl⟩
    have hK' : (k + 1) / 2 - 1 = K + 1 := by omega
    rw [hK, hK']
    have hb := blockOff_one q
    generalize hu₁ : u.write .r6 (BitVec.ofNat 64 (64 * (k + 1) / 2 ^ 9)) = u₁ at b₁
    have g₁ : ∀ r, r ≠ .r6 → u₁.gpr r = u.gpr r := fun r h => by rw [← hu₁]; exact RegUpd.gpr_write_of_ne _ _ h
    have m₁ : u₁.mem = u.mem := by rw [← hu₁]; rfl
    have w₁ : u₁.wr = u.wr := by rw [← hu₁]; rfl
    have hc : isa.eval (.nonzero .d .r6) u₁ = some true := by
      simp only [eval, State.read, ← hu₁, RegUpd.gpr_write_self, Option.some.injEq, bne_iff_ne, ne_eq]
      intro h'
      have := congrArg BitVec.toNat h'
      rw [show Size.d.bits = 64 from rfl, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      replace this : 64 * (k + 1) / 2 ^ 9 = 0 := this
      omega
    have b₂ := storesAt_run q 0 (64 * (k + 1)) hB hqB 16 0 u₁ (by omega) ((g₁ _ (by decide)).trans h0)
      ((g₁ _ (by decide)).trans (h12.trans hq0.symm)) (w₁ ▸ hw)
    generalize hu₂ : ({ u₁ with mem := zeroOn (q + BitVec.ofNat 64 0) (8 * 0) (8 * (0 + 16)) u₁.mem } : State) = u₂ at b₂
    have g₂ : u₂.gpr = u₁.gpr := by rw [← hu₂]
    have h6 : (BitVec.ofNat 64 (64 * (k + 1) / 2 ^ 7)) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (K + 1) := by
      rw [show 64 * (k + 1) / 2 ^ 7 = K + 1 + 1 by omega]; bv_omega
    generalize hu₃ : u₂.write .r6 (BitVec.ofNat 64 (K + 1)) = u₃
    have b₃ : execBlock isa (stores 0 16 ++ [.lsr .d .r6 .r5 7, .subi .r6 .r6 1]) u₁ =
        some (u₃, storesTr (q + BitVec.ofNat 64 0) 0 16) := by
      rw [execBlock_append, b₂]
      simp only [Option.bind_some, execBlock, isa, exec_lsr_d (show 7 < 64 by decide),
        exec_subi (show Reg.r6 ≠ .r0 by decide) (show 1 ≤ 2 ^ 15 by decide), g₂, g₁ .r5 (by decide), h5,
        hsh 7 (by decide), RegUpd.gpr_write_self, h6, Option.map_some, addrs, List.map_nil, List.append_nil, ← hu₃,
        Option.some.injEq, Prod.mk.injEq, and_true]
      cases u₂; simp only [State.write, State.mk.injEq, and_true]
      funext r; split <;> rfl
    have g₃ : ∀ r, r ≠ .r6 → u₃.gpr r = u.gpr r := fun r h => by
      rw [← hu₃, RegUpd.gpr_write_of_ne _ _ h, g₂, g₁ r h]
    obtain ⟨g, hg, g12, g5, e⟩ := clearBlockLoop_run q (64 * (k + 1)) hB hqB K 0 (64 * (k + 1)) u₃ (by omega)
      (by omega) ((g₃ _ (by decide)).trans h0) ((g₃ _ (by decide)).trans (h12.trans (by rw [Nat.mul_zero, hq0])))
      ((g₃ _ (by decide)).trans h5) (by rw [← hu₃]; exact RegUpd.gpr_write_self ..)
      (by rw [← hu₃, ← hu₂]; exact w₁ ▸ hw)
    refine ⟨by omega, g, zeroOn q (blockOff q 1 + 128 * 0) (blockOff q 1 + 128 * (0 + K + 1)) u₃.mem,
      fun r h₁ h₂ h₃ => (hg r h₁ h₂ h₃).trans (g₃ r h₂), ?_, ?_, ?_, ?_⟩
    · rw [g12, show 128 * (0 + K + 1) = 64 * (2 * (K + 1)) by omega]
    · rw [g5, show 64 * (k + 1) - 128 * (K + 1) = 64 * (k - 2 * (K + 1) + 1) by omega]
    · rw [← hu₃, ← hu₂]
      funext x
      simp only [State.write, m₁, hq0, zeroOn]
      generalize (x - q).toNat = d
      repeat' split
      all_goals first | (exfalso; omega) | rfl
    · have e' := Exec.seq (.block b₁) (.iteT (el := .block []) hc (.seq (.block b₃) e))
      rw [← hu₃, ← hu₂, ← hu₁] at e' ⊢
      exact e'

/-- The registers `clearAll` leaves. -/
def clearG (g : Reg → BitVec 64) : Reg → BitVec 64 := fun r => if r = .r3 ∨ r = .r4 ∨ r ∉ .r0 :: scratchRegs then g r else 0

/-- The trace of `clearAll` in a frame whose region is the `64 (k + 1)` bytes at `q`. -/
def clearAllTr (q : Addr) (k : Nat) : List Leak := 
  [] ++ (clearBlocksTr q k ++ (clearLoopTr q (blocksEnd k) (k - blocksEnd k) ++ ([] ++ ([] ++ []))))

/-- `clearAll`, in its caller's frame, whose region `q` is at `r1 + 32`. -/
theorem clearAll_run (k : Nat) (hk : 64 * (k + 1) < 2 ^ 15) (u : State)
    (hq : (u.sp + 32).toNat + 64 * (k + 1) ≤ 2 ^ 64) (h5 : u.gpr .r5 = BitVec.ofNat 64 (64 * (k + 1)))
    (hw : ⟨u.sp + 32, 64 * (k + 1)⟩ ∈ u.wr) :
    Exec isa clearAll u (clearAllTr (u.sp + 32) k)
      { u with
        gpr := clearG u.gpr, vpr := fun v => if v ∈ vregs then 0 else u.vpr v, ca := false,
        fsr := fun f => if f ∈ fregs then 0 else u.fsr f, mem := zeroOn (u.sp + 32) 0 (64 * (k + 1)) u.mem } := by
  have h₁ : execBlock isa [zeroR .r0, .addSp .r12 32] u =
      some ((u.write .r0 0).write .r12 (u.sp + 32), []) := by
    simp only [execBlock, zeroR, isa, exec, show 32 < 2 ^ 15 by decide,
      ite_true, Option.map_some, addrs, List.map_nil, List.append_nil]
    rfl
  generalize hu₁ : (u.write .r0 0).write .r12 (u.sp + 32) = u₁ at h₁
  have g₁ : ∀ r, r ≠ .r0 → r ≠ .r12 → u₁.gpr r = u.gpr r := fun r a b => by
    rw [← hu₁]; simp only [State.write, a, b, ite_false]
  obtain ⟨hle, g', m, hg', g12, g5, hm, hb⟩ := clearBlocks_run (u.sp + 32) k hk hq u₁ (by rw [← hu₁]; rfl)
    (by rw [← hu₁]; rfl) ((g₁ _ (by decide) (by decide)).trans h5) (by rw [← hu₁]; exact hw)
  obtain ⟨g, hgl, h₂⟩ := clearLoop_run (u.sp + 32) (64 * (k + 1)) hk hq (k - blocksEnd k) (blocksEnd k)
    { u₁ with gpr := g', mem := m } (by omega_using [hle])
    ((hg' _ (by decide) (by decide) (by decide)).trans (by rw [← hu₁]; rfl)) g12 g5
    (by rw [← hu₁]; exact hw)
  have hg : ∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r12 → g r = u₁.gpr r := fun r a b c => (hgl r a c).trans (hg' r a b c)
  rw [show blocksEnd k + (k - blocksEnd k) + 1 = k + 1 by omega_using [hle], hm] at h₂
  generalize hu₂ : ({ u₁ with
    gpr := g, mem := zeroOn (u.sp + 32) 0 (64 * (k + 1)) u₁.mem } : State) = u₂ at h₂
  have h₃ := zeroRs_run clearRegs u₂
  have h₄ := last_run { u₂ with gpr := fun r => if r ∈ clearRegs then 0 else u₂.gpr r } true vregs (fun _ => by
    rw [← hu₂]
    show (if Reg.r0 ∈ clearRegs then 0 else g .r0) = 0
    rw [ite_eq_right (by decide), hg _ (by decide) (by decide) (by decide), ← hu₁]; rfl)
  have h₅ := zeroFs_run fregs { u₂ with
    gpr := fun r => if r ∈ clearRegs then 0 else u₂.gpr r
    vpr := fun v => if v ∈ vregs then 0 else u₂.vpr v, ca := false }
  have e := Exec.seq (.block h₁) (.seq hb (.seq h₂ (.seq (.block h₃) (.seq (.block h₄) (.block h₅)))))
  have es : ({ u₂ with
      gpr := fun r => if r ∈ clearRegs then 0 else u₂.gpr r
      vpr := fun v => if v ∈ vregs then 0 else u₂.vpr v, ca := false
      fsr := fun f => if f ∈ fregs then 0 else u₂.fsr f } : State) = { u with
        gpr := clearG u.gpr, vpr := fun v => if v ∈ vregs then 0 else u.vpr v, ca := false,
        fsr := fun f => if f ∈ fregs then 0 else u.fsr f, mem := zeroOn (u.sp + 32) 0 (64 * (k + 1)) u.mem } := by
    have hr : (fun r => if r ∈ clearRegs then 0 else g r) = clearG u.gpr := by
      funext r
      have hg0 : g .r0 = 0 := by rw [hg _ (by decide) (by decide) (by decide), ← hu₁]; rfl
      by_cases h0 : r = .r0
      · subst h0; simp only [clearG]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hg0
      · by_cases hc : r ∈ clearRegs
        · simp only [clearG, hc, ite_true]
          rw [ite_eq_right]; revert hc; cases r <;> decide
        · have h5 : r ≠ .r5 := fun h => hc (h ▸ by decide)
          have h6 : r ≠ .r6 := fun h => hc (h ▸ by decide)
          have h12 : r ≠ .r12 := fun h => hc (h ▸ by decide)
          simp only [clearG, hc, ite_false]
          rw [hg r h5 h6 h12, g₁ r h0 h12, ite_eq_left]
          revert hc h0; cases r <;> decide
    subst hu₂ hu₁
    simp only [hr]
    rfl
  rw [← es]
  exact e

/-! ## The caller's part -/

/-- The memory after `clearTail` of `n` bytes, from `r1 = p`, the unknowns `U`
and the memory `m`: of the four unknowns the call takes, then the frame's. -/
def clearM (n : Nat) (p : Addr) (U : Nat → BitVec 64) (m : Mem) : Mem :=
  lose (zeroOn (p - BitVec.ofNat 64 n + 32) 0 (n - 32) (chainStores (frameSteps probeStep n) m p))
    (p - BitVec.ofNat 64 n) n (fun i => U (i + 4))

/-- What the cleanup can clear: the bytes of a frame of 32 more than a
multiple of 64 bytes, not zero. -/
def ClearOk (n : Nat) : Prop := n % 64 = 32 ∧ 96 ≤ n ∧ n ≤ frameMax

/-- The trace of `clearTail rb n` from `r1 = p`. -/
def clearTr (n : Nat) (p : Addr) : List Leak :=
  [.addr (p - BitVec.ofNat 64 n)] ++ clearAllTr (p - BitVec.ofNat 64 n + 32) ((n - 32) / 64 - 1)

/-- The run of `clearTail`. -/
theorem clearTail_run {rb n : Nat} (hn : ClearOk n) (u : State) (hs : n ≤ u.sp.toNat) :
    Exec isa (clearTail rb n) u (clearTr n u.sp)
      { finState rb Clear.all u with
        mem := clearM n u.sp u.unknowns u.mem, unknowns := fun i => u.unknowns (i + (4 + n / 4)) } := by
  obtain ⟨h64, h96, hmax⟩ := hn
  unfold frameMax at hmax
  have hp := u.sp.isLt
  have hq : (u.sp - BitVec.ofNat 64 n).toNat = u.sp.toNat - n := toNat_sub_ofNat _ _ hs
  have hq32 : (u.sp - BitVec.ofNat 64 n + 32).toNat = u.sp.toNat - n + 32 := by
    rw [show (32 : Addr) = BitVec.ofNat 64 32 from rfl, toNat_add_ofNat _ _ (by omega_using [hq, h96, hs, hp]), hq]
  obtain ⟨k, hk⟩ : ∃ k, n - 32 = 64 * (k + 1) := ⟨(n - 32) / 64 - 1, by omega_using [h64, h96]⟩
  have hk' : (n - 32) / 64 - 1 = k := by omega_using [hk]
  -- In the frame.
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : State, u₁ = u.write .r4 u.lr := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : State, f = { u₁ with
      sp := u₁.sp - BitVec.ofNat 64 n, mem := chainStores (frameSteps probeStep n) u₁.mem u₁.sp,
      wr := ⟨u₁.sp - BitVec.ofNat 64 n + 32, n - 32⟩ :: u₁.wr } := ⟨_, rfl⟩
  have hpush : isa.push (.alloc n) u₁ = some f := by
    rw [hf]
    simp only [isa, push, show 32 < n by omega_using [h96], show n ≤ frameMax from hmax,
      show n % 16 = 0 by omega_using [h64], show n ≤ u₁.sp.toNat by rw [hu₁]; exact hs, and_self, ite_true]
  obtain ⟨f', hf'⟩ : ∃ f' : State, f' = f.write .r5 (BitVec.ofNat 64 (n - 32)) := ⟨_, rfl⟩
  have hli : execBlock isa [.li .r5 (n - 32)] f = some (f', []) := by
    simp only [execBlock, isa, exec_li (show n - 32 < 2 ^ 15 by omega_using [hmax]), Option.map_some, addrs,
      List.map_nil, List.append_nil, hf']
  obtain ⟨a, ha⟩ : ∃ a, call f' = some a := ⟨_, rfl⟩
  have ha' := ha
  simp only [call, Option.some.injEq] at ha'
  have asp : a.sp = u.sp - BitVec.ofNat 64 n := by rw [← ha', hf', hf, hu₁]; rfl
  have e := clearAll_run k (by omega_using [hk, hmax]) a (by rw [asp, hq32]; omega_using [hk, hs, hp])
    (by rw [← ha', ← hk, hf']; rfl)
    (by rw [asp, ← hk, ← ha', hf', hf, hu₁]; exact List.mem_cons_self)
  generalize hb : ({ a with
    gpr := clearG a.gpr, vpr := fun v => if v ∈ vregs then 0 else a.vpr v, ca := false,
    fsr := fun f => if f ∈ fregs then 0 else a.fsr f,
    mem := zeroOn (a.sp + 32) 0 (64 * (k + 1)) a.mem } : State) = b at e
  have hr : ret a b = some b := by rw [← hb]; simp only [ret, ite_true]
  have ec : Exec isa (.call "vg_clear_all" clearAll) f' _ _ := .call ha e hr
  have hpop : isa.pop (.free n) f b = some { b with
      sp := b.sp + BitVec.ofNat 64 n, wr := b.wr.tail, mem := lose b.mem b.sp n b.unknowns,
      unknowns := fun i => b.unknowns (i + n / 4) } := by
    have h₁ : b.sp = f.sp := by rw [← hb, ← ha', hf']; rfl
    have h₂ : b.wr = f.wr := by rw [← hb, ← ha', hf']; rfl
    have h₃ : f.wr.head? = some ⟨f.sp + 32, n - 32⟩ := by rw [hf]; rfl
    simp only [isa, pop, show 32 < n by omega_using [h96], show n ≤ frameMax from hmax,
      show n % 16 = 0 by omega_using [h64], h₁, h₂, h₃, and_self, ite_true]
  have ef := Exec.frame (M := isa) (i := Instr.alloc n) (j := Instr.free n) hpush (.seq (.block hli) ec) hpop
  generalize hc : ({ b with
      sp := b.sp + BitVec.ofNat 64 n, wr := b.wr.tail, mem := lose b.mem b.sp n b.unknowns,
      unknowns := fun i => b.unknowns (i + n / 4) } : State) = c at ef
  have hl := retFix_run (rb := rb) (({ c with lr := c.gpr .r4 } : State).write .r4 0)
  have eb : execBlock isa (.mtlr .r4 :: zeroR .r4 :: retFix rb) c =
      some ({ finState rb Clear.all u with
        mem := clearM n u.sp u.unknowns u.mem, unknowns := fun i => u.unknowns (i + (4 + n / 4)) }, []) := by
    simp only [execBlock, zeroR, isa, exec_mtlr, exec_li (show 0 < 2 ^ 15 by decide)] at hl ⊢
    rw [show (BitVec.ofNat 64 0) = 0 from rfl, hl]
    simp only [Option.map_some, addrs, List.map_nil, List.append_nil, Option.some.injEq, Prod.mk.injEq, and_true]
    have hg : ∀ r, c.gpr r = clearG a.gpr r := fun r => by rw [← hc, ← hb]
    have ga : ∀ r, r ≠ .r0 → r ≠ .r11 → r ≠ .r12 → r ≠ .r5 → a.gpr r = if r = .r4 then u.lr else u.gpr r := by
      intro r h0 h11 h12 h5
      rw [← ha', hf', hf, hu₁]
      simp only [h0, h11, h12, h5, State.write, ite_false]
    have gr : (fun r => if r = .r3 then fixA rb (c.gpr .r3) else if r = .r4 then 0 else c.gpr r) =
        finG rb Clear.all u.gpr := by
      funext r
      rw [hg, hg]
      cases r <;> simp [finG, Clear.Zeroes, Clear.all, scratchRegs, clearG, ga]
    have g4 : c.gpr .r4 = u.lr := by rw [hg]; simp [clearG, ga]
    have hm : c.mem = clearM n u.sp u.unknowns u.mem := by
      rw [← hc, ← hb, ← ha', hf', hf, hu₁]
      simp only [clearM, State.write, ← hk]
    simp only [State.write, reduceCtorEq, ite_false, g4]
    rw [State.mk.injEq]
    simp only [gr, hm, finState]
    rw [← hc, ← hb, ← ha', hf', hf, hu₁]
    simp only [State.write, List.tail_cons, BitVec.sub_add_cancel, true_and, Clear.all, ite_true]
    refine ⟨rfl, rfl, funext fun i => congrArg _ (by omega), trivial⟩
  have h := Exec.seq (.block (show execBlock isa [.mflr .r4] u = some (u₁, []) by rw [hu₁]; rfl)) (.seq ef (.block eb))
  refine cast ?_ h
  congr 1
  have h1 : u₁.sp = u.sp := by rw [hu₁]; rfl
  simp only [addrs, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    clearTr, asp, h1, hk']

/-- `chainStores` changes no byte outside its steps, each of at least 8 bytes. -/
theorem chainStores_out : ∀ (bs : List Nat) (m : Mem) (p x : Addr), (∀ b ∈ bs, 8 ≤ b) → bs.sum ≤ p.toNat →
    ¬ (p.toNat - bs.sum ≤ x.toNat ∧ x.toNat < p.toNat) → chainStores bs m p x = m x
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, m, p, x, h8, hs, hx => by
    rw [List.sum_cons] at hs hx
    have hb := h8 b List.mem_cons_self
    have hp := p.isLt
    have hq := toNat_sub_ofNat p b (by omega_using [hs])
    simp only [chainStores]
    rw [chainStores_out bs _ _ x (fun b' h => h8 b' (List.mem_cons_of_mem _ h)) (by rw [hq]; omega_using [hs])
      (by rw [hq]; omega_using [hx, hs])]
    refine Mem.write_apply fun h => ?_
    have := (sub_lt_iff (a := p - BitVec.ofNat 64 b) (x := x) (n := 8) (by rw [hq]; omega_using [hp, hs, hb])).mp h
    rw [hq] at this
    omega_using [this, hx, hs, hb]

/-- `chainStores` is a function of each byte. -/
theorem chainStores_congr : ∀ (bs : List Nat) {m₁ m₂ : Mem} (p : Addr) {x : Addr}, m₁ x = m₂ x →
    chainStores bs m₁ p x = chainStores bs m₂ p x
  | [], _, _, _, _, h => h
  | _ :: bs, _, _, _, _, h => chainStores_congr bs _ (write_congr _ h)

theorem clearM_congr {n : Nat} (hn : ClearOk n) (p : Addr) (U : Nat → BitVec 64) (m₁ m₂ : Mem) (x : Addr)
    (hs : n ≤ p.toNat) (h : (p.toNat - n + 32 ≤ x.toNat ∧ x.toNat < p.toNat) ∨ m₁ x = m₂ x) :
    clearM n p U m₁ x = clearM n p U m₂ x := by
  have h96 := hn.2.1
  refine lose_congr _ ?_
  simp only [zeroOn]
  rcases h with h | h
  · have hp := p.isLt
    have hq : (p - BitVec.ofNat 64 n + 32).toNat = p.toNat - n + 32 := by
      rw [show (32 : Addr) = BitVec.ofNat 64 32 from rfl,
        toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat _ _ hs]; omega_using [hp, h96, hs]), toNat_sub_ofNat _ _ hs]
    have hz : (x - (p - BitVec.ofNat 64 n + 32)).toNat < n - 32 :=
      (sub_lt_iff (by omega_using [hq, hs, hp, h96])).mpr (by rw [hq]; omega_using [h.1, h.2, h96, hs])
    simp only [Nat.zero_le, true_and, hz, ite_true]
  · split
    · rfl
    · exact chainStores_congr _ _ h

theorem clearM_out {n : Nat} (hn : ClearOk n) (p : Addr) (U : Nat → BitVec 64) (m : Mem) (x : Addr)
    (hs : n ≤ p.toNat) (h : ¬ (p.toNat - n ≤ x.toNat ∧ x.toNat < p.toNat)) : clearM n p U m x = m x := by
  obtain ⟨h64, h96, -⟩ := hn
  have hp := p.isLt
  have hq := toNat_sub_ofNat p n hs
  have h₁ : ¬ (x - (p - BitVec.ofNat 64 n)).toNat < n := by
    rw [sub_lt_iff (by omega_using [hq, hs, hp])]; rw [hq]; omega_using [h, hs]
  have h₃ : ¬ (0 ≤ (x - (p - BitVec.ofNat 64 n + 32)).toNat ∧ (x - (p - BitVec.ofNat 64 n + 32)).toNat < n - 32) := by
    rintro ⟨-, h'⟩
    have e := (off_lt x (p - BitVec.ofNat 64 n) 32 (n - 32) (by omega_using [h96, hp, hs])).mp
    rw [show (32 : Addr) = BitVec.ofNat 64 32 from rfl] at h'
    have := e h'
    exact h₁ (by omega_using [this, h96])
  simp only [clearM, lose_out _ h₁, zeroOn, h₃, ite_false]
  refine chainStores_out _ _ _ _ (fun b hb => ?_) (by rw [frameSteps_sum]; exact hs) (by rw [frameSteps_sum]; exact h)
  have := frameSteps_page_ge (show n % 16 = 0 by omega_using [h64]) b hb; omega_using [this]

/-- Two runs of verified code, whose frames use at most the `D` bytes of
stack that the cleanup clears, leave memories that agree outside the buffers
and those bytes, as `Verified.scrubOfRun` asks. -/
theorem Verified.agreeWithin {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} {D : Nat}
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hd : c.ppc64leDepth ≤ D) (hcs : D ≤ stack)
    (hsy : ∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      ∀ n ∈ inames c, s₁.syms n = s₂.syms n) :
    ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa stack leak).pre s₁ →
      (sig.contract A pre post wa stack leak).pre s₂ → (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      u₁.unknowns = u₂.unknowns ∧
        ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ¬ (s₁.sp.toNat - D + 32 ≤ x.toNat ∧ x.toNat < s₁.sp.toNat) → u₁.mem x = u₂.mem x := by
  intro s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hun a₁ a₂
  have hD₁ : D ≤ s₁.sp.toNat := by
    rcases (contract_pre_scrub hA h₁).1 with h0 | h0
    · omega_using [h0, hcs]
    · omega_using [h0, hcs]
  have hL : (s₁.sp - BitVec.ofNat 64 D).toNat = s₁.sp.toNat - D := toNat_sub_ofNat _ _ hD₁
  obtain ⟨-, hwr, -, -, -, -, -, hsp, -, hm⟩ := ho
  obtain ⟨-, hU, hA'⟩ := Exec.agreeS (R := s₁.rd ++ s₁.wr) (L := s₁.sp - BitVec.ofNat 64 D)
    (T := s₁.sp) a₁ [] [] a₂ (hsy _ _ hp) hsp hwr hun (fun r hr => .inl (List.mem_append_right _ hr))
    (by rw [hL]; omega_using [hD₁, hd]) (Nat.le_refl _) (fun x hx _ => hm x hx)
    (by rw [List.append_nil, List.append_nil]; exact (h.2.1) _ _ _ _ _ _ h₁ h₂ hp a₁ a₂)
  refine ⟨hU, fun x hx hc => hA' x hx fun hz => hc ?_⟩
  simp only [InZ, hL] at hz; exact hz

/-! ## What the cleanup needs of a registration -/

/-- What `sharedScrubbedAll` needs of code `c` that cleans `n` bytes of stack:
that its frames use no more, that `n` is a size the cleanup takes, that it
calls indirectly only functions of `ts`, and that the result has at most 64
bits. -/
noncomputable def sharedSide (c : Prog isa) (n rb : Nat) (ts : List (String × List FnTable) := []) : Bool :=
  decide (depthK c ≤ n) && n % 64 == 32 && decide (96 ≤ n) && decide (n ≤ frameMax) && decide (rb ≤ 64) &&
    CodeWalk.namesIn (tableFns ts) c

/-- Code keeps what `Clear.all` does not clear: nothing volatile. -/
theorem keeps_all (c : Prog isa) : Clear.all.Keeps c := by
  intro s t u _
  refine ⟨fun r _ hv hz => absurd ?_ hz, fun h => absurd h (by decide), fun v hv => absurd ?_ hv,
    fun h => absurd h (by decide), fun f hf => absurd ?_ hf⟩
  · rcases hv with rfl | hv
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr hv
  · cases v <;> decide
  · cases f <;> decide

/-- The result of code followed by `clearTail`, as ELFv2 requires it. -/
theorem retAbi_shared {A : Abi isa} (hA : ScrubAbi A) {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack n : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hv : ClearOk n)
    (hn : n ≤ stack) :
    RetAbi target (scrubAllShared (sig.retBits A.ptrBits) n c) (sig.contract A pre post wa stack leak) := by
  refine retAbi_of_fixA (rb := sig.retBits A.ptrBits) (fun f hf => retBits_of_retExt hA hf)
    fun _ s t s' hs he => ?_
  cases he with | seq a b =>
  rename_i u _ _
  obtain ⟨_, u', a', ha, -⟩ := h.1 s hs
  obtain ⟨-, rfl⟩ := Exec.det a a'
  have hsp : n ≤ u.sp.toNat := by
    rw [show u.sp = s.sp from ha.2.1]
    rcases (contract_pre_scrub hA hs).1 with h0 | h0
    · omega_using [h0, hn]
    · omega_using [h0, hn]
  rw [(Exec.det b (clearTail_run hv u hsp)).2]
  exact ⟨u.gpr .r3, by simp [finState, finG, Clear.Zeroes, Clear.all, scratchRegs]⟩

/-- The stack the shared cleanup uses, and the functions it calls. -/
theorem depth_scrubAllShared {rb n : Nat} {c : Prog isa} :
    (scrubAllShared rb n c).ppc64leDepth ≤ max c.ppc64leDepth n := by
  simp only [scrubAllShared, clearTail, clearAll, clearBlocks, Code.ppc64leDepth, frameBytes]
  omega_using []

theorem inames_scrubAllShared {rb n : Nat} {c : Prog isa} : inames (scrubAllShared rb n c) = inames c := by
  simp only [scrubAllShared, clearTail, clearAll, clearBlocks, inames, List.append_nil]

/-! ## A contract with more stack -/

/-- A calling convention whose functions may use less stack than they
reserve. -/
structure StackMono (A : Abi isa) : Prop where
  wf : ∀ ws n N s, n ≤ N → A.wf ws N s → A.wf ws n s
  reserved : ∀ ws n N s (r : Region), n ≤ N → A.wf ws N s → (∀ q ∈ A.reserved N s, q.Disjoint r) →
    ∀ q ∈ A.reserved n s, q.Disjoint r

theorem StackMono.abi : StackMono abi where
  wf ws n N s hn h := by
    simp only [VG.PPC64LE.abi] at h ⊢
    split at h <;> cases n <;> cases N <;> simp_all <;> omega_using [h, hn]
  reserved ws n N s r hn h hr := by
    refine resv_mono hn ?_ hr
    rcases abi_wf_stack h with h' | h'
    · omega_using [h']
    · exact Nat.lt_of_le_of_lt h' s.sp.isLt

theorem StackMono.consts {A : Abi isa} (hA : StackMono A) (cs : List (String × List (BitVec 64))) :
    StackMono (A.withConsts cs) := by
  unfold Abi.withConsts
  split
  · exact hA
  · exact hA
  · exact {
      wf := fun ws n N s hn ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨hA.wf ws n N s hn h₁, h₂, h₃, fun t ht =>
        ⟨(h₄ t ht).1, (h₄ t ht).2.1, fun q hq => (hA.reserved ws n N s t hn h₁
          (fun y hy => ((h₄ t ht).2.2 y hy).symm) q hq).symm⟩, h₅⟩
      reserved := fun ws n N s r hn h hr => hA.reserved ws n N s r hn h.1 hr }

theorem StackMono.tables {A : Abi isa} (hA : StackMono A) (sig : Sig) (ts : List (String × List FnTable)) :
    StackMono (A.withTables sig ts) := by
  cases ts with
  | nil => exact hA
  | cons t ts => exact {
      wf := fun ws n N s hn h => ⟨hA.wf ws n N s hn h.1, h.2⟩
      reserved := fun ws n N s r hn h hr => hA.reserved ws n N s r hn h.1 hr }

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {n N : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- A state that satisfies a contract satisfies it with less stack. -/
theorem StackMono.contractPre (hA : StackMono A) (hn : n ≤ N) {s : State} (hs : (sig.contract A pre post wa N leak).pre s) :
    (sig.contract A pre post wa n leak).pre s := by
  simp only [Sig.contract] at hs ⊢
  split at hs
  · exact hs.elim
  · obtain ⟨hwf, hrd, hwr, hpw, hres, h⟩ := hs
    exact ⟨hA.wf _ _ _ s hn hwf, hrd, hwr, hpw,
      fun r hr a ha => hA.reserved _ _ _ s _ hn hwf (fun q hq => hres q hq a ha) r hr, h⟩

/-- Code verified with less stack is verified with more, for a contract that
some state satisfies. -/
theorem StackMono.verified (hA : StackMono A) (hn : n ≤ N) {c : Prog isa}
    (h : Verified target c (sig.contract A pre post wa n leak)) (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) :
    Verified target c (sig.contract A pre post wa N leak) :=
  ⟨fun s hs => h.1 s (hA.contractPre hn hs), fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => h.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (hA.contractPre hn h₁) (hA.contractPre hn h₂), hsat⟩

/-! ## Code followed by the shared cleanup -/

/-- Code `c` followed by the shared cleanup of `m` bytes of stack meets its
contract, with `N ≥ n` bytes of stack, in constant time and returns without
secret residue, if two runs of it leave memories that agree outside the
buffers and what the cleanup wipes (`hag`). -/
theorem VerifiedScrubbed.shared {c : Prog isa} {m : Nat} (hA : ScrubAbi A) (hM : StackMono A)
    (h : Verified target c (sig.contract A pre post wa n leak))
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) (hn : n ≤ N) (hm : m ≤ N)
    (hc : ClearOk m) (hrb : sig.retBits A.ptrBits ≤ 64)
    (hpost : PostOut (sig.contract A pre post wa n leak) (sig.retBits A.ptrBits))
    (hag : ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa N leak).pre s₁ →
      (sig.contract A pre post wa N leak).pre s₂ → (sig.contract A pre post wa N leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      u₁.unknowns = u₂.unknowns ∧
        ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ¬ (s₁.sp.toNat - m + 32 ≤ x.toNat ∧ x.toNat < s₁.sp.toNat) → u₁.mem x = u₂.mem x) :
    VerifiedScrubbed target (scrubAllShared (sig.retBits A.ptrBits) m c) (sig.contract A pre post wa N leak)
      (sig.retBits A.ptrBits) := by
  have hv := hM.verified hn h hsat
  have h' := Verified.scrubOfRun (fun u hu => clearTail_run hc u hu) (clearM_congr hc) (clearM_out hc) hA hv hm clearAll_wf (keeps_all _) hrb
    (fun s u u' hp => hpost s u u' (hM.contractPre hn hp)) hag
  exact ⟨h'.1, h'.2, retAbi_shared hA hv hc hm, Code.fpSafe_of_forall (fun _ => rfl) _⟩

/-- `VerifiedScrubbed.shared` of code that `sharedSide` holds of. -/
theorem VerifiedScrubbed.sharedAll {c : Prog isa} {m : Nat} {ts : List (String × List FnTable)}
    (hA : ScrubAbi A) (hM : StackMono A) (h : Verified target c (sig.contract A pre post wa n leak))
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) (hn : n ≤ N) (hm : m ≤ N)
    (hs : sharedSide c m (sig.retBits A.ptrBits) ts = true)
    (hpost : PostOut (sig.contract A pre post wa n leak) (sig.retBits A.ptrBits))
    (hsy : ∀ s₁ s₂, (sig.contract A pre post wa N leak).pub s₁ s₂ → ∀ f ∈ tableFns ts, s₁.syms f = s₂.syms f) :
    VerifiedScrubbed target (scrubAllShared (sig.retBits A.ptrBits) m c) (sig.contract A pre post wa N leak)
        (sig.retBits A.ptrBits) ∧
      (scrubAllShared (sig.retBits A.ptrBits) m c).ppc64leDepth ≤ N ∧
      ∀ s₁ s₂, (sig.contract A pre post wa N leak).pub s₁ s₂ →
        ∀ f ∈ inames (scrubAllShared (sig.retBits A.ptrBits) m c), s₁.syms f = s₂.syms f := by
  simp only [sharedSide, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, depthK_eq] at hs
  obtain ⟨⟨⟨⟨⟨hd, h64⟩, h96⟩, hmax⟩, hrb⟩, hnm⟩ := hs
  have hsy' : ∀ s₁ s₂, (sig.contract A pre post wa N leak).pub s₁ s₂ → ∀ f ∈ inames c, s₁.syms f = s₂.syms f :=
    fun s₁ s₂ hp f hf => hsy s₁ s₂ hp f (CodeWalk.namesIn_iff.mp hnm f (by rwa [inames_walk]))
  refine ⟨VerifiedScrubbed.shared hA hM h hsat hn hm ⟨h64, h96, hmax⟩ hrb hpost
    (Verified.agreeWithin hA (hM.verified hn h hsat) hd hm hsy'), ?_,
    fun s₁ s₂ hp f hf => hsy' s₁ s₂ hp f (by rwa [inames_scrubAllShared] at hf)⟩
  have := depth_scrubAllShared (rb := sig.retBits A.ptrBits) (c := c) (n := m)
  omega_using [this, hd, hm]

end

/-! ## Leaving a frame's wipe to the shared cleanup -/

/-- A run of `withStackScratchWiped B r w body` is one of `withStackScratch B r body`
but for the wipe: `r3` and what the calling convention preserves are the same,
memory differs at most in the frame, and the trace ends in the wipe's, of the
stack pointer alone. -/
theorem Exec.unwiped {B w : Nat} {r : Reg} {body : Prog isa} (hB : 32 < B ∧ B < 4096) (hw : 8 * w ≤ B - 32)
    {s u : State} {t : List Leak} (e : Exec isa (withStackScratchWiped B r w body) s t u) (hBs : B ≤ s.sp.toNat) :
    ∃ t' u', Exec isa (withStackScratch B r body) s t' u' ∧
      t = t' ++ VG.PPC64LE.wipeTr (s.sp - BitVec.ofNat 64 B + 32) w ∧ (abiPreserved s u → abiPreserved s u') ∧
      u'.gpr .r3 = u.gpr .r3 ∧
      ∀ x, ¬ (s.sp.toNat - B ≤ x.toNat ∧ x.toNat < s.sp.toNat) → u'.mem x = u.mem x := by
  have hp := s.sp.isLt
  have hL : (s.sp - BitVec.ofNat 64 B).toNat = s.sp.toNat - B := toNat_sub_ofNat _ _ hBs
  unfold withStackScratchWiped withStackScratch at e
  cases e with | @frame _ _ _ _ f y _ tb hpu b hpo =>
  cases b with | seq a b =>
  cases b with | seq b c =>
  cases c with | block hwp =>
  rename_i v₁ _ v₂ _ _
  have hfs : f.sp = s.sp - BitVec.ofNat 64 B := by
    simp only [isa, push] at hpu; split at hpu <;> [skip; cases hpu]; cases hpu; rfl
  have hfr : ⟨f.sp + 32, B - 32⟩ ∈ f.wr := by
    simp only [isa, push] at hpu; split at hpu <;> [skip; cases hpu]; cases hpu; exact List.mem_cons_self
  obtain ⟨-, wv₁, pv₁⟩ := Exec.rdwr a
  obtain ⟨-, wv₂, pv₂⟩ := Exec.rdwr b
  have hv : v₂.sp = s.sp - BitVec.ofNat 64 B := (pv₂.trans pv₁).trans hfs
  have hq : (v₂.sp + 32).toNat = s.sp.toNat - B + 32 := by
    rw [hv, show (32 : Addr) = BitVec.ofNat 64 32 from rfl,
      toNat_add_ofNat _ _ (by omega_using [hL, hBs, hp, hB]), hL]
  have hx := wipe_exec (B - 32) v₂ w (by rw [wv₂, wv₁, hv, ← hfs]; exact hfr) (by omega_using [hw])
    (by omega_using [hB]) (by omega_using [hq, hBs, hp, hB])
  rw [hx] at hwp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hwp)
  simp only [isa, pop, wipeRegs, State.write] at hpo
  obtain ⟨hc, hu⟩ := Option.ite_none_right_eq_some.mp hpo
  cases hu
  have hpo' : pop (.free B) f v₂ = some { v₂ with
      sp := v₂.sp + BitVec.ofNat 64 B, wr := v₂.wr.tail, mem := lose v₂.mem v₂.sp B v₂.unknowns,
      unknowns := fun n => v₂.unknowns (n + B / 4) } := by
    simp only [pop]; exact ite_eq_left hc
  refine ⟨_, _, .frame hpu (.seq a b) hpo', ?_, ?_, rfl, ?_⟩
  · rw [hv]; simp [addrs]
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun q hq => ?_, h₂, h₃⟩
    rw [← h₁ q hq]
    cases q <;> first | rfl | (exact absurd hq (by decide))
  · intro x hx
    have hn : ¬ (x - v₂.sp).toNat < B := fun h => hx (by
      have := (sub_lt_iff (a := v₂.sp) (x := x) (n := B) (by rw [hv, hL]; omega_using [hBs, hp])).mp h
      rw [hv, hL] at this; omega_using [this, hBs])
    show lose _ _ _ _ x = lose _ _ _ _ x
    rw [lose_out _ hn, lose_out _ hn]
    simp only [Scrub.zeroOn]
    refine (ite_eq_right_iff.mpr fun h => absurd ?_ hx).symm
    have := (sub_lt_iff (a := v₂.sp + 32) (x := x) (n := 8 * w) (by omega_using [hq, hw, hBs, hp, hB])).mp h.2
    omega_using [this, hq, hw, hBs, hB]

/-- Code verified with a wipe of its frame is verified without it, if its
postcondition reads the memory on return only within the buffers. -/
theorem Verified.unwiped {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {B w : Nat} {r : Reg} {body : Prog isa}
    (hA : ScrubAbi A)
    (h : Verified target (withStackScratchWiped B r w body) (sig.contract A pre post wa stack leak))
    (hB : 32 < B ∧ B < 4096) (hw : 8 * w ≤ B - 32) (hs : B ≤ stack)
    (hpost : PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits)) :
    Verified target (withStackScratch B r body) (sig.contract A pre post wa stack leak) := by
  obtain ⟨hcor, hct, hsat⟩ := h
  have hst : ∀ s, (sig.contract A pre post wa stack leak).pre s → stack ≤ s.sp.toNat := by
    intro s h
    rcases (contract_pre_scrub hA h).1 with h0 | h0
    · omega_using [h0, hs, hB]
    · exact h0
  -- Each run, with the wiped code's.
  have run : ∀ s t u, (sig.contract A pre post wa stack leak).pre s → Exec isa (withStackScratch B r body) s t u →
      ∃ u', Exec isa (withStackScratchWiped B r w body) s (t ++ VG.PPC64LE.wipeTr (s.sp - BitVec.ofNat 64 B + 32) w) u' := by
    intro s t u h e
    obtain ⟨t₁, u₁, e₁, -⟩ := hcor s h
    obtain ⟨t', u', e', rfl, -⟩ := Exec.unwiped hB hw e₁ (Nat.le_trans hs (hst s h))
    obtain ⟨rfl, -⟩ := Exec.det e e'
    exact ⟨_, e₁⟩
  refine ⟨fun s h => ?_, fun s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, e, ha, hq⟩ := hcor s h
    obtain ⟨t', u', e', -, ha', h3, hm⟩ := Exec.unwiped hB hw e (Nat.le_trans hs (hst s h))
    refine ⟨t', u', e', ha' ha, hpost s u u' h hq (fun x ⟨q, hq, hx⟩ => hm x ?_) (by rw [h3])⟩
    exact out_below hs (hst s h) ((contract_pre_scrub hA h).2 q hq (by omega_using [hs, hB])) hx
  · obtain ⟨_, e₁'⟩ := run s₁ t₁ u₁ h₁ e₁
    obtain ⟨_, e₂'⟩ := run s₂ t₂ u₂ h₂ e₂
    have := hct _ _ _ _ _ _ h₁ h₂ hp e₁' e₂'
    rw [contract_pub_sp hA hp] at this
    exact List.append_cancel_right this

/-! ## The theorems a registration binds -/

/-- `r`'s code with the shared cleanup of `m` bytes of stack, in its frame
(`framed`), meets its contract `k'`, the registration's with 56 more bytes of
stack than `N ≥ m`, in constant time and returns without secret residue. -/
theorem sharedScrubbedAll {api : Api} (r : Unscrubbed api target) (m : Nat) {W N rb : Nat} {k' : Contract isa}
    (hpost : PostOut r.contract rb) (hs : sharedSide r.code m rb r.tables = true) (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (N + 56) leak := by ppc_framed_sig)
    (hW : W ≤ N := by first | decide | (dsimp only; decide))
    (hm : m ≤ N := by first | decide | (dsimp only; decide)) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framed (scrubAllShared rb m r.code)) k' rb := by
  obtain ⟨pre, post, leak, e, rfl⟩ := hk'
  have hv := r.verified
  have hF := frameAbiOf r hk
  have hM := (StackMono.abi.consts r.consts).tables api.sig r.tables
  replace hk := words_rabi r hk
  subst hb
  rw [e] at hv hpost
  obtain ⟨h, hd, hsy⟩ := VerifiedScrubbed.sharedAll (ScrubAbi.of r.consts api.sig r.tables) hM hv
    (hF.stackMono hk (Nat.le_add_right _ _) hsat) hW hm hs hpost
    (fun s₁ s₂ hp => tables_pub_syms (contract_pub hp))
  exact framed_keptS hF h hsy hk hd (hF.kept_of_scrubPost hk fun s u u' hp => hpost s u u' (hM.contractPre hW hp)) hsat

/-- `sharedScrubbedAll` of code verified with a wipe of its own frame
(`withStackScratchWiped bytes reg words body`), as emitted without it: the
shared cleanup of `m` bytes of stack clears the frame. -/
theorem sharedScrubbedUnwiped {api : Api} (r : Unscrubbed api target) (m bytes : Nat) (reg : Reg) (words : Nat)
    (body : Prog isa) {W N rb : Nat} {k' : Contract isa}
    (hc : r.code = withStackScratchWiped bytes reg words body) (hpost : PostOut r.contract rb)
    (hs : (decide (32 < bytes) && decide (bytes < 4096) && decide (8 * words ≤ bytes - 32) &&
      sharedSide (withStackScratch bytes reg body) m rb r.tables) = true) (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (N + 56) leak := by ppc_framed_sig)
    (hst : bytes ≤ W := by first | decide | (dsimp only; decide))
    (hW : W ≤ N := by first | decide | (dsimp only; decide))
    (hm : m ≤ N := by first | decide | (dsimp only; decide)) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target
      (Impl.Frame.PPC64LE.framed (scrubAllShared rb m (withStackScratch bytes reg body))) k' rb := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hB₁, hB₂⟩, hw⟩, hs⟩ := hs
  obtain ⟨pre, post, leak, e, e'⟩ := hk'
  have hv := r.verified
  have hp := hpost
  subst hb
  rw [hc, e] at hv
  rw [e] at hp
  have hv' := Verified.unwiped (ScrubAbi.of r.consts api.sig r.tables) hv ⟨hB₁, hB₂⟩ hw hst hp
  have hsp := r.spSafe
  rw [hc] at hsp
  simp only [withStackScratchWiped, withStackScratch, Code.all, Bool.and_eq_true] at hsp
  exact sharedScrubbedAll { r with
      code := withStackScratch bytes reg body
      verified := by rw [e]; exact hv'
      spSafe := by simp only [withStackScratch, Code.all, Bool.and_eq_true]; exact ⟨⟨hsp.1.1, hsp.1.2.1, hsp.1.2.2.1⟩, hsp.2⟩
      written := []
      writtenOk := fun _ _ _ _ _ => trivial } m
    hpost hs hsat ⟨pre, post, leak, e, e'⟩ hW hm rfl hk

/-- `sharedScrubbedAll` of a function of which `k` arguments are on the stack,
all public (`sharedArgsScrubbedAll`), with `argDrop k` more bytes of stack than
the larger of `r`'s and `m`. -/
theorem sharedArgsScrubbedAll {api : Api} {K : Nat → Contract isa} (r : Unscrubbed api target)
    (hl : LocalContract (abi.withTables api.sig r.tables) api.sig K) (m : Nat) {W rb N k : Nat}
    (hpost : PostOut r.contract rb) (hs : sharedSide r.code m rb r.tables = true) (hsat : ∃ s, (K N).pre s)
    (hr : r.contract = K W := by rfl)
    (hW : W + argDrop k ≤ N := by decide) (hm : m + argDrop k ≤ N := by decide)
    (hb : api.sig.retBits 64 = rb := by rfl)
    (hk : k = (api.sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (hpub : stackPub api.sig = true := by decide)
    (ht : tablesFit api.sig.params r.tables = true := by first | decide | (dsimp only; decide)) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framedArgs k (scrubAllShared rb m r.code)) (K N) rb := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + argDrop k := ⟨N - argDrop k, by omega_using [hW]⟩
  have hW := Nat.le_of_add_le_add_right hW
  have hm := Nat.le_of_add_le_add_right hm
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  have hA := ScrubAbi.plain.tables api.sig r.tables
  have hM := StackMono.abi.tables api.sig r.tables
  have hv := r.verified
  subst hb
  rw [hr, hK] at hv hpost
  rw [hK] at hsat ⊢
  obtain ⟨h, hd, hsy⟩ := VerifiedScrubbed.sharedAll hA hM hv
    (hsat.elim fun s h => ⟨s, hM.contractPre (Nat.le_add_right _ _) h⟩) hW hm (by rw [hA.ptrBits]; exact hs)
    (by rw [hA.ptrBits]; exact hpost) (fun s₁ s₂ hp => tables_pub_syms (contract_pub hp))
  rw [hA.ptrBits] at h hd hsy
  exact framedArgs_kept h hloc ht hsy hd hk h0 hk' hpub hsat

end VG.PPC64LE.Scrub
