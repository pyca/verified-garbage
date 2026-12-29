module

public import VerifiedGarbage.Impl.Scrub.X86_64.ClearAll
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubVclear
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.ScrubChunks
import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset

/-!
# The cleanup as one shared function (x86-64)

`scrubAllShared` is a `Scrubber`: `clearAll` runs `scrubTail` from the state
its call leaves, 8 bytes further down, and all it leaves of the function's stack
is its return address, an unknown that two runs with the same trace take alike
(`tailRunClearAll`).
-/

@[expose] public section

open VG.Impl.Scrub.X86_64

namespace VG.X86_64.Scrub

open VG.X86_64 VG.X86_64.Residue

/-- The return of the shared cleanup gives the state that a cleanup in the
caller's own code would. -/
theorem finState_ret (v : VecLevel) {ps gs : List Reg} (hp : .rsp ∉ ps) (hg : .rsp ∉ gs) (m' : Mem)
    (U' : Nat → BitVec 64) (u : State) :
    (finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp) =
      finState v 64 xregs ps gs m' U' u .avx := by
  have h : ((finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp)).gpr =
      (finState v 64 xregs ps gs m' U' u .avx).gpr := by
    funext r
    by_cases hr : r = .rsp
    · subst hr
      rw [finState_gpr hp hg (by decide)]
      simp [State.setReg]
    · simp only [finState, clearedG, State.setReg, hr, ↓reduceIte, clearedP_gpr, (clearedH_keep v _).1]
      simp only [clearedV, State.callEntry_gpr u hr, State.callEntry_gpr u (show Reg.rax ≠ .rsp by decide)]
  generalize hF : finState v 64 xregs ps gs m' U' u .avx = F at h ⊢
  have e : (finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp) =
      { F with gpr := ((finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp)).gpr } := by
    subst hF
    unfold finState clearedP
    cases v <;> split <;> rfl
  rw [e, h]

/-- What `retFix rb` does after a cleanup that left `rax`. -/
theorem retFix_run (v : VecLevel) {rb : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) {ps gs : List Reg} (hax : .rax ∉ gs)
    (m' : Mem) (U' : Nat → BitVec 64) (u : State) :
    execBlock isa (retFix rb) (finState v 64 xregs ps gs m' U' u .avx) =
      some (finState v rb xregs ps gs m' U' u .avx, []) := by
  unfold finState
  generalize ({ clearedP ps (clearedH v (clearedV v xregs u)) with
    mem := m', mxcsr := fixMx .avx u.mxcsr, unknowns := U' } : State) = X
  have h64 : retVal 64 (u.gpr .rax) = u.gpr .rax := rfl
  rw [h64]
  generalize u.gpr .rax = a
  rcases hrb with rfl | rfl | rfl
  · rw [show retFix 0 = [Reg.rax].map zeroR from rfl, execBlock_gprs _ (by simp)]
    simp only [clearedG, State.setReg, retVal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true, State.mk.injEq]
    funext r; by_cases hr : r = .rax
    · subst hr; simp [hax]
    · simp [hr]
  · rw [show retFix 32 = [.mov32 .rax (.reg .rax)] from rfl]
    simp only [execBlock, isa, reduceExec, readSrc32, Option.map_some, reduceAddrs, srcAddrs,
      List.map_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
    simp only [clearedG, State.setReg32, State.setReg, hax, ↓reduceIte, State.mk.injEq, and_true]
    funext r; by_cases hr : r = .rax
    · subst hr; simp [hax, retVal]
    · simp [hr]
  · rfl

/-- The `a` bytes below a return address end where the `n = a + 8` below the
caller's stack pointer do. -/
theorem below_ret {p : Addr} {a n : Nat} (h : a + 8 = n) : p - 8 - BitVec.ofNat 64 a = p - BitVec.ofNat 64 n := by
  subst h
  rw [BitVec.ofNat_add]
  bv_omega

theorem sub_ret {p x : Addr} {a n : Nat} (h : a + 8 = n) :
    x - (p - 8) = x - (p - BitVec.ofNat 64 n) - BitVec.ofNat 64 a := by
  rw [← below_ret h]
  generalize p - 8 = q
  generalize BitVec.ofNat 64 a = b
  bv_omega

/-- `clearAll`'s `TailRun`, with `retFix` after it. -/
theorem tailRunClearAll (v : VecLevel) {rb n : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) {ps gs : List Reg} {ks cs : List Nat}
    {nm : String} (hcs : cs.sum + 8 = n) (hst : n + 8 < 2 ^ 64) (hv : ∀ b ∈ cs, 0 < b ∧ b < 4096 ∧ b % 8 = 0)
    (ht : TailOk 64 xregs ps gs ks) :
    TailRun (.seq (.call nm (scrubTail v 64 xregs ps gs ks cs .avx)) (.block (retFix rb))) v .avx rb ps gs n
      (fun p => ([.addr (p - 8)] : List Leak) ++ tailTr v gs ks cs (p - 8) .avx ++ ([.addr (p - 8)] : List Leak))
      (fun U k => U (k + wipeK cs + mxK .avx + 1)) (fun p x => (x - (p - 8)).toNat < 8 ∨ WCov ks cs (p - 8) x)
      (fun p U m => tailMem .avx ks cs (p - 8) (fun k => U (k + 1)) (m.writeW (p - 8) (U 0))) where
  run u hl := by
    have hsp : .rsp ∉ ps := fun h => absurd (ht.psOk _ h) (by decide)
    have hsg : .rsp ∉ gs := fun h => absurd (ht.gsOk _ h) (by decide)
    have hax : .rax ∉ gs := fun h => absurd (ht.gsOk _ h) (by decide)
    have h8 : (u.gpr .rsp - 8).toNat = (u.gpr .rsp).toNat - 8 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]; rfl
    obtain ⟨m', e, hm⟩ := tail_run (lm := loopMin) (f := .avx) v 64 cs ht u.callEntry hv
      (by rw [State.callEntry_rsp, h8]; omega) (by rw [State.callEntry_rsp]; exact fun h => absurd h (by decide))
    rw [State.callEntry_rsp] at e hm
    refine ⟨m', ?_, hm⟩
    have hg : (finState v 64 xregs ps gs m' (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx)) u.callEntry
        .avx).gpr .rsp = u.gpr .rsp - 8 := by
      rw [finState_gpr hsp hsg (by decide), State.callEntry_rsp]
    have hr : isa.ret u.callEntry (finState v 64 xregs ps gs m' (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx))
        u.callEntry .avx) = some (finState v 64 xregs ps gs m'
          (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx)) u .avx) := by
      show ret _ _ = _
      unfold ret
      rw [hg, State.callEntry_rsp, finState_other.1, ite_eq_left, BitVec.sub_add_cancel, finState_ret v hsp hsg]
      refine ⟨rfl, Mem.readW_congr fun i hi => ?_⟩
      rw [hm]
      refine tailMem_frame .avx ks cs _ _ _ (fun h => absurd h (by decide)) _ fun r hr' => ?_
      simp only [List.mem_singleton] at hr'
      subst hr'
      refine slot_not_below (by omega) ?_
      simp only [Region.Contains]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Nat.reduceDiv] at hi; omega
    have ec := Exec.seq (Exec.call (name := nm) (call_callEntry u) e hr) (.block (retFix_run v hrb hax m' _ u))
    have htr : ∀ t, (isa.callAddrs u).map Leak.addr ++ t ++
        (isa.retAddrs (finState v 64 xregs ps gs m' (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx)) u.callEntry
          .avx)).map Leak.addr = [.addr (u.gpr .rsp - 8)] ++ t ++ [.addr (u.gpr .rsp - 8)] := by
      intro t
      show [Leak.addr (u.gpr .rsp - 8)] ++ t ++ [Leak.addr ((finState v 64 xregs ps gs m' _ u.callEntry .avx).gpr .rsp)] = _
      rw [hg]
    rw [htr, List.append_nil] at ec
    exact ec
  frame p U m x hl h := by
    refine (tailMem_frame .avx ks cs _ _ _ (fun h' => absurd h' (by decide)) x fun r hr' => ?_).trans
      (writeW_out8 _ (ret_not_out (by omega) (by omega) h))
    simp only [List.mem_singleton] at hr'
    subst hr'
    rw [below_ret hcs]
    intro hc
    refine h ?_
    simp only [Region.Contains] at hc ⊢
    omega
  congr p U m₁ m₂ x _ h := by
    refine tailMem_congr _ _ _ _ _ x fun hw => ?_
    by_cases hs : (x - (p - 8)).toNat < 8
    · simp only [Mem.writeW, Mem.write, Nat.reduceDiv, hs, ite_true]
    · exact writeW_congr8 _ _ x (h fun h' => h'.elim hs hw)

/-- What `clearAll` of `n` bytes needs. -/
def clearAllSide (n rb : Nat) : Bool :=
  decide (n + 8 < 2 ^ 64) && (clearAllCs n).sum + 8 == n &&
  (clearAllCs n).all (fun b => decide (0 < b ∧ b < 4096 ∧ b % 8 = 0)) && (rb == 0 || rb == 32 || rb == 64)

theorem scrubAllShared_spSafe {v : VecLevel} {rb n : Nat} {c : Prog isa}
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (scrubAllShared v rb n c).all (fun i => !isa.writesSp i) = true := by
  refine kSeq_spSafe _ ?_
  have := scrubWith_spSafe (c := .block []) v 64 xregs (psOf (wipeKs (clearAllCs n))) (gsAll (wipeKs (clearAllCs n))) (wipeKs (clearAllCs n)) (clearAllCs n) (f := .avx) (lm := loopMin)
    (psOf_ok _) (gsAll_ok _) rfl
  simp only [scrubWith, Code.all, Bool.and_eq_true] at this
  simp only [clearAll, Code.all, Bool.and_eq_true]
  refine ⟨h, this.2, ?_⟩
  unfold retFix
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem scrubAllShared_fp {v : VecLevel} {rb n : Nat} {c : Prog isa} (h : noFp c = true) :
    noFp (.seq c (.seq (clearAll v n) (.block (retFix rb)))) = true := by
  have := scrubWith_fp (c := .block []) v 64 xregs (psOf (wipeKs (clearAllCs n))) (gsAll (wipeKs (clearAllCs n))) (wipeKs (clearAllCs n)) (clearAllCs n) (f := .avx) (lm := loopMin)
    (psOf_ok _) (gsAll_ok _) rfl
  unfold noFp at h this ⊢
  simp only [scrubWith, Code.all, Bool.and_eq_true] at this
  simp only [clearAll, Code.all, Bool.and_eq_true]
  refine ⟨h, this.2, ?_⟩
  unfold retFix
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem scrubAllShared_depth {v : VecLevel} {rb n : Nat} {c : Prog isa} (hn : (clearAllCs n).sum + 8 = n)
    (hd : c.x86_64Depth ≤ n) :
    (scrubAllShared v rb n c).x86_64Depth ≤ n ∧ UpperLock.inames (scrubAllShared v rb n c) = UpperLock.inames c := by
  obtain ⟨h₁, h₂⟩ := kSeq_depth (.seq c (.seq (clearAll v n) (.block (retFix rb)))) (kRegsOf c)
  unfold scrubAllShared
  rw [h₁, h₂]
  simp only [clearAll, scrubTail, Code.x86_64Depth, UpperLock.inames, mxFix, (wipe_depth _ _ _ _ _).1,
    (wipe_depth _ _ _ _ _).2, List.append_nil]
  exact ⟨by omega, trivial⟩

/-- `scrubAllShared` is a `Scrubber`. -/
theorem scrubber_shared (v : VecLevel) {rb n : Nat} (hs : clearAllSide n rb = true) :
    Scrubber v rb n (scrubAllShared v rb n) := by
  simp only [clearAllSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hs
  have hcv' : ∀ b ∈ clearAllCs n, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  refine ⟨?_, scrubAllShared_spSafe, scrubAllShared_depth hcs⟩
  intro A hA sig pre post wa leak c h hpost hsp hd hlv hmx hin hfp hb
  subst hb
  let ks := wipeKs (clearAllCs n)
  have ht : ∀ r, TailOk r xregs (psOf ks) (gsAll ks) ks := fun _ =>
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := psOf_ok ks
      gsOk := gsAll_ok ks
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll ks → q ∉ psOf ks → ∀ i ∈ instrs c, Taint.clobbers i q = false :=
    fun q hq hg hp => ((gsAll_cover ks q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have hlv' : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hlv) i hi
  have key := Verified.scrubTl (f := .avx) hA h (SpSafe.of_all hsp) hd hst hlv' (fun _ => hmx)
    (by omega) hpost (fun s₁ s₂ _ _ _ _ _ _ _ _ _ _ _ _ x hx hn => by
      refine absurd ?_ hn
      by_cases h8 : (x - (s₁.gpr .rsp - 8)).toNat < 8
      · exact .inl h8
      · right
        show WCov (wipeKs (clearAllCs n)) _ _ _
        rw [wipeKs_eq]
        refine wcov_all (fun b hb => (hcv' b hb).2.2) ?_
        simp only [Region.Contains] at hx ⊢
        rw [below_ret hcs]
        refine Nat.lt_of_not_le fun hle => h8 ?_
        have ha : (BitVec.ofNat 64 (clearAllCs n).sum).toNat = (clearAllCs n).sum := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hst, hcs])]
        rw [sub_ret hcs, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; exact hle), ha]
        omega_using [hx, hcs])
    (tailRunClearAll v (nm := clearAllName v n) (by omega) hcs hst hcv' (ht 64)) (ht _) hgk
  exact VerifiedScrubbed.kSeq key.1 (key.2 hin) (fun ty _ h => by cases ty <;> cases h) hpost (scrubAllShared_fp hfp)

end VG.X86_64.Scrub
