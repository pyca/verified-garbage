module

public import VerifiedGarbage.Proof.ChaCha20.AArch64.Neon4.Setup
public import VerifiedGarbage.Proof.ChaCha20.AArch64.Rows6.Rounds
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.PlainSimp


/-! ## ChaCha20.AArch64.Rows6.Setup -/

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Rows6
open VG VG.AArch64 VG.Impl.ChaCha20.AArch64.Rows6
open VG.Spec.ChaCha20 (Word stateAt)
abbrev LoadSame := VG.Proof.ChaCha20.AArch64.Neon4.LoadSame

/-- A loaded vector's lane, including the per-block counter offset. -/
def input (s : State) (k : Fin 24) (j : Nat) : Word :=
  let w := s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4) + 4 * j)) 32
  if k.val % 4 = 3 ∧ j = 0 then w + BitVec.ofNat 32 (k.val / 4) else w

theorem input_same {s s' : State} (h : LoadSame s s') (k : Fin 24) (j : Nat) :
    input s' k j = input s k j := by rw [input, h.mem, h.gpr _ (by decide)]; rfl

theorem vword_read16 (m : Mem) (a : Addr) (j : Nat) (hj : j < 4) :
    vword (m.read a 16) j = m.readW (a + BitVec.ofNat 64 (4 * j)) 32 := by
  rw [read16, vword_ofVWords _ _ _ _ hj]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem inputRowInto_ok (s : State) (k : Fin 24) (d : VReg)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4) :
    WP isa (.block (inputRowInto k d)) s fun u =>
      (∀ j, j < 4 → vword (u.v d) j = input s k j) ∧
      (∀ r, r ≠ d → u.v r = s.v r) ∧ LoadSame s u := by
  have ha : 16 * (k.val % 4) % 16 = 0 ∧ 16 * (k.val % 4) < 4096 * 16 := by omega_using []
  change InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 48) 4 at hctr
  have hb : k.val / 4 < 4096 := by omega_using []
  unfold inputRowInto
  split
  · rename_i hk
    apply WP.of_runBlock
    simp (config := {decide := true}) only [List.cons_append, List.nil_append, runBlock_cons, exec, addr,
      ha, ite_true, State.load, State.setV, hin, Option.bind_some, Option.map_some,
      isa, runStep_some]
    simp (config := {decide := true}) only [hctr, ite_true, Option.map_some, runStep_some,
      runBlock_cons, runBlock_nil, exec, hb, VOp.eval, State.read, Size.bits,
      State.write, State.setV, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
      Option.some.injEq, exists_eq_left']
    refine ⟨fun j hj => ?_, fun r hr => ?_, fun r hr => ?_,rfl,rfl,rfl,rfl⟩
    · rw [VG.Proof.ChaCha20.AArch64.Neon4.vword_insert _ _ (i := 0) (by decide) hj]
      simp only [input, hk, Nat.reduceMul, true_and]
      by_cases hj0 : j = 0
      · subst j; simp only [ite_true, Nat.mul_zero, Nat.add_zero]
        rfl
      · simp only [hj0, ite_false]
        rw [vword_read16 _ _ j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
    · simp only [hr, ite_false]
    · simp only [hr, ite_false]
  · rename_i hk
    apply WP.of_runBlock
    simp only [List.append_nil, runBlock_cons, runBlock_nil, exec, addr,
      ha, and_self, ite_true, State.load, State.setV, hin, Option.bind_some, Option.map_some,
      isa, runStep_some, Option.some.injEq, exists_eq_left']
    refine ⟨fun j hj => ?_,fun r hr => ?_,fun r hr => ?_,rfl,rfl,rfl,rfl⟩
    · rw [vword_read16 _ _ j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [input, hk, false_and, ite_false]
    · exact RegUpd.v_setV_of_ne _ _ hr
    · rfl
structure Loaded (s₀ : State) (ks : List (Fin 24)) (s : State) : Prop where
  words : ∀ k ∈ ks, ∀ j, j < 4 → vword (s.v (vreg k)) j = input s₀ k j
  same : LoadSame s₀ s

theorem setupRow_ok {s₀ s : State} {ks : List (Fin 24)} (h : Loaded s₀ ks s) (k : Fin 24)
    (hin : ∀ k : Fin 24, InRegions (s₀.rd ++ s₀.wr)
      (s₀.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .x0 + 48) 4) :
    WP isa (.block (setupRow k)) s (Loaded s₀ (k :: ks)) := by
  have hi : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16 := by
    rw [h.same.rd,h.same.wr,h.same.gpr _ (by decide)]; exact hin k
  have hc : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4 := by
    rw [h.same.rd,h.same.wr,h.same.gpr _ (by decide)]; exact hctr
  refine (inputRowInto_ok s k (vreg k) hi hc).mono fun u ⟨hw,hv,hs⟩ => ?_
  refine ⟨fun l hl j hj => ?_, h.same.trans hs⟩
  by_cases e : l = k
  · subst e; rw [hw j hj,input_same h.same]
  · rw [hv _ (fun he => e ((vreg_inj l k).mp he))]
    exact h.words l ((List.mem_cons.mp hl).resolve_left e) j hj

theorem setupList_ok (ks : List (Fin 24)) {s₀ s : State} {done : List (Fin 24)}
    (h : Loaded s₀ done s)
    (hin : ∀ k : Fin 24, InRegions (s₀.rd ++ s₀.wr)
      (s₀.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .x0 + 48) 4) :
    WP isa (.block (ks.flatMap setupRow)) s fun u =>
      (∀ k ∈ ks ++ done, ∀ j, j < 4 → vword (u.v (vreg k)) j = input s₀ k j) ∧ LoadSame s₀ u := by
  induction ks generalizing s done with
  | nil => exact WP.block_nil ⟨h.words,h.same⟩
  | cons k ks ih =>
    refine WP.block_append ((setupRow_ok h k hin hctr).mono fun _ h' => ?_)
    exact (ih h').mono fun _ ⟨hw,hs⟩ => ⟨fun l hl j hj => hw l (by simpa [List.mem_append,
      List.mem_cons,or_assoc,or_left_comm,or_comm] using hl) j hj,hs⟩

theorem setup_words (s : State)
    (hin : ∀ k : Fin 24, InRegions (s.rd ++ s.wr)
      (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4) :
    WP isa (.block setup) s fun u =>
      (∀ k : Fin 24, ∀ j, j < 4 → vword (u.v (vreg k)) j = input s k j) ∧
      LoadSame s u ∧ u.v .v30 = VG.Impl.ChaCha20.AArch64.Neon4.rol8Table := by
  rw [setup]
  refine WP.block_append ((setupList_ok (List.finRange 24) (done := [])
    ⟨(fun _ h => by cases h),VG.Proof.ChaCha20.AArch64.Neon4.LoadSame.refl s⟩ hin hctr).mono fun a ⟨hw,hs⟩ => ?_)
  refine (VG.Proof.ChaCha20.AArch64.Neon4.setupTable_ok a).mono fun u ⟨ht,hv,has⟩ => ⟨?_,hs.trans has,ht⟩
  intro k j hj
  rw [hv (vreg k) (vreg_ne30 k), hw k (by simp) j hj]

theorem input_ctr (s : State) (k : Fin 24) (j : Nat) (hj : j < 4) :
    input s k j = (pack (fun b => ctr (stateAt s.mem (s.gpr .x0)) b) j)[k] := by
  rw [pack_get]
  simp only [Nat.mod_eq_of_lt hj, ctr, Vector.getElem_set, stateAt, Vector.getElem_ofFn]
  have he : (12 = 4 * (k.val % 4) + j) ↔ (k.val % 4 = 3 ∧ j = 0) := by omega_using [hj]
  have hoff : 16 * (k.val % 4) + 4 * j = 4 * (4 * (k.val % 4) + j) := by omega_using []
  simp only [input, he, hoff]
  split
  · rename_i h
    rcases h with ⟨hrow,hj0⟩
    simp only [hrow,hj0]
  · rfl

theorem setup_ok (s : State)
    (hin : ∀ k : Fin 24, InRegions (s.rd ++ s.wr)
      (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4) :
    WP isa (.block setup) s fun u =>
      Holds (pack (fun b => ctr (stateAt s.mem (s.gpr .x0)) b)) u ∧
      LoadSame s u ∧ u.v .v30 = VG.Impl.ChaCha20.AArch64.Neon4.rol8Table := by
  refine (setup_words s hin hctr).mono fun u ⟨hu,hs,ht⟩ => ⟨?_,hs,ht⟩
  intro k j hj
  exact (hu k j hj).trans (input_ctr s k j hj)

end VG.Proof.ChaCha20.AArch64.Rows6

end

/-! ### `ChaCha20.AArch64.Rows6.Add`, which only this module used -/

section

/-! Feed the original input into the six row-oriented round results. -/

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Rows6
open VG VG.AArch64 VG.Impl.ChaCha20.AArch64.Rows6
open VG.Spec.ChaCha20 (Word)

theorem addRow_ok (s : State) (k : Fin 24)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4) :
    WP isa (.block (addRow k)) s fun u =>
      (∀ j, j < 4 → vword (u.v (vreg k)) j = vword (s.v (vreg k)) j + input s k j) ∧
      (∀ r, r ≠ vreg k → r ≠ .v31 → u.v r = s.v r) ∧ LoadSame s u := by
  apply WP.block_append
  refine (inputRowInto_ok s k .v31 hin hctr).mono fun a ⟨hw,hv,hs⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons,runBlock_nil,exec,VOp.eval,isa,runStep_some,
    Option.map_some,Option.some.injEq,exists_eq_left']
  refine ⟨fun j hj => ?_,fun r hr h31 => ?_,?_,hs.mem,hs.rd,hs.wr,hs.sp⟩
  · rw [RegUpd.v_setV_self,vword_map2 _ _ _ hj,hv _ (vreg_ne k),hw j hj]
  · rw [RegUpd.v_setV_of_ne _ _ hr,hv r h31]
  · intro r hr
    exact hs.gpr r hr

structure Added (s₀ : State) (done : List (Fin 24)) (s : State) : Prop where
  words : ∀ k : Fin 24, ∀ j, j < 4 → vword (s.v (vreg k)) j =
    vword (s₀.v (vreg k)) j + if k ∈ done then input s₀ k j else 0
  same : LoadSame s₀ s

theorem addList_ok (ks : List (Fin 24)) (hn : ks.Nodup) {s₀ s : State} {done : List (Fin 24)}
    (h : Added s₀ done s) (hf : ∀ k ∈ ks, k ∉ done)
    (hin : ∀ k : Fin 24, InRegions (s₀.rd ++ s₀.wr)
      (s₀.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .x0 + 48) 4) :
    WP isa (.block (ks.flatMap addRow)) s (Added s₀ (ks ++ done)) := by
  induction ks generalizing s done with
  | nil => exact WP.block_nil h
  | cons k ks ih =>
    have hi : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16 := by
      rw [h.same.rd,h.same.wr,h.same.gpr _ (by decide)]; exact hin k
    have hc : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4 := by
      rw [h.same.rd,h.same.wr,h.same.gpr _ (by decide)]; exact hctr
    apply WP.block_append
    refine (addRow_ok s k hi hc).mono fun a ⟨hw,hv,hs⟩ => ?_
    have h' : Added s₀ (k :: done) a := by
      refine ⟨fun l j hj => ?_,h.same.trans hs⟩
      by_cases he : l = k
      · subst l
        rw [hw j hj,h.words k j hj,input_same h.same]
        simp [hf k (List.mem_cons_self ..)]
      · rw [hv _ (fun e => he ((vreg_inj l k).mp e)) (vreg_ne l),h.words l j hj]
        simp only [List.mem_cons,he,false_or]
    have hf' : ∀ l ∈ ks, l ∉ k :: done := by
      intro l hl
      simp only [List.mem_cons,not_or]
      exact ⟨fun he => (List.nodup_cons.mp hn).1 (he ▸ hl),hf l (List.mem_cons_of_mem _ hl)⟩
    refine (ih (List.nodup_cons.mp hn).2 h' hf').mono fun u hu => ?_
    refine ⟨fun l j hj => ?_,hu.same⟩
    simpa only [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using hu.words l j hj

end VG.Proof.ChaCha20.AArch64.Rows6

end

end

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Rows6
open VG VG.AArch64 VG.Impl.ChaCha20.AArch64.Rows6

/-- Add a common state row without rereading it for each block. -/
theorem cachedAdd_ok {s₀ s : State} {done : List (Fin 24)} (h : Added s₀ done s)
    (k : Fin 24) (hk : k ∉ done)
    (hc : ∀ j, j < 4 → vword (s.v .v31) j = input s₀ k j) :
    WP isa (.block [.vop (.add .s4 (vreg k) (vreg k) .v31)]) s fun u =>
      Added s₀ (k :: done) u ∧ u.v .v31 = s.v .v31 := by
  apply WP.of_runBlock
  simp only [runBlock_cons,runBlock_nil,exec,VOp.eval,isa,runStep_some,
    Option.map_some,Option.some.injEq,exists_eq_left']
  refine ⟨⟨fun l j hj => ?_,⟨h.same.gpr,h.same.mem,h.same.rd,h.same.wr,h.same.sp⟩⟩,?_⟩
  · by_cases he : l = k
    · subst l
      rw [RegUpd.v_setV_self,vword_map2 _ _ _ hj,h.words k j hj,hc j hj]
      simp only [hk,ite_false,List.mem_cons_self,ite_true]
      exact congrArg (fun x => x + input s₀ k j) (BitVec.add_zero _)
    · rw [RegUpd.v_setV_of_ne _ _ (fun e => he ((vreg_inj l k).mp e)),h.words l j hj]
      simp only [List.mem_cons,he,false_or]
  · exact RegUpd.v_setV_of_ne _ _ (Ne.symm (vreg_ne k))

theorem cachedAdds_ok (ks : List (Fin 24)) (hn : ks.Nodup) {s₀ s : State}
    {done : List (Fin 24)} (h : Added s₀ done s) (hf : ∀ k ∈ ks, k ∉ done)
    (hc : ∀ k ∈ ks, ∀ j, j < 4 → vword (s.v .v31) j = input s₀ k j) :
    WP isa (.block (ks.map fun k => Instr.vop (.add .s4 (vreg k) (vreg k) .v31))) s
      (Added s₀ (ks ++ done)) := by
  induction ks generalizing s done with
  | nil => exact WP.block_nil h
  | cons k ks ih =>
    change WP isa (.block (([Instr.vop (.add .s4 (vreg k) (vreg k) .v31)] : List Instr) ++
      ks.map fun k => Instr.vop (.add .s4 (vreg k) (vreg k) .v31))) s _
    apply WP.block_append
    refine (cachedAdd_ok h k (hf _ (List.mem_cons_self ..))
      (hc _ (List.mem_cons_self ..))).mono
      fun a ⟨ha,hcache⟩ => ?_
    refine (ih (List.nodup_cons.mp hn).2 ha (fun l hl => ?_)
      (fun l hl j hj => by rw [hcache]; exact hc l (List.mem_cons_of_mem _ hl) j hj)).mono
      fun u hu => ?_
    · simp only [List.mem_cons,not_or]
      exact ⟨fun he => (List.nodup_cons.mp hn).1 (he ▸ hl),hf l (List.mem_cons_of_mem _ hl)⟩
    · refine ⟨fun l j hj => ?_,hu.same⟩
      simpa only [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using hu.words l j hj

def rowKeys (r : Fin 4) : List (Fin 24) := (List.finRange 6).map (fun b => row b r)

theorem rowKeys_nodup (r : Fin 4) : (rowKeys r).Nodup := by
  exact (by decide +kernel : ∀ r : Fin 4, (rowKeys r).Nodup) r

theorem rowKeys_mod (r : Fin 4) (k : Fin 24) (hk : k ∈ rowKeys r) : k.val % 4 = r.val := by
  exact (by decide +kernel : ∀ r : Fin 4, ∀ k : Fin 24, k ∈ rowKeys r → k.val % 4 = r.val) r k hk

theorem cachedFeedRow_ok (r : Fin 3) {s₀ s : State} {done : List (Fin 24)}
    (h : Added s₀ done s) (hf : ∀ k ∈ rowKeys ⟨r.val, by omega_using []⟩, k ∉ done)
    (hin : ∀ k : Fin 24, InRegions (s₀.rd ++ s₀.wr)
      (s₀.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .x0 + 48) 4) :
    WP isa (.block (cachedFeedRow r)) s (Added s₀ (rowKeys ⟨r.val, by omega_using []⟩ ++ done)) := by
  let k : Fin 24 := ⟨r.val, by omega_using []⟩
  have hm : k.val % 4 = r.val := Nat.mod_eq_of_lt (by change r.val < 4; omega_using [])
  have hi : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16 := by
    rw [h.same.rd,h.same.wr,h.same.gpr _ (by decide)]; exact hin k
  have hc : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4 := by
    rw [h.same.rd,h.same.wr,h.same.gpr _ (by decide)]; exact hctr
  have he : cachedFeedRow r = inputRowInto k .v31 ++
      ((rowKeys ⟨r.val, by omega_using []⟩).map fun l => Instr.vop (.add .s4 (vreg l) (vreg l) .v31)) := by
    simp only [cachedFeedRow,inputRowInto,hm,show ¬r.val = 3 by omega_using [],ite_false,
      List.append_nil,rowKeys,List.map_map]
    rfl
  rw [he]
  apply WP.block_append
  refine (inputRowInto_ok s k .v31 hi hc).mono fun a ⟨hw,hv,hs⟩ => ?_
  have ha : Added s₀ done a := ⟨fun l j hj => by rw [hv _ (vreg_ne l)]; exact h.words l j hj,
    h.same.trans hs⟩
  refine cachedAdds_ok _ (rowKeys_nodup _) ha hf ?_
  intro l hl j hj
  rw [hw j hj,input_same h.same]
  simp only [input,hm,rowKeys_mod _ l hl,show ¬(r.val = 3 ∧ j = 0) by omega_using [],ite_false]

theorem feedForward_ok (s : State)
    (hin : ∀ k : Fin 24, InRegions (s.rd ++ s.wr)
      (s.gpr .x0 + BitVec.ofNat 64 (16 * (k.val % 4))) 16)
    (hctr : InRegions (s.rd ++ s.wr) (s.gpr .x0 + 48) 4) :
    WP isa (.block feedForward) s fun u =>
      (∀ k : Fin 24, ∀ j, j < 4 → vword (u.v (vreg k)) j =
        vword (s.v (vreg k)) j + input s k j) ∧ LoadSame s u := by
  have h : Added s [] s := ⟨fun _ _ _ => by simp,
    VG.Proof.ChaCha20.AArch64.Neon4.LoadSame.refl s⟩
  unfold feedForward
  rw [List.append_assoc,List.append_assoc]
  apply WP.block_append
  refine (cachedFeedRow_ok 0 h (fun _ _ h => by cases h) hin hctr).mono fun a ha => ?_
  apply WP.block_append
  refine (cachedFeedRow_ok 1 ha (by decide +kernel) hin hctr).mono fun b hb => ?_
  apply WP.block_append
  refine (cachedFeedRow_ok 2 hb (by decide +kernel) hin hctr).mono fun c hc => ?_
  change WP isa (.block ((rowKeys 3).flatMap addRow)) c _
  refine (addList_ok (rowKeys 3) (rowKeys_nodup 3) hc (by decide +kernel) hin hctr).mono
    fun u hu => ⟨?_,hu.same⟩
  intro k j hj
  have hall : k ∈ rowKeys 3 ++ (rowKeys 2 ++ (rowKeys 1 ++ (rowKeys 0 ++ []))) := by
    exact (by decide +kernel : ∀ k : Fin 24,
      k ∈ rowKeys 3 ++ (rowKeys 2 ++ (rowKeys 1 ++ (rowKeys 0 ++ [])))) k
  have hw := hu.words k j hj
  change vword (u.v (vreg k)) j = vword (s.v (vreg k)) j +
    if k ∈ rowKeys 3 ++ (rowKeys 2 ++ (rowKeys 1 ++ (rowKeys 0 ++ []))) then input s k j else 0 at hw
  simpa only [hall,ite_true] using hw

end VG.Proof.ChaCha20.AArch64.Rows6
