module

public import VerifiedGarbage.Proof.ChaCha20.AArch64.Neon4.Rounds
public import VerifiedGarbage.Proof.ChaCha20.AArch64.Neon4.Store
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.ChaCha20.Keystream
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.ChaCha20.AArch64.Neon4.Lit
import VerifiedGarbage.Proof.Framework.Lit


/-! ## ChaCha20.AArch64.Neon4.Transpose -/

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Neon4

open VG VG.AArch64 VG.Impl.ChaCha20.AArch64.Neon4

/-- ZIP's word arrangement, without widening and narrowing its lanes. -/
theorem zip1_s4 (x y : BitVec 128) :
    VPermOp.eval .zip1 .s4 x y = ofVWords (vword x 0) (vword y 0) (vword x 1) (vword y 1) := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.range_succ, List.getD]

theorem zip2_s4 (x y : BitVec 128) :
    VPermOp.eval .zip2 .s4 x y = ofVWords (vword x 2) (vword y 2) (vword x 3) (vword y 3) := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.range_succ, List.getD]

theorem zip1_d2 (x y : BitVec 128) :
    VPermOp.eval .zip1 .d2 x y = ofVWords (vword x 0) (vword x 1) (vword y 0) (vword y 1) := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.range_succ, List.getD]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofVDwords, ofVWords, vdword, vword, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  simp only [Nat.reduceMul, Nat.zero_add]
  by_cases h : i < 64
  · by_cases h' : i < 32
    · simp (disch := omega_arith) only [↓ite_eq_left, decide_eq_true, Bool.true_and]
    · simp (disch := omega_arith) only [↓ite_eq_left, ↓ite_eq_right, decide_eq_true, Bool.true_and]
      congr 1 <;> omega_using [h']
  · by_cases h' : i < 96
    · simp (disch := omega_arith) only [↓ite_eq_left, ↓ite_eq_right, decide_eq_true, Bool.true_and]
      congr 1 <;> omega
    · simp (disch := omega_arith) only [↓ite_eq_right, decide_eq_true, Bool.true_and]
      congr 1 <;> omega_using [h']

theorem zip2_d2 (x y : BitVec 128) :
    VPermOp.eval .zip2 .d2 x y = ofVWords (vword x 2) (vword x 3) (vword y 2) (vword y 3) := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.range_succ, List.getD]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofVDwords, ofVWords, vdword, vword, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  simp only [Nat.reduceMul]
  by_cases h : i < 64
  · by_cases h' : i < 32
    · simp (disch := omega_arith) only [↓ite_eq_left, decide_eq_true, Bool.true_and]
    · simp (disch := omega_arith) only [↓ite_eq_left, ↓ite_eq_right, decide_eq_true, Bool.true_and]
      congr 1 <;> omega_using [h']
  · by_cases h' : i < 96
    · simp (disch := omega_arith) only [↓ite_eq_left, ↓ite_eq_right, decide_eq_true, Bool.true_and]
      congr 1 <;> omega
    · simp (disch := omega_arith) only [↓ite_eq_right, decide_eq_true, Bool.true_and]
      congr 1 <;> omega_using [h']

theorem rowWord_inj (r i j : Fin 4) : rowWord r i = rowWord r j ↔ i = j := by
  simp only [rowWord, Fin.ext_iff]; omega_using []

theorem vreg_scratch (k : Fin 16) :
    vreg k ≠ .v24 ∧ vreg k ≠ .v25 ∧ vreg k ≠ .v26 ∧ vreg k ≠ .v27 :=
  (show ∀ k : Fin 16, vreg k ≠ .v24 ∧ vreg k ≠ .v25 ∧ vreg k ≠ .v26 ∧ vreg k ≠ .v27
    by decide) k

def transposed (s : State) (r j : Fin 4) : BitVec 128 :=
  ofVWords (vword (s.v (vreg (rowWord r 0))) j) (vword (s.v (vreg (rowWord r 1))) j)
    (vword (s.v (vreg (rowWord r 2))) j) (vword (s.v (vreg (rowWord r 3))) j)

structure TPrep (s₀ : State) (r : Fin 4) (s : State) : Prop where
  t24 : s.v .v24 = VPermOp.eval .zip1 .s4 (s₀.v (vreg (rowWord r 0))) (s₀.v (vreg (rowWord r 1)))
  t25 : s.v .v25 = VPermOp.eval .zip2 .s4 (s₀.v (vreg (rowWord r 0))) (s₀.v (vreg (rowWord r 1)))
  t26 : s.v .v26 = VPermOp.eval .zip1 .s4 (s₀.v (vreg (rowWord r 2))) (s₀.v (vreg (rowWord r 3)))
  t27 : s.v .v27 = VPermOp.eval .zip2 .s4 (s₀.v (vreg (rowWord r 2))) (s₀.v (vreg (rowWord r 3)))
  keep : ∀ k : Fin 16, s.v (vreg k) = s₀.v (vreg k)
  same : Same s₀ s

theorem transposePrep_ok (s : State) (r : Fin 4) :
    WP isa (.block (transposePrep (vreg (rowWord r 0)) (vreg (rowWord r 1))
      (vreg (rowWord r 2)) (vreg (rowWord r 3)))) s (TPrep s r) := by
  have hn0 := fun k => (vreg_scratch k).1
  have hn1 := fun k => (vreg_scratch k).2.1
  have hn2 := fun k => (vreg_scratch k).2.2.1
  have hn3 := fun k => (vreg_scratch k).2.2.2
  apply WP.of_runBlock
  simp only [↓reduceIte, transposePrep, runBlock_cons, runBlock_nil,
    reduceExec, reduceVOpEval, isa, runStep_some, Option.map_some, Option.some.injEq,
    exists_eq_left', RegUpd.v_setV, hn0, hn1, hn2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [RegUpd.v_setV]; rfl
  · simp only [RegUpd.v_setV]; rfl
  · simp only [RegUpd.v_setV]; rfl
  · exact RegUpd.v_setV_self _ _ _
  · intro k; simp only [RegUpd.v_setV, hn0, hn1, hn2, hn3, ite_false]
  all_goals simp only [RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV,
    RegUpd.sp_setV]

theorem transposeEnd_ok {s₀ s : State} {r : Fin 4} (h : TPrep s₀ r s) :
    WP isa (.block (transposeEnd (vreg (rowWord r 0)) (vreg (rowWord r 1))
      (vreg (rowWord r 2)) (vreg (rowWord r 3)))) s fun s' =>
      (∀ j : Fin 4, s'.v (vreg (rowWord r j)) = transposed s₀ r j) ∧
      (∀ k : Fin 16, k.val / 4 ≠ r.val → s'.v (vreg k) = s₀.v (vreg k)) ∧ Same s₀ s' := by
  have hn0 := fun k => Ne.symm (vreg_scratch k).1
  have hn1 := fun k => Ne.symm (vreg_scratch k).2.1
  have hn2 := fun k => Ne.symm (vreg_scratch k).2.2.1
  have hn3 := fun k => Ne.symm (vreg_scratch k).2.2.2
  apply WP.of_runBlock
  simp only [transposeEnd, runBlock_cons, runBlock_nil, reduceExec, reduceVOpEval, isa, runStep_some,
    Option.map_some, Option.some.injEq, exists_eq_left', RegUpd.v_setV,
    hn0, hn1, hn2, hn3, ite_false, h.t24, h.t25, h.t26, h.t27]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · simp only [RegUpd.gpr_setV, h.same.gpr]
  · simp only [RegUpd.mem_setV, h.same.mem]
  · simp only [RegUpd.rd_setV, h.same.rd]
  · simp only [RegUpd.wr_setV, h.same.wr]
  · simp only [RegUpd.sp_setV, h.same.sp]
  · intro j
    rcases j with ⟨j, hj⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega_using [hj]) with rfl | rfl | rfl | rfl <;>
      simp only [vreg_inj, rowWord_inj] <;>
      simp (config := {decide := true}) only [Fin.ext_iff,
        ite_true, ite_false, zip1_s4, zip2_s4, zip1_d2, zip2_d2,
        vword_ofVWords_0, vword_ofVWords_1, vword_ofVWords_2, vword_ofVWords_3, transposed]
  · intro k hk
    have hne (j : Fin 4) : k ≠ rowWord r j := by
      intro e; subst k; simp only [rowWord] at hk; omega_using [hk]
    simp only [vreg_inj, hne, ite_false, h.keep]

theorem transpose_ok (s : State) (r : Fin 4) :
    WP isa (.block (transpose (vreg (rowWord r 0)) (vreg (rowWord r 1))
      (vreg (rowWord r 2)) (vreg (rowWord r 3)))) s fun s' =>
      (∀ j : Fin 4, s'.v (vreg (rowWord r j)) = transposed s r j) ∧
      (∀ k : Fin 16, k.val / 4 ≠ r.val → s'.v (vreg k) = s.v (vreg k)) ∧ Same s s' :=
  WP.block_append ((transposePrep_ok s r).mono fun _ h => transposeEnd_ok h)

end VG.Proof.ChaCha20.AArch64.Neon4

end

@[expose] public section

namespace VG.Proof.ChaCha20.AArch64.Neon4

open VG VG.AArch64 VG.Impl.ChaCha20.AArch64.Neon4

/-- One 16-byte row of the final four ChaCha blocks. -/
def output (vs : Nat → CState) (n : Nat) : BitVec 128 :=
  ofVWords ((vs (n / 4))[4 * (n % 4)]'(by omega_using []))
    ((vs (n / 4))[4 * (n % 4) + 1]'(by omega_using []))
    ((vs (n / 4))[4 * (n % 4) + 2]'(by omega_using []))
    ((vs (n / 4))[4 * (n % 4) + 3]'(by omega_using []))

theorem output_slot (vs : Nat → CState) (r j : Fin 4) :
    output vs (slot r j) = ofVWords ((vs j)[rowWord r 0]) ((vs j)[rowWord r 1])
      ((vs j)[rowWord r 2]) ((vs j)[rowWord r 3]) := by
  have hd : slot r j / 4 = j.val := by unfold slot; omega_using []
  have hm : slot r j % 4 = r.val := by unfold slot; omega_using []
  simp only [output, hd, hm, rowWord, Fin.getElem_fin]; rfl

structure Keep (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

theorem Keep.trans {s₀ s₁ s₂ : State} (h : Keep s₀ s₁) (h' : Keep s₁ s₂) : Keep s₀ s₂ :=
  ⟨h'.gpr.trans h.gpr, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.sp.trans h.sp⟩

def rowSlots (r : Fin 4) : List Nat := (List.finRange 4).map (slot r)

/-- Row `r` of the four blocks transposed and XORed with the source (at `x1`,
`q`) into the destination (at `d`, `p`). -/
theorem finishRowForTo_ok (d : Reg) (js : List (Fin 4)) (hj : js.Nodup) {s : State} {m₀ : Mem}
    {q p : Addr} {N : Nat} {vs : Nat → CState} {done : List Nat}
    (r : Fin 4) (hd : DataTo m₀ s.mem q p N (output vs) done) (hq : s.gpr .x1 = q)
    (hp : s.gpr d = p) (halias : q = p ∨ (⟨q, N⟩ : Region).Disjoint ⟨p, N⟩) (hN : N ≤ 2 ^ 64)
    (hv : ∀ i j : Fin 4, vword (s.v (vreg (rowWord r i))) j = (vs j)[rowWord r i])
    (hfresh : ∀ j ∈ js, slot r j ∉ done)
    (hfit : ∀ j ∈ js, 16 * slot r j + 16 ≤ N)
    (hin : ∀ j ∈ js, InRegions (s.rd ++ s.wr) (q + BitVec.ofNat 64 (64 * j + 16 * r)) 16)
    (hout : ∀ j ∈ js, InRegions s.wr (p + BitVec.ofNat 64 (64 * j + 16 * r)) 16) :
    WP isa (.block (finishRowForTo d js r)) s fun s' =>
      DataTo m₀ s'.mem q p N (output vs) (js.map (slot r) ++ done) ∧
      (∀ k : Fin 16, k.val / 4 ≠ r.val → s'.v (vreg k) = s.v (vreg k)) ∧ Keep s s' := by
  apply WP.block_append
  refine (transpose_ok s r).mono fun t ⟨ht, ho, hs⟩ => ?_
  have hd' : DataTo m₀ t.mem q p N (output vs) done := hs.mem ▸ hd
  have hq' : t.gpr .x1 = q := by rw [hs.gpr, hq]
  have hp' : t.gpr d = p := by rw [hs.gpr, hp]
  have hv' : ∀ j : Fin 4, t.v (vreg (rowWord r j)) = output vs (slot r j) := by
    intro j; rw [ht j, transposed, output_slot, hv 0 j, hv 1 j, hv 2 j, hv 3 j]
  have hin' : ∀ j ∈ js, InRegions (t.rd ++ t.wr) (q + BitVec.ofNat 64 (64 * j + 16 * r)) 16 := by
    intro j hjs; rw [hs.rd, hs.wr]; exact hin j hjs
  have hout' : ∀ j ∈ js, InRegions t.wr (p + BitVec.ofNat 64 (64 * j + 16 * r)) 16 := by
    intro j hjs; rw [hs.wr]; exact hout j hjs
  refine (xorListTo_ok d r js hj hd' hq' hp' halias hN hv'
    hfresh hfit hin' hout').mono fun u ⟨hu, hk⟩ => ⟨hu, ?_, ?_⟩
  · intro k hkr; rw [hk.v, ho k hkr]
  · exact ⟨hk.gpr.trans hs.gpr, hk.rd.trans hs.rd, hk.wr.trans hs.wr, hk.sp.trans hs.sp⟩

theorem slot_ne {r t : Fin 4} (hne : r ≠ t) (i j : Fin 4) : slot r i ≠ slot t j := by
  intro e; apply hne; apply Fin.ext; unfold slot at e; omega_using [e]

theorem finishRowsForTo_ok (d : Reg) (js : List (Fin 4)) (hj : js.Nodup) (rs : List (Fin 4))
    (hn : rs.Nodup) {s : State} {m₀ : Mem} {q p : Addr} {N : Nat} {vs : Nat → CState}
    {done : List Nat}
    (hd : DataTo m₀ s.mem q p N (output vs) done) (hq : s.gpr .x1 = q) (hp : s.gpr d = p)
    (halias : q = p ∨ (⟨q, N⟩ : Region).Disjoint ⟨p, N⟩) (hN : N ≤ 2 ^ 64)
    (hv : ∀ r ∈ rs, ∀ i j : Fin 4, vword (s.v (vreg (rowWord r i))) j = (vs j)[rowWord r i])
    (hfresh : ∀ r ∈ rs, ∀ j ∈ js, slot r j ∉ done)
    (hfit : ∀ r : Fin 4, ∀ j ∈ js, 16 * slot r j + 16 ≤ N)
    (hin : ∀ r : Fin 4, ∀ j ∈ js, InRegions (s.rd ++ s.wr) (q + BitVec.ofNat 64 (64 * j + 16 * r)) 16)
    (hout : ∀ r : Fin 4, ∀ j ∈ js, InRegions s.wr (p + BitVec.ofNat 64 (64 * j + 16 * r)) 16) :
    WP isa (.block (rs.flatMap (finishRowForTo d js))) s fun s' =>
      DataTo m₀ s'.mem q p N (output vs) (rs.flatMap (fun r => js.map (slot r)) ++ done) ∧
        Keep s s' := by
  induction rs generalizing s done with
  | nil => exact WP.block_nil ⟨hd, rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
    have hr := (List.nodup_cons.mp hn).1
    apply WP.block_append
    refine (finishRowForTo_ok d js hj r hd hq hp halias hN (hv r (List.mem_cons_self ..))
      (hfresh r (List.mem_cons_self ..)) (hfit r) (hin r) (hout r)).mono fun t ⟨ht, hvkeep, hs⟩ => ?_
    have hq' : t.gpr .x1 = q := by rw [hs.gpr, hq]
    have hp' : t.gpr d = p := by rw [hs.gpr, hp]
    have hv' : ∀ x ∈ rs, ∀ i j : Fin 4,
        vword (t.v (vreg (rowWord x i))) j = (vs j)[rowWord x i] := by
      intro x hx i j
      have hxr : (rowWord x i).val / 4 ≠ r.val := by
        have hxr : x ≠ r := fun e => hr (e ▸ hx)
        simp only [rowWord] at *; omega
      rw [hvkeep _ hxr]; exact hv x (List.mem_cons_of_mem _ hx) i j
    have hfresh' : ∀ x ∈ rs, ∀ j ∈ js, slot x j ∉ js.map (slot r) ++ done := by
      intro x hx j hjs
      simp only [List.mem_append, not_or]
      refine ⟨?_, hfresh x (List.mem_cons_of_mem _ hx) j hjs⟩
      intro hm
      obtain ⟨i, _, he⟩ := List.mem_map.mp hm
      exact slot_ne (fun (e : x = r) => hr (e ▸ hx)) j i he.symm
    have hin' : ∀ x : Fin 4, ∀ j ∈ js,
        InRegions (t.rd ++ t.wr) (q + BitVec.ofNat 64 (64 * j + 16 * x)) 16 := by
      intro x j hjs; rw [hs.rd, hs.wr]; exact hin x j hjs
    have hout' : ∀ x : Fin 4, ∀ j ∈ js, InRegions t.wr (p + BitVec.ofNat 64 (64 * j + 16 * x)) 16 := by
      intro x j hjs; rw [hs.wr]; exact hout x j hjs
    refine (ih (List.nodup_cons.mp hn).2 ht hq' hp' hv' hfresh' hin' hout').mono fun u ⟨hu, hk⟩ =>
      ⟨?_, hs.trans hk⟩
    intro x
    simpa only [DataTo, List.flatMap_cons, List.mem_append, or_assoc, or_left_comm] using hu x

theorem all_slots (n : Fin 16) : n.val ∈ (List.finRange 4).flatMap rowSlots :=
  (show ∀ n : Fin 16, n.val ∈ (List.finRange 4).flatMap rowSlots by decide) n

theorem output_word (vs : Nat → CState) (n : Nat) {e : Nat} (he : e < 4) :
    vword (output vs n) e = (vs (n / 4))[4 * (n % 4) + e]'(by omega_using [he]) := by
  rw [output, vword_ofVWords _ _ _ _ he]
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> rfl

theorem byte_vword (v : BitVec 128) {i : Nat} (_hi : i < 16) :
    v.extractLsb' (8 * i) 8 = (vword v (i / 4)).extractLsb' (8 * (i % 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [vword, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    show 8 * (i % 4) + b < 32 by omega_using [hb]]
  exact congrArg v.getLsbD (by omega_using [])

theorem output_byte (vs : Nat → CState) {k : Nat} (_hk : k < 256) :
    (output vs (k / 16)).extractLsb' (8 * (k % 16)) 8 =
      (VG.Spec.ChaCha20.serialize (vs (k / 64))).getD (k % 64) 0 := by
  rw [byte_vword _ (by omega_using []), output_word _ _ (by omega_using []),
    VG.Proof.ChaCha20.serialize_getD _ (by omega_using [])]
  simp only [show k / 16 / 4 = k / 64 by omega_using [],
    show 4 * (k / 16 % 4) + k % 16 / 4 = k % 64 / 4 by omega_using [],
    show k % 16 % 4 = k % 64 % 4 by omega_using []]

/-- The four blocks' keystream XORed with the 256 bytes of the source (at
`x1`) into the destination (at `d`), which is the source or apart from it. -/
theorem finishBlocksTo_ok (d : Reg) {s : State} {vs : Nat → CState} (h : Holds vs s)
    (halias : s.gpr .x1 = s.gpr d ∨ (⟨s.gpr .x1, 256⟩ : Region).Disjoint ⟨s.gpr d, 256⟩)
    (hin : ∀ r j : Fin 4, InRegions (s.rd ++ s.wr)
      (s.gpr .x1 + BitVec.ofNat 64 (64 * j + 16 * r)) 16)
    (hout : ∀ r j : Fin 4, InRegions s.wr
      (s.gpr d + BitVec.ofNat 64 (64 * j + 16 * r)) 16) :
    WP isa (.block ((List.finRange 4).flatMap (finishRowTo d))) s fun s' =>
      (∀ k < 256, s'.mem (s.gpr d + BitVec.ofNat 64 k) =
        s.mem (s.gpr .x1 + BitVec.ofNat 64 k) ^^^
        (VG.Spec.ChaCha20.serialize (vs (k / 64))).getD (k % 64) 0) ∧
      Frame [⟨s.gpr d, 256⟩] s.mem s'.mem ∧ Keep s s' := by
  refine (finishRowsForTo_ok d (List.finRange 4) (List.nodup_finRange 4) (List.finRange 4)
    (List.nodup_finRange 4) (DataTo.nil s.mem (s.gpr .x1) (s.gpr d) 256 (output vs)) rfl rfl halias
    (by decide) (fun r _ i j => h (rowWord r i) j j.isLt) (fun _ _ _ _ => List.not_mem_nil)
    (fun r j _ => by have := slot_lt r j; omega_using [this]) (fun r j _ => hin r j)
    (fun r j _ => hout r j)).mono fun s' ⟨hd, hs⟩ => ⟨?_, hd.frame, hs⟩
  intro k hk
  rw [hd _, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk] : k < 2 ^ 64),
    ite_eq_left ⟨List.mem_append_left _ (all_slots ⟨k / 16, by omega_using [hk]⟩), hk⟩,
    output_byte vs hk]

/-- `finishBlocksTo_ok` in place. -/
theorem finishBlocks_ok {s : State} {vs : Nat → CState} (h : Holds vs s)
    (hout : ∀ r j : Fin 4, InRegions s.wr
      (s.gpr .x1 + BitVec.ofNat 64 (64 * j + 16 * r)) 16) :
    WP isa (.block ((List.finRange 4).flatMap finishRow)) s fun s' =>
      (∀ k < 256, s'.mem (s.gpr .x1 + BitVec.ofNat 64 k) =
        s.mem (s.gpr .x1 + BitVec.ofNat 64 k) ^^^
        (VG.Spec.ChaCha20.serialize (vs (k / 64))).getD (k % 64) 0) ∧
      Frame [⟨s.gpr .x1, 256⟩] s.mem s'.mem ∧ Keep s s' :=
  finishBlocksTo_ok .x1 h (.inl rfl)
    (fun r j => by obtain ⟨q, hq, hc⟩ := hout r j; exact ⟨q, List.mem_append_right _ hq, hc⟩) hout

/-- The four-block finish, which `finishCall` shares, is a leaf that keeps its link. -/
theorem finish_leaf : CallLink.Leaf [] (.block VG.Impl.ChaCha20.AArch64.Neon4.finish) := ⟨by lit_decide, by lit_decide⟩

end VG.Proof.ChaCha20.AArch64.Neon4
