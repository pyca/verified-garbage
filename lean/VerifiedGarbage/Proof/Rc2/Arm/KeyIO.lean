module

public import VerifiedGarbage.Proof.Rc2.Arm.Save
public import VerifiedGarbage.Proof.Rc2.Arm.KeyLoop
public import VerifiedGarbage.Proof.Framework.Arm.Spill
public import VerifiedGarbage.Proof.Rc2.Expansion
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Rc2.PiLit

@[expose] public section

section

/-! # Public effective-key mask selection -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm VG.Proof.Rc2.Word32

theorem small_imm (i : Nat) (hi : i < 256) :
    (BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_arith

theorem cmpMask_ok (s : State) (i : Nat) (hi : i < 7) :
    ∃ s', runBlock isa [.cmp .r9 (.imm (BitVec.ofNat 32 (i + 1)))] s = some s' ∧
      zeroFlag s' = some (s.gpr .r9 == BitVec.ofNat 32 (i + 1)) ∧ Keep [] s s' := by
  have enc : encodable (BitVec.ofNat 32 (i + 1)) = true := by
    have fact : ∀ i < 7, encodable (BitVec.ofNat 32 (i + 1)) = true := by decide
    exact fact i hi
  refine ⟨subFlags s (s.gpr .r9) (BitVec.ofNat 32 (i + 1)), ?_, ?_⟩
  · simp only [runBlock_cons, exec, Op2.eval, enc, ite_true, Option.map_some, runStep_some, runBlock_nil]
  constructor
  · change some ((s.gpr .r9 - BitVec.ofNat 32 (i + 1)) == 0) = _
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    bv_omega
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem setMask_ok (s : State) (i : Nat) (hi : i < 7) :
    ∃ s', runBlock isa [imm .r2 (2 ^ (i + 1) - 1)] s = some s' ∧
      s'.gpr .r2 = BitVec.ofNat 32 (2 ^ (i + 1) - 1) ∧ Keep [.r2] s s' := by
  refine ⟨_, by
    simp only [imm, runBlock_cons, exec]
    rfl, ?_⟩
  constructor
  · simp only [gpr_setReg_self]
    apply small_imm
    have bound : ∀ i < 7, 2 ^ (i + 1) - 1 < 256 := by decide
    exact bound i hi
  · exact ⟨fun r hr => gpr_setReg_of_ne _ _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; exact hr), rfl, rfl, rfl⟩

theorem maskBranch_ok (s : State) (i : Nat) (hi : i < 7) :
    WP isa (.seq (.block [.cmp .r9 (.imm (BitVec.ofNat 32 (i + 1)))])
      (.ite .eq (.block [imm .r2 (2 ^ (i + 1) - 1)]) (.block []))) s (fun s' =>
        s'.gpr .r2 = (if s.gpr .r9 = BitVec.ofNat 32 (i + 1)
          then BitVec.ofNat 32 (2 ^ (i + 1) - 1) else s.gpr .r2) ∧ Keep [.r2] s s') := by
  apply WP.seq
  obtain ⟨s₁, run₁, flag₁, keep₁⟩ := cmpMask_ok s i hi
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  apply WP.ite (s.gpr .r9 == BitVec.ofNat 32 (i + 1)) (by exact flag₁)
  · intro he
    have eq := beq_iff_eq.mp he
    obtain ⟨s₂, run₂, out₂, keep₂⟩ := setMask_ok s₁ i hi
    apply WP.of_runBlock
    refine ⟨s₂, run₂, ?_, ?_⟩
    · rw [ite_eq_left eq]; exact out₂
    · exact (keep₁.weaken (by simp)).trans keep₂
  · intro he
    have ne : s.gpr .r9 ≠ BitVec.ofNat 32 (i + 1) := by simpa using he
    apply WP.block_nil
    refine ⟨?_, keep₁.weaken (by simp)⟩
    rw [ite_eq_right ne]
    exact keep₁.reg .r2 (by simp)

private theorem seq_assoc {a b c : Prog isa} {s : State} {Q : State → Prop} :
    WP isa (.seq (.seq a b) c) s Q ↔ WP isa (.seq a (.seq b c)) s Q := by
  constructor
  · intro h
    exact WP.seq (WP.mono (WP.seq_iff.mp (WP.seq_iff.mp h)) fun _ h => WP.seq h)
  · intro h
    exact WP.seq (WP.seq (WP.mono (WP.seq_iff.mp h) fun _ h => WP.seq_iff.mp h))

theorem maskBranches_ok (is : List Nat) (hi : ∀ i ∈ is, i < 7)
    (s : State) (k : Nat) (hk : k < 8) (index : s.gpr .r9 = BitVec.ofNat 32 k) :
    WP isa (is.foldr (fun i rest =>
      .seq (.block [.cmp .r9 (.imm (BitVec.ofNat 32 (i + 1)))])
        (.seq (.ite .eq (.block [imm .r2 (2 ^ (i + 1) - 1)]) (.block [])) rest)) (.block []))
      s (fun s' => s'.gpr .r2 = (if k ∈ is.map (· + 1) then
        BitVec.ofNat 32 (2 ^ k - 1) else s.gpr .r2) ∧ Keep [.r2] s s') := by
  induction is generalizing s with
  | nil =>
    apply WP.block_nil
    exact ⟨by simp, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  | cons i is ih =>
    rw [List.foldr_cons, ← seq_assoc]
    apply WP.seq
    apply WP.mono (maskBranch_ok s i (hi i List.mem_cons_self))
    intro s₁ h₁
    have index₁ := (h₁.2.reg .r9 (by decide)).trans index
    apply WP.mono (ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) s₁ index₁)
    intro s₂ h₂
    refine ⟨?_, h₁.2.trans h₂.2⟩
    rw [h₂.1, h₁.1, index]
    have eq : BitVec.ofNat 32 k = BitVec.ofNat 32 (i + 1) ↔ k = i + 1 := by
      have bound := hi i List.mem_cons_self
      bv_omega
    simp only [eq, List.map_cons, List.mem_cons]
    by_cases he : k = i + 1
    · subst k; simp
    · by_cases hm : k ∈ is.map (· + 1) <;> simp [he, hm]

theorem maskStart_ok (s : State) :
    ∃ s', runBlock isa ([rr .r9 .r7] ++ mask .r9 3 ++ [imm .r2 255]) s = some s' ∧
      s'.gpr .r9 = s.gpr .r7 &&& 7 ∧ s'.gpr .r2 = 255 ∧ Keep [.r2, .r9] s s' := by
  refine ⟨_, by
    simp only [↓reduceIte, Nat.reduceLeDiff, Nat.reduceSub, and_self, rr, imm, mask, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, gpr_setReg,
      ]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
    rw [maskBits _ 3 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (s.gpr .r7).toNat % 8 % 2 ^ 32 = (s.gpr .r7).toNat &&& (2 ^ 3 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega_arith
  · rfl
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2, ite_false]
    · rfl
    · rfl
    · rfl

theorem maskCode_ok (s : State) (bits : Nat) (hb : 1 ≤ bits) (hb' : bits ≤ 1024)
    (input : s.gpr .r7 = BitVec.ofNat 32 bits) :
    WP isa maskCode s (fun s' =>
      (s'.gpr .r2).setWidth 8 = BitVec.ofNat 8 (255 % 2 ^ (8 + bits - 8 * ((bits + 7) / 8))) ∧
      Keep [.r2, .r9] s s') := by
  rw [maskCode]
  apply WP.seq
  obtain ⟨s₁, run₁, index₁, mask₁, keep₁⟩ := maskStart_ok s
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  have index : s₁.gpr .r9 = BitVec.ofNat 32 (bits % 8) := by
    rw [index₁, input]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    change bits % 2 ^ 32 &&& (2 ^ 3 - 1) = bits % 8 % 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega_arith
  apply WP.mono (maskBranches_ok (List.range 7) (by simp)
    s₁ (bits % 8) (Nat.mod_lt _ (by decide)) index)
  intro s₂ h₂
  refine ⟨?_, keep₁.trans (h₂.2.weaken (by simp))⟩
  rw [h₂.1, mask₁]
  have exponent : 8 + bits - 8 * ((bits + 7) / 8) = if bits % 8 = 0 then 8 else bits % 8 := by
    split <;> omega_arith
  rw [exponent]
  have fact : ∀ r < 8,
      ((if r ∈ (List.range 7).map (· + 1) then BitVec.ofNat 32 (2 ^ r - 1)
        else 255).setWidth 8) = BitVec.ofNat 8 (255 % 2 ^ (if r = 0 then 8 else r)) := by decide
  exact fact _ (Nat.mod_lt _ (by decide))

end VG.Proof.Rc2.Arm

end

section

/-! # Forward expansion to 128 bytes, by a call of `vg_rc2_pi_loop` -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Impl.Rc2.Arm

/-- The fill's operand `L[i - T]`: `q + d` for `q = L + i`, `d = L - (L + T)`. -/
theorem fill_operand (L : BitVec 32) (t j : Nat) (ht : 1 ≤ t) :
    L + BitVec.ofNat 32 (t - 1 + (j + 1)) + (L - (L + BitVec.ofNat 32 t)) = L + BitVec.ofNat 32 j := by
  rw [show t - 1 + (j + 1) = t + j by omega_arith, BitVec.ofNat_add]
  bv_omega

/-- `a + b - c = a + (b - c)`. -/
theorem add_sub_assoc32 (a b c : BitVec 32) : a + b - c = a + (b - c) := by bv_omega

/-- `L + a - L = a`. -/
theorem add_sub_self (L a : BitVec 32) : L + a - L = a := by bv_omega

/-- `L + a - (L + b) = a - b`. -/
theorem add_sub_add (L a b : BitVec 32) : L + a - (L + b) = a - b := by bv_omega

theorem fillCall_ok (s : State) (key : List Byte) (ht : 1 ≤ key.length) (ht' : key.length < 128)
    {T : BitVec 32} (hT : PiAt T s) (sep : (⟨State.addr T, 256⟩ : Region).Disjoint ⟨State.addr (s.gpr .r6), 128⟩)
    (outFit : (s.gpr .r6).toNat + 128 ≤ 2 ^ 32)
    (start : s.gpr .r0 = BitVec.ofNat 32 key.length)
    (writable : ∀ i < 128, InRegions s.wr (State.addr (s.gpr .r6) + BitVec.ofNat 64 i) 1)
    (initialPrefix : BytesPrefix s.mem (State.addr (s.gpr .r6)) (fill key 0) key.length) :
    WP isa fillCall s (fun s' => KeyFrame s s' ∧
      BytesPrefix s'.mem (State.addr (s.gpr .r6)) (fill key (128 - key.length)) 128) := by
  obtain ⟨s₁, run₁, r0₁, r4₁, r1₁, r5₁, r6₁, k₁⟩ := fillArgs_ok s
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain ⟨L, hL⟩ : ∃ L, s.gpr .r6 = L := ⟨_, rfl⟩
  obtain ⟨t, htk⟩ : ∃ t, key.length = t := ⟨_, rfl⟩
  rw [hL] at r0₁ r4₁ r5₁ sep outFit writable initialPrefix ⊢
  rw [htk] at ht ht' start initialPrefix ⊢
  rw [start] at r0₁ r4₁
  have at_ (i : Nat) (hi : i < 128) : State.addr (L + BitVec.ofNat 32 i) = State.addr L + BitVec.ofNat 64 i :=
    addr_add (by omega_arith)
  have rd₁ (i : Nat) (hi : i < 128) : InRegions (s₁.rd ++ s₁.wr) (State.addr L + BitVec.ofNat 64 i) 1 := by
    obtain ⟨r, hr, hc⟩ := writable i hi
    rw [k₁.wr]; exact ⟨r, List.mem_append_right _ hr, hc⟩
  let tgt : Nat → BitVec 32 := fun j => L + BitVec.ofNat 32 (t - 1 + j)
  let I : Nat → Mem → Prop := fun j m =>
    Frame [⟨State.addr L, 128⟩] s.mem m ∧ BytesPrefix m (State.addr L) (fill key j) (t + j)
  refine WP.seq (WP.mono_syms (piCall_ok s₁ (hT.run run₁ k₁) r1₁ r4₁ r5₁ (n := 128 - t) (by omega_arith) tgt
    (by rw [r0₁]; show _ = L + BitVec.ofNat 32 (t - 1 + 0)
        rw [Nat.add_zero, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
          counter_sub _ ht])
    (fun j _ => by show _ = _ + _ + 1; rw [BitVec.add_assoc, counter_add, Nat.add_assoc])
    (fun j hj => by
      show (L + BitVec.ofNat 32 (t - 1 + (j + 1)) - (L + 127) == 0) = _
      rw [add_sub_add, show t - 1 + (j + 1) = t + j by omega_arith]
      exact (counter_eq (t + j) 127 (by omega_arith) (by decide)).trans (decide_eq_decide.mpr (by omega_arith)))
    (by show InRegions _ (State.addr (L + BitVec.ofNat 32 (t - 1 + 0))) 1
        rw [at_ _ (by omega_arith)]; exact rd₁ _ (by omega_arith))
    I ⟨by rw [k₁.mem]; exact Frame.refl _ _, by rw [k₁.mem, Nat.add_zero]; exact initialPrefix⟩
    (fun j hj m ⟨F, P⟩ => ?_)) fun s₂ ⟨_, ⟨F, P⟩, k⟩ sy => ?_)
  · have hq : tgt (j + 1) = L + BitVec.ofNat 32 (t + j) := by
      show L + BitVec.ofNat 32 (t - 1 + (j + 1)) = _; rw [show t - 1 + (j + 1) = t + j by omega_arith]
    have hd : tgt (j + 1) + (L - (L + BitVec.ofNat 32 t)) = L + BitVec.ofNat 32 j := fill_operand L t j ht
    have hp : tgt j = L + BitVec.ofNat 32 (t + j - 1) := by
      show L + BitVec.ofNat 32 (t - 1 + j) = _; rw [show t - 1 + j = t + j - 1 by omega_arith]
    rw [hd, hq, hp, at_ _ (by omega_arith), at_ _ (by omega_arith), at_ _ (by omega_arith),
      show ((1 : BitVec 32) - 1 == 0) = true from rfl, P _ (by omega_arith), P _ (by omega_arith)]
    refine ⟨fun i hi => ?_, by rw [k₁.wr]; exact writable _ (by omega_arith),
      rd₁ _ (by omega_arith), ?_, ?_⟩
    · rw [F.bytes (R := ⟨State.addr T, 256⟩) (by simpa using sep) (by simp) hi]
      exact hT.held i hi
    · exact F.writeW List.mem_cons_self _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    · rw [fill_succ]
      have h := P.extend (show t + j < 128 by omega_arith) (Spec.Rc2.pi (opB true
        ((fill key j).getD (t + j - 1) 0) ((fill key j).getD j 0)))
      simpa only [fillStep, htk, Nat.add_sub_cancel_left, Nat.add_assoc, opB, ite_true] using h
  · obtain ⟨s', run', r7', r6', k'⟩ := fillRestore_ok s₂
    refine WP.of_runBlock ⟨s', run', ⟨fun r hr => ?_, by rw [k'.rd, k.rd, k₁.rd], by rw [k'.wr, k.wr, k₁.wr],
      ?_, ?_⟩, ?_⟩
    · by_cases e7 : r = .r7
      · rw [e7, r7', k.reg .r6 (by decide), r6₁]
      by_cases e6 : r = .r6
      · rw [e6, r6', k.reg .r5 (by decide), r5₁, hL, BitVec.add_sub_cancel]
      have h0 : r ∉ [Reg.r7, .r6] := by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨e7, e6⟩
      have h1 : r ∉ piCallRegs := fun h => hr (by
        simp only [piCallRegs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h <;> subst r <;> first | decide | exact absurd rfl e7)
      have h2 : r ∉ [Reg.r0, .r4, .r1, .r5, .r6] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> subst r <;> first | decide | exact absurd rfl e6)
      rw [k'.reg r h0, k.reg r h1, k₁.reg r h2]
    · rw [hL, k'.mem]; exact F
    · rw [runBlock_syms run', sy, runBlock_syms run₁]
    · rw [k'.mem]; rw [show t + (128 - t) = 128 by omega_arith] at P; exact P

end VG.Proof.Rc2.Arm

end

section

/-! # The key-copy loop -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Impl.Rc2.Arm

theorem copyLoop_ok (s : State) (t : Nat) (ht : 1 ≤ t) (ht' : t ≤ 128)
    (keyFit : (s.gpr .r4).toNat + t ≤ 2 ^ 32)
    (outFit : (s.gpr .r6).toNat + 128 ≤ 2 ^ 32)
    (len : s.gpr .r5 = BitVec.ofNat 32 t) (zero : s.gpr .r0 = 0)
    (readable : ∀ i < t, InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r4) + BitVec.ofNat 64 i) 1)
    (writable : ∀ i < 128, InRegions s.wr (State.addr (s.gpr .r6) + BitVec.ofNat 64 i) 1)
    (sep : (Region.mk (State.addr (s.gpr .r4)) t).Disjoint ⟨State.addr (s.gpr .r6), 128⟩) :
    WP isa (.loop (.block copyKey) .ne) s (fun s' =>
      s'.gpr .r0 = BitVec.ofNat 32 t ∧ KeyFrame s s' ∧
      BytesPrefix s'.mem (State.addr (s.gpr .r6)) (fill (Spec.Rc2.bytesAt s.mem (State.addr (s.gpr .r4)) t) 0) t ∧
      s'.gpr .r5 = s.gpr .r5) := by
  let key := Spec.Rc2.bytesAt s.mem (State.addr (s.gpr .r4)) t
  let I (i : Nat) (s' : State) := s'.gpr .r0 = BitVec.ofNat 32 i ∧ KeyFrame s s' ∧
    BytesPrefix s'.mem (State.addr (s.gpr .r6)) (fill key 0) i ∧ s'.gpr .r5 = s.gpr .r5 ∧
    s'.gpr .r4 = s.gpr .r4
  refine WP.mono (forwardLoop (.block copyKey) I t ?_ 0 (by omega_arith) s
    ⟨zero, KeyFrame.refl s, fun i hi => by omega_arith, rfl, rfl⟩) fun s' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  intro i hi s₁ ⟨index₁, frame₁, prefix₁, r5₁, r4₁⟩
  have keyPtr := r4₁
  have outPtr := frame₁.reg .r6 (by decide)
  have len₁ := r5₁.trans len
  have read₁ : InRegions (s₁.rd ++ s₁.wr) (State.addr (s₁.gpr .r4 + s₁.gpr .r0)) 1 := by
    rw [frame₁.rd, frame₁.wr, keyPtr, index₁, addr_add (by omega_arith)]
    exact readable i hi
  have write₁ : InRegions s₁.wr (State.addr (s₁.gpr .r6 + s₁.gpr .r0)) 1 := by
    rw [frame₁.wr, outPtr, index₁, addr_add (by omega_arith)]
    exact writable i (by omega_arith)
  have byte₁ : s₁.mem (State.addr (s₁.gpr .r4 + s₁.gpr .r0)) = key.getD i 0 := by
    rw [keyPtr, index₁, addr_add (by omega_arith), bytesAt_getD _ _ _ _ hi]
    exact frame₁.mem.bytes (by simpa using sep) (by change t ≤ 2 ^ 64; omega_arith) hi
  obtain ⟨s₂, run₂, index₂, flag₂, keep₂⟩ := copyKey_ok s₁ read₁ write₁
  have keep₂' : Keep keyTemps
      {s₁ with mem := s₁.mem.writeW (State.addr (s.gpr .r6) + BitVec.ofNat 64 i) (key.getD i 0)} s₂ := by
    rw [byte₁] at keep₂
    simpa only [outPtr, index₁, addr_add (by omega_arith : (s.gpr .r6).toNat + i < 2 ^ 32)] using keep₂
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  constructor
  · refine ⟨?_, frame₁.step i (by omega_arith) _ (keep₂'.weaken (by decide)) (runBlock_syms run₂), ?_,
      (keep₂'.reg .r5 (by decide)).trans r5₁, (keep₂'.reg .r4 (by decide)).trans r4₁⟩
    · rw [index₂, index₁, counter_add]
    · rw [keep₂'.mem]
      have prefix₂ := prefix₁.extend (show i < 128 by omega_arith) (key.getD i 0)
      rw [initial_set key i] at prefix₂
      exact prefix₂
  · rw [flag₂, index₁, len₁, counter_add]
    exact congrArg some (counter_eq (i + 1) t (by omega_arith) (by omega_arith))

end VG.Proof.Rc2.Arm

end

/-! # Key-expansion control and register setup -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm VG.Proof.Rc2.Word32

theorem cmp128_ok (s : State) :
    ∃ s', runBlock isa [.cmp .r0 (.imm 128)] s = some s' ∧
      zeroFlag s' = some ((s.gpr .r0 - 128) == 0) ∧ Keep [] s s' := by
  refine ⟨subFlags s (s.gpr .r0) 128, ?_, ?_⟩
  · simp (config := {decide := true}) only [runBlock_cons, exec, Op2.eval, Option.map_some,
      ite_true, runStep_some, runBlock_nil]
  constructor
  · rfl
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem maybeFill_ok (s : State) (key : List Byte) (ht : 1 ≤ key.length) (ht' : key.length ≤ 128)
    {T : BitVec 32} (hT : PiAt T s) (sep : (⟨State.addr T, 256⟩ : Region).Disjoint ⟨State.addr (s.gpr .r6), 128⟩)
    (outFit : (s.gpr .r6).toNat + 128 ≤ 2 ^ 32)
    (start : s.gpr .r0 = BitVec.ofNat 32 key.length)
    (writable : ∀ i < 128, InRegions s.wr (State.addr (s.gpr .r6) + BitVec.ofNat 64 i) 1)
    (initialPrefix : BytesPrefix s.mem (State.addr (s.gpr .r6)) (fill key 0) key.length) :
    WP isa (.seq (.block [.cmp .r0 (.imm 128)])
      (.ite .ne fillCall (.block []))) s (fun s' =>
        KeyFrame s s' ∧
        BytesPrefix s'.mem (State.addr (s.gpr .r6)) (fill key (128 - key.length)) 128) := by
  apply WP.seq
  obtain ⟨s₁, run₁, flag₁, keep₁⟩ := cmp128_ok s
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  have frame₁ := (KeyFrame.refl s).keep (keep₁.weaken (by simp [frameTemps])) (runBlock_syms run₁)
  have flag : zeroFlag s₁ = some (decide (key.length = 128)) := by
    rw [flag₁, start]
    exact congrArg some (counter_eq _ _ (by omega_arith) (by decide))
  have ptr₁ := keep₁.reg .r6 (by simp)
  by_cases he : key.length = 128
  · apply WP.ite false (by simp only [eval_nonzero, flag, he, decide_true, Option.map_some, Bool.not_true])
    · simp
    · intro _
      apply WP.block_nil
      refine ⟨frame₁, ?_⟩
      rw [keep₁.mem]
      simpa only [he, Nat.sub_self] using initialPrefix
  · apply WP.ite true (by simp only [eval_nonzero, flag, he, decide_false, Option.map_some, Bool.not_false])
    · intro _
      have writes : ∀ i < 128, InRegions s₁.wr (State.addr (s₁.gpr .r6) + BitVec.ofNat 64 i) 1 := by
        rw [keep₁.wr, ptr₁]; exact writable
      have initial : BytesPrefix s₁.mem (State.addr (s₁.gpr .r6)) (fill key 0) key.length := by
        rw [keep₁.mem, ptr₁]; exact initialPrefix
      apply WP.mono (fillCall_ok s₁ key ht (by omega_arith) (hT.run run₁ keep₁) (by rw [ptr₁]; exact sep)
        (by rw [ptr₁]; exact outFit) ((keep₁.reg .r0 (by simp)).trans start) writes initial)
      intro s₂ h₂
      exact ⟨frame₁.trans h₂.1, by rw [ptr₁] at h₂; exact h₂.2⟩
    · simp

end VG.Proof.Rc2.Arm


section

/-! # Composing the RC2 key-expansion stages -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Impl.Rc2.Arm

def coreRegs : List Reg := [.r8, .r6]

structure CoreFrame (s₀ s : State) : Prop where
  reg : ∀ r ∈ coreRegs, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : Frame [⟨State.addr (s₀.gpr .r6), 128⟩] s₀.mem s.mem

theorem CoreFrame.of_keep {s s' : State} {rs : List Reg} (keep : Keep rs s s')
    (sep : ∀ r ∈ coreRegs, r ∉ rs) : CoreFrame s s' := by
  refine ⟨fun r hr => keep.reg r (sep r hr), keep.rd, keep.wr, ?_⟩
  rw [keep.mem]; exact Frame.refl _ _

theorem CoreFrame.of_key {s s' : State} (h : KeyFrame s s') : CoreFrame s s' := by
  have sep : ∀ r ∈ coreRegs, r ∉ frameTemps := by decide
  exact ⟨fun r hr => h.reg r (sep r hr), h.rd, h.wr, h.mem⟩

theorem CoreFrame.trans {s₀ s₁ s₂ : State} (h₁ : CoreFrame s₀ s₁) (h₂ : CoreFrame s₁ s₂) :
    CoreFrame s₀ s₂ := by
  refine ⟨fun r hr => (h₂.reg r hr).trans (h₁.reg r hr), h₂.rd.trans h₁.rd,
    h₂.wr.trans h₁.wr, ?_⟩
  have frame₂ := h₂.mem
  rw [h₁.reg .r6 (by decide)] at frame₂
  exact h₁.mem.trans frame₂

theorem expandCopyFill_ok (s : State) (t : Nat) (ht : 1 ≤ t) (ht' : t ≤ 128)
    {T : BitVec 32} (hT : PiAt T s) (tsep : (⟨State.addr T, 256⟩ : Region).Disjoint ⟨State.addr (s.gpr .r6), 128⟩)
    (keyFit : (s.gpr .r4).toNat + t ≤ 2 ^ 32)
    (outFit : (s.gpr .r6).toNat + 128 ≤ 2 ^ 32)
    (len : s.gpr .r5 = BitVec.ofNat 32 t) (zero : s.gpr .r0 = 0)
    (readable : ∀ i < t, InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r4) + BitVec.ofNat 64 i) 1)
    (writable : ∀ i < 128, InRegions s.wr (State.addr (s.gpr .r6) + BitVec.ofNat 64 i) 1)
    (sep : (Region.mk (State.addr (s.gpr .r4)) t).Disjoint ⟨State.addr (s.gpr .r6), 128⟩) :
    WP isa expandCopyFill s (fun s' => KeyFrame s s' ∧
      BytesPrefix s'.mem (State.addr (s.gpr .r6)) (fill (Spec.Rc2.bytesAt s.mem (State.addr (s.gpr .r4)) t) (128 - t)) 128) := by
  rw [expandCopyFill]
  apply WP.seq
  apply WP.mono (copyLoop_ok s t ht ht' keyFit outFit len zero readable writable sep)
  intro s₁ h₁
  have length : (Spec.Rc2.bytesAt s.mem (State.addr (s.gpr .r4)) t).length = t := by
    simp [Spec.Rc2.bytesAt]
  have ptr₁ := h₁.2.1.reg .r6 (by decide)
  have writes : ∀ i < 128, InRegions s₁.wr (State.addr (s₁.gpr .r6) + BitVec.ofNat 64 i) 1 := by
    rw [h₁.2.1.wr, ptr₁]; exact writable
  apply WP.mono (maybeFill_ok s₁ (Spec.Rc2.bytesAt s.mem (State.addr (s.gpr .r4)) t)
    (by rw [length]; exact ht) (by rw [length]; exact ht') (hT.frame h₁.2.1 tsep) (by rw [ptr₁]; exact tsep)
    (by rw [ptr₁]; exact outFit)
    (by rw [length]; exact h₁.1) writes (by rw [ptr₁, length]; exact h₁.2.2.1))
  intro s₂ h₂
  exact ⟨h₁.2.1.trans h₂.1, by rw [length, ptr₁] at h₂; exact h₂.2⟩

private theorem writeW8_writeW8 (m : Mem) (a : Addr) (x y : Byte) : (m.writeW a x).writeW a y = m.writeW a y := by
  funext z
  rw [WriteBytes.writeW8_apply, WriteBytes.writeW8_apply, WriteBytes.writeW8_apply]
  split <;> rfl

/-- The descending loop's next `q`: a step of `-1`. -/
theorem desc_step (L : BitVec 32) (k : Nat) (hk : k < 128) :
    L + BitVec.ofNat 32 k = L + BitVec.ofNat 32 (k + 1) + ~~~0 := by bv_omega

theorem expandReduce_ok (s : State) (l : KeyBytes) (bits : Nat) (hb : 1 ≤ bits) (hb' : bits ≤ 1024)
    {T : BitVec 32} (hT : PiAt T s) (sep : (⟨State.addr T, 256⟩ : Region).Disjoint ⟨State.addr (s.gpr .r6), 128⟩)
    (outFit : (s.gpr .r6).toNat + 128 ≤ 2 ^ 32)
    (input : s.gpr .r7 = BitVec.ofNat 32 bits)
    (writable : ∀ i < 128, InRegions s.wr (State.addr (s.gpr .r6) + BitVec.ofNat 64 i) 1)
    (initialPrefix : BytesPrefix s.mem (State.addr (s.gpr .r6)) l 128) :
    WP isa expandReduce s (fun s' => CoreFrame s s' ∧ BytesPrefix s'.mem (State.addr (s.gpr .r6))
      (descend (reduce l bits) ((bits + 7) / 8) (128 - (bits + 7) / 8)) 128) := by
  rw [expandReduce]
  obtain ⟨L, hL⟩ : ∃ L, s.gpr .r6 = L := ⟨_, rfl⟩
  have r6eq := hL
  rw [hL] at sep outFit writable initialPrefix ⊢
  have bound : 1 ≤ (bits + 7) / 8 ∧ (bits + 7) / 8 ≤ 128 := by omega_arith
  obtain ⟨t8, ht8⟩ : ∃ t8, (bits + 7) / 8 = t8 := ⟨_, rfl⟩
  rw [ht8] at bound ⊢
  have at_ (i : Nat) (hi : i < 128) : State.addr (L + BitVec.ofNat 32 i) = State.addr L + BitVec.ofNat 64 i :=
    addr_add (by omega_arith)
  have rdL (rd wr : List Region) (hw : wr = s.wr) (i : Nat) (hi : i < 128) :
      InRegions (rd ++ wr) (State.addr L + BitVec.ofNat 64 i) 1 := by
    obtain ⟨r, hr, hc⟩ := writable i hi
    rw [hw]; exact ⟨r, List.mem_append_right _ hr, hc⟩
  apply WP.seq
  refine WP.mono_syms (maskCode_ok s bits hb hb' input) fun s₂ ⟨mask₂, k₂⟩ sy₂ => ?_
  apply WP.seq
  rw [WP.block_append_iff, WP.block_append_iff]
  obtain ⟨s₃, run₃, _, r0₃, k₃⟩ := reduceSetup_ok s₂
  have t8eq : (s₂.gpr .r7 + 7#32) >>> 3 = BitVec.ofNat 32 t8 := by
    rw [k₂.reg .r7 (by decide), input, ← ht8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_arith
  have p₃ : s₃.gpr .r0 = L + BitVec.ofNat 32 (128 - t8) := by
    rw [r0₃, t8eq, k₂.reg .r6 (by decide), r6eq, add_sub_assoc32]
    exact congrArg (L + ·) (Offset.ofNat_sub_ofNat (by omega_arith))
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  have w₃ : InRegions s₃.wr (State.addr (s₃.gpr .r0)) 1 := by
    rw [k₃.wr, k₂.wr, p₃, at_ _ (by omega_arith)]; exact writable _ (by omega_arith)
  obtain ⟨s₄, run₄, k₄⟩ := reduceMask_ok s₃ w₃
  refine WP.of_runBlock ⟨s₄, run₄, ?_⟩
  obtain ⟨s₅, run₅, r5₅, r1₅, r4₅, k₅⟩ := reduceArgs_ok s₄
  refine WP.of_runBlock ⟨s₅, run₅, ?_⟩
  have r0₄ : s₄.gpr .r0 = L + BitVec.ofNat 32 (128 - t8) := by rw [k₄.reg .r0 (by decide), p₃]
  have mask₃ : (s₃.gpr .r2).setWidth 8 = BitVec.ofNat 8 (255 % 2 ^ (8 + bits - 8 * t8)) := by
    rw [k₃.reg .r2 (by decide), mask₂, ht8]
  obtain ⟨A, hA⟩ : ∃ A, State.addr L + BitVec.ofNat 64 (128 - t8) = A := ⟨_, rfl⟩
  have m₅ : s₅.mem = s.mem.writeW A (s.mem A &&& BitVec.ofNat 8 (255 % 2 ^ (8 + bits - 8 * t8))) := by
    rw [k₅.mem, k₄.mem]
    show s₃.mem.writeW _ _ = _
    rw [k₃.mem, k₂.mem, p₃, at_ _ (by omega_arith), mask₃, hA]
  have F₅ : Frame [⟨State.addr L, 128⟩] s.mem s₅.mem := by
    rw [m₅, ← hA]
    exact (Frame.refl _ _).writeW List.mem_cons_self _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  have sy₅ : s₅.syms = s.syms := by rw [runBlock_syms run₅, runBlock_syms run₄, runBlock_syms run₃, sy₂]
  have rd₅ : s₅.rd = s.rd := by rw [k₅.rd, k₄.rd, k₃.rd, k₂.rd]
  have wr₅ : s₅.wr = s.wr := by rw [k₅.wr, k₄.wr, k₃.wr, k₂.wr]
  have held (m : Mem) (F : Frame [⟨State.addr L, 128⟩] s.mem m) :
      ∀ i < 256, m (State.addr T + BitVec.ofNat 64 i) = Spec.Rc2.piTable.getD i 0 := fun i hi => by
    rw [F.bytes (R := ⟨State.addr T, 256⟩) (by simpa using sep) (by simp) hi]
    exact hT.held i hi
  have hT₅ : PiAt T s₅ := ⟨⟨hT.fit, by rw [rd₅]; exact hT.rd, held _ F₅⟩, by rw [sy₅]; exact hT.syms⟩
  have z : s₅.mem (State.addr (T + BitVec.ofNat 32 209)) = 0#8 := by
    rw [addr_add (by have := hT.fit; omega_arith), held _ F₅ 209 (by decide), VG.Rc2.piTable_getD]
    lit_decide
  have ed : L + BitVec.ofNat 32 (128 - t8) + (T + 209 - (L + BitVec.ofNat 32 (128 - t8))) =
      T + BitVec.ofNat 32 209 := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]; rfl
  have mp : s₅.mem A = s.mem A &&& BitVec.ofNat 8 (255 % 2 ^ (8 + bits - 8 * t8)) := by
    rw [m₅, WriteBytes.writeW8_apply, ite_eq_left rfl]
  have r4₅' : s₅.gpr .r4 = T + 209 - (L + BitVec.ofNat 32 (128 - t8)) := by
    rw [r4₅, runBlock_syms run₄, runBlock_syms run₃, sy₂, hT.syms, r0₄]
  have core (u : State) (hr8 : u.gpr .r8 = s.gpr .r8) (hr6 : u.gpr .r6 = L) (hrd : u.rd = s.rd)
      (hwr : u.wr = s.wr) (F : Frame [⟨State.addr L, 128⟩] s.mem u.mem) : CoreFrame s u :=
    ⟨fun r hr => by
      simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hr8
      · rw [hr6, r6eq], hrd, hwr, by rw [r6eq]; exact F⟩
  -- the reduction: one step, from `L[p]` and PITABLE's zero byte
  apply WP.seq
  refine WP.mono_syms (piCall_ok s₅ hT₅ r1₅ r4₅' r5₅ (n := 1) (by decide)
    (fun _ => L + BitVec.ofNat 32 (128 - t8)) (by rw [k₅.reg .r0 (by decide), r0₄])
    (fun _ _ => (BitVec.add_zero _).symm) (fun j hj => by rw [show j = 0 by omega_arith, r0₄]; simp)
    (by rw [at_ _ (by omega_arith)]; exact rdL _ _ wr₅ _ (by omega_arith))
    (fun j m => Frame [⟨State.addr L, 128⟩] s.mem m ∧ (j = 0 → m = s₅.mem) ∧
      (j = 1 → BytesPrefix m (State.addr L) (reduce l bits) 128))
    ⟨F₅, fun _ => rfl, fun h => absurd h (by decide)⟩ ?_) fun s₆ ⟨a₆, ⟨F₆, _, P₆⟩, k₆⟩ sy₆ => ?_
  · intro j hj m ⟨F, h0, _⟩
    obtain rfl : j = 0 := by omega_arith
    obtain rfl := h0 rfl
    rw [ed, z, at_ (128 - t8) (by omega_arith), hA, mp, show ((0 : BitVec 32) - 1 == 0) = false from rfl]
    simp only [opB, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    refine ⟨held _ F,
      by rw [wr₅, ← hA]; exact writable _ (by omega_arith), ?_, ?_, fun h => absurd h (by decide), fun _ => ?_⟩
    · rw [rd₅, wr₅]
      exact ⟨⟨State.addr T, 256⟩, List.mem_append_left _ hT.rd, by
        rw [addr_add (by have := hT.fit; omega_arith)]
        exact Offset.contains_base _ (by decide) (by have := hT.fit; omega_arith)⟩
    · rw [← hA]
      exact F₅.writeW List.mem_cons_self _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    · rw [m₅, writeW8_writeW8, ← hA]
      simp only [reduce, ht8]
      rw [initialPrefix (128 - t8) (by omega_arith)]
      exact initialPrefix.write (i := 128 - t8) (by decide) (by omega_arith) _
  obtain P₆ := P₆ rfl
  have r6₆ : s₆.gpr .r6 = L := by
    rw [k₆.reg .r6 (by decide), k₅.reg .r6 (by decide), k₄.reg .r6 (by decide), k₃.reg .r6 (by decide),
      k₂.reg .r6 (by decide), r6eq]
  have r8₆ : s₆.gpr .r8 = s.gpr .r8 := by
    rw [k₆.reg .r8 (by decide), k₅.reg .r8 (by decide), k₄.reg .r8 (by decide), k₃.reg .r8 (by decide),
      k₂.reg .r8 (by decide)]
  have rd₆ : s₆.rd = s.rd := by rw [k₆.rd, rd₅]
  have wr₆ : s₆.wr = s.wr := by rw [k₆.wr, wr₅]
  apply WP.seq
  obtain ⟨s₇, run₇, z₇, k₇⟩ := cmpBase_ok s₆
  refine WP.of_runBlock ⟨s₇, run₇, ?_⟩
  have flag : zeroFlag s₇ = some (decide (t8 = 128)) := by
    rw [z₇, a₆, r6₆, add_sub_self]
    have eqZero := counter_eq (128 - t8) 0 (by omega_arith) (by decide)
    simp only [BitVec.sub_zero] at eqZero
    change some (BitVec.ofNat 32 (128 - t8) == 0#32) = _
    rw [eqZero]
    exact congrArg some (decide_eq_decide.mpr (by omega_arith))
  by_cases he : t8 = 128
  · apply WP.ite false (by simp only [eval_nonzero, flag, he, decide_true, Option.map_some, Bool.not_true])
    · simp
    · intro _
      apply WP.block_nil
      refine ⟨core s₇ (by rw [k₇.reg .r8 (by decide), r8₆]) (by rw [k₇.reg .r6 (by decide), r6₆])
        (by rw [k₇.rd, rd₆]) (by rw [k₇.wr, wr₆]) (by rw [k₇.mem]; exact F₆), ?_⟩
      rw [k₇.mem]
      subst he
      exact P₆
  · apply WP.ite true (by simp only [eval_nonzero, flag, he, decide_false, Option.map_some, Bool.not_false])
    · intro _
      apply WP.seq
      obtain ⟨s₈, run₈, r4₈, r1₈, r5₈, k₈⟩ := descendArgs_ok s₇
      refine WP.of_runBlock ⟨s₈, run₈, ?_⟩
      have t8₇ : s₇.gpr .r6 + 128 - s₇.gpr .r0 = BitVec.ofNat 32 t8 := by
        rw [k₇.reg .r6 (by decide), k₇.reg .r0 (by decide), r6₆, a₆, add_sub_add]
        exact (Offset.ofNat_sub_ofNat (by omega_arith)).trans (by rw [Nat.sub_sub_self (by omega_arith)])
      rw [t8₇] at r4₈
      rw [k₇.reg .r6 (by decide), r6₆] at r5₈
      have rd₈ : s₈.rd = s.rd := by rw [k₈.rd, k₇.rd, rd₆]
      have wr₈ : s₈.wr = s.wr := by rw [k₈.wr, k₇.wr, wr₆]
      have m₈ : s₈.mem = s₆.mem := by rw [k₈.mem, k₇.mem]
      have sy₈ : s₈.syms = s.syms := by rw [runBlock_syms run₈, runBlock_syms run₇, sy₆, sy₅]
      have hT₈ : PiAt T s₈ :=
        ⟨⟨hT.fit, by rw [rd₈]; exact hT.rd, by rw [m₈]; exact held _ F₆⟩, by rw [sy₈]; exact hT.syms⟩
      refine WP.mono_syms (piCall_ok s₈ hT₈ r1₈ r4₈ r5₈ (n := 128 - t8) (by omega_arith)
        (fun j => L + BitVec.ofNat 32 (128 - t8 - j))
        (by rw [k₈.reg .r0 (by decide), k₇.reg .r0 (by decide), a₆, Nat.sub_zero])
        (fun j hj => by
          rw [show 128 - t8 - j = 128 - t8 - (j + 1) + 1 by omega_arith]
          exact desc_step L _ (by omega_arith))
        (fun j hj => by
          rw [add_sub_self]
          have eqZero := counter_eq (128 - t8 - (j + 1)) 0 (by omega_arith) (by decide)
          simp only [BitVec.sub_zero] at eqZero
          change (BitVec.ofNat 32 (128 - t8 - (j + 1)) == 0#32) = _
          rw [eqZero]
          exact decide_eq_decide.mpr (by omega_arith))
        (by rw [Nat.sub_zero, at_ (128 - t8) (by omega_arith)]; exact rdL _ _ wr₈ _ (by omega_arith))
        (fun j m => Frame [⟨State.addr L, 128⟩] s.mem m ∧
          BytesPrefix m (State.addr L) (descend (reduce l bits) t8 j) 128)
        ⟨by rw [m₈]; exact F₆, by rw [m₈]; exact P₆⟩ ?_) fun s₉ ⟨_, ⟨F₉, P₉⟩, k₉⟩ _ => ?_
      · intro j hj m ⟨F, P⟩
        rw [show 128 - t8 - (j + 1) = 127 - t8 - j by omega_arith,
          show 128 - t8 - j = 127 - t8 - j + 1 by omega_arith, BitVec.add_assoc, ← BitVec.ofNat_add,
          at_ (127 - t8 - j) (by omega_arith), at_ (127 - t8 - j + t8) (by omega_arith),
          at_ (127 - t8 - j + 1) (by omega_arith),
          show ((~~~0 : BitVec 32) - 1 == 0) = false from rfl, P _ (by omega_arith), P _ (by omega_arith)]
        refine ⟨held _ F,
          by rw [wr₈]; exact writable _ (by omega_arith), rdL _ _ wr₈ _ (by omega_arith),
          F.writeW List.mem_cons_self _ (Offset.contains_base _ (by omega_arith) (by omega_arith)), ?_⟩
        rw [descend_succ]
        have h := P.write (by decide) (show 127 - t8 - j < 128 by omega_arith)
          (Spec.Rc2.pi ((descend (reduce l bits) t8 j).getD (127 - t8 - j + 1) 0 ^^^
            (descend (reduce l bits) t8 j).getD (127 - t8 - j + t8) 0))
        simpa only [descendStep, opB, Bool.false_eq_true, ↓reduceIte] using h
      · refine ⟨core s₉ ?_ ?_ (by rw [k₉.rd, rd₈]) (by rw [k₉.wr, wr₈]) F₉, P₉⟩
        · rw [k₉.reg .r8 (by decide), k₈.reg .r8 (by decide), k₇.reg .r8 (by decide), r8₆]
        · rw [k₉.reg .r6 (by decide), k₈.reg .r6 (by decide), k₇.reg .r6 (by decide), r6₆]
    · simp

end VG.Proof.Rc2.Arm

end

/-! # Register setup and scratch saves for key expansion -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm VG.Proof.Rc2.Word32

theorem keySave_eq : save .r12 0 = (slotsOf saved).map (fun p => Instr.str p.1 .r12 p.2) := by rfl

theorem keyRestore_eq : restore .r12 0 = (slotsOf saved).map (fun p => Instr.ldr p.1 .r12 p.2) := by rfl

theorem keySlots_ok : Spill.Slots 0 36 (slotsOf saved) := by decide

theorem pinKey_ok (s : State) :
    ∃ s', runBlock isa [rr .r8 .r12, rr .r4 .r0, rr .r5 .r1, rr .r6 .r3, rr .r7 .r2, imm .r0 0] s = some s' ∧
      s'.gpr .r8 = s.gpr .r12 ∧ s'.gpr .r4 = s.gpr .r0 ∧ s'.gpr .r5 = s.gpr .r1 ∧
      s'.gpr .r6 = s.gpr .r3 ∧ s'.gpr .r7 = s.gpr .r2 ∧ s'.gpr .r0 = 0 ∧ Keep [.r8, .r4, .r5, .r6, .r7, .r0] s s' := by
  refine ⟨_, by
    simp only [rr, imm, runBlock_cons, exec]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · exact gpr_setReg_self _ _ _
  · constructor
    · intro r hr
      have sep : r ≠ .r8 ∧ r ≠ .r4 ∧ r ≠ .r5 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r0 := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hr
      simp only [gpr_setReg, sep.1, sep.2.1, sep.2.2.1, sep.2.2.2.1,
        sep.2.2.2.2.1, sep.2.2.2.2.2, ite_false]
    · rfl
    · rfl
    · rfl

theorem loadScratch_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (stackArgAddr s 0) 4) :
    ∃ s', runBlock isa [.ldrSp .r12 0] s = some s' ∧
      s'.gpr .r12 = stackArg s 0 ∧ Keep [.r12] s s' := by
  have rd : InRegions (s.rd ++ s.wr) (State.addr s.sp) 4 := by
    simpa only [stackArgAddr, Nat.mul_zero, BitVec.add_zero] using readable
  refine ⟨s.setReg .r12 (stackArg s 0), ?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceLT, runBlock_cons, exec,
      State.load32, rd, BitVec.add_zero,
      Option.map_some, runStep_some, runBlock_nil, stackArg, stackArgAddr, Nat.mul_zero]
  · exact ⟨rfl, fun r hr => gpr_setReg_of_ne _ _ (by simpa using hr), rfl, rfl, rfl⟩

theorem scratchBase_ok (s : State) :
    ∃ s', runBlock isa [rr .r12 .r8] s = some s' ∧
      s'.gpr .r12 = s.gpr .r8 ∧ Keep [.r12] s s' := by
  refine ⟨s.setReg .r12 (s.gpr .r8), rfl, rfl, ?_⟩
  exact ⟨fun r hr => gpr_setReg_of_ne _ _ (by simpa using hr), rfl, rfl, rfl⟩

theorem bytesAt_frame {m m' : Mem} {p : Addr} {n : Nat} {rs : List Region}
    (frame : Frame rs m m') (sep : ∀ r ∈ rs, (Region.mk p n).Disjoint r) (bound : n ≤ 2 ^ 64) :
    Spec.Rc2.bytesAt m' p n = Spec.Rc2.bytesAt m p n := by
  unfold Spec.Rc2.bytesAt
  apply List.map_congr_left
  intro i hi
  exact frame.bytes sep bound (List.mem_range.mp hi)

end VG.Proof.Rc2.Arm
