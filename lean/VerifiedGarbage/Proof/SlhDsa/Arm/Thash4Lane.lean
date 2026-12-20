module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
public import VerifiedGarbage.Proof.SlhDsa.Shake
public import VerifiedGarbage.Proof.Framework.Arm.Spill
public import VerifiedGarbage.Proof.Sha3.Arm.Permute
import VerifiedGarbage.Proof.MdStream.Arm.Common
import VerifiedGarbage.Proof.Sha512.Arm.Rounds
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Sha3.Arith

-- separate module: the absorption of one lane, which the proof of the whole function (`Thash4Correct`) runs for each lane.

/-!
# SLH-DSA on ARMv7: SHAKE's `thash4`, one lane

What holds between the lanes (`Base`: the variables, the saved registers,
what memory has changed, the outputs so far), and the absorption of one
lane's message into the Keccak state at `work` (`stateAt`): a row of eight
bytes XORed into the state as two words (`row_ok`), the permutation after
each block (`perm_ok`), the loop over the rows (`absorb_ok`), with the
state the streaming representation of the message so far (`Rep`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4

open VG VG.Arm
open VG.Impl.SlhDsa.Arm (mov)
open VG.Impl.SlhDsa.Arm.Thash4 (perm row body)
open VG.Spec.Sha3 (bytesAt keccakF stateAt)
open VG.Proof.Sha3 (byteOf xorAt xorByte Rep rep_append byteOf_xorAt ext_bytes byteOf_stateAt)
open VG.Proof.MdStream.Arm (Upd Mupd Fupd op2_imm op2_reg wp_mov wp_add wp_sub wp_cmp wp_ldr wp_str)
open VG.Proof.Sha512.Arm (wp_eor)

/-! ## The entry state -/

section
variable (σ : State)

abbrev W : Addr := State.addr (σ.gpr .r4)
/-- The permutation's scratch space, `work + 200`, where the prologue
stores the round constants. -/
abbrev rcb : BitVec 32 := σ.gpr .r4 + BitVec.ofNat 32 200
/-- Lane `k`'s address, as the code computes it. -/
abbrev lane32 (k : Nat) : BitVec 32 := σ.gpr .r0 + BitVec.ofNat 32 (k * (σ.gpr .r1).toNat)
abbrev lanesR : Region := ⟨State.addr (σ.gpr .r0), 4 * (σ.gpr .r1).toNat⟩
/-- The number of rows of each message. -/
abbrev nw : Nat := (σ.gpr .r2).toNat / 8

/-- What the code may have changed after `k` lanes: their outputs, and the
working space. -/
def chg (n k : Nat) : List Region := (List.range k).map (fun j => ⟨outAt σ n j, n⟩) ++ [⟨W σ, workUsed⟩]

end

/-- Where the caller's registers are saved. -/
def slots : List (Reg × Nat) :=
  [(.r5, 712), (.r6, 716), (.r7, 720), (.r8, 724), (.r9, 728), (.r10, 732), (.r11, 736), (.lr, 740)]

theorem slots_ok : Spill.Slots 712 744 slots := by decide

variable {n : Nat} {σ : State}

theorem kstr_le (σ : State) {k : Nat} (hk : k < 4) : k * (σ.gpr .r1).toNat + (σ.gpr .r1).toNat ≤ 4 * (σ.gpr .r1).toNat := by
  have := Nat.mul_le_mul_right ((σ.gpr .r1).toNat) (show k + 1 ≤ 4 by omega_using [hk])
  rw [Nat.succ_mul] at this; exact this

theorem laneAt_off (k d : Nat) :
    laneAt σ k + BitVec.ofNat 64 d = State.addr (σ.gpr .r0) + BitVec.ofNat 64 (k * (σ.gpr .r1).toNat + d) :=
  Offset.add_add _ _ _

theorem rw_of {s : State} {a : Addr} {w : Nat} (h : InRegions s.wr a w) : InRegions (s.rd ++ s.wr) a w :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

section
variable (hp : Thash4Pre shakeFam n σ)
include hp

theorem wfit : (σ.gpr .r4).toNat + 1024 ≤ 2 ^ 32 := hp.work_fit

theorem lfit : (σ.gpr .r0).toNat + 4 * (σ.gpr .r1).toNat ≤ 2 ^ 32 := hp.lanes_fit

theorem addr_lane {k d : Nat} (hk : k < 4) (hd : d < (σ.gpr .r1).toNat) :
    State.addr (lane32 σ k + BitVec.ofNat 32 d) = laneAt σ k + BitVec.ofNat 64 d := by
  have h1 := lfit hp
  have h2 := kstr_le σ hk
  rw [laneAt_off, Offset.add_add, addr_add (by omega_using [h1, h2, hd])]

theorem addr_work {d : Nat} (hd : d < 1024) :
    State.addr (σ.gpr .r4 + BitVec.ofNat 32 d) = W σ + BitVec.ofNat 64 d :=
  addr_add (by have := wfit hp; omega_using [this, hd])

theorem in_lane {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < 4) (hd : d + w ≤ (σ.gpr .r1).toNat) :
    InRegions s.wr (laneAt σ k + BitVec.ofNat 64 d) w := by
  have h1 := lfit hp
  have h2 := kstr_le σ hk
  refine ⟨lanesR σ, by rw [hw, hp.wr]; simp, ?_⟩
  rw [laneAt_off]
  exact Offset.contains_base _ (by omega_using [hd, h2]) (by omega_using [hd, h2, h1])

theorem in_work {s : State} (hw : s.wr = σ.wr) {d w : Nat} (hd : d + w ≤ 1024) :
    InRegions s.wr (W σ + BitVec.ofNat 64 d) w :=
  ⟨⟨W σ, workLen⟩, by rw [hw, hp.wr]; simp, Offset.contains_base _ (by simp only [workLen]; omega_using [hd])
    (by omega_using [hd])⟩


/-- A range of the lanes and a range of `work` are disjoint. -/
theorem lane_work {e l d w : Nat} (he : e + l ≤ 4 * (σ.gpr .r1).toNat) (hd : d + w ≤ 1024) :
    Region.Disjoint ⟨State.addr (σ.gpr .r0) + BitVec.ofNat 64 e, l⟩ ⟨W σ + BitVec.ofNat 64 d, w⟩ :=
  (hp.lanes_work.sub_left (Offset.sub_base _ he)).sub_right (Offset.sub_base _ (by simp only [workLen]; omega_using [hd]))

theorem out_sub {j : Nat} (hj : j < 4) : Region.Sub ⟨outAt σ n j, n⟩ (lanesR σ) := by
  have h2 := kstr_le σ hj
  have h3 := hp.out_fit
  simp only [outAt]
  rw [laneAt_off]
  exact Offset.sub_base _ (by omega_using [h2, h3])

theorem out_work {j d w : Nat} (hj : j < 4) (hd : d + w ≤ 1024) :
    Region.Disjoint ⟨outAt σ n j, n⟩ ⟨W σ + BitVec.ofNat 64 d, w⟩ :=
  (hp.lanes_work.sub_left (out_sub hp hj)).sub_right (Offset.sub_base _ (by simp only [workLen]; omega_using [hd]))

/-- A byte of the lanes, at offset `e`, outside the outputs of the lanes
before `k`, is unchanged where only those and `work` have changed. -/
theorem lanes_byte {k e : Nat} {m : Mem} (hk : k ≤ 4) (hf : Frame (chg σ n k) σ.mem m)
    (he : e < 4 * (σ.gpr .r1).toNat) (hout : ∀ j < k, e < j * (σ.gpr .r1).toNat + (n + 32) ∨ j * (σ.gpr .r1).toNat + (n + 32) + n ≤ e) :
    m (State.addr (σ.gpr .r0) + BitVec.ofNat 64 e) = σ.mem (State.addr (σ.gpr .r0) + BitVec.ofNat 64 e) := by
  have h1 := lfit hp
  refine hf _ fun r hr => ?_
  simp only [chg, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · have h2 := kstr_le σ (show j < 4 by omega_using [hj, hk])
    have h3 := hp.out_fit
    have hd : Region.Disjoint ⟨State.addr (σ.gpr .r0) + BitVec.ofNat 64 e, 1⟩ ⟨outAt σ n j, n⟩ := by
      simp only [outAt]
      rw [laneAt_off]
      exact Offset.disjoint _ (by have := hout j hj; omega_using [this]) (by omega_using [he, h1])
        (by omega_using [h2, h3])
    exact hd _ (Region.contains_self _ _)
  · have hd := lane_work hp (e := e) (l := 1) (d := 0) (w := workUsed) (by omega_using [he])
      (by simp only [workUsed]; omega_using [])
    rw [BitVec.add_zero] at hd
    exact hd _ (Region.contains_self _ _)

end

theorem bytesAt_congr {m m' : Mem} {p : Addr} {c : Nat} (h : ∀ i < c, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    bytesAt m' p c = bytesAt m p c :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-! ## Between the lanes -/

/-- A message that takes the short path (`Impl.SlhDsa.Arm.Thash4.shortTest`):
at least `lo n` lanes, shorter than a block. -/
abbrev Short (n : Nat) (σ : State) : Prop :=
  8 * Impl.SlhDsa.Arm.Thash4.lo n ≤ (σ.gpr .r2).toNat ∧ (σ.gpr .r2).toNat < 136

/-- After `k` lanes. -/
structure Base (n : Nat) (σ : State) (k : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  r4 : s.gpr .r4 = σ.gpr .r4
  r5 : s.gpr .r5 = lane32 σ k
  r6 : s.gpr .r6 = σ.gpr .r1
  r7 : s.gpr .r7 = σ.gpr .r2
  r8 : s.gpr .r8 = BitVec.ofNat 32 ((σ.gpr .r3).toNat - k)
  frame : Frame (chg σ n k) σ.mem s.mem
  saved : Spill.Saved s.mem (W σ) σ.gpr slots
  outs : ∀ j < k, bytesAt s.mem (outAt σ n j) n = Spec.Sha3.shake256 (msg σ j) n
  /-- For messages of the short path, the round constants, which their
  permutations take from the scratch space. -/
  rc : Short n σ → Proof.Sha3.Arm.RCs (rcb σ) s.mem

/-- Word `d` of the permutation's scratch space. -/
theorem rcb_addr (hp : Thash4Pre shakeFam n σ) {d : Nat} (hd : d < 824) :
    Proof.Sha512.Arm.A (rcb σ) d = W σ + BitVec.ofNat 64 (200 + d) := by
  have hW := wfit hp
  rw [Proof.Sha3.Arm.A_add, Proof.Sha512.Arm.A_eq (by omega_using [hW, hd])]

/-- The round constants are kept where only the Keccak state changes. -/
theorem rc_frame (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (hf : Frame [⟨W σ, 200⟩] m m')
    (h : Proof.Sha3.Arm.RCs (rcb σ) m) : Proof.Sha3.Arm.RCs (rcb σ) m' := by
  refine h.keep fun d hd hd' => hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  rw [List.mem_singleton] at hr; subst hr
  rw [rcb_addr hp (by omega_using [hd'])]
  exact Offset.disjoint_base _ (by omega_using [hd]) (by omega_using [hd'])

/-- A change of the Keccak state is one of `work` below its saved registers. -/
theorem Frame.work712 {m m' : Mem} (h : Frame [⟨W σ, 200⟩] m m') : Frame [⟨W σ, 712⟩] m m' :=
  h.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by decide)⟩

/-- What a lane changes of the state: `work` below its saved registers, and
the round constants only for a message of the general path. -/
theorem Base.keep (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k ≤ 4) {s s' : State} (hb : Base n σ k s)
    (rd : s'.rd = s.rd) (wr : s'.wr = s.wr) (sp : s'.sp = s.sp)
    (g : ∀ r, r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r7 ∨ r = .r8 → s'.gpr r = s.gpr r)
    (hf : Frame [⟨W σ, 712⟩] s.mem s'.mem)
    (hrc : Short n σ → Proof.Sha3.Arm.RCs (rcb σ) s.mem → Proof.Sha3.Arm.RCs (rcb σ) s'.mem) :
    Base n σ k s' where
  rd := rd.trans hb.rd
  wr := wr.trans hb.wr
  sp := sp.trans hb.sp
  r4 := (g _ (.inl rfl)).trans hb.r4
  r5 := (g _ (.inr (.inl rfl))).trans hb.r5
  r6 := (g _ (.inr (.inr (.inl rfl)))).trans hb.r6
  r7 := (g _ (.inr (.inr (.inr (.inl rfl))))).trans hb.r7
  r8 := (g _ (.inr (.inr (.inr (.inr rfl))))).trans hb.r8
  frame := hb.frame.trans (hf.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Region.sub_prefix (by simp only [workUsed]; omega_using [])⟩)
  saved := Spill.Saved.frame hb.saved slots_ok hf fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint_base _ (Nat.le_refl _) (by omega_using [])
  outs j hj := by
    rw [← hb.outs j hj]
    refine bytesAt_congr fun i hi => ?_
    have hd := out_work hp (j := j) (d := 0) (w := 712) (by omega_using [hj, hk]) (by omega_using [])
    rw [BitVec.add_zero] at hd
    exact hf.bytes (R := ⟨outAt σ n j, n⟩) (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hd)
      (by have h1 := hp.out_fit; have h2 := (σ.gpr .r1).isLt; simp only; omega_using [h1, h2]) hi
  rc h := hrc h (hb.rc h)

/-- A byte of the message of lane `k < 4`, framed by the lanes before it. -/
theorem msg_mem (hp : Thash4Pre shakeFam n σ) {k e : Nat} {s : State} (hk : k < 4) (hb : Base n σ k s)
    (he : e < (σ.gpr .r2).toNat) :
    s.mem (laneAt σ k + BitVec.ofNat 64 e) = σ.mem (laneAt σ k + BitVec.ofNat 64 e) := by
  have h1 := hp.len_le
  have h2 := kstr_le σ hk
  have h3 := hp.out_fit
  rw [laneAt_off]
  refine lanes_byte hp (by omega_using [hk]) hb.frame (by omega_using [he, h1, h2]) fun j hj => .inr ?_
  have := Nat.mul_le_mul_right ((σ.gpr .r1).toNat) (show j + 1 ≤ k by omega_using [hj])
  rw [Nat.succ_mul] at this
  omega_using [this, h3]

/-! ## Bytes of words -/

theorem writeW32_off (m : Mem) (p : Addr) (v : BitVec 32) {e i : Nat} (he : e < 2 ^ 32) (hi : i < 2 ^ 32) :
    (m.writeW (p + BitVec.ofNat 64 e) v) (p + BitVec.ofNat 64 i) =
      if e ≤ i ∧ i < e + 4 then v.extractLsb' (8 * (i - e)) 8 else m (p + BitVec.ofNat 64 i) := by
  rw [Proof.Sha3.Arm.writeW32_apply, Offset.sub_toNat' p (by omega_using [he]) (by omega_using [hi])]
  by_cases h₁ : e ≤ i
  · rw [ite_eq_left h₁]
    by_cases h₂ : i < e + 4
    · rw [ite_eq_left (by omega_using [h₁, h₂]), ite_eq_left ⟨h₁, h₂⟩]
    · rw [ite_eq_right (by omega_using [h₂]), ite_eq_right (fun h => h₂ h.2)]
  · rw [ite_eq_right h₁, ite_eq_right (by omega_using [h₁, hi, he]), ite_eq_right (fun h => h₁ h.1)]

theorem readW_ext (m : Mem) (a : Addr) {d : Nat} (hd : d < 4) :
    (m.readW a 32).extractLsb' (8 * d) 8 = m (a + BitVec.ofNat 64 d) := (Mem.readW_byte m a hd).symm

/-- Two words of the state at `p`, lane `j`, XORed with `u` and `v`, the
bytes `bs`. -/
theorem stateAt_xor2 {m : Mem} {p : Addr} {j : Nat} (hj : j < 25) {u v : BitVec 32} {bs : List Byte}
    (hbs : bs.length = 8) (hu : ∀ d < 4, u.extractLsb' (8 * d) 8 = bs.getD d 0)
    (hv : ∀ d < 4, v.extractLsb' (8 * d) 8 = bs.getD (d + 4) 0) :
    stateAt ((m.writeW (p + BitVec.ofNat 64 (8 * j)) (m.readW (p + BitVec.ofNat 64 (8 * j)) 32 ^^^ u)).writeW
      (p + BitVec.ofNat 64 (8 * j + 4)) (m.readW (p + BitVec.ofNat 64 (8 * j + 4)) 32 ^^^ v)) p =
      xorAt (stateAt m p) (8 * j) bs := by
  refine ext_bytes fun i hi => ?_
  rw [byteOf_stateAt _ _ hi, byteOf_xorAt _ _ _ hi, byteOf_stateAt _ _ hi, hbs,
    writeW32_off _ _ _ (by omega_using [hj]) (by omega_using [hi]),
    writeW32_off _ _ _ (by omega_using [hj]) (by omega_using [hi])]
  by_cases c₂ : 8 * j + 4 ≤ i ∧ i < 8 * j + 4 + 4
  · rw [ite_eq_left c₂, ite_eq_left ⟨by omega_using [c₂], by omega_using [c₂]⟩, BitVec.extractLsb'_xor,
      readW_ext _ _ (by omega_using [c₂]), Offset.add_add, show 8 * j + 4 + (i - (8 * j + 4)) = i by omega_using [c₂],
      hv _ (by omega_using [c₂]), show i - (8 * j + 4) + 4 = i - 8 * j by omega_using [c₂]]
  · rw [ite_eq_right c₂]
    by_cases c₁ : 8 * j ≤ i ∧ i < 8 * j + 4
    · rw [ite_eq_left c₁, ite_eq_left ⟨c₁.1, by omega_using [c₁]⟩, BitVec.extractLsb'_xor,
        readW_ext _ _ (by omega_using [c₁]), Offset.add_add, show 8 * j + (i - 8 * j) = i by omega_using [c₁],
        hu _ (by omega_using [c₁])]
    · rw [ite_eq_right c₁, ite_eq_right (by omega_using [c₁, c₂])]

/-! ## A row -/

/-- The 8 bytes of message `k` after its first `8 w`. -/
abbrev chunk8 (σ : State) (k w : Nat) : List Byte := ((msg σ k).drop (8 * w)).take 8

theorem length_msg (k : Nat) : (msg σ k).length = (σ.gpr .r2).toNat := by simp [msg, bytesAt]

theorem chunk8_getD (k w : Nat) {d : Nat} (hd : d < 8) (hl : 8 * w + d < (σ.gpr .r2).toNat) :
    (chunk8 σ k w).getD d 0 = σ.mem (laneAt σ k + BitVec.ofNat 64 (8 * w + d)) := by
  simp [msg, bytesAt, List.getD_eq_getElem?_getD, List.getElem?_drop, hd, hl]

theorem length_chunk8 (k : Nat) {w : Nat} (hw : 8 * w + 8 ≤ (σ.gpr .r2).toNat) : (chunk8 σ k w).length = 8 := by
  simp [length_msg]; omega_using [hw]

/-- Absorbing a row. -/
theorem rep_step {w : Nat} (hw8 : 8 * w + 8 ≤ (σ.gpr .r2).toNat) (k : Nat) :
    Rep 136 ((msg σ k).take (8 * (w + 1))) =
      if w % 17 = 16 then keccakF (xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w))
      else xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w) := by
  have hl : ((msg σ k).take (8 * w)).length = 8 * w := by
    rw [List.length_take, length_msg]; omega_using [hw8]
  have hm : ((msg σ k).take (8 * w)).length % 136 = 8 * (w % 17) := by rw [hl]; omega_using []
  rw [show 8 * (w + 1) = 8 * w + 8 by omega_using [], List.take_add,
    rep_append (by decide) (by decide) _ _ (by rw [length_chunk8 k hw8]; decide)
      (by rw [hm, length_chunk8 k hw8]; omega_using []),
    hm, length_chunk8 k hw8]
  by_cases h : w % 17 = 16
  · rw [ite_eq_left (show 8 * (w % 17) + 8 = 136 by omega_using [h]), ite_eq_left h]
  · rw [ite_eq_right (show ¬ 8 * (w % 17) + 8 = 136 by omega_using [h]), ite_eq_right h]

/-- In the loop over the rows of lane `k`, after `w` of them. -/
structure LInv (n : Nat) (σ : State) (k w : Nat) (s : State) : Prop where
  base : Base n σ k s
  r9 : s.gpr .r9 = lane32 σ k + BitVec.ofNat 32 (8 * w)
  r10 : s.gpr .r10 = BitVec.ofNat 32 ((σ.gpr .r2).toNat - 8 * w)
  r11 : s.gpr .r11 = σ.gpr .r4 + BitVec.ofNat 32 (8 * (w % 17))
  st : stateAt s.mem (W σ) = Rep 136 ((msg σ k).take (8 * w))

/-- After a row. -/
structure RowPost (n : Nat) (σ : State) (k w : Nat) (s : State) : Prop where
  base : Base n σ k s
  r9 : s.gpr .r9 = lane32 σ k + BitVec.ofNat 32 (8 * (w + 1))
  r10 : s.gpr .r10 = BitVec.ofNat 32 ((σ.gpr .r2).toNat - 8 * (w + 1))
  r11 : s.gpr .r11 = σ.gpr .r4 + BitVec.ofNat 32 (8 * (w % 17) + 8)
  st : stateAt s.mem (W σ) = xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w)
  z : s.z = decide (w % 17 = 16)

theorem row_ok (hp : Thash4Pre shakeFam n σ) {k w : Nat} (hk : k < 4) (hw : 8 * w + 8 ≤ (σ.gpr .r2).toNat)
    {s : State} (hI : LInv n σ k w s) : WP isa (.block row) s (RowPost n σ k w) := by
  have hL := hp.len_le
  have hW := wfit hp
  have hj : w % 17 < 17 := Nat.mod_lt _ (by decide)
  have hwr := hI.base.wr
  unfold row
  refine wp_ldr (a := laneAt σ k + BitVec.ofNat 64 (8 * w)) (by decide)
    (by rw [hI.r9, BitVec.add_zero]; exact addr_lane hp hk (by omega_using [hw, hL]))
    (rw_of (in_lane hp hwr hk (by omega_using [hw, hL]))) fun s₁ u₁ => ?_
  refine wp_ldr (a := W σ + BitVec.ofNat 64 (8 * (w % 17))) (by decide)
    (by rw [u₁.other _ (by decide), hI.r11, BitVec.add_zero]; exact addr_work hp (by omega_using [hj]))
    (rw_of (in_work hp (by rw [u₁.wr, hwr]) (by omega_using [hj]))) fun s₂ u₂ => ?_
  refine wp_eor (op2_reg _ _) fun s₃ u₃ => ?_
  refine wp_str (a := W σ + BitVec.ofNat 64 (8 * (w % 17))) (by decide)
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hI.r11, BitVec.add_zero]
        exact addr_work hp (by omega_using [hj]))
    (in_work hp (by rw [u₃.wr, u₂.wr, u₁.wr, hwr]) (by omega_using [hj])) fun s₄ m₄ => ?_
  refine wp_ldr (a := laneAt σ k + BitVec.ofNat 64 (8 * w + 4)) (by decide)
    (by rw [m₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hI.r9,
          Offset.add_add]
        exact addr_lane hp hk (by omega_using [hw, hL]))
    (rw_of (in_lane hp (by rw [m₄.wr, u₃.wr, u₂.wr, u₁.wr, hwr]) hk (by omega_using [hw, hL]))) fun s₅ u₅ => ?_
  refine wp_ldr (a := W σ + BitVec.ofNat 64 (8 * (w % 17) + 4)) (by decide)
    (by rw [u₅.other _ (by decide), m₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
          u₁.other _ (by decide), hI.r11, Offset.add_add]
        exact addr_work hp (by omega_using [hj]))
    (rw_of (in_work hp (by rw [u₅.wr, m₄.wr, u₃.wr, u₂.wr, u₁.wr, hwr]) (by omega_using [hj]))) fun s₆ u₆ => ?_
  refine wp_eor (op2_reg _ _) fun s₇ u₇ => ?_
  refine wp_str (a := W σ + BitVec.ofNat 64 (8 * (w % 17) + 4)) (by decide)
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), m₄.gpr,
          u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hI.r11, Offset.add_add]
        exact addr_work hp (by omega_using [hj]))
    (in_work hp (by rw [u₇.wr, u₆.wr, u₅.wr, m₄.wr, u₃.wr, u₂.wr, u₁.wr, hwr]) (by omega_using [hj]))
    fun s₈ m₈ => ?_
  refine wp_add (op2_imm (by decide)) fun s₉ u₉ => wp_add (op2_imm (by decide)) fun s₁₀ u₁₀ =>
    wp_sub (op2_imm (by decide)) fun s₁₁ u₁₁ => wp_sub (op2_reg _ _) fun s₁₂ u₁₂ =>
    wp_cmp (op2_imm (by decide)) fun s₁₃ u₁₃ hz => WP.block_nil ?_
  obtain g : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → s₁₃.gpr r = s.gpr r :=
    fun r h0 h1 h9 h10 h11 => by
      rw [u₁₃.gpr, u₁₂.other r h0, u₁₁.other r h10, u₁₀.other r h11, u₉.other r h9, m₈.gpr, u₇.other r h1,
        u₆.other r h1, u₅.other r h0, m₄.gpr, u₃.other r h1, u₂.other r h1, u₁.other r h0]
  obtain e₁₁ : s₁₁.gpr .r11 = σ.gpr .r4 + BitVec.ofNat 32 (8 * (w % 17) + 8) := by
    rw [u₁₁.other _ (by decide), u₁₀.gpr, u₉.other _ (by decide), m₈.gpr, u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), m₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hI.r11, show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, Offset.add_add]
  obtain e₄ : s₁₁.gpr .r4 = σ.gpr .r4 := by
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr, u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), m₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hI.base.r4]
  -- the memory
  obtain hP4 : s₄.mem.readW (laneAt σ k + BitVec.ofNat 64 (8 * w + 4)) 32 =
      s.mem.readW (laneAt σ k + BitVec.ofNat 64 (8 * w + 4)) 32 := by
    rw [m₄.mem, u₃.mem, u₂.mem, u₁.mem]
    refine Mem.readW_writeW_sep ?_ (by decide)
    have h2 := kstr_le σ hk
    have hd := lane_work hp (e := k * (σ.gpr .r1).toNat + (8 * w + 4)) (l := 4) (d := 8 * (w % 17)) (w := 4)
      (by omega_using [h2, hw, hL]) (by omega_using [hj])
    rw [← laneAt_off] at hd
    exact hd.sep (Region.contains_self _ _) (Region.contains_self _ _)
  obtain hA4 : s₄.mem.readW (W σ + BitVec.ofNat 64 (8 * (w % 17) + 4)) 32 =
      s.mem.readW (W σ + BitVec.ofNat 64 (8 * (w % 17) + 4)) 32 := by
    rw [m₄.mem, u₃.mem, u₂.mem, u₁.mem]
    exact Mem.readW_writeW_sep (Offset.sep _ (by omega_using []) (by omega_using [hj]) (by omega_using [hj]))
      (by decide)
  obtain hm : s₁₃.mem = (s.mem.writeW (W σ + BitVec.ofNat 64 (8 * (w % 17)))
      (s.mem.readW (W σ + BitVec.ofNat 64 (8 * (w % 17))) 32 ^^^ s.mem.readW (laneAt σ k + BitVec.ofNat 64 (8 * w)) 32)).writeW
      (W σ + BitVec.ofNat 64 (8 * (w % 17) + 4))
      (s.mem.readW (W σ + BitVec.ofNat 64 (8 * (w % 17) + 4)) 32 ^^^
        s.mem.readW (laneAt σ k + BitVec.ofNat 64 (8 * w + 4)) 32) := by
    rw [u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, m₈.mem, u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.gpr,
      u₇.mem, u₆.mem, u₅.mem, hP4, hA4, m₄.mem, u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₃.mem, u₂.mem,
      u₁.mem]
  have hc8 := length_chunk8 (σ := σ) k hw
  have hmsg : ∀ d < 8, s.mem (laneAt σ k + BitVec.ofNat 64 (8 * w + d)) = (chunk8 σ k w).getD d 0 := fun d hd => by
    rw [msg_mem hp hk hI.base (by omega_using [hd, hw]), chunk8_getD k w hd (by omega_using [hd, hw])]
  have f200 : Frame [⟨W σ, 200⟩] s.mem s₁₃.mem := by
    rw [hm]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))
  refine ⟨Base.keep hp (by omega_using [hk]) hI.base ?_ ?_ ?_ ?_ (Frame.work712 f200) (fun _ => rc_frame hp f200),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₁₃.rd, u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, m₈.rd, u₇.rd, u₆.rd, u₅.rd, m₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₁₃.wr, u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, m₈.wr, u₇.wr, u₆.wr, u₅.wr, m₄.wr, u₃.wr, u₂.wr, u₁.wr]
  · rw [u₁₃.sp, u₁₂.sp, u₁₁.sp, u₁₀.sp, u₉.sp, m₈.sp, u₇.sp, u₆.sp, u₅.sp, m₄.sp, u₃.sp, u₂.sp, u₁.sp]
  · rintro r (rfl | rfl | rfl | rfl | rfl) <;> exact g _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [u₁₃.gpr, u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, m₈.gpr,
      u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), m₄.gpr, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hI.r9, show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
      Offset.add_add, show 8 * w + 8 = 8 * (w + 1) by omega_using []]
  · rw [u₁₃.gpr, u₁₂.other _ (by decide), u₁₁.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr,
      u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), m₄.gpr, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hI.r10, show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
      VG.Proof.MdStream.Arm.sub_ofNat (by omega_using [hw]), show (σ.gpr .r2).toNat - 8 * w - 8 =
        (σ.gpr .r2).toNat - 8 * (w + 1) by omega_using []]
  · rw [u₁₃.gpr, u₁₂.other _ (by decide), e₁₁]
  · rw [u₁₃.mem, ← u₁₃.mem, hm, stateAt_xor2 (by omega_using [hj]) hc8 (fun d hd => by
        rw [readW_ext _ _ hd, Offset.add_add, hmsg d (by omega_using [hd])])
      (fun d hd => by
        rw [readW_ext _ _ hd, Offset.add_add, show 8 * w + 4 + d = 8 * w + (d + 4) by omega_using [],
          hmsg (d + 4) (by omega_using [hd])]), hI.st]
  · rw [hz, u₁₂.gpr, e₁₁, e₄, Offset.add_sub_cancel_left, show (136 : BitVec 32) = BitVec.ofNat 32 136 from rfl,
      VG.Proof.MdStream.Arm.sub_beq (by omega_using [hj]) (by decide)]
    exact decide_eq_decide.mpr (by omega_using [hj])

/-! ## The permutation -/

/-- `Base` over code that changes no memory and none of `r4`–`r8`. -/
theorem Base.regs (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k ≤ 4) {s s' : State} (hb : Base n σ k s)
    (rd : s'.rd = s.rd) (wr : s'.wr = s.wr) (sp : s'.sp = s.sp)
    (g : ∀ r, r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r7 ∨ r = .r8 → s'.gpr r = s.gpr r) (hm : s'.mem = s.mem) :
    Base n σ k s' :=
  hb.keep hp hk rd wr sp g (by rw [hm]; exact Frame.refl _ _) fun _ h => by rw [hm]; exact h

private theorem Base.of_fupd (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k ≤ 4) {s s' : State} (hb : Base n σ k s)
    (u : Fupd s s') : Base n σ k s' :=
  hb.regs hp hk u.rd u.wr u.sp (fun r _ => by rw [u.gpr]) u.mem

private theorem LInv.of_fupd (hp : Thash4Pre shakeFam n σ) {k w : Nat} (hk : k ≤ 4) {s s' : State} (h : LInv n σ k w s)
    (u : Fupd s s') : LInv n σ k w s' where
  base := h.base.of_fupd hp hk u
  r9 := by rw [u.gpr]; exact h.r9
  r10 := by rw [u.gpr]; exact h.r10
  r11 := by rw [u.gpr]; exact h.r11
  st := by rw [u.mem]; exact h.st

/-- The permutation of the state at `work`, for a message of the general
path. -/
theorem perm_ok (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k ≤ 4) (hl : ¬ Short n σ) {s : State}
    (hb : Base n σ k s) :
    WP isa perm s fun t => Base n σ k t ∧ (∀ r ∈ preserved, r ≠ .lr → t.gpr r = s.gpr r) ∧
      stateAt t.mem (W σ) = keccakF (stateAt s.mem (W σ)) := by
  have hW := wfit hp
  have ea := addr_work hp (d := 200) (by decide)
  unfold perm
  refine WP.seq (wp_mov (op2_reg _ _) fun s₁ u₁ => wp_add (op2_imm (by decide)) fun s₂ u₂ => WP.block_nil ?_)
  refine Proof.Sha3.Arm.call_ok (st := σ.gpr .r4) (scr := σ.gpr .r4 + BitVec.ofNat 32 200)
    (by rw [u₂.other _ (by decide), u₁.gpr, hb.r4])
    (by rw [u₂.gpr, u₁.other _ (by decide), hb.r4]; rfl) (by omega_using [hW])
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 200 < 2 ^ 32 by decide),
      Nat.mod_eq_of_lt (by omega_using [hW])]; omega_using [hW])
    (by show Region.Disjoint ⟨W σ, 200⟩ ⟨State.addr (σ.gpr .r4 + BitVec.ofNat 32 200), 512⟩
        rw [ea]; exact Offset.base_disjoint _ (Nat.le_refl _) (by decide))
    (Covers.of_sub fun r hr => ⟨⟨W σ, workLen⟩, by rw [u₂.wr, u₁.wr, hb.wr, hp.wr]; simp, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, by simp, by simp only [workLen]; omega_using []⟩
      · exact ⟨200, ea, by simp only [workLen]; omega_using []⟩⟩)
    fun t rd wr sp cs _ _ f e => ⟨?_, fun r hr hl => ?_, ?_⟩
  · refine hb.keep hp hk (by rw [rd, u₂.rd, u₁.rd]) (by rw [wr, u₂.wr, u₁.wr]) (by rw [sp, u₂.sp, u₁.sp])
      (fun r hr => ?_) ?_ ?_
    · have h : r ∈ preserved ∧ r ≠ .lr ∧ r ≠ .r0 ∧ r ≠ .r1 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [cs r h.1 h.2.1, u₂.other r h.2.2.2, u₁.other r h.2.2.1]
    · rw [u₂.mem, u₁.mem] at f
      refine f.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Region.sub_prefix (by decide)
      · show Region.Sub ⟨State.addr (σ.gpr .r4 + BitVec.ofNat 32 200), 512⟩ _
        rw [ea]; exact Offset.sub_base _ (by decide)
    · exact fun h _ => absurd h hl
  · have h : r ≠ .r0 ∧ r ≠ .r1 := by
      revert hr hl; revert r; decide
    rw [cs r hr hl, u₂.other r h.2, u₁.other r h.1]
  · rw [e, u₂.mem, u₁.mem]

/-! ## The loop over the rows -/

theorem body_ok (hp : Thash4Pre shakeFam n σ) {k w : Nat} (hk : k < 4) (hw : w + 1 ≤ nw σ) {s : State}
    (hI : LInv n σ k w s) :
    WP isa body s fun t => LInv n σ k (w + 1) t ∧ t.z = decide (w + 1 = nw σ) := by
  have hmod := hp.len_mod
  have hw8 : 8 * w + 8 ≤ (σ.gpr .r2).toNat := by simp only [nw] at hw; omega_using [hw, hmod]
  have hj : w % 17 < 17 := Nat.mod_lt _ (by decide)
  have hk4 : k ≤ 4 := by omega_using [hk]
  unfold body
  refine WP.seq (WP.mono (row_ok hp hk hw8 hI) fun t ht => ?_)
  refine WP.seq (WP.mono (Q := LInv n σ k (w + 1)) ?_ fun t₁ h₁ => ?_)
  · refine WP.ite (decide (w % 17 = 16)) (by rw [show isa.eval .eq t = some t.z from rfl, ht.z]) (fun hb => ?_)
      (fun hb => ?_)
    · have h16 : w % 17 = 16 := of_decide_eq_true hb
      refine WP.seq (WP.mono (perm_ok hp hk4 (fun (h : Short n σ) => absurd h.2
          (by simp only [nw] at hw; omega_using [hw, hmod, h16])) ht.base)
        fun v ⟨hbv, hg, hst⟩ => ?_)
      refine wp_mov (op2_reg _ _) fun v₁ u₁ => WP.block_nil ?_
      refine ⟨hbv.regs hp hk4 u₁.rd u₁.wr u₁.sp (fun r hr => u₁.other r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)) u₁.mem,
        ?_, ?_, ?_, ?_⟩
      · rw [u₁.other _ (by decide), hg _ (by decide) (by decide), ht.r9]
      · rw [u₁.other _ (by decide), hg _ (by decide) (by decide), ht.r10]
      · rw [u₁.gpr, hbv.r4, show 8 * ((w + 1) % 17) = 0 by omega_using [h16]]; simp
      · rw [u₁.mem, hst, ht.st, rep_step hw8, ite_eq_left h16]
    · have h16 : ¬ w % 17 = 16 := fun h => by simp [h] at hb
      refine WP.block_nil ⟨ht.base, ht.r9, ht.r10, ?_, ?_⟩
      · rw [ht.r11, show 8 * (w % 17) + 8 = 8 * ((w + 1) % 17) by omega_using [h16, hj]]
      · rw [ht.st, rep_step hw8, ite_eq_right h16]
  · refine wp_cmp (op2_imm (by decide)) fun t₂ u₂ hz => WP.block_nil ⟨h₁.of_fupd hp hk4 u₂, ?_⟩
    rw [hz, h₁.r10, VG.Proof.MdStream.Arm.cmp0 (by have := (σ.gpr .r2).isLt; omega_using [this])]
    exact decide_eq_decide.mpr (by simp only [nw] at hw ⊢; omega_using [hw, hmod])

theorem absorb_ok (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k < 4) {s : State} (hI : LInv n σ k 0 s) :
    WP isa (.loop body .ne) s (LInv n σ k (nw σ)) := by
  have h0 := hp.len_pos
  have hmod := hp.len_mod
  have hpos : 1 ≤ nw σ := by simp only [nw]; omega_using [h0, hmod]
  refine WP.loop (M := isa) (Q := LInv n σ k (nw σ))
    (fun (m : Nat) (t : State) => ∃ w, m = nw σ - w ∧ w + 1 ≤ nw σ ∧ LInv n σ k w t) ?_ (nw σ) s
    ⟨0, rfl, hpos, hI⟩
  rintro m t ⟨w, rfl, hw, hIw⟩
  refine WP.mono (body_ok hp hk hw hIw) fun t' ⟨h1, hz⟩ => ?_
  have ev : isa.eval .ne t' = some (!t'.z) := rfl
  by_cases e : w + 1 = nw σ
  · exact Or.inl ⟨by rw [ev, hz, decide_eq_true e]; rfl, e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev, hz, decide_eq_false e]; rfl, _, by omega_using [hw, e], w + 1, rfl,
      by omega_using [hw, e], h1⟩

end VG.Proof.SlhDsa.Arm.Thash4
