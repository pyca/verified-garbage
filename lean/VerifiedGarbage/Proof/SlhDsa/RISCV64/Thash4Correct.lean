module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4
public import VerifiedGarbage.Proof.SlhDsa.Shake
public import VerifiedGarbage.Proof.Sha3.Stream
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Absorb
import VerifiedGarbage.Spec.Sha3.Contract
import VerifiedGarbage.TCB.Artifact
import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Sha3.Arith

-- separate module: it builds in parallel with the constant-time checks (`Thash4CT`).

/-!
# SLH-DSA on RISC-V: the SHAKE `thash`, correctness

`Thash4.thash L n` from a state satisfying `Thash4Pre shakeFam L n` ends with
each output `SHAKE256` of its message, the calling convention's registers
kept, and memory changed only in the outputs, the first `workUsed` bytes of
`work` and the permutation's frame below the stack pointer (`correct`). As
AArch64's (`Proof/SlhDsa/AArch64/Thash4Correct.lean`): the prologue
(`pro_ok`), the loop that absorbs a doubleword of each message at a time with
the invariant `Inv` (`body_ok`), the padding, the last permutation, the
extraction and the restoring of the registers. State `k` is the 200 bytes at
`work + 200 k` (`St`), which a call of `vg_keccak_f1600` permutes (`permK_ok`,
from the permutation's contract, `Proof.Sha3.permuteRISCV64`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Thash4

open VG VG.RISCV64 VG.RISCV64.Steps
open VG.Impl.SlhDsa.RISCV64.Thash4
open VG.Proof.Sha3 (byteOf xorAt xorByte Rep rep_nil rep_append byteOf_xorAt byteOf_xorByte ext_bytes
  byteOf_stateAt)
open VG.Spec.Sha3 (bytesAt keccakF stateAt)
open VG.Proof.SlhDsa (finalState)
open VG.Proof.SlhDsa.RISCV64 (Thash4Pre msg outAt thash4Changes workLen workUsed t4Stack)

abbrev KState := Spec.Sha3.State

/-! ## Memory, byte by byte -/

theorem addOf (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Byte `j < 8` of the doubleword at `a`. -/
theorem byte_readW (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    m (a + BitVec.ofNat 64 j) = (m.readW a 64).extractLsb' (8 * j) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hj]
  simp only [Mem.readW]
  rfl

/-- Byte `j < 8` of a doubleword written. -/
theorem writeW_in (m : Mem) (a : Addr) (v : BitVec 64) {j : Nat} (hj : j < 8) :
    (m.writeW a v) (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  rw [byte_readW (m.writeW a v) a hj, Mem.readW_writeW_self64]

/-- A byte outside a doubleword written. -/
theorem writeW_out (m : Mem) (a : Addr) (v : BitVec 64) {x : Addr} (h : 8 ≤ (x - a).toNat) :
    (m.writeW a v) x = m x :=
  Mem.write_apply (n := 8) (by omega_using [h])

theorem readW_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 8⟩ r) : m'.readW a 64 = m.readW a 64 :=
  hf.readW (r := ⟨a, 8⟩) (by simp [Region.Contains]) hd (by decide)

/-- An address at an offset below `2⁶⁴` of an 8-byte aligned one, by a
multiple of 8, is 8-byte aligned. -/
theorem al8 {p : Addr} {d : Nat} (hp : p.toNat % 8 = 0) (hd : d % 8 = 0) (hfit : p.toNat + d < 2 ^ 64) :
    (p + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega_using [hfit]),
    Nat.mod_eq_of_lt hfit]
  omega_using [hp, hd]

/-! ## The states

State `k` is the 200 bytes at `p + 200 k`, as `stateAt` reads it. -/

/-- The first `nl` states at `p`. -/
def St (m : Mem) (p : Addr) (nl : Nat) (A : Nat → KState) : Prop :=
  ∀ k < nl, stateAt m (p + BitVec.ofNat 64 (200 * k)) = A k

theorem st_of_bytes {m : Mem} {p : Addr} {nl : Nat} {A : Nat → KState}
    (h : ∀ k < nl, ∀ q < 200, m (p + BitVec.ofNat 64 (200 * k + q)) = byteOf (A k) q) : St m p nl A :=
  fun k hk => ext_bytes fun q hq => by rw [byteOf_stateAt _ _ hq, addOf, h k hk q hq]

theorem byte_of_st {m : Mem} {p : Addr} {nl : Nat} {A : Nat → KState} (h : St m p nl A) {k q : Nat}
    (hk : k < nl) (hq : q < 200) : m (p + BitVec.ofNat 64 (200 * k + q)) = byteOf (A k) q := by
  rw [← h k hk, byteOf_stateAt _ _ hq, addOf]

theorem st_congr {m : Mem} {p : Addr} {nl : Nat} {A B : Nat → KState} (h : St m p nl A)
    (e : ∀ k < nl, A k = B k) : St m p nl B := fun k hk => by rw [← e k hk]; exact h k hk

/-- Memory that frames `rs` keeps the states at `p` if none of `rs` meets
their 800 bytes. -/
theorem st_frame {m m' : Mem} {p : Addr} {nl : Nat} {A : Nat → KState} (h : St m p nl A) (hnl : nl ≤ 4)
    (hp : p.toNat + 800 ≤ 2 ^ 64) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 800⟩ r) : St m' p nl A := fun k hk => by
  rw [← h k hk]
  refine Proof.Sha3.stateAt_congr fun i hi => ?_
  rw [addOf]
  refine hf _ fun r hr hc => hd r hr _ ?_ hc
  exact Offset.contains_base _ (by omega_using [hi, hk, hnl]) (by omega_using [hi, hk, hnl, hp])

/-- The distance between byte `e` and doubleword `d` of the states, at
least 8 unless the byte is in the doubleword. -/
theorem far {p : Addr} {d e : Nat} (hd : d + 8 ≤ 800) (he : e < 800)
    (h : ¬ (d ≤ e ∧ e < d + 8)) : 8 ≤ (p + BitVec.ofNat 64 e - (p + BitVec.ofNat 64 d)).toNat := by
  rw [Offset.sub_toNat' _ (by omega_using [hd]) (by omega_using [he])]
  split <;> rename_i hs <;> omega_using [h, hs, hd, he]

/-- Writing doubleword `i` of state `k`, its bytes those of the lane XORed
with `bs`. -/
theorem st_xorLane {m : Mem} {p : Addr} {nl : Nat} {A : Nat → KState} (h : St m p nl A) (hnl : nl ≤ 4)
    {i k : Nat} (hi : i < 25) (hk : k < nl) {v : BitVec 64} {bs : List Byte}
    (hbs : bs.length = 8)
    (hv : ∀ d < 8, v.extractLsb' (8 * d) 8 = m (p + BitVec.ofNat 64 (200 * k + 8 * i + d)) ^^^ bs.getD d 0) :
    St (m.writeW (p + BitVec.ofNat 64 (200 * k + 8 * i)) v) p nl
      (fun k' => if k' = k then xorAt (A k') (8 * i) bs else A k') := by
  refine st_of_bytes fun k' hk' q hq => ?_
  by_cases c : k' = k ∧ q / 8 = i
  · obtain ⟨rfl, hqi⟩ := c
    have e : p + BitVec.ofNat 64 (200 * k' + q) = p + BitVec.ofNat 64 (200 * k' + 8 * i) + BitVec.ofNat 64 (q % 8) := by
      rw [addOf]; congr 2; omega_using [hqi]
    rw [e, writeW_in _ _ _ (by omega_using []), hv _ (by omega_using []),
      show 200 * k' + 8 * i + q % 8 = 200 * k' + q by omega_using [hqi], byte_of_st h hk hq, ite_eq_left rfl,
      byteOf_xorAt _ _ _ hq, hbs, ite_eq_left (by omega_using [hqi]), show q - 8 * i = q % 8 by omega_using [hqi]]
  · rw [writeW_out _ _ _ (far (by omega_using [hi, hk, hnl]) (by omega_using [hq, hk', hnl])
        (fun h' => c (by
        have e1 : k' = k := by omega
        exact ⟨e1, by omega⟩))), byte_of_st h hk' hq]
    by_cases e : k' = k
    · subst e
      have c' : q / 8 ≠ i := fun h => c ⟨rfl, h⟩
      rw [ite_eq_left rfl, byteOf_xorAt _ _ _ hq, hbs, ite_eq_right (by omega_using [c'])]
    · rw [ite_eq_right e]

/-- Writing doubleword `i` of state `k`, its bytes those of the lane with `b`
XORed into byte `d₀`. -/
theorem st_xorByte {m : Mem} {p : Addr} {nl : Nat} {A : Nat → KState} (h : St m p nl A) (hnl : nl ≤ 4)
    {i k d₀ : Nat} (hi : i < 25) (hk : k < nl) (hd₀ : d₀ < 8) {v : BitVec 64}
    {b : Byte}
    (hv : ∀ d < 8, v.extractLsb' (8 * d) 8 =
      m (p + BitVec.ofNat 64 (200 * k + 8 * i + d)) ^^^ (if d = d₀ then b else 0)) :
    St (m.writeW (p + BitVec.ofNat 64 (200 * k + 8 * i)) v) p nl
      (fun k' => if k' = k then xorByte (A k') (8 * i + d₀) b else A k') := by
  refine st_of_bytes fun k' hk' q hq => ?_
  by_cases c : k' = k ∧ q / 8 = i
  · obtain ⟨rfl, hqi⟩ := c
    have e : p + BitVec.ofNat 64 (200 * k' + q) = p + BitVec.ofNat 64 (200 * k' + 8 * i) + BitVec.ofNat 64 (q % 8) := by
      rw [addOf]; congr 2; omega_using [hqi]
    rw [e, writeW_in _ _ _ (by omega_using []), hv _ (by omega_using []),
      show 200 * k' + 8 * i + q % 8 = 200 * k' + q by omega_using [hqi], byte_of_st h hk hq, ite_eq_left rfl,
      byteOf_xorByte _ _ _ hq]
    by_cases e2 : q % 8 = d₀
    · rw [ite_eq_left e2, ite_eq_left (by omega_using [e2, hqi])]
    · rw [ite_eq_right e2, ite_eq_right (by omega_using [e2, hqi])]; exact BitVec.xor_zero
  · rw [writeW_out _ _ _ (far (by omega_using [hi, hk, hnl]) (by omega_using [hq, hk', hnl])
        (fun h' => c (by
        have e1 : k' = k := by omega
        exact ⟨e1, by omega⟩))), byte_of_st h hk' hq]
    by_cases e : k' = k
    · subst e
      have c' : q / 8 ≠ i := fun h => c ⟨rfl, h⟩
      rw [ite_eq_left rfl, byteOf_xorByte _ _ _ hq, ite_eq_right (by omega_using [c', hd₀])]
    · rw [ite_eq_right e]

theorem byteOf_zero (q : Nat) : byteOf Spec.Sha3.zero q = 0 := by
  have : (Spec.Sha3.zero)[q / 8]! = 0 := by
    by_cases h : q / 8 < 25
    · rw [getElem!_pos Spec.Sha3.zero (q / 8) h]; simp [Spec.Sha3.zero]
    · rw [getElem!_neg Spec.Sha3.zero (q / 8) h]; rfl
  rw [byteOf, this]; simp

/-! ## The entry state -/

section
variable (σ : State)

abbrev inp : Addr := σ.gpr .a0
abbrev str : Nat := (σ.gpr .a1).toNat
abbrev mlen : Nat := (σ.gpr .a2).toNat
abbrev W : Addr := σ.gpr .a4
abbrev laneP (k : Nat) : Addr := inp σ + BitVec.ofNat 64 (k * str σ)
abbrev lanesR (nl : Nat) : Region := ⟨inp σ, nl * str σ⟩
abbrev workR : Region := ⟨W σ, workLen⟩
/-- What the code may change, from the entry state: the work it uses, and
the stack the permutation uses. -/
abbrev wk : List Region := [⟨W σ, workUsed⟩, below σ.sp t4Stack]
/-- The number of doublewords of each message. -/
abbrev nw : Nat := mlen σ / 8

end

variable {nl n : Nat} {σ : State}

theorem work_fit' (hp : Thash4Pre shakeFam nl n σ) : (W σ).toNat + 1440 ≤ 2 ^ 64 := hp.work_fit

theorem wr_work (hp : Thash4Pre shakeFam nl n σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions s.wr (W σ + BitVec.ofNat 64 d) k :=
  ⟨workR σ, by rw [hw, hp.wr]; simp, Offset.contains_base _ h (by have := h; simp only [workLen] at this; omega_using [this])⟩

theorem rw_work (hp : Thash4Pre shakeFam nl n σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions (s.rd ++ s.wr) (W σ + BitVec.ofNat 64 d) k :=
  let ⟨r, hr, hc⟩ := wr_work hp hw h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem al_work (hp : Thash4Pre shakeFam nl n σ) {d : Nat} (hd : d % 8 = 0) (h : d < workLen) :
    (W σ + BitVec.ofNat 64 d).toNat % 8 = 0 :=
  al8 hp.work_al hd (by have := work_fit' hp; simp only [workLen] at h; omega_using [this, h])

theorem str_lt (hp : Thash4Pre shakeFam nl n σ) : nl * str σ ≤ 2 ^ 64 := by
  have h1 := hp.lanes_fit
  show nl * (σ.gpr .a1).toNat ≤ 2 ^ 64
  omega_using [h1]

theorem kstr_le {k : Nat} (hk : k < nl) : k * str σ + str σ ≤ nl * str σ := by
  have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ nl by omega_using [hk])
  rw [Nat.succ_mul] at this; exact this

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = inp σ + BitVec.ofNat 64 (k * str σ + d) :=
  addOf _ _ _

theorem laneP_zero : laneP σ 0 = σ.gpr .a0 := by simp [laneP, inp]

theorem laneP_succ (k : Nat) : laneP σ (k + 1) = laneP σ k + σ.gpr .a1 := by
  simp only [laneP, inp, str]
  rw [Nat.succ_mul, ← addOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem laneP_al (hp : Thash4Pre shakeFam nl n σ) {k d : Nat} (hk : k < nl) (hd : d % 8 = 0)
    (hle : d < str σ) : (laneP σ k + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have := str_lt hp
  have h2 := kstr_le (σ := σ) hk
  have ha := hp.stride_al
  rw [laneP_off]
  refine al8 hp.in_al ?_ ?_
  · have : (k * str σ) % 8 = 0 := by simp only [str]; rw [Nat.mul_mod, ha, Nat.mul_zero, Nat.zero_mod]
    omega_using [this, hd]
  · have h1 := hp.lanes_fit
    simp only [str, inp] at this h2 h1 hle ⊢
    omega_using [h1, h2, hle]

theorem rd_lane (hp : Thash4Pre shakeFam nl n σ) {s : State} (hw : s.wr = σ.wr) {k d : Nat} (hk : k < nl)
    (hd : d + 8 ≤ str σ) : InRegions (s.rd ++ s.wr) (laneP σ k + BitVec.ofNat 64 d) 8 := by
  have := str_lt hp
  refine ⟨lanesR σ nl, List.mem_append_right _ (by rw [hw, hp.wr]; simp), ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, h2]) (by omega_using [hd, h2, this])

theorem wr_lane (hp : Thash4Pre shakeFam nl n σ) {s : State} (hw : s.wr = σ.wr) {k d : Nat} (hk : k < nl)
    (hd : d + 8 ≤ str σ) : InRegions s.wr (laneP σ k + BitVec.ofNat 64 d) 8 := by
  have := str_lt hp
  refine ⟨lanesR σ nl, by rw [hw, hp.wr]; simp, ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, h2]) (by omega_using [hd, h2, this])

/-- A byte of the lanes, framed by the work. -/
theorem lane_byte {m : Mem} (hp : Thash4Pre shakeFam nl n σ) (hf : Frame (wk σ) σ.mem m) {a : Addr}
    (ha : (lanesR σ nl).Contains a 1) : m a = σ.mem a :=
  hf a fun r hr hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.lanes_work a ha (Region.sub_prefix (by decide) a hc)
    · exact hp.stk_lanes a hc ha

theorem msg_byte (k : Nat) {j : Nat} (hj : j < mlen σ) :
    (msg σ k).getD j 0 = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  simp [msg, bytesAt, hj]

theorem length_msg (k : Nat) : (msg σ k).length = mlen σ := by simp [msg, bytesAt]

theorem len_eq (hp : Thash4Pre shakeFam nl n σ) : mlen σ = 8 * nw σ := by
  have h := hp.len_mod
  show (σ.gpr .a2).toNat = 8 * ((σ.gpr .a2).toNat / 8)
  omega_using [h]

/-! ## The invariant of the loop -/

/-- The registers `thash` never writes, which the permutation keeps. -/
abbrev kept : List Reg := [.s0, .s1, .s11]

/-- After `w` doublewords of each message. -/
structure Inv (σ : State) (nl w : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  s2 : s.gpr .s2 = W σ
  ptr : ∀ k < nl, s.gpr (lanePtr k) = laneP σ k
  pos : s.gpr .s7 = BitVec.ofNat 64 (8 * w)
  left : s.gpr .s8 = BitVec.ofNat 64 (mlen σ - 8 * w)
  row : s.gpr .s9 = W σ + BitVec.ofNat 64 (8 * (w % 17))
  cnt : s.gpr .s10 = BitVec.ofNat 64 (17 - w % 17)
  st : St s.mem (W σ) nl (fun k => Rep 136 ((msg σ k).take (8 * w)))
  frame : Frame (wk σ) σ.mem s.mem
  sv : ∀ p ∈ saved, s.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  kp : ∀ r ∈ kept, s.gpr r = σ.gpr r

/-! ## The prologue -/

/-- The saved register `i`. -/
def sreg (i : Nat) : Reg := [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .ra].getD i .s2

theorem saved_eq : saved = (List.range 10).map fun i => (sreg i, oSave + 8 * i) := rfl

theorem save_eq : save = (List.range 10).map fun i => .store .d (sreg i) .a4 (oSave + 8 * i) := rfl

theorem mem_saved {p : Reg × Nat} (h : p ∈ saved) : ∃ i < 10, p = (sreg i, oSave + 8 * i) := by
  rw [saved_eq, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- Distance between two offsets of `p` at least 8 apart. -/
theorem far' (p : Addr) {d e : Nat} (hd : d + 8 < 2 ^ 64) (he : e < 2 ^ 64) (h : ¬ (d ≤ e ∧ e < d + 8)) :
    8 ≤ (p + BitVec.ofNat 64 e - (p + BitVec.ofNat 64 d)).toNat := by
  rw [Offset.sub_toNat' _ (by omega_using [hd]) he]
  split <;> rename_i hs <;> omega_using [h, hs, hd, he]

theorem saves_ok (hp : Thash4Pre shakeFam nl n σ) : ∀ j ≤ 10, ∀ t : State, t.gpr .a4 = W σ → t.wr = σ.wr →
    WP isa (.block ((List.range j).map fun i => .store .d (sreg i) .a4 (oSave + 8 * i))) t (fun t' =>
      t'.gpr = t.gpr ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      (∀ i < j, t'.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = t.gpr (sreg i)) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oSave, 80⟩] t.mem t'.mem) := by
  have hW := work_fit' hp
  intro j
  induction j with
  | zero => intro _ t _ _; exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h4 hw
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h4 hw) fun t₁ ⟨g₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    refine wp_sd (a := W σ + BitVec.ofNat 64 (oSave + 8 * j)) (by simp only [oSave]; omega_using [hj])
      (by rw [g₁, h4]) (al_work hp (by simp only [oSave]; omega_using []) (by simp only [oSave, workLen]; omega_using [hj]))
      (wr_work hp (by rw [w₁, hw]) (by simp [oSave, workLen]; omega_using [hj])) fun t₂ m₂ => WP.block_nil ?_
    refine ⟨by rw [m₂.gpr, g₁], by rw [m₂.rd, r₁], by rw [m₂.wr, w₁], by rw [m₂.sp, p₁],
      fun i hi => ?_, ?_⟩
    · rw [m₂.mem, g₁]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [c]) (by simp only [oSave]; omega_using [hj, hW, c])
          (by simp only [oSave]; omega_using [hj, hW, c])) (by decide), b₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [m₂.mem]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by simp only [oSave]; omega_using [])
        (by simp only [oSave]; omega_using [hj]) (by simp only [oSave]; omega_using [hW]))

theorem zeros_ok (hp : Thash4Pre shakeFam nl n σ) : ∀ j ≤ 100, ∀ t : State, t.gpr .s2 = W σ → t.wr = σ.wr →
    t.gpr .t0 = 0 →
    WP isa (.block ((List.range j).map fun i => .store .d .t0 .s2 (8 * i))) t (fun t' => t'.gpr = t.gpr ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      (∀ q < 8 * j, t'.mem (W σ + BitVec.ofNat 64 q) = 0) ∧ Frame [⟨W σ, 800⟩] t.mem t'.mem) := by
  have hW := work_fit' hp
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun q hq => absurd hq (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h2 hw h0
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h2 hw h0) fun t₁ ⟨g₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    refine wp_sd (a := W σ + BitVec.ofNat 64 (8 * j)) (by omega_using [hj])
      (by rw [g₁, h2]) (al_work hp (by omega_using []) (by simp only [workLen]; omega_using [hj]))
      (wr_work hp (by rw [w₁, hw]) (by simp [workLen]; omega_using [hj])) fun t₂ m₂ => WP.block_nil ?_
    refine ⟨by rw [m₂.gpr, g₁], by rw [m₂.rd, r₁], by rw [m₂.wr, w₁], by rw [m₂.sp, p₁],
      fun q hq => ?_, ?_⟩
    · rw [m₂.mem, g₁, h0]
      by_cases c : q < 8 * j
      · rw [writeW_out _ _ _ (far' _ (by omega_using [hj]) (by omega_using [hq, hj]) (by omega_using [c])), b₁ q c]
      · rw [show W σ + BitVec.ofNat 64 q = W σ + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (q - 8 * j) by
          rw [addOf]; congr 2; omega_using [c], writeW_in _ _ _ (by omega_using [hq, c])]
        simp
    · rw [m₂.mem]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))

/-- The lanes' registers. -/
abbrev lregs : List Reg := [.s3, .s4, .s5, .s6]

theorem lanePtr_mem {k : Nat} (hk : k < 4) : lanePtr k ∈ lregs := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> decide

theorem lanes_ok (hnl : nl = 1 ∨ nl = 4) {t : State} (h0 : t.gpr .a0 = σ.gpr .a0) (h1 : t.gpr .a1 = σ.gpr .a1) :
    WP isa (.block (lanes nl)) t fun t' => (∀ k < nl, t'.gpr (lanePtr k) = laneP σ k) ∧
      (∀ g, g ∉ lregs → t'.gpr g = t.gpr g) ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp := by
  rcases hnl with rfl | rfl
  · rw [show lanes 1 = [.addi .s3 .a0 0] from rfl]
    refine wp_mv fun t₁ u₁ => WP.block_nil ⟨fun k hk => ?_, fun g hg => u₁.other _ fun e => hg (by rw [e]; decide),
      u₁.mem, u₁.rd, u₁.wr, u₁.sp⟩
    obtain rfl : k = 0 := by omega_using [hk]
    rw [show lanePtr 0 = .s3 from rfl, u₁.gpr, h0, laneP_zero]
  · rw [show lanes 4 = [.addi .s3 .a0 0, .add .s4 .s3 .a1, .add .s5 .s4 .a1, .add .s6 .s5 .a1] from rfl]
    refine wp_mv fun t₁ u₁ => wp_add fun t₂ u₂ => wp_add fun t₃ u₃ => wp_add fun t₄ u₄ => WP.block_nil
      ⟨fun k hk => ?_, fun g hg => ?_, by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd],
        by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr], by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp]⟩
    · have a1 : ∀ t' : State, (∀ g, g ≠ .s3 → g ≠ .s4 → g ≠ .s5 → g ≠ .s6 → t'.gpr g = t.gpr g) →
          t'.gpr .a1 = σ.gpr .a1 := fun t' h => by rw [h _ (by decide) (by decide) (by decide) (by decide), h1]
      have e3 : t₁.gpr .s3 = laneP σ 0 := by rw [u₁.gpr, h0, laneP_zero]
      have e4 : t₂.gpr .s4 = laneP σ 1 := by
        rw [u₂.gpr, e3, a1 t₁ fun g h3 _ _ _ => u₁.other _ h3, laneP_succ (σ := σ) 0]
      have e5 : t₃.gpr .s5 = laneP σ 2 := by
        rw [u₃.gpr, e4, a1 t₂ fun g h3 h4 _ _ => by rw [u₂.other _ h4, u₁.other _ h3], laneP_succ (σ := σ) 1]
      have e6 : t₄.gpr .s6 = laneP σ 3 := by
        rw [u₄.gpr, e5, a1 t₃ fun g h3 h4 h5 _ => by rw [u₃.other _ h5, u₂.other _ h4, u₁.other _ h3],
          laneP_succ (σ := σ) 2]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
      · show t₄.gpr .s3 = _
        rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), e3]
      · show t₄.gpr .s4 = _
        rw [u₄.other _ (by decide), u₃.other _ (by decide), e4]
      · show t₄.gpr .s5 = _
        rw [u₄.other _ (by decide), e5]
      · exact e6
    · have n3 : g ≠ .s3 := fun e => hg (by rw [e]; decide)
      have n4 : g ≠ .s4 := fun e => hg (by rw [e]; decide)
      have n5 : g ≠ .s5 := fun e => hg (by rw [e]; decide)
      have n6 : g ≠ .s6 := fun e => hg (by rw [e]; decide)
      rw [u₄.other _ n6, u₃.other _ n5, u₂.other _ n4, u₁.other _ n3]

theorem pro_eq (nl : Nat) : pro nl = save ++ ([.addi .s2 .a4 0] : List Instr) ++ lanes nl ++
    ([.li .s7 0, .addi .s8 .a2 0, .addi .s9 .s2 0, .li .s10 17] : List Instr) ++
    (.li .t0 0 :: (List.range (25 * nl)).map fun i => .store .d .t0 .s2 (8 * i)) := rfl

theorem slot_disj (hp : Thash4Pre shakeFam nl n σ) {i : Nat} (hi : i < 10) :
    Region.Disjoint ⟨W σ + BitVec.ofNat 64 (oSave + 8 * i), 8⟩ ⟨W σ, 1312⟩ :=
  have hW := work_fit' hp
  Offset.disjoint_base _ (by simp only [oSave]; omega_using []) (by simp only [oSave]; omega_using [hi, hW])

theorem pro_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl = 1 ∨ nl = 4) : WP isa (.block (pro nl)) σ (Inv σ nl 0) := by
  have hW := work_fit' hp
  have hnl4 : nl ≤ 4 := by omega_using [hnl]
  rw [pro_eq, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (saves_ok hp 10 (Nat.le_refl _) σ rfl rfl) fun s₀ ⟨g₀, r₀, w₀, p₀, b₀, f₀⟩ => ?_
  refine wp_mv fun s₁ u₁ => WP.block_nil ?_
  have a2 : s₁.gpr .s2 = W σ := by rw [u₁.gpr, g₀]
  refine WP.mono (lanes_ok (σ := σ) hnl (t := s₁) (by rw [u₁.other _ (by decide), g₀])
    (by rw [u₁.other _ (by decide), g₀])) fun s₂ ⟨l₂, o₂, m₂, r₂, w₂, p₂⟩ => ?_
  refine wp_li (imm := 0) (by decide) fun s₃ u₃ => wp_mv fun s₄ u₄ => wp_mv fun s₅ u₅ =>
    wp_li (imm := 17) (by decide) fun s₆ u₆ => WP.block_nil ?_
  have k5 : ∀ r, r ≠ .s7 → r ≠ .s8 → r ≠ .s9 → r ≠ .s10 → s₆.gpr r = s₂.gpr r := fun r h7 h8 h9 h10 => by
    rw [u₆.other _ h10, u₅.other _ h9, u₄.other _ h8, u₃.other _ h7]
  have k0 : ∀ r, r ∉ lregs → r ≠ .s2 → s₂.gpr r = σ.gpr r := fun r hl h2 => by
    rw [o₂ r hl, u₁.other _ h2, g₀]
  have m₆ : s₆.mem = s₀.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, m₂, u₁.mem]
  have rd₆ : s₆.rd = σ.rd := by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, r₂, u₁.rd, r₀]
  have wr₆ : s₆.wr = σ.wr := by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, w₂, u₁.wr, w₀]
  have sp₆ : s₆.sp = σ.sp := by rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, p₂, u₁.sp, p₀]
  have s2₆ : s₆.gpr .s2 = W σ := by
    rw [k5 _ (by decide) (by decide) (by decide) (by decide), o₂ _ (by decide), a2]
  refine wp_li (imm := 0) (by decide) fun s₇ u₇ => ?_
  refine WP.mono (zeros_ok hp (25 * nl) (by omega_using [hnl4]) s₇ (by rw [u₇.other _ (by decide), s2₆])
    (by rw [u₇.wr, wr₆]) u₇.gpr) fun t ⟨gt, rt, wt, pt, bt, ft⟩ => ?_
  have gT : ∀ r, r ≠ .t0 → t.gpr r = s₆.gpr r := fun r h => by rw [gt, u₇.other _ h]
  refine ⟨by rw [rt, u₇.rd, rd₆], by rw [wt, u₇.wr, wr₆], by rw [pt, u₇.sp, sp₆], by rw [gT _ (by decide), s2₆],
    fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => ?_, fun r hr => ?_⟩
  · have hm := lanePtr_mem (show k < 4 by omega_using [hk, hnl4])
    have hn : lanePtr k ≠ .t0 := fun e => by rw [e] at hm; revert hm; decide
    have h7 : lanePtr k ≠ .s7 := fun e => by rw [e] at hm; revert hm; decide
    have h8 : lanePtr k ≠ .s8 := fun e => by rw [e] at hm; revert hm; decide
    have h9 : lanePtr k ≠ .s9 := fun e => by rw [e] at hm; revert hm; decide
    have h10 : lanePtr k ≠ .s10 := fun e => by rw [e] at hm; revert hm; decide
    rw [gT _ hn, k5 _ h7 h8 h9 h10, l₂ k hk]
  · rw [gT _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr]
  · rw [gT _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide),
      k0 _ (by decide) (by decide)]
    simp
  · rw [gT _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      o₂ _ (by decide), a2]
    simp
  · rw [gT _ (by decide), u₆.gpr]
  · refine st_of_bytes fun k hk q hq => ?_
    rw [bt _ (by omega_using [hk, hq])]
    simp [rep_nil, byteOf_zero]
  · rw [u₇.mem, m₆] at ft
    exact (f₀.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self, Offset.sub_base _ (by simp only [oSave, workUsed]; omega_using [])⟩).trans
      (ft.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩)
  · obtain ⟨i, hi, rfl⟩ := mem_saved hp'
    rw [readW_frame ft fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact (slot_disj hp hi).sub_right (Region.sub_prefix (by decide)), u₇.mem, m₆, b₀ i hi]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      rw [gT _ (by decide), k5 _ (by decide) (by decide) (by decide) (by decide), k0 _ (by decide) (by decide)]

/-! ## A row -/

/-- The 8 bytes of message `k` after its first `8 w`. -/
abbrev chunk8 (σ : State) (k w : Nat) : List Byte := ((msg σ k).drop (8 * w)).take 8

theorem chunk8_getD (k w : Nat) {d : Nat} (hd : d < 8) :
    (chunk8 σ k w).getD d 0 = (msg σ k).getD (8 * w + d) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hd]

theorem length_chunk8 (k : Nat) {w : Nat} (hw : 8 * w + 8 ≤ mlen σ) : (chunk8 σ k w).length = 8 := by
  simp [length_msg]; omega_using [hw]

/-- Doubleword `w` of message `k`, as it is in memory framed by the work. -/
theorem msg_word (hp : Thash4Pre shakeFam nl n σ) {m : Mem} (hf : Frame (wk σ) σ.mem m) {k w : Nat} (hk : k < nl)
    (hw8 : 8 * w + 8 ≤ mlen σ) {d : Nat} (hd : d < 8) :
    (m.readW (laneP σ k + BitVec.ofNat 64 (8 * w)) 64).extractLsb' (8 * d) 8 = (chunk8 σ k w).getD d 0 := by
  have hle : mlen σ ≤ str σ := hp.len_le
  have h2 := kstr_le (σ := σ) hk
  have := str_lt hp
  rw [← byte_readW _ _ hd, addOf, chunk8_getD _ _ hd, msg_byte _ (by omega_using [hd, hw8])]
  refine lane_byte hp hf ?_
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, hw8, hle, h2]) (by omega_using [hd, hw8, hle, h2, this])

theorem lanePtr_ne {k : Nat} (hk : k < 4) : lanePtr k ≠ .t0 ∧ lanePtr k ≠ .t1 ∧ lanePtr k ≠ .s7 ∧
    lanePtr k ≠ .s8 ∧ lanePtr k ≠ .s9 ∧ lanePtr k ≠ .s10 ∧ lanePtr k ≠ .s2 ∧ lanePtr k ∉ kept := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> decide

/-- Lane `k`: doubleword `r` of state `k` gets doubleword `w` of message `k`
XORed into it. -/
theorem lane_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) {k : Nat} (hk : k < nl) {w r : Nat}
    (hw8 : 8 * w + 8 ≤ mlen σ) (hr : r < 17) {A : Nat → KState} {t : State} (hwr : t.wr = σ.wr)
    (h9 : t.gpr .s9 = W σ + BitVec.ofNat 64 (8 * r)) (hptr : t.gpr (lanePtr k) = laneP σ k)
    (h7 : t.gpr .s7 = BitVec.ofNat 64 (8 * w)) (hst : St t.mem (W σ) nl A) (hf : Frame (wk σ) σ.mem t.mem) :
    WP isa (.block (xorLane k)) t fun t' => (∀ g, g ≠ .t0 → g ≠ .t1 → t'.gpr g = t.gpr g) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      St t'.mem (W σ) nl (fun k' => if k' = k then xorAt (A k') (8 * r) (chunk8 σ k w) else A k') ∧
      Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  have hW := work_fit' hp
  have hle : mlen σ ≤ str σ := hp.len_le
  have hoff : 200 * k + 8 * r + 8 ≤ 800 := by omega_using [hk, hnl, hr]
  have ea : t.gpr .s9 + BitVec.ofNat 64 (200 * k) = W σ + BitVec.ofNat 64 (200 * k + 8 * r) := by
    rw [h9, addOf, Nat.add_comm]
  obtain ⟨n0, n1, -⟩ := lanePtr_ne (show k < 4 by omega_using [hk, hnl])
  unfold xorLane
  refine wp_add fun s₁ u₁ => wp_ld (a := laneP σ k + BitVec.ofNat 64 (8 * w)) (off := 0) (by decide)
    (by rw [u₁.gpr, hptr, h7, BitVec.add_zero]) (laneP_al hp hk (by omega_using []) (by omega_using [hw8, hle]))
    (by rw [u₁.rd, u₁.wr]; exact rd_lane hp hwr hk (by omega_using [hw8, hle])) fun s₂ u₂ => ?_
  refine wp_ld (a := W σ + BitVec.ofNat 64 (200 * k + 8 * r)) (by omega_using [hk, hnl])
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), ea])
    (al_work hp (by omega_using []) (by simp only [workLen]; omega_using [hoff]))
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact rw_work hp hwr (by simp only [workLen]; omega_using [hoff]))
    fun s₃ u₃ => wp_xor fun s₄ u₄ => ?_
  refine wp_sd (a := W σ + BitVec.ofNat 64 (200 * k + 8 * r)) (by omega_using [hk, hnl])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), ea])
    (al_work hp (by omega_using []) (by simp only [workLen]; omega_using [hoff]))
    (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact wr_work hp hwr (by simp only [workLen]; omega_using [hoff]))
    fun s₅ m₅ => WP.block_nil ?_
  have mem₄ : s₄.mem = t.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have v1 : s₄.gpr .t1 = t.mem.readW (W σ + BitVec.ofNat 64 (200 * k + 8 * r)) 64 ^^^
      t.mem.readW (laneP σ k + BitVec.ofNat 64 (8 * w)) 64 := by
    rw [u₄.gpr, u₃.gpr, u₃.other _ (by decide), u₂.gpr, u₂.mem, u₁.mem]
  refine ⟨fun g h0 h1 => by rw [m₅.gpr, u₄.other _ h1, u₃.other _ h1, u₂.other _ h0, u₁.other _ h0],
    by rw [m₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [m₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr],
    by rw [m₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp], ?_, ?_⟩
  · rw [m₅.mem, mem₄, v1]
    refine st_xorLane hst hnl (by omega_using [hr]) hk (length_chunk8 k hw8) fun d hd => ?_
    rw [BitVec.extractLsb'_xor, ← byte_readW _ _ hd, addOf, msg_word hp hf hk hw8 hd]
  · rw [m₅.mem, mem₄]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hoff]))

/-- The first `j` lanes of a row. -/
theorem lanes_row_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) {w r : Nat} (hw8 : 8 * w + 8 ≤ mlen σ)
    (hr : r < 17) : ∀ j ≤ nl, ∀ (A : Nat → KState) (t : State), t.wr = σ.wr →
      t.gpr .s9 = W σ + BitVec.ofNat 64 (8 * r) → (∀ k < nl, t.gpr (lanePtr k) = laneP σ k) →
      t.gpr .s7 = BitVec.ofNat 64 (8 * w) → St t.mem (W σ) nl A → Frame (wk σ) σ.mem t.mem →
      WP isa (.block ((List.range j).flatMap xorLane)) t fun t' =>
        (∀ g, g ≠ .t0 → g ≠ .t1 → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
        St t'.mem (W σ) nl (fun k => if k < j then xorAt (A k) (8 * r) (chunk8 σ k w) else A k) ∧
        Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  intro j
  induction j with
  | zero =>
    intro _ A t _ _ _ _ hst _
    exact WP.block_nil ⟨fun _ _ _ => rfl, rfl, rfl, rfl, st_congr hst fun k _ => by simp, Frame.refl _ _⟩
  | succ j ih =>
    intro hj A t hw h9 hptr h7 hst hf
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) A t hw h9 hptr h7 hst hf)
      fun t₁ ⟨g₁, r₁, w₁, p₁, l₁, f₁⟩ => ?_)
    have hj4 : j < nl := by omega_using [hj]
    obtain ⟨n0, n1, -⟩ := lanePtr_ne (show j < 4 by omega_using [hj4, hnl])
    have fw : Frame (wk σ) σ.mem t₁.mem := hf.trans (f₁.sub fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩)
    refine WP.mono (lane_ok hp hnl hj4 hw8 hr (by rw [w₁, hw]) (by rw [g₁ _ (by decide) (by decide), h9])
      (by rw [g₁ _ n0 n1, hptr j hj4]) (by rw [g₁ _ (by decide) (by decide), h7]) l₁ fw)
      fun t₂ ⟨g₂, r₂, w₂, p₂, l₂, f₂⟩ => ⟨fun g h0 h1 => by rw [g₂ g h0 h1, g₁ g h0 h1], by rw [r₂, r₁],
        by rw [w₂, w₁], by rw [p₂, p₁], st_congr l₂ fun k _ => ?_, f₁.trans f₂⟩
    by_cases e : k = j
    · subst e; simp
    · rw [ite_eq_right e]
      by_cases c : k < j
      · rw [ite_eq_left c, ite_eq_left (by omega_using [c])]
      · rw [ite_eq_right c, ite_eq_right (by omega_using [c, e])]

/-- After a row of the loop from `Inv σ nl w`. -/
structure RowPost (σ : State) (nl w : Nat) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  s2 : t.gpr .s2 = W σ
  ptr : ∀ k < nl, t.gpr (lanePtr k) = laneP σ k
  pos : t.gpr .s7 = BitVec.ofNat 64 (8 * (w + 1))
  left : t.gpr .s8 = BitVec.ofNat 64 (mlen σ - 8 * (w + 1))
  row : t.gpr .s9 = W σ + BitVec.ofNat 64 (8 * (w % 17) + 8)
  cnt : t.gpr .s10 = BitVec.ofNat 64 (16 - w % 17)
  st : St t.mem (W σ) nl (fun k => xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  kp : ∀ r ∈ kept, t.gpr r = σ.gpr r

theorem row_eq (nl : Nat) : row nl = (List.range nl).flatMap xorLane ++ ([.addi .s7 .s7 8, .addi .s9 .s9 8,
    .addi .s8 .s8 (-8), .addi .s10 .s10 (-1)] : List Instr) := rfl

theorem frame800 {m m' : Mem} (h : Frame [⟨W σ, 800⟩] m m') : Frame (wk σ) m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩

theorem frame1312 {m m' : Mem} (h : Frame [⟨W σ, 1312⟩, below σ.sp t4Stack] m m') : Frame (wk σ) m m' :=
  h.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩

theorem frame800_s {m m' : Mem} (h : Frame [⟨W σ, 800⟩] m m') : Frame [⟨W σ, 1312⟩, below σ.sp t4Stack] m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩

theorem sv_frame (hp : Thash4Pre shakeFam nl n σ) {m m' : Mem} (h : Frame [⟨W σ, 1312⟩, below σ.sp t4Stack] m m')
    (hs : ∀ p ∈ saved, m.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1) :
    ∀ p ∈ saved, m'.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1 := fun p hp' => by
  obtain ⟨i, hi, rfl⟩ := mem_saved hp'
  rw [readW_frame h fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact slot_disj hp hi
    · exact (hp.stk_work.sub_right (Offset.sub_base _ (by simp only [oSave, workLen]; omega_using [hi]))).symm]
  exact hs _ hp'

theorem row_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State}
    (hI : Inv σ nl w s) : WP isa (.block (row nl)) s (RowPost σ nl w) := by
  have hL := len_eq hp
  have hw8 : 8 * w + 8 ≤ mlen σ := by omega_using [hL, hw]
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  rw [row_eq]
  refine WP.block_append (WP.mono (lanes_row_ok hp hnl hw8 hr nl (Nat.le_refl _) _ s hI.wr hI.row hI.ptr hI.pos
    hI.st hI.frame) fun t₁ ⟨g₁, r₁, w₁, p₁, l₁, f₁⟩ => ?_)
  refine wp_addi (by decide) fun u₄ v₄ => wp_addi (by decide) fun u₅ v₅ => wp_subi (imm := 8) (by decide) fun u₆ v₆ =>
    wp_subi (imm := 1) (by decide) fun u₇ v₇ => WP.block_nil ?_
  have hm : u₇.mem = t₁.mem := by rw [v₇.mem, v₆.mem, v₅.mem, v₄.mem]
  have g : ∀ r, r ≠ .s7 → r ≠ .s8 → r ≠ .s9 → r ≠ .s10 → r ≠ .t0 → r ≠ .t1 → u₇.gpr r = s.gpr r :=
    fun r h7 h8 h9 h10 h0 h1 => by rw [v₇.other _ h10, v₆.other _ h8, v₅.other _ h9, v₄.other _ h7, g₁ _ h0 h1]
  have fT : Frame [⟨W σ, 800⟩] s.mem u₇.mem := by rw [hm]; exact f₁
  refine ⟨by rw [v₇.rd, v₆.rd, v₅.rd, v₄.rd, r₁, hI.rd], by rw [v₇.wr, v₆.wr, v₅.wr, v₄.wr, w₁, hI.wr],
    by rw [v₇.sp, v₆.sp, v₅.sp, v₄.sp, p₁, hI.sp], ?_, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr' => ?_⟩
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI.s2]
  · obtain ⟨n0, n1, n7, n8, n9, n10, -⟩ := lanePtr_ne (show k < 4 by omega_using [hk, hnl])
    rw [g _ n7 n8 n9 n10 n0 n1, hI.ptr k hk]
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr,
      g₁ _ (by decide) (by decide), hI.pos, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [v₇.other _ (by decide), v₆.gpr, v₅.other _ (by decide), v₄.other _ (by decide),
      g₁ _ (by decide) (by decide), hI.left, Proof.Sha3.sub_ofNat (by omega_using [hw8])]
    congr 1
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.gpr, v₄.other _ (by decide),
      g₁ _ (by decide) (by decide), hI.row, addOf]
  · rw [v₇.gpr, v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      g₁ _ (by decide) (by decide), hI.cnt, Proof.Sha3.sub_ofNat (by omega_using [hr])]
    congr 1; omega_using []
  · rw [hm]
    exact st_congr l₁ fun k hk => by rw [ite_eq_left hk]
  · exact hI.frame.trans (frame800 fT)
  · exact sv_frame hp (frame800_s fT) hI.sv
  · have h7 : r ≠ .s7 := fun e => by rw [e] at hr'; revert hr'; decide
    have h8 : r ≠ .s8 := fun e => by rw [e] at hr'; revert hr'; decide
    have h9 : r ≠ .s9 := fun e => by rw [e] at hr'; revert hr'; decide
    have h10 : r ≠ .s10 := fun e => by rw [e] at hr'; revert hr'; decide
    have h0 : r ≠ .t0 := fun e => by rw [e] at hr'; revert hr'; decide
    have h1 : r ≠ .t1 := fun e => by rw [e] at hr'; revert hr'; decide
    rw [g _ h7 h8 h9 h10 h0 h1, hI.kp r hr']

/-! ## The permutation -/

theorem permK_eq (k : Nat) : permK k = .seq (.block [.addi .a0 .s2 ((200 * k : Nat) : Int), .addi .a1 .s2 ((800 : Nat) : Int)])
    (.call "vg_keccak_f1600" Impl.Sha3.RISCV64.permute) := by
  simp [permK, oScr]

/-- The stack the permutation's frame takes, apart from the work. -/
theorem stk_disj (hp : Thash4Pre shakeFam nl n σ) {d l : Nat} (h : d + l ≤ workLen) :
    Region.Disjoint (below σ.sp 608) ⟨W σ + BitVec.ofNat 64 d, l⟩ :=
  hp.stk_work.sub_right (Offset.sub_base _ h)

/-- State `k` permuted, by a call of `vg_keccak_f1600` with the scratch
space at `work + 800`. -/
theorem permK_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) {k : Nat} (hk : k < nl) {u : State}
    (hwr : u.wr = σ.wr) (h2 : u.gpr .s2 = W σ) {X : Nat → KState} (hst : St u.mem (W σ) nl X) (hsp : u.sp = σ.sp) :
    WP isa (permK k) u fun v => St v.mem (W σ) nl (fun k' => if k' = k then keccakF (X k') else X k') ∧
      Frame [⟨W σ, 1312⟩, below σ.sp t4Stack] u.mem v.mem ∧
      v.rd = u.rd ∧ v.wr = u.wr ∧ v.sp = u.sp ∧ ∀ r ∈ preserved, v.gpr r = u.gpr r := by
  have hW := work_fit' hp
  have hk4 : 200 * k + 200 ≤ 800 := by omega_using [hk, hnl]
  rw [permK_eq]
  refine WP.seq (wp_addi (by omega_using [hk, hnl]) fun u₁ v₁ => wp_addi (by decide) fun u₂ v₂ => WP.block_nil ?_)
  have a0 : u₂.gpr .a0 = W σ + BitVec.ofNat 64 (200 * k) := by rw [v₂.other _ (by decide), v₁.gpr, h2]
  have a1 : u₂.gpr .a1 = W σ + BitVec.ofNat 64 800 := by rw [v₂.gpr, v₁.other _ (by decide), h2]
  have sp₂ : u₂.sp = σ.sp := by rw [v₂.sp, v₁.sp, hsp]
  have wr₂ : u₂.wr = σ.wr := by rw [v₂.wr, v₁.wr, hwr]
  have c0 : u₂.callEntry.gpr .a0 = W σ + BitVec.ofNat 64 (200 * k) := (State.callEntry_gpr _ (by decide)).trans a0
  have c1 : u₂.callEntry.gpr .a1 = W σ + BitVec.ofNat 64 800 := (State.callEntry_gpr _ (by decide)).trans a1
  have dss : Region.Disjoint ⟨W σ + BitVec.ofNat 64 (200 * k), 200⟩ ⟨W σ + BitVec.ofNat 64 800, 512⟩ :=
    Offset.disjoint _ (.inl hk4) (by omega_using [hk4, hW]) (by omega_using [hW])
  have hsp608 : 608 ≤ σ.sp.toNat := hp.sp_le
  have cov : Covers [⟨W σ + BitVec.ofNat 64 (200 * k), 200⟩, ⟨W σ + BitVec.ofNat 64 800, 512⟩] u₂.wr :=
    Covers.pair (Covers.one (wr_work hp wr₂ (by simp only [workLen]; omega_using [hk4])))
      (Covers.one (wr_work hp wr₂ (by simp only [workLen]; omega_using [])))
  refine WP.callAny (k := Proof.Sha3.permuteRISCV64) Proof.Sha3.RISCV64.permute_correct
    (rd := []) (wr := [⟨W σ + BitVec.ofNat 64 (200 * k), 200⟩, ⟨W σ + BitVec.ofNat 64 800, 512⟩]) ?_ ?_ cov ?_
    (by rw [Proof.Sha3.RISCV64.permute_sdepth]; decide)
  · simp only [Proof.Sha3.permuteRISCV64, State.withRegions_gpr, State.withRegions_rd,
      State.withRegions_wr, State.withRegions_sp, State.callEntry_sp, c0, c1, sp₂]
    exact ⟨trivial, trivial, dss, hp.sp_al, hsp608, stk_disj hp (by simp only [workLen]; omega_using [hk4]),
      stk_disj hp (by simp only [workLen]; omega_using [])⟩
  · intro a m h
    obtain ⟨r, hr, hc⟩ := cov a m (by simpa using h)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · intro v hrd hwr' hsp' hf hcs hpost
    simp only [Proof.Sha3.permuteRISCV64, State.withRegions_gpr, State.withRegions_mem,
      State.callEntry_mem, c0] at hpost
    rw [Proof.Sha3.RISCV64.permute_sdepth, sp₂] at hf
    rw [v₂.mem, v₁.mem] at hf hpost
    have hsub : ∀ r ∈ [(⟨W σ + BitVec.ofNat 64 (200 * k), 200⟩ : Region), ⟨W σ + BitVec.ofNat 64 800, 512⟩] ++
        [below σ.sp 608], ∃ r' ∈ [(⟨W σ, 1312⟩ : Region), below σ.sp t4Stack], r.Sub r' := by
      intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl) | rfl
      · exact ⟨_, List.mem_cons_self, Offset.sub_base _ (by omega_using [hk4])⟩
      · exact ⟨_, List.mem_cons_self, Offset.sub_base _ (by omega_using [])⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
    refine ⟨fun k' hk' => ?_, hf.sub hsub, by rw [hrd, v₂.rd, v₁.rd], by rw [hwr', v₂.wr, v₁.wr],
      by rw [hsp', v₂.sp, v₁.sp], fun r hr => ?_⟩
    · dsimp only
      by_cases e : k' = k
      · subst e; rw [ite_eq_left rfl, hpost, hst k' hk']
      · rw [ite_eq_right e, ← hst k' hk']
        have hk'4 : 200 * k' + 200 ≤ 800 := by omega_using [hk', hnl]
        refine Proof.Sha3.stateAt_congr fun i hi => ?_
        rw [addOf]
        refine hf _ fun r hr hc => ?_
        have hin : (⟨W σ + BitVec.ofNat 64 (200 * k'), 200⟩ : Region).Contains
            (W σ + BitVec.ofNat 64 (200 * k' + i)) 1 :=
          Offset.contains _ (by omega_using []) (by omega_using [hi]) (by omega_using [hk'4, hW])
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl) | rfl
        · exact Offset.disjoint _ (by omega_using [e, hk', hk]) (by omega_using [hk'4, hW])
            (by omega_using [hk4, hW]) _ hin hc
        · exact Offset.disjoint _ (.inl hk'4) (by omega_using [hk'4, hW]) (by omega_using [hW]) _ hin hc
        · exact stk_disj hp (d := 200 * k') (l := 200) (by simp only [workLen]; omega_using [hk'4]) _ hc hin
    · rw [hcs r hr, v₂.other _ (fun e => by rw [e] at hr; revert hr; decide),
        v₁.other _ (fun e => by rw [e] at hr; revert hr; decide)]

/-- What `permK` and `perm` ensure, from `u`, for the states `Y`. -/
def PermPost (σ : State) (nl : Nat) (u : State) (Y : Nat → KState) (v : State) : Prop :=
  St v.mem (W σ) nl Y ∧ Frame [⟨W σ, 1312⟩, below σ.sp t4Stack] u.mem v.mem ∧
    v.rd = u.rd ∧ v.wr = u.wr ∧ v.sp = u.sp ∧ ∀ r ∈ preserved, v.gpr r = u.gpr r

theorem s2_preserved : Reg.s2 ∈ preserved := by decide

/-- One more state permuted after others. -/
theorem permK_then (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) {k : Nat} (hk : k < nl) {u u₁ : State}
    (hwr : u.wr = σ.wr) (h2 : u.gpr .s2 = W σ) (hsp : u.sp = σ.sp) {Y : Nat → KState}
    (h₁ : PermPost σ nl u Y u₁) :
    WP isa (permK k) u₁ (PermPost σ nl u (fun k' => if k' = k then keccakF (Y k') else Y k')) := by
  obtain ⟨l₁, f₁, r₁, w₁, p₁, g₁⟩ := h₁
  refine WP.mono (permK_ok hp hnl hk (by rw [w₁, hwr]) (by rw [g₁ _ s2_preserved, h2]) l₁ (by rw [p₁, hsp]))
    fun v ⟨l, f, r, w, p, g⟩ => ⟨l, f₁.trans f, by rw [r, r₁], by rw [w, w₁], by rw [p, p₁],
      fun x hx => by rw [g x hx, g₁ x hx]⟩

/-- The `nl` states permuted. -/
theorem perm_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl = 1 ∨ nl = 4) {u : State} (hwr : u.wr = σ.wr)
    (h2 : u.gpr .s2 = W σ) {X : Nat → KState} (hst : St u.mem (W σ) nl X) (hsp : u.sp = σ.sp) :
    WP isa (perm nl) u (PermPost σ nl u fun k => keccakF (X k)) := by
  have hnl4 : nl ≤ 4 := by omega_using [hnl]
  have base : PermPost σ nl u X u := ⟨hst, Frame.refl _ _, rfl, rfl, rfl, fun _ _ => rfl⟩
  rcases hnl with rfl | rfl
  · rw [show perm 1 = permK 0 from rfl]
    refine WP.mono (permK_then hp hnl4 (by decide) hwr h2 hsp base) fun v ⟨l, rest⟩ =>
      ⟨st_congr l fun k hk => by obtain rfl : k = 0 := by omega_using [hk]
                                 simp, rest⟩
  · rw [show perm 4 = .seq (permK 0) (.seq (permK 1) (.seq (permK 2) (permK 3))) from rfl]
    refine WP.seq (WP.mono (permK_then hp hnl4 (by decide) hwr h2 hsp base) fun v₁ h₁ =>
      WP.seq (WP.mono (permK_then hp hnl4 (by decide) hwr h2 hsp h₁) fun v₂ h₂ =>
        WP.seq (WP.mono (permK_then hp hnl4 (by decide) hwr h2 hsp h₂) fun v₃ h₃ =>
          WP.mono (permK_then hp hnl4 (by decide) hwr h2 hsp h₃) fun v ⟨l, rest⟩ =>
            ⟨st_congr l fun k hk => ?_, rest⟩)))
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> simp

/-! ## The loop -/

theorem rep_step {w : Nat} (hw8 : 8 * w + 8 ≤ mlen σ) (k : Nat) :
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

theorem body_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl = 1 ∨ nl = 4) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State}
    (hI : Inv σ nl w s) : WP isa (body nl) s (Inv σ nl (w + 1)) := by
  have hnl4 : nl ≤ 4 := by omega_using [hnl]
  have hL := len_eq hp
  have hw8 : 8 * w + 8 ≤ mlen σ := by omega_using [hL, hw]
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  unfold body
  refine WP.seq (WP.mono (row_ok hp hnl4 hw hI) fun t ht => ?_)
  refine WP.ite (decide (w % 17 = 16)) (by
      rw [eval_zero t .s10, ht.cnt, ofNat_beq_zero (by omega_using [hr])]
      congr 1; simp only [decide_eq_decide]; omega_using [hr]) (fun hb => ?_) (fun hb => ?_)
  · have h16 : w % 17 = 16 := of_decide_eq_true hb
    unfold permuteKeep
    refine WP.seq (WP.mono (perm_ok hp hnl ht.wr ht.s2 ht.st ht.sp) fun v ⟨lv, fv, rv, wv, pv, gv⟩ => ?_)
    refine wp_mv fun v₁ u₁ => wp_li (imm := 17) (by decide) fun v₂ u₂ => WP.block_nil ?_
    have g : ∀ r ∈ preserved, r ≠ .s9 → r ≠ .s10 → v₂.gpr r = t.gpr r := fun r hr h9 h10 => by
      rw [u₂.other _ h10, u₁.other _ h9, gv r hr]
    refine ⟨by rw [u₂.rd, u₁.rd, rv, ht.rd], by rw [u₂.wr, u₁.wr, wv, ht.wr], by rw [u₂.sp, u₁.sp, pv, ht.sp],
      by rw [g _ (by decide) (by decide) (by decide), ht.s2], fun k hk => ?_,
      by rw [g _ (by decide) (by decide) (by decide), ht.pos], ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · obtain ⟨-, -, -, -, h9, h10, -, -⟩ := lanePtr_ne (show k < 4 by omega_using [hk, hnl4])
      have hm := lanePtr_mem (show k < 4 by omega_using [hk, hnl4])
      have hpr : lanePtr k ∈ preserved := by revert hm; generalize lanePtr k = x; decide +revert
      rw [g _ hpr h9 h10, ht.ptr k hk]
    · rw [g _ (by decide) (by decide) (by decide), ht.left]
    · rw [u₂.other _ (by decide), u₁.gpr, gv _ s2_preserved, ht.s2, show 8 * ((w + 1) % 17) = 0 by omega_using [h16]]
      simp
    · rw [u₂.gpr, show (w + 1) % 17 = 0 by omega_using [h16]]
    · rw [u₂.mem, u₁.mem]
      exact st_congr lv fun k _ => by rw [rep_step hw8 k, ite_eq_left h16]
    · rw [u₂.mem, u₁.mem]; exact ht.frame.trans (frame1312 fv)
    · rw [u₂.mem, u₁.mem]; exact sv_frame hp fv ht.sv
    · have hpr : r ∈ preserved := by revert hr; generalize r = x; decide +revert
      rw [g _ hpr (fun e => by rw [e] at hr; revert hr; decide) (fun e => by rw [e] at hr; revert hr; decide),
        ht.kp r hr]
  · have h16 : ¬ w % 17 = 16 := fun h => by simp [h] at hb
    refine WP.block_nil ⟨ht.rd, ht.wr, ht.sp, ht.s2, ht.ptr, ht.pos, ht.left, ?_, ?_, ?_, ht.frame, ht.sv, ht.kp⟩
    · rw [ht.row, show 8 * ((w + 1) % 17) = 8 * (w % 17) + 8 by omega_using [h16]]
    · rw [ht.cnt, show 17 - (w + 1) % 17 = 16 - w % 17 by omega_using [h16, hr]]
    · exact st_congr ht.st fun k _ => by rw [rep_step hw8 k, ite_eq_right h16]

theorem loop_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl = 1 ∨ nl = 4) {s : State} (hI : Inv σ nl 0 s) :
    WP isa (.loop (body nl) (.nonzero .s8)) s (Inv σ nl (nw σ)) := by
  have hL := len_eq hp
  have h0 : 0 < mlen σ := hp.len_pos
  have hpos : 1 ≤ nw σ := by omega_using [h0, hL]
  refine WP.loop (M := isa) (Q := Inv σ nl (nw σ))
    (fun (m : Nat) (t : State) => ∃ w, m = nw σ - w ∧ w + 1 ≤ nw σ ∧ Inv σ nl w t) ?_ (nw σ) s ⟨0, rfl, hpos, hI⟩
  rintro m t ⟨w, rfl, hw, hIw⟩
  refine WP.mono (body_ok hp hnl hw hIw) fun t' h1 => ?_
  have hlt : mlen σ - 8 * (w + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (σ.gpr .a2).isLt
  have ev : isa.eval (.nonzero .s8) t' = some (decide (w + 1 ≠ nw σ)) := by
    rw [eval_nonzero t' .s8, h1.left]
    have := ofNat_beq_zero hlt
    simp only [bne, this]
    congr 1; rw [← decide_not]; simp only [decide_eq_decide]; omega_using [hL, hw]
  by_cases e : w + 1 = nw σ
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], _, by omega_using [hw, e], w + 1, rfl, by omega_using [hw, e], h1⟩

/-! ## The padding -/

/-- One lane of the padding. -/
def padL (b : Reg) (o : Nat) : List Instr := [.load .d .t0 b o, .logic .xor .t0 .t0 .t1, .store .d .t0 b o]

theorem padAll_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) {b : Reg} (hb0 : b ≠ .t0) {off : Nat → Nat}
    {r d₀ : Nat} (hr : r < 25) (hd₀ : d₀ < 8) {byte : Byte} {c : BitVec 64}
    (hc : ∀ d < 8, c.extractLsb' (8 * d) 8 = if d = d₀ then byte else 0) (ho : ∀ k < nl, off k < 2048) :
    ∀ j ≤ nl, ∀ (t : State) (A : Nat → KState), t.gpr .t1 = c → t.wr = σ.wr →
      (∀ k < nl, t.gpr b + BitVec.ofNat 64 (off k) = W σ + BitVec.ofNat 64 (200 * k + 8 * r)) →
      St t.mem (W σ) nl A →
      WP isa (.block ((List.range j).flatMap fun k => padL b (off k))) t fun t' =>
        St t'.mem (W σ) nl (fun k => if k < j then xorByte (A k) (8 * r + d₀) byte else A k) ∧
        (∀ g, g ≠ .t0 → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
        Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  intro j
  induction j with
  | zero =>
    intro _ t A _ _ _ hst
    exact WP.block_nil ⟨st_congr hst fun k _ => by simp, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  | succ j ih =>
    intro hj t A h1 hw hb hst
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t A h1 hw hb hst)
      fun t₁ ⟨l₁, g₁, r₁, w₁, p₁, f₁⟩ => ?_)
    have hj4 : j < nl := by omega_using [hj]
    have hoff : 200 * j + 8 * r + 8 ≤ 800 := by omega_using [hj4, hnl, hr]
    have ha : t₁.gpr b + BitVec.ofNat 64 (off j) = W σ + BitVec.ofNat 64 (200 * j + 8 * r) := by
      rw [g₁ _ hb0, hb j hj4]
    have hal := al_work hp (d := 200 * j + 8 * r) (by omega_using []) (by simp only [workLen]; omega_using [hoff])
    refine wp_ld (ho j hj4) ha hal
      (by rw [r₁, w₁]; exact rw_work hp hw (by simp only [workLen]; omega_using [hoff])) fun t₂ u₂ => ?_
    refine wp_xor fun t₃ u₃ => wp_sd (ho j hj4) (by rw [u₃.other _ hb0, u₂.other _ hb0, ha]) hal
      (by rw [u₃.wr, u₂.wr, w₁]; exact wr_work hp hw (by simp only [workLen]; omega_using [hoff]))
      fun t₄ m₄ => WP.block_nil ?_
    have x0 : t₃.gpr .t0 = t₁.mem.readW (W σ + BitVec.ofNat 64 (200 * j + 8 * r)) 64 ^^^ c := by
      rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), g₁ _ (by decide), h1]
    have hm : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
    refine ⟨?_, fun g hg => by rw [m₄.gpr, u₃.other _ hg, u₂.other _ hg, g₁ _ hg],
      by rw [m₄.rd, u₃.rd, u₂.rd, r₁], by rw [m₄.wr, u₃.wr, u₂.wr, w₁], by rw [m₄.sp, u₃.sp, u₂.sp, p₁], ?_⟩
    · rw [m₄.mem, hm, x0]
      refine st_congr (st_xorByte l₁ hnl hr hj4 hd₀ fun d hd => by
        rw [BitVec.extractLsb'_xor, ← byte_readW _ _ hd, addOf, hc d hd]) fun k hk => ?_
      by_cases e : k = j
      · subst e; simp
      · rw [ite_eq_right e]
        simp only [show (k < j) = (k < j + 1) from propext ⟨fun h => by omega_using [h], fun h => by omega_using [h, e]⟩]
    · rw [m₄.mem, hm]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hoff]))

theorem pad_eq (nl : Nat) : pad nl = .li .t1 0x1f :: ((List.range nl).flatMap fun k => padL .s9 (200 * k)) ++
    ([.li .t1 1, .shift .sll .d .t1 .t1 63] : List Instr) ++ ((List.range nl).flatMap fun k => padL .s2 (200 * k + 128)) :=
  rfl

theorem bytes_1f : ∀ d < 8, (BitVec.ofNat 64 31).extractLsb' (8 * d) 8 = if d = 0 then (0x1f : Byte) else 0 := by
  decide

theorem bytes_80 : ∀ d < 8, (BitVec.ofNat 64 1 <<< 63).extractLsb' (8 * d) 8 = if d = 7 then (0x80 : Byte) else 0 := by
  decide

/-- The padded states, whose permutation's first bytes are the outputs. -/
abbrev padded (M : List Byte) : KState := xorByte (xorByte (Rep 136 M) (M.length % 136) 0x1f) 135 0x80

/-- After the padding. -/
structure PadPost (σ : State) (nl : Nat) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  s2 : t.gpr .s2 = W σ
  ptr : ∀ k < nl, t.gpr (lanePtr k) = laneP σ k
  st : St t.mem (W σ) nl (fun k => padded (msg σ k))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  kp : ∀ r ∈ kept, t.gpr r = σ.gpr r

theorem pad_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) {s : State} (hI : Inv σ nl (nw σ) s) :
    WP isa (.block (pad nl)) s (PadPost σ nl) := by
  have hL := len_eq hp
  have hr : nw σ % 17 < 17 := Nat.mod_lt _ (by decide)
  have htake : ∀ k, (msg σ k).take (8 * nw σ) = msg σ k := fun k => by
    rw [List.take_of_length_le (by rw [length_msg]; omega_using [hL])]
  rw [pad_eq]
  refine wp_li (imm := 31) (by decide) fun s₁ u₁ => ?_
  simp only [List.append_eq, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (padAll_ok hp hnl (b := .s9) (by decide) (off := fun k => 200 * k) (r := nw σ % 17) (d₀ := 0)
    (by omega_using [hr]) (by decide) bytes_1f (fun k hk => by omega_using [hk, hnl]) nl (Nat.le_refl _) s₁
    (fun k => Rep 136 ((msg σ k).take (8 * nw σ))) u₁.gpr
    (by rw [u₁.wr, hI.wr]) (fun k hk => by
      rw [u₁.other _ (by decide), hI.row, addOf, Nat.add_comm]) (by rw [u₁.mem]; exact hI.st))
    fun t₁ ⟨l₁, g₁, r₁, w₁, p₁, f₁⟩ => ?_
  refine wp_li (imm := 1) (by decide) fun s₂ u₂ => wp_sll (by decide) fun s₃ u₃ => ?_
  refine WP.mono (padAll_ok hp hnl (b := .s2) (by decide) (off := fun k => 200 * k + 128) (r := 16) (d₀ := 7)
    (by decide) (by decide) bytes_80 (fun k hk => by omega_using [hk, hnl]) nl (Nat.le_refl _) s₃
    (fun k => if k < nl then xorByte (Rep 136 ((msg σ k).take (8 * nw σ))) (8 * (nw σ % 17) + 0) 0x1f
      else Rep 136 ((msg σ k).take (8 * nw σ)))
    (by rw [u₃.gpr, u₂.gpr]) (by rw [u₃.wr, u₂.wr, w₁, u₁.wr, hI.wr]) (fun k hk => by
      rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), u₁.other _ (by decide), hI.s2])
    (by rw [u₃.mem, u₂.mem]; exact l₁))
    fun t₂ ⟨l₂, g₂, r₂, w₂, p₂, f₂⟩ => ?_
  have g : ∀ r, r ≠ .t0 → r ≠ .t1 → t₂.gpr r = s.gpr r := fun r h0 h1 => by
    rw [g₂ _ h0, u₃.other _ h1, u₂.other _ h1, g₁ _ h0, u₁.other _ h1]
  have fT : Frame [⟨W σ, 800⟩] s.mem t₂.mem := by
    rw [u₁.mem] at f₁; rw [u₃.mem, u₂.mem] at f₂; exact f₁.trans f₂
  refine ⟨by rw [r₂, u₃.rd, u₂.rd, r₁, u₁.rd, hI.rd], by rw [w₂, u₃.wr, u₂.wr, w₁, u₁.wr, hI.wr],
    by rw [p₂, u₃.sp, u₂.sp, p₁, u₁.sp, hI.sp], by rw [g _ (by decide) (by decide), hI.s2], fun k hk => ?_, ?_,
    hI.frame.trans (frame800 fT), sv_frame hp (frame800_s fT) hI.sv, fun r hr' => ?_⟩
  · obtain ⟨h0, h1, -⟩ := lanePtr_ne (show k < 4 by omega_using [hk, hnl])
    rw [g _ h0 h1, hI.ptr k hk]
  · refine st_congr l₂ fun k hk => ?_
    rw [ite_eq_left hk, ite_eq_left hk, htake, padded, length_msg, hL, show 8 * 16 + 7 = 135 from rfl,
      show 8 * nw σ % 136 = 8 * (nw σ % 17) + 0 by omega_using []]
  · rw [g _ (fun e => by rw [e] at hr'; revert hr'; decide) (fun e => by rw [e] at hr'; revert hr'; decide),
      hI.kp r hr']

/-! ## The outputs -/

/-- Doubleword `i` of output `k`. -/
abbrev oaddr (σ : State) (n k i : Nat) : Addr := inp σ + BitVec.ofNat 64 (k * str σ + (n + 32) + 8 * i)

theorem outAt_eq (hp : Thash4Pre shakeFam nl n σ) (k : Nat) :
    outAt σ k = inp σ + BitVec.ofNat 64 (k * str σ + (n + 32)) := by
  rw [outAt, hp.out_eq, addOf, Nat.add_comm]

theorem outAt_word (hp : Thash4Pre shakeFam nl n σ) (k i : Nat) :
    outAt σ k + BitVec.ofNat 64 (8 * i) = oaddr σ n k i := by
  rw [outAt_eq hp, addOf]

theorem laneP_word (k i : Nat) : laneP σ k + BitVec.ofNat 64 (n + 32 + 8 * i) = oaddr σ n k i := by
  rw [laneP, addOf]
  exact congrArg (fun x => inp σ + BitVec.ofNat 64 x) (by omega_using [])

theorem out_off (hp : Thash4Pre shakeFam nl n σ) {k i : Nat} (hk : k < nl) (hi : 8 * i + 8 ≤ n) :
    k * str σ + (n + 32) + 8 * i + 8 ≤ nl * str σ ∧ nl * str σ ≤ 2 ^ 64 := by
  have h := hp.out_fit
  have h2 := kstr_le (σ := σ) hk
  exact ⟨by simp only [str] at h h2 ⊢; omega_using [h, h2, hi], str_lt hp⟩

/-- An output lies apart from the work. -/
theorem out_work (hp : Thash4Pre shakeFam nl n σ) {k : Nat} (hk : k < nl) {l : Nat} (hl : l ≤ workLen) :
    Region.Disjoint ⟨outAt σ k, n⟩ ⟨W σ, l⟩ := by
  have hf := hp.out_fit
  have h2 := kstr_le (σ := σ) hk
  refine (hp.lanes_work.sub_left ?_).sub_right (Region.sub_prefix hl)
  rw [outAt_eq hp]
  exact Offset.sub_base _ (by simp only [str] at hf h2 ⊢; omega_using [hf, h2])

/-- Outputs `k` and `k'` are different doublewords. -/
theorem out_sep (hp : Thash4Pre shakeFam nl n σ) {k k' i i' : Nat} (hk : k < nl) (hk' : k' < nl)
    (hi : 8 * i + 8 ≤ n) (hi' : 8 * i' + 8 ≤ n) (h : k ≠ k' ∨ i ≠ i') :
    Mem.Sep (oaddr σ n k i) 8 (oaddr σ n k' i') 8 := by
  obtain ⟨a1, a2⟩ := out_off hp hk hi
  obtain ⟨b1, -⟩ := out_off hp hk' hi'
  have hf := hp.out_fit
  refine Offset.sep _ ?_ (by omega_using [a1, a2]) (by omega_using [b1, a2])
  by_cases e : k = k'
  · subst e; rcases h with h | h
    · exact absurd rfl h
    · omega_using [h]
  · rcases Nat.lt_or_gt_of_ne e with c | c
    · have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ k' by omega_using [c])
      rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi, hi']
    · have := Nat.mul_le_mul_right (str σ) (show k' + 1 ≤ k by omega_using [c])
      rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi, hi']

theorem out_contains (hp : Thash4Pre shakeFam nl n σ) (hn : n ≤ 32) {k i : Nat} (hi : 8 * i + 8 ≤ n) :
    (⟨outAt σ k, n⟩ : Region).Contains (oaddr σ n k i) (64 / 8) := by
  rw [← outAt_word hp]; exact Offset.contains_base _ hi (by omega_using [hi, hn])

theorem word_out_disj (hp : Thash4Pre shakeFam nl n σ) {k k' i : Nat} (hk : k < nl) (hk' : k' < nl) (hne : k ≠ k')
    (hi : 8 * i + 8 ≤ n) : Region.Disjoint ⟨oaddr σ n k i, 8⟩ ⟨outAt σ k', n⟩ := by
  obtain ⟨a1, a2⟩ := out_off hp hk hi
  have hf := hp.out_fit
  have h2 := kstr_le (σ := σ) hk'
  rw [outAt_eq hp]
  simp only [str] at a1 a2
  refine Offset.disjoint _ ?_ (by simp only [str]; omega_using [a1, a2]) (by simp only [str] at hf h2 ⊢; omega_using [hf, h2, a2])
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ k' by omega_using [c])
    rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi]
  · have := Nat.mul_le_mul_right (str σ) (show k' + 1 ≤ k by omega_using [c])
    rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi]

/-- The output doublewords of state `k` written so far. -/
def OutW (σ : State) (n : Nat) (F : Nat → KState) (m : Mem) (k j : Nat) : Prop :=
  ∀ i < j, m.readW (oaddr σ n k i) 64 = (F k)[i]!

/-- Doubleword `i` of state `k`. -/
theorem st_word {m : Mem} {p : Addr} {nl : Nat} {F : Nat → KState} (h : St m p nl F) {k i : Nat} (hk : k < nl)
    (hi : i < 25) : m.readW (p + BitVec.ofNat 64 (200 * k + 8 * i)) 64 = (F k)[i]! := by
  rw [← h k hk, Proof.Sha3.getElem!_eq _ hi]
  simp only [stateAt, Vector.getElem_ofFn]
  rw [addOf]

theorem outs_disj (hp : Thash4Pre shakeFam nl n σ) {k : Nat} (hk : k < nl) :
    ∀ r ∈ [(⟨outAt σ k, n⟩ : Region)], Region.Disjoint ⟨W σ, 800⟩ r := by
  intro r hr
  rw [List.mem_singleton] at hr; subst hr
  exact (out_work hp hk (by decide)).symm

theorem extractK_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) (hn : n ≤ 32) (hn8 : n % 8 = 0) {k : Nat}
    (hk : k < nl) {F : Nat → KState} :
    ∀ j ≤ n / 8, ∀ t : State, t.gpr .s2 = W σ → t.gpr (lanePtr k) = laneP σ k → t.wr = σ.wr →
      St t.mem (W σ) nl F →
      WP isa (.block ((List.range j).flatMap fun i => [.load .d .t0 .s2 (200 * k + 8 * i),
          .store .d .t0 (lanePtr k) (n + 32 + 8 * i)])) t
        fun t' => (∀ g, g ≠ .t0 → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
          t'.sp = t.sp ∧ OutW σ n F t'.mem k j ∧ Frame [⟨outAt σ k, n⟩] t.mem t'.mem := by
  have hle : mlen σ ≤ str σ := hp.len_le
  obtain ⟨l0, -⟩ := lanePtr_ne (show k < 4 by omega_using [hk, hnl])
  intro j
  induction j with
  | zero =>
    intro _ t _ _ _ _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h2 hptr hw hst
    have hj8 : 8 * j + 8 ≤ n := by omega_using [hj]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h2 hptr hw hst)
      fun t₁ ⟨g₁, r₁, w₁, p₁, o₁, f₁⟩ => ?_)
    have hoff : 200 * k + 8 * j + 8 ≤ 800 := by omega_using [hk, hnl, hj8, hn]
    have st₁ : St t₁.mem (W σ) nl F := st_frame hst hnl (by have := work_fit' hp; omega_using [this]) f₁
      (outs_disj hp hk)
    refine wp_ld (a := W σ + BitVec.ofNat 64 (200 * k + 8 * j)) (by omega_using [hoff])
      (by rw [g₁ _ (by decide), h2])
      (al_work hp (by omega_using []) (by simp only [workLen]; omega_using [hoff]))
      (by rw [r₁, w₁]; exact rw_work hp hw (by simp only [workLen]; omega_using [hoff])) fun s₁ u₁ => ?_
    have hf := hp.out_fit
    refine wp_sd (a := oaddr σ n k j) (by omega_using [hj8, hn])
      (by rw [u₁.other _ l0, g₁ _ l0, hptr, laneP_word])
      (by rw [← laneP_word]; exact laneP_al hp hk (by omega_using [hn8]) (by simp only [str] at hf ⊢; omega_using [hf, hj8]))
      (by
        rw [u₁.wr, w₁]
        obtain ⟨R, hR, hc⟩ := wr_lane hp hw hk (d := n + 32 + 8 * j) (by simp only [str] at hf ⊢; omega_using [hf, hj8])
        exact ⟨R, hR, by rw [← laneP_word]; exact hc⟩) fun s₂ m₂ => WP.block_nil ?_
    have v0 : s₁.gpr .t0 = (F k)[j]! := by
      rw [u₁.gpr, st_word st₁ hk (by omega_using [hj, hn])]
    refine ⟨fun g h0 => by rw [m₂.gpr, u₁.other _ h0, g₁ _ h0], by rw [m₂.rd, u₁.rd, r₁],
      by rw [m₂.wr, u₁.wr, w₁], by rw [m₂.sp, u₁.sp, p₁], fun i hi => ?_, ?_⟩
    · rw [m₂.mem, u₁.mem, v0]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (out_sep hp hk hk (by omega_using [hi, hj8]) hj8 (.inr (by omega_using [c])))
          (by decide), o₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [m₂.mem, u₁.mem]
      exact f₁.writeW (List.mem_singleton_self _) _ (out_contains hp hn hj8)

/-- The outputs of the first `j` states. -/
theorem extract_ok (hp : Thash4Pre shakeFam nl n σ) (hnl : nl ≤ 4) (hn : n ≤ 32) (hn8 : n % 8 = 0)
    {F : Nat → KState} :
    ∀ j ≤ nl, ∀ t : State, t.gpr .s2 = W σ → (∀ k < nl, t.gpr (lanePtr k) = laneP σ k) → t.wr = σ.wr →
      St t.mem (W σ) nl F →
      WP isa (.block ((List.range j).flatMap (extractK n))) t
        fun t' => (∀ g, g ≠ .t0 → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
          t'.sp = t.sp ∧ (∀ k < j, OutW σ n F t'.mem k (n / 8)) ∧
          Frame ((List.range nl).map fun k => (⟨outAt σ k, n⟩ : Region)) t.mem t'.mem := by
  intro j
  induction j with
  | zero =>
    intro _ t _ _ _ _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, rfl, fun k hk => absurd hk (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h2 hptr hw hst
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h2 hptr hw hst)
      fun t₁ ⟨g₁, r₁, w₁, p₁, o₁, f₁⟩ => ?_)
    have hj4 : j < nl := by omega_using [hj]
    have hW := work_fit' hp
    have st₁ : St t₁.mem (W σ) nl F := st_frame hst hnl (by omega_using [hW]) f₁ fun r hr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact (out_work hp (List.mem_range.mp hk) (by decide)).symm
    obtain ⟨l0, -⟩ := lanePtr_ne (show j < 4 by omega_using [hj4, hnl])
    refine WP.mono (extractK_ok hp hnl hn hn8 hj4 (n / 8) (Nat.le_refl _) t₁ (by rw [g₁ _ (by decide), h2])
      (by rw [g₁ _ l0, hptr j hj4]) (by rw [w₁, hw]) st₁) fun t₂ ⟨g₂, r₂, w₂, p₂, o₂, f₂⟩ =>
      ⟨fun g h0 => by rw [g₂ g h0, g₁ g h0], by rw [r₂, r₁], by rw [w₂, w₁], by rw [p₂, p₁], fun k hk => ?_,
        f₁.trans (f₂.mono fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj4, rfl⟩)⟩
    by_cases e : k = j
    · subst e; exact o₂
    · intro i hi
      rw [readW_frame f₂ fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact word_out_disj hp (by omega_using [hk, hj]) hj4 e (by omega_using [hi])]
      exact o₁ k (by omega_using [hk, e]) i hi

/-! ## The registers restored -/

theorem restore_eq : restore = ((List.range 9).map fun i => .load .d (sreg (i + 1)) .s2 (oSave + 8 * (i + 1))) ++
    ([.load .d .s2 .s2 oSave] : List Instr) := rfl

theorem sreg_ne : ∀ i < 9, sreg (i + 1) ≠ .s2 := by decide

theorem sreg_inj : ∀ i < 10, ∀ j < 10, sreg i = sreg j → i = j := by decide

theorem restores_ok (hp : Thash4Pre shakeFam nl n σ) : ∀ j ≤ 9, ∀ t : State, t.gpr .s2 = W σ → t.wr = σ.wr →
    (∀ i < 10, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (sreg i)) →
    WP isa (.block ((List.range j).map fun i => .load .d (sreg (i + 1)) .s2 (oSave + 8 * (i + 1)))) t fun t' =>
      (∀ i < j, t'.gpr (sreg (i + 1)) = σ.gpr (sreg (i + 1))) ∧
      (∀ g, (∀ i < j, g ≠ sreg (i + 1)) → t'.gpr g = t.gpr g) ∧
      t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp := by
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact WP.block_nil ⟨fun i hi => absurd hi (by omega_using []), fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    intro hj t h2 hw hs
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h2 hw hs) fun t₁ ⟨a₁, g₁, m₁, r₁, w₁, p₁⟩ => ?_)
    have s2 : t₁.gpr .s2 = W σ := by
      rw [g₁ _ fun i hi e => sreg_ne i (by omega_using [hi, hj]) e.symm, h2]
    refine wp_ld (a := W σ + BitVec.ofNat 64 (oSave + 8 * (j + 1))) (by simp only [oSave]; omega_using [hj])
      (by rw [s2]) (al_work hp (by simp only [oSave]; omega_using []) (by simp only [oSave, workLen]; omega_using [hj]))
      (by rw [r₁, w₁]; exact rw_work hp hw (by simp only [oSave, workLen]; omega_using [hj])) fun t₂ u₂ =>
        WP.block_nil ⟨fun i hi => ?_, fun g hg => ?_, by rw [u₂.mem, m₁], by rw [u₂.rd, r₁], by rw [u₂.wr, w₁],
          by rw [u₂.sp, p₁]⟩
    · by_cases c : i < j
      · rw [u₂.other _ fun e => by have := sreg_inj _ (by omega_using [hi, hj]) _ (by omega_using [hj]) e; omega_using [this, c],
          a₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [u₂.gpr, m₁, hs _ (by omega_using [hj])]
    · rw [u₂.other _ (hg j (by omega_using [])), g₁ _ fun i hi => hg i (by omega_using [hi])]

/-! ## Correctness -/

theorem bytes_out (hp : Thash4Pre shakeFam nl n σ) (hn : n ≤ 32) {F : Nat → KState} {m : Mem} {k : Nat}
    (h : OutW σ n F m k (n / 8)) (hn8 : n % 8 = 0) (M : List Byte) (hF : F k = finalState M) :
    bytesAt m (outAt σ k) n = Spec.Sha3.shake256 M n := by
  refine Proof.SlhDsa.shake256_ext (by omega_using [hn]) (by simp [bytesAt]) fun j hj => ?_
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [show j = 8 * (j / 8) + j % 8 by omega_using [], ← addOf, outAt_word hp, byte_readW m _ (j := j % 8) (by omega_using []),
    h _ (by omega_using [hj, hn8]), hF]
  simp only [byteOf]
  rw [show (8 * (j / 8) + j % 8) / 8 = j / 8 by omega_using [], show (8 * (j / 8) + j % 8) % 8 = j % 8 by omega_using []]

theorem slot_out (hp : Thash4Pre shakeFam nl n σ) {i k : Nat} (hi : i < 10) (hk : k < nl) :
    Region.Disjoint ⟨W σ + BitVec.ofNat 64 (oSave + 8 * i), 8⟩ ⟨outAt σ k, n⟩ :=
  ((out_work hp hk (l := workLen) (Nat.le_refl _)).sub_right
    (Offset.sub_base _ (by simp only [oSave, workLen]; omega_using [hi]))).symm

theorem correct (hp : Thash4Pre shakeFam nl n σ) (hnl : nl = 1 ∨ nl = 4) (hn : n ≤ 32) (hn8 : n % 8 = 0) :
    WP isa (thash nl n) σ fun s' => abiPreserved σ s' ∧ (thash4Contract shakeFam nl n).post σ s' := by
  have hnl4 : nl ≤ 4 := by omega_using [hnl]
  have hW := work_fit' hp
  unfold thash
  refine WP.seq (WP.mono (pro_ok hp hnl) fun s₁ h₁ => WP.seq (WP.mono (loop_ok hp hnl h₁) fun s₂ h₂ =>
    WP.seq (WP.mono (pad_ok hp hnl4 h₂) fun s₃ h₃ => WP.seq ?_)))
  refine WP.mono (perm_ok hp hnl h₃.wr h₃.s2 h₃.st h₃.sp) fun s₄ ⟨l₄, f₄, r₄, w₄, p₄, g₄⟩ => ?_
  rw [WP.block_append_iff]
  have ptr₄ : ∀ k < nl, s₄.gpr (lanePtr k) = laneP σ k := fun k hk => by
    have hm := lanePtr_mem (show k < 4 by omega_using [hk, hnl4])
    have hpr : lanePtr k ∈ preserved := by revert hm; generalize lanePtr k = x; decide +revert
    rw [g₄ _ hpr, h₃.ptr k hk]
  have s2₄ : s₄.gpr .s2 = W σ := by rw [g₄ _ s2_preserved, h₃.s2]
  have wr₄ : s₄.wr = σ.wr := by rw [w₄, h₃.wr]
  refine WP.mono (extract_ok hp hnl4 hn hn8 nl (Nat.le_refl _) s₄ s2₄ ptr₄ wr₄ l₄)
    fun s₅ ⟨g₅, r₅, w₅, p₅, o₅, f₅⟩ => ?_
  rw [restore_eq, WP.block_append_iff]
  have sv₅ : ∀ i < 10, s₅.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (sreg i) := fun i hi => by
    have hs := sv_frame hp f₄ h₃.sv (sreg i, oSave + 8 * i) (by rw [saved_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    rw [readW_frame f₅ fun r hr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact slot_out hp hi (List.mem_range.mp hk)]
    exact hs
  refine WP.mono (restores_ok hp 9 (Nat.le_refl _) s₅ (by rw [g₅ _ (by decide), s2₄]) (by rw [w₅, wr₄]) sv₅)
    fun s₆ ⟨a₆, g₆, m₆, r₆, w₆, p₆⟩ => ?_
  have s2₆ : s₆.gpr .s2 = W σ := by
    rw [g₆ _ fun i hi e => sreg_ne i hi e.symm, g₅ _ (by decide), s2₄]
  refine wp_ld (a := W σ + BitVec.ofNat 64 oSave) (by decide) (by rw [s2₆])
    (al_work hp (by decide) (by decide)) (rw_work hp (s := s₆) (d := oSave) (k := 8) (by rw [w₆, w₅, wr₄]) (by decide)) fun s₇ u₇ => WP.block_nil ?_
  have sp₇ : s₇.sp = σ.sp := by rw [u₇.sp, p₆, p₅, p₄, h₃.sp]
  have mem₇ : s₇.mem = s₅.mem := by rw [u₇.mem, m₆]
  -- The registers.
  have back : ∀ i < 9, s₇.gpr (sreg (i + 1)) = σ.gpr (sreg (i + 1)) := fun i hi => by
    rw [u₇.other _ (sreg_ne i hi), a₆ i hi]
  have s2₇ : s₇.gpr .s2 = σ.gpr .s2 := by
    rw [u₇.gpr, m₆]
    have := sv₅ 0 (by decide)
    exact this
  have keep : ∀ r ∈ kept, s₇.gpr r = σ.gpr r := fun r hr => by
    have hs : ∀ i < 9, r ≠ sreg (i + 1) := by
      intro i hi e; subst e; revert hr; revert i; decide
    have h2 : r ≠ .s2 := fun e => by rw [e] at hr; revert hr; decide
    have h0 : r ≠ .t0 := fun e => by rw [e] at hr; revert hr; decide
    have hpr : r ∈ preserved := by revert hr; generalize r = x; decide +revert
    rw [u₇.other _ h2, g₆ _ hs, g₅ _ h0, g₄ _ hpr, h₃.kp r hr]
  refine ⟨⟨fun r hr => ?_, sp₇, ?_⟩, fun k hk => ?_, ?_⟩
  · have hc : r = .s2 ∨ (∃ i < 9, r = sreg (i + 1)) ∨ r ∈ kept := by revert hr; generalize r = x; decide +revert
    rcases hc with rfl | ⟨i, hi, rfl⟩ | hk
    · exact s2₇
    · exact back i hi
    · exact keep r hk
  · exact back 8 (by decide)
  · rw [mem₇]
    show bytesAt s₅.mem (outAt σ k) n = Spec.Sha3.shake256 (msg σ k) n
    exact bytes_out hp hn (o₅ k hk) hn8 _ (by simp [finalState, padded])
  · rw [mem₇]
    have fw : Frame (wk σ) σ.mem s₄.mem := h₃.frame.trans (frame1312 f₄)
    refine (fw.mono fun r hr => ?_).trans (f₅.mono fun r hr => ?_)
    · simp only [thash4Changes, List.mem_append]
      exact .inr hr
    · simp only [thash4Changes, List.mem_append]
      exact .inl hr

end VG.Proof.SlhDsa.RISCV64.Thash4
