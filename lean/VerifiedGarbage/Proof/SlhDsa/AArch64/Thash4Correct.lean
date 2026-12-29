module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Call
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
public import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Permute
import VerifiedGarbage.Proof.Sha3.AArch64.Call
public import VerifiedGarbage.Proof.SlhDsa.Shake
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.InterleavePairs
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Sha3.Arith

-- separate module: correctness supplies the invariants used by the constant-time proof.

/-!
# SLH-DSA on AArch64: `thash4`, correctness

`Thash4.general n sha3` from a state satisfying `Thash4Pre shakeFam n` ends with each
output `SHAKE256` of its message, the calling convention's registers kept,
and memory changed only in the outputs and the first `workUsed` bytes of
`work` (`correct`). The proof follows the code, whose shared
functions are leaves: `start` (`pro_ok`); the loop over the blocks, with the
invariant `Between` between them (`body_ok`), which absorbs a block a word of
each message at a time with the invariant `Inv` (`absorb_ok`), pads the last
(`pad_ok`) and permutes the states (`perm_ok`); and `finish` (`finish_ok`).
The return address is in its slot of `work` meanwhile.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4

open VG VG.AArch64
open VG.Impl.SlhDsa.AArch64.Thash4
open VG.Proof.Sha3 (byteOf xorAt xorByte Rep rep_nil rep_append byteOf_xorAt byteOf_xorByte ext_bytes getElem!_eq)
open VG.Proof.Sha3.AArch64 (Upd Mupd wp_addImm wp_subImm wp_movz wp_add wp_eor wp_ldr wp_str wp_nil
  eval_zero eval_nonzero)
open VG.Proof.Sha3.AArch64.Neon (PairAt wordAddr pairR RegKeep)
open VG.Proof.Sha3.AArch64.Neon.X2 (scrR stateX2_of_pairAt pairAt_stateX2)
open VG.Spec.Sha3 (bytesAt keccakF)
open VG.Proof.SlhDsa (finalState)
open VG.Proof.SlhDsa.AArch64 (Thash4Pre msg outAt thash4Changes workLen workUsed)

abbrev KState := Spec.Sha3.State

/-! ## Memory, byte by byte -/

theorem addOf (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Byte `j < 8` of the word at `a`. -/
theorem byte_readW (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    m (a + BitVec.ofNat 64 j) = (m.readW a 64).extractLsb' (8 * j) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hj]
  simp only [Mem.readW]
  rfl

/-- Byte `j < 8` of a word written. -/
theorem writeW_in (m : Mem) (a : Addr) (v : BitVec 64) {j : Nat} (hj : j < 8) :
    (m.writeW a v) (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  rw [byte_readW (m.writeW a v) a hj, Mem.readW_writeW_self64]

/-- A byte outside a word written. -/
theorem writeW_out (m : Mem) (a : Addr) (v : BitVec 64) {x : Addr} (h : 8 ≤ (x - a).toNat) :
    (m.writeW a v) x = m x :=
  Mem.write_apply (n := 8) (by omega_using [h])

/-- Two lanes with the same bytes. -/
theorem lane_ext {v w : BitVec 64} (h : ∀ j < 8, v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) :
    v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have := congrArg (·.getLsbD (b % 8)) (h (b / 8) (by omega_using [hb]))
  simp only [BitVec.getLsbD_extractLsb', show b % 8 < 8 by omega_using [], decide_true, Bool.true_and] at this
  rwa [show 8 * (b / 8) + b % 8 = b by omega_using []] at this

theorem readW_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 8⟩ r) : m'.readW a 64 = m.readW a 64 :=
  hf.readW (r := ⟨a, 8⟩) (by simp [Region.Contains]) hd (by decide)

/-! ## The four states

Lane `i` of state `k` is the word at `la p i k`. -/

/-- The offset of lane `i` of state `k`. -/
abbrev lo (i k : Nat) : Nat := 400 * (k / 2) + 16 * i + 8 * (k % 2)

/-- Lane `i` of state `k` of the four at `p`. -/
abbrev la (p : Addr) (i k : Nat) : Addr := p + BitVec.ofNat 64 (lo i k)

/-- Byte `q` of state `k` of the four at `p`. -/
abbrev ba (p : Addr) (k q : Nat) : Addr := p + BitVec.ofNat 64 (lo (q / 8) k + q % 8)

/-- The four states at `p`. -/
def St4 (m : Mem) (p : Addr) (A : Nat → KState) : Prop :=
  ∀ i < 25, ∀ k < 4, m.readW (la p i k) 64 = (A k)[i]!

theorem lo_lt {i k : Nat} (hi : i < 25) (hk : k < 4) : lo i k + 8 ≤ 800 := by
  simp only [lo]; omega_using [hi, hk]

theorem la_byte (p : Addr) {i k j : Nat} (hj : j < 8) :
    la p i k + BitVec.ofNat 64 j = ba p k (8 * i + j) := by
  rw [la, addOf, ba, show (8 * i + j) / 8 = i by omega_using [hj], show (8 * i + j) % 8 = j by omega_using [hj]]

theorem st4_of_bytes {m : Mem} {p : Addr} {A : Nat → KState}
    (h : ∀ k < 4, ∀ q < 200, m (ba p k q) = byteOf (A k) q) : St4 m p A := fun i hi k hk =>
  lane_ext fun j hj => by
    rw [← byte_readW _ _ hj, la_byte _ hj, h k hk _ (by omega_using [hi, hj]),
      Proof.Sha3.byteOf_eq _ hi hj, getElem!_eq _ hi]

theorem byte_of_st4 {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {k q : Nat} (hk : k < 4)
    (hq : q < 200) : m (ba p k q) = byteOf (A k) q := by
  rw [byteOf, ← h (q / 8) (by omega_using [hq]) k hk, ← byte_readW _ _ (by omega_using []),
    la_byte _ (by omega_using []), show 8 * (q / 8) + q % 8 = q by omega_using []]

theorem ba_lt {k q : Nat} (hk : k < 4) (hq : q < 200) : lo (q / 8) k + q % 8 < 800 := by
  have := lo_lt (i := q / 8) (by omega_using [hq]) hk
  omega_using [this]

theorem st4_congr {m : Mem} {p : Addr} {A B : Nat → KState} (h : St4 m p A) (e : ∀ k < 4, A k = B k) :
    St4 m p B := fun i hi k hk => by rw [← e k hk]; exact h i hi k hk

/-- Memory that frames `rs` keeps the four states at `p` if none of `rs`
meets them. -/
theorem st4_frame {m m' : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 800⟩ r) : St4 m' p A := fun i hi k hk => by
  rw [← h i hi k hk]
  exact readW_frame hf fun r hr => (hd r hr).sub_left (Offset.sub_base p (lo_lt hi hk))

theorem lane_sep (p : Addr) {i k k' q : Nat} (hi : i < 25) (hk : k < 4) (hk' : k' < 4)
    (hq : q < 200) (c : ¬(k' = k ∧ q / 8 = i)) : 8 ≤ (ba p k' q - la p i k).toNat := by
  have h1 := ba_lt hk' hq
  have h2 := lo_lt hi hk
  unfold ba la
  rw [Offset.sub_toNat' _ (by omega_using [h2]) (by omega_using [h1])]
  simp only [lo]
  split <;> rename_i hs <;> omega_using [c, hi, hk, hk', hq, hs]

/-- Writing lane `i` of state `k`, its bytes those of the lane XORed with
`bs`. -/
theorem st4_xorLane {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {i k : Nat}
    (hi : i < 25) (hk : k < 4) {v : BitVec 64} {bs : List Byte} (hbs : bs.length = 8)
    (hv : ∀ d < 8, v.extractLsb' (8 * d) 8 = m (la p i k + BitVec.ofNat 64 d) ^^^ bs.getD d 0) :
    St4 (m.writeW (la p i k) v) p (fun k' => if k' = k then xorAt (A k') (8 * i) bs else A k') := by
  refine st4_of_bytes fun k' hk' q hq => ?_
  by_cases c : k' = k ∧ q / 8 = i
  · obtain ⟨rfl, hqi⟩ := c
    have e : ba p k' q = la p i k' + BitVec.ofNat 64 (q % 8) := by
      rw [la_byte _ (by omega_using []), ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using []]
    rw [e, writeW_in _ _ _ (by omega_using []), hv _ (by omega_using []), la_byte _ (by omega_using []),
      ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using [], byte_of_st4 h hk hq, ite_eq_left rfl,
      byteOf_xorAt _ _ _ hq, hbs, ite_eq_left (by omega_using [hqi]), show q - 8 * (q / 8) = q % 8 by omega_using []]
  · have hne := lane_sep p hi hk hk' hq c
    rw [writeW_out _ _ _ hne, byte_of_st4 h hk' hq]
    by_cases e : k' = k
    · subst e
      rw [ite_eq_left rfl, byteOf_xorAt _ _ _ hq, hbs, ite_eq_right (by omega_using [c])]
    · rw [ite_eq_right e]

theorem la0 (p : Addr) (i : Nat) : la p i 0 = p + BitVec.ofNat 64 (16 * i) := by
  rw [la, show lo i 0 = 16 * i by simp [lo] <;> omega_using []]
theorem la1 (p : Addr) (i : Nat) : la p i 1 = p + BitVec.ofNat 64 (16 * i + 8) := by
  rw [la, show lo i 1 = 16 * i + 8 by simp [lo] <;> omega_using []]
theorem la2 (p : Addr) (i : Nat) : la p i 2 = p + BitVec.ofNat 64 400 + BitVec.ofNat 64 (16 * i) := by
  rw [la, addOf, show lo i 2 = 400 + 16 * i by simp [lo] <;> omega_using []]
theorem la3 (p : Addr) (i : Nat) : la p i 3 = p + BitVec.ofNat 64 400 + BitVec.ofNat 64 (16 * i + 8) := by
  rw [la, addOf, show lo i 3 = 400 + (16 * i + 8) by simp [lo] <;> omega_using []]

/-- The four states as the two pairs of the two-way permutation. -/
theorem pairs_of_st4 {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) :
    PairAt m p (A 0) (A 1) ∧ PairAt m (p + BitVec.ofNat 64 400) (A 2) (A 3) :=
  ⟨Proof.Sha3.AArch64.Neon.X2.pairAt_of_words (fun i hi => by rw [← la0]; exact h i hi 0 (by decide))
      (fun i hi => by rw [← la1]; exact h i hi 1 (by decide)),
    Proof.Sha3.AArch64.Neon.X2.pairAt_of_words (fun i hi => by rw [← la2]; exact h i hi 2 (by decide))
      (fun i hi => by rw [← la3]; exact h i hi 3 (by decide))⟩

theorem st4_of_pairs {m : Mem} {p : Addr} {A : Nat → KState} (h₀ : PairAt m p (A 0) (A 1))
    (h₁ : PairAt m (p + BitVec.ofNat 64 400) (A 2) (A 3)) : St4 m p A := by
  intro i hi k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
  · rw [la0]; exact Proof.Sha3.AArch64.Neon.X2.word0 h₀ hi
  · rw [la1]; exact Proof.Sha3.AArch64.Neon.X2.word1 h₀ hi
  · rw [la2]; exact Proof.Sha3.AArch64.Neon.X2.word0 h₁ hi
  · rw [la3]; exact Proof.Sha3.AArch64.Neon.X2.word1 h₁ hi

/-! ## Steps -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_mov' {d n : Reg} (k : ∀ s', Upd s s' d (s.gpr n) → WP isa (.block is) s' Q) :
    WP isa (.block (mov d n :: is)) s Q :=
  wp_addImm (by decide) fun s' u => k s' (by simpa using u)

theorem wp_movi0 {d : VReg} (k : ∀ s', Proof.MlKem.AArch64.VUpd s s' d 0 → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.movi0 d) :: is)) s Q :=
  Proof.MlKem.AArch64.wp_vop rfl k

/-- `movz x_d, #imm, lsl #48`. -/
theorem wp_movz3 {d : Reg} {imm : BitVec 16}
    (k : ∀ s', Upd s s' d (imm.setWidth 64 <<< 48) → WP isa (.block is) s' Q) :
    WP isa (.block (.movz .x d imm 3 :: is)) s Q :=
  Proof.Sha3.AArch64.WP.cons (s' := s.write .x d (imm.setWidth 64 <<< 48)) (by simp [reduceExec, Size.bits])
    (k _ (Upd.write64 _ _ _))

end

/-! ## The entry state -/

section
variable (σ : State)

abbrev inp : Addr := σ.gpr .x0
abbrev str : Nat := (σ.gpr .x1).toNat
abbrev L : Nat := (σ.gpr .x2).toNat
abbrev W : Addr := σ.gpr .x4
abbrev laneP (k : Nat) : Addr := inp σ + BitVec.ofNat 64 (k * str σ)
abbrev lanesR : Region := ⟨inp σ, 4 * str σ⟩
abbrev workR : Region := ⟨W σ, workLen⟩
/-- What the code may change, from the entry state: the work it uses, and
the stack the permutation uses. -/
abbrev wk : List Region := [⟨W σ, workUsed⟩, below σ.sp t4Stack]
/-- The number of words of each message. -/
abbrev nw : Nat := L σ / 8

end

variable {n : Nat} {σ : State}

theorem work_fit' (hp : Thash4Pre shakeFam n σ) : (W σ).toNat + 1024 ≤ 2 ^ 64 := hp.work_fit

theorem wr_work (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions s.wr (W σ + BitVec.ofNat 64 d) k :=
  ⟨workR σ, by rw [hw, hp.wr]; simp, Offset.contains_base _ h (by simp [workLen] at h ⊢; omega_using [h])⟩

theorem rw_work (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions (s.rd ++ s.wr) (W σ + BitVec.ofNat 64 d) k :=
  let ⟨r, hr, hc⟩ := wr_work hp hw h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem str_lt (hp : Thash4Pre shakeFam n σ) : 4 * str σ ≤ 2 ^ 64 := by
  have h1 := hp.lanes_fit
  show 4 * (σ.gpr .x1).toNat ≤ 2 ^ 64
  omega_using [h1]

theorem kstr_le {k : Nat} (hk : k < 4) : k * str σ + str σ ≤ 4 * str σ := by
  have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ 4 by omega_using [hk])
  rw [Nat.succ_mul] at this; exact this

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = inp σ + BitVec.ofNat 64 (k * str σ + d) :=
  addOf _ _ _

theorem laneP_zero : laneP σ 0 = σ.gpr .x0 := by simp [laneP, inp]

theorem laneP_succ (k : Nat) : laneP σ (k + 1) = laneP σ k + σ.gpr .x1 := by
  simp only [laneP, inp, str]
  rw [Nat.succ_mul, ← addOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem rd_lane (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {k d : Nat} (hk : k < 4)
    (hd : d + 8 ≤ str σ) : InRegions (s.rd ++ s.wr) (laneP σ k + BitVec.ofNat 64 d) 8 := by
  have := str_lt hp
  refine ⟨lanesR σ, List.mem_append_right _ (by rw [hw, hp.wr]; simp), ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, h2]) (by omega_using [hd, h2, this])

theorem wr_lane (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {k d : Nat} (hk : k < 4)
    (hd : d + 8 ≤ str σ) : InRegions s.wr (laneP σ k + BitVec.ofNat 64 d) 8 := by
  have := str_lt hp
  refine ⟨lanesR σ, by rw [hw, hp.wr]; simp, ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, h2]) (by omega_using [hd, h2, this])

/-- A byte of the lanes, framed by the work. -/
theorem lane_byte {m : Mem} (hp : Thash4Pre shakeFam n σ) (hf : Frame (wk σ) σ.mem m) {a : Addr}
    (ha : (lanesR σ).Contains a 1) : m a = σ.mem a :=
  hf a fun r hr hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.lanes_work a ha (Region.sub_prefix (by decide) a hc)
    · exact hp.stk_lanes a hc ha

theorem msg_byte (k : Nat) {j : Nat} (hj : j < L σ) :
    (msg σ k).getD j 0 = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  simp [msg, bytesAt, hj]

theorem length_msg (k : Nat) : (msg σ k).length = L σ := by simp [msg, bytesAt]

theorem len_eq (hp : Thash4Pre shakeFam n σ) : L σ = 8 * nw σ := by
  have h := hp.len_mod
  show (σ.gpr .x2).toNat = 8 * ((σ.gpr .x2).toNat / 8)
  omega_using [h]

/-! ## The invariant of the loop -/

/-- The second pair need not be permuted when only the first two hashes
are requested. We still track the unused lanes to justify the same accesses. -/
def turn (two : Bool) (k : Nat) (X : KState) : KState :=
  if two && decide (2 ≤ k) then X else keccakF X

abbrev part (σ : State) (k w : Nat) : List Byte := ((msg σ k).drop (8 * w)).take 8

def rows (two : Bool) (σ : State) (k : Nat) : Nat → KState
  | 0 => Rep 136 []
  | w + 1 =>
    let x := xorAt (rows two σ k w) (8 * (w % 17)) (part σ k w)
    if w % 17 = 16 then turn two k x else x

/-- After `w` words of each message. -/
structure Inv (two : Bool) (σ : State) (w : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x19 : s.gpr .x19 = W σ
  ptr : ∀ k < 4, s.gpr (lanePtr k) = laneP σ k
  pos : s.gpr .x24 = BitVec.ofNat 64 (8 * w)
  left : s.gpr .x25 = BitVec.ofNat 64 (L σ - 8 * w)
  row : s.gpr .x26 = W σ + BitVec.ofNat 64 (16 * (w % 17))
  cnt : s.gpr .x27 = BitVec.ofNat 64 (17 - w % 17)
  st : St4 s.mem (W σ) (fun k => rows two σ k w)
  frame : Frame (wk σ) σ.mem s.mem
  sv : ∀ p ∈ saved, s.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  x28 : s.gpr .x28 = σ.gpr .x28
  ra : s.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  vk : ∀ r ∈ preservedV, (s.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

/-- Between the blocks, after `w` words of each message. -/
structure Between (two : Bool) (σ : State) (w : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x19 : s.gpr .x19 = W σ
  ptr : ∀ k < 4, s.gpr (lanePtr k) = laneP σ k
  pos : s.gpr .x24 = BitVec.ofNat 64 (8 * w)
  left : s.gpr .x25 = BitVec.ofNat 64 (L σ - 8 * w)
  st : St4 s.mem (W σ) (fun k => rows two σ k w)
  frame : Frame (wk σ) σ.mem s.mem
  sv : ∀ p ∈ saved, s.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  x28 : s.gpr .x28 = σ.gpr .x28
  ra : s.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  vk : ∀ r ∈ preservedV, (s.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

/-- The start of a function called with the arguments of `thash4`, which saved its return address. -/
structure Entry (σ s : State) : Prop where
  gpr : ∀ r, r ≠ .x30 → r ≠ .x16 → r ≠ .x17 → s.gpr r = σ.gpr r
  v : s.v = σ.v
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  ra : s.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  frame : Frame [⟨W σ + BitVec.ofNat 64 oRet, 8⟩] σ.mem s.mem

/-! ## The prologue -/

/-- The saved register `i`. -/
def sreg (i : Nat) : Reg := [Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27].getD i .x19

theorem saved_eq : saved = (List.range 9).map fun i => (sreg i, oSave + 8 * i) := rfl

theorem save_eq : save = (List.range 9).map fun i => .str .x (sreg i) .x4 (oSave + 8 * i) := rfl

theorem saves_ok (hp : Thash4Pre shakeFam n σ) : ∀ j ≤ 9, ∀ t : State, t.gpr .x4 = W σ → t.wr = σ.wr →
    WP isa (.block ((List.range j).map fun i => .str .x (sreg i) .x4 (oSave + 8 * i))) t (fun t' =>
      t'.gpr = t.gpr ∧ t'.v = t.v ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      (∀ i < j, t'.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = t.gpr (sreg i)) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oSave, 72⟩] t.mem t'.mem) := by
  have hW := work_fit' hp
  intro j
  induction j with
  | zero => intro _ t _ _; exact wp_nil ⟨rfl, rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h4 hw
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h4 hw) fun t₁ ⟨g₁, v₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    refine wp_str (a := W σ + BitVec.ofNat 64 (oSave + 8 * j)) ⟨by simp only [oSave]; omega_using [], by simp only [oSave]; omega_using [hj]⟩
      (by rw [g₁, h4]) (wr_work hp (by rw [w₁, hw]) (by simp [oSave, workLen]; omega_using [hj])) fun t₂ m₂ => wp_nil ?_
    refine ⟨by rw [m₂.gpr, g₁], by rw [m₂.vec, v₁], by rw [m₂.rd, r₁], by rw [m₂.wr, w₁], by rw [m₂.sp, p₁],
      fun i hi => ?_, ?_⟩
    · rw [m₂.mem, g₁]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [c]) (by simp only [oSave]; omega_using [hj, hW, c])
          (by simp only [oSave]; omega_using [hj, hW, c])) (by decide), b₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [m₂.mem]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by simp only [oSave]; omega_using []) (by simp only [oSave]; omega_using [hj])
        (by simp only [oSave]; omega_using [hW]))

theorem byteOf_zero (q : Nat) : byteOf Spec.Sha3.zero q = 0 := by
  have : (Spec.Sha3.zero)[q / 8]! = 0 := by
    by_cases h : q / 8 < 25
    · rw [getElem!_pos Spec.Sha3.zero (q / 8) h]; simp [Spec.Sha3.zero]
    · rw [getElem!_neg Spec.Sha3.zero (q / 8) h]; rfl
  rw [byteOf, this]; simp

/-- The rows of the states zeroed. -/
theorem zeros_ok (hp : Thash4Pre shakeFam n σ) : ∀ j ≤ 50, ∀ t : State, t.gpr .x19 = W σ → t.wr = σ.wr → t.v .v16 = 0 →
    WP isa (.block ((List.range j).map fun i => .strq .v16 .x19 (16 * i))) t (fun t' => t'.gpr = t.gpr ∧
      t'.v = t.v ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      (∀ q < 16 * j, t'.mem (W σ + BitVec.ofNat 64 q) = 0) ∧ Frame [⟨W σ, 800⟩] t.mem t'.mem) := by
  have hW := work_fit' hp
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact wp_nil ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => absurd hq (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h19 hw h0
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h19 hw h0) fun t₁ ⟨g₁, v₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    refine Proof.MlKem.AArch64.wp_strq (a := W σ + BitVec.ofNat 64 (16 * j)) ⟨by omega_using [], by omega_using [hj]⟩
      (by rw [g₁, h19]) (wr_work hp (by rw [w₁, hw]) (by simp [workLen]; omega_using [hj])) fun t₂ m₂ => wp_nil ?_
    refine ⟨by rw [m₂.gpr, g₁], by rw [m₂.v, v₁], by rw [m₂.rd, r₁], by rw [m₂.wr, w₁], by rw [m₂.sp, p₁],
      fun q hq => ?_, ?_⟩
    · rw [m₂.mem, v₁, h0]
      have e := Offset.sub_toNat' (W σ) (d := 16 * j) (e := q) (by omega_using [hq, hj]) (by omega_using [hq, hj])
      by_cases c : q < 16 * j
      · rw [Mem.write_apply (by rw [e]; split <;> rename_i hs <;> omega_using [c, hs, hq, hj]), b₁ q c]
      · have hlt : (W σ + BitVec.ofNat 64 q - (W σ + BitVec.ofNat 64 (16 * j))).toNat < 16 := by
          rw [e]; split <;> rename_i hs <;> omega_using [c, hs, hq, hj]
        simp only [Mem.write, hlt, ite_true]
        simp
    · rw [m₂.mem]
      exact f₁.write (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))

theorem pro_eq : pro = save ++ ([mov .x19 .x4, mov .x20 .x0, .add .x .x21 .x20 .x1, .add .x .x22 .x21 .x1,
    .add .x .x23 .x22 .x1, .movz .x .x24 0 0, mov .x25 .x2] : List Instr) ++
    (.vop (.movi0 .v16) :: (List.range 25).map fun i => .stpq .v16 .v16 .x19 (32 * i)) := rfl

theorem mem_saved {p : Reg × Nat} (h : p ∈ saved) : ∃ i < 9, p = (sreg i, oSave + 8 * i) := by
  rw [saved_eq, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem sreg_link : ∀ i < 9, sreg i ≠ .x30 ∧ sreg i ≠ .x16 ∧ sreg i ≠ .x17 := by decide

theorem slot_disj (hp : Thash4Pre shakeFam n σ) {i : Nat} (hi : i < 9) :
    Region.Disjoint ⟨W σ + BitVec.ofNat 64 (oSave + 8 * i), 8⟩ ⟨W σ, 928⟩ :=
  have hW := work_fit' hp
  Offset.disjoint_base _ (by simp only [oSave]; omega_using []) (by simp only [oSave]; omega_using [hi, hW])

/-- The return address's slot through a change of the states and the working space. -/
theorem ra_frame (hp : Thash4Pre shakeFam n σ) {m m' : Mem} {x : BitVec 64} (h : Frame [⟨W σ, 928⟩, below σ.sp t4Stack] m m')
    (hs : m.readW (W σ + BitVec.ofNat 64 oRet) 64 = x) : m'.readW (W σ + BitVec.ofNat 64 oRet) 64 = x := by
  have hW := work_fit' hp
  rw [readW_frame h fun r hr => ?_, hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.disjoint_base _ (by decide) (by simp only [oRet]; omega_using [hW])
  · exact (hp.stk_work.sub_right (Offset.sub_base _ (by decide))).symm

theorem pro_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) {s : State} (hs : Entry σ s) :
    WP isa (.block pro) s (Between two σ 0) := by
  have hW := work_fit' hp
  rw [pro_eq, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (saves_ok hp 9 (Nat.le_refl _) s (hs.gpr _ (by decide) (by decide) (by decide)) hs.wr) fun s₀ ⟨g₀, v₀, r₀, w₀, p₀, b₀, f₀⟩ => ?_
  have e : ∀ r, r ≠ .x30 → r ≠ .x16 → r ≠ .x17 → s₀.gpr r = σ.gpr r := fun r a b c => by rw [g₀, hs.gpr r a b c]
  refine wp_mov' fun s₁ u₁ => ?_
  have a19 : s₁.gpr .x19 = W σ := by rw [u₁.gpr, e _ (by decide) (by decide) (by decide)]
  refine wp_mov' fun s₂ u₂ => ?_
  have a20 : s₂.gpr .x20 = laneP σ 0 := by rw [u₂.gpr, u₁.other _ (by decide), e _ (by decide) (by decide) (by decide), laneP_zero]
  refine wp_add fun s₃ u₃ => ?_
  have a21 : s₃.gpr .x21 = laneP σ 1 := by
    rw [u₃.gpr, a20, u₂.other _ (by decide), u₁.other _ (by decide), e _ (by decide) (by decide) (by decide), laneP_succ (σ := σ) 0]
  refine wp_add fun s₄ u₄ => ?_
  have a22 : s₄.gpr .x22 = laneP σ 2 := by
    rw [u₄.gpr, a21, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), e _ (by decide) (by decide) (by decide), laneP_succ (σ := σ) 1]
  refine wp_add fun s₅ u₅ => ?_
  have a23 : s₅.gpr .x23 = laneP σ 3 := by
    rw [u₅.gpr, a22, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), e _ (by decide) (by decide) (by decide), laneP_succ (σ := σ) 2]
  refine wp_movz fun s₆ u₆ => wp_mov' fun s₇ u₇ => wp_nil ?_
  -- the registers after the moves
  have k5 : ∀ r, r ≠ .x24 → r ≠ .x25 → s₇.gpr r = s₅.gpr r := fun r h24 h25 => by
    rw [u₇.other _ h25, u₆.other _ h24]
  have k0 : ∀ r, r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → s₅.gpr r = s.gpr r :=
    fun r h19 h20 h21 h22 h23 => by
      rw [u₅.other _ h23, u₄.other _ h22, u₃.other _ h21, u₂.other _ h20, u₁.other _ h19, g₀]
  have m₇ : s₇.mem = s₀.mem := by
    rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have v₇ : s₇.v = σ.v := by
    rw [u₇.vec, u₆.vec, u₅.vec, u₄.vec, u₃.vec, u₂.vec, u₁.vec, v₀, hs.v]
  have rd₇ : s₇.rd = σ.rd := by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r₀, hs.rd]
  have wr₇ : s₇.wr = σ.wr := by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w₀, hs.wr]
  have sp₇ : s₇.sp = σ.sp := by rw [u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, p₀, hs.sp]
  have x19₇ : s₇.gpr .x19 = W σ := by
    rw [k5 _ (by decide) (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), a19]
  refine wp_movi0 fun s₁₀ u₁₀ => ?_
  apply VG.AArch64.Interleave.WP.of_expand
  refine WP.mono (zeros_ok hp 50 (Nat.le_refl _) s₁₀ (by rw [u₁₀.gpr, x19₇]) (by rw [u₁₀.wr, wr₇]) u₁₀.v)
    fun t ⟨gt, vt, rt, wt, pt, bt, ft⟩ => ?_
  have gT : ∀ r, t.gpr r = s₇.gpr r := fun r => by rw [gt, u₁₀.gpr]
  refine ⟨by rw [rt, u₁₀.rd, rd₇], by rw [wt, u₁₀.wr, wr₇], by rw [pt, u₁₀.sp, sp₇], by rw [gT, x19₇],
    fun k hk => ?_, ?_, ?_, ?_, ?_, fun p hp' => ?_, ?_, ?_, fun r hr => ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
    · show t.gpr .x20 = _; rw [gT, k5 _ (by decide) (by decide), u₅.other _ (by decide),
        u₄.other _ (by decide), u₃.other _ (by decide), a20]
    · show t.gpr .x21 = _; rw [gT, k5 _ (by decide) (by decide), u₅.other _ (by decide),
        u₄.other _ (by decide), a21]
    · show t.gpr .x22 = _; rw [gT, k5 _ (by decide) (by decide), u₅.other _ (by decide), a22]
    · show t.gpr .x23 = _; rw [gT, k5 _ (by decide) (by decide), a23]
  · rw [gT, u₇.other _ (by decide), u₆.gpr]; rfl
  · rw [gT, u₇.gpr, u₆.other _ (by decide), k0 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      hs.gpr _ (by decide) (by decide) (by decide)]
    simp
  · refine st4_of_bytes fun k hk q hq => ?_
    rw [bt _ (by have := ba_lt hk hq; omega_using [this])]
    simp [rows, rep_nil, byteOf_zero]
  · have fe := hs.frame
    rw [u₁₀.mem, m₇] at ft
    exact ((fe.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self, Offset.sub_base _ (by decide)⟩).trans (f₀.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self, Offset.sub_base _ (by decide)⟩)).trans
      (ft.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩)
  · obtain ⟨i, hi, rfl⟩ := mem_saved hp'
    rw [readW_frame ft fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact (slot_disj hp hi).sub_right (Region.sub_prefix (by decide)), u₁₀.mem, m₇, b₀ i hi,
      hs.gpr _ (sreg_link i hi).1 (sreg_link i hi).2.1 (sreg_link i hi).2.2]
  · rw [gT, k5 _ (by decide) (by decide), k0 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      hs.gpr _ (by decide) (by decide) (by decide)]
  · refine ra_frame hp (m := s₀.mem) ?_ ?_
    · rw [u₁₀.mem, m₇] at ft
      exact ft.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩
    · rw [readW_frame f₀ fun r hr => ?_, hs.ra]
      rw [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (.inl (by decide)) (by simp only [oRet]; omega_using [hW]) (by simp only [oSave]; omega_using [hW])
  · have hne : r ≠ .v16 := by intro e; subst e; revert hr; decide
    rw [vt, u₁₀.other _ hne, v₇]

/-! ## A row -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_ldp2 {t1 t2 n : Reg} {off : Nat} {a : Addr} (ht : t1 ≠ t2) (ho : off % 8 = 0 ∧ off ≤ 504)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (h₁ : InRegions (s.rd ++ s.wr) a 8)
    (h₂ : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 8) 8)
    (k : ∀ s₁ s₂, Upd s s₁ t1 (s.mem.readW a 64) → Upd s₁ s₂ t2 (s.mem.readW (a + BitVec.ofNat 64 8) 64) →
      WP isa (.block is) s₂ Q) :
    WP isa (.block (.ldp t1 t2 n off :: is)) s Q := by
  refine Proof.Sha3.AArch64.WP.cons (s' := (s.write .x t1 (s.mem.readW a 64)).write .x t2
    (s.mem.readW (a + BitVec.ofNat 64 8) 64)) ?_ (k _ _ (Upd.write64 _ _ _) (Upd.write64 _ _ _))
  have h₂' : InRegions (s.rd ++ s.wr) (a + 8) 8 := h₂
  simp only [reduceExec, ht, ne_eq, not_false_eq_true, ho, and_self, ite_true, ha, State.load, h₁, h₂',
    Option.bind_some, Option.map_some, Mem.readW]
  rfl

theorem wp_stp2 {t1 t2 n : Reg} {off : Nat} {a : Addr} (ho : off % 8 = 0 ∧ off ≤ 504)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (h₁ : InRegions s.wr a 8) (h₂ : InRegions s.wr (a + BitVec.ofNat 64 8) 8)
    (k : ∀ s', Mupd s s' ((s.mem.writeW a (s.gpr t1)).writeW (a + BitVec.ofNat 64 8) (s.gpr t2)) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.stp t1 t2 n off :: is)) s Q := by
  refine Proof.Sha3.AArch64.WP.cons
    (s' := { s with mem := (s.mem.writeW a (s.gpr t1)).writeW (a + BitVec.ofNat 64 8) (s.gpr t2) }) ?_ (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have h₂' : InRegions s.wr (a + 8) 8 := h₂
  simp only [reduceExec, ho, and_self, ite_true, ha, State.store, h₁, h₂', Option.bind_some, Mem.writeW,
    State.read]
  rfl


end
/-- The 8 bytes of message `k` after its first `8 w`. -/
abbrev chunk8 (σ : State) (k w : Nat) : List Byte := ((msg σ k).drop (8 * w)).take 8

theorem chunk8_getD (k w : Nat) {d : Nat} (hd : d < 8) :
    (chunk8 σ k w).getD d 0 = (msg σ k).getD (8 * w + d) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hd]

theorem length_chunk8 (k : Nat) {w : Nat} (hw : 8 * w + 8 ≤ L σ) : (chunk8 σ k w).length = 8 := by
  simp [length_msg]; omega_using [hw]

/-- Word `w` of message `k`, as it is in memory framed by the work. -/
theorem msg_word (hp : Thash4Pre shakeFam n σ) {m : Mem} (hf : Frame (wk σ) σ.mem m) {k w : Nat} (hk : k < 4)
    (hw8 : 8 * w + 8 ≤ L σ) {d : Nat} (hd : d < 8) :
    (m.readW (laneP σ k + BitVec.ofNat 64 (8 * w)) 64).extractLsb' (8 * d) 8 = (chunk8 σ k w).getD d 0 := by
  have hle : L σ ≤ str σ := hp.len_le
  have h2 := kstr_le (σ := σ) hk
  have := str_lt hp
  rw [← byte_readW _ _ hd, addOf, chunk8_getD _ _ hd, msg_byte _ (by omega_using [hd, hw8])]
  refine lane_byte hp hf ?_
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, hw8, hle, h2]) (by omega_using [hd, hw8, hle, h2, this])

/-- Lane `r` of state `k` XORed with word `w` of message `k`. -/
theorem xorWord (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (hf : Frame (wk σ) σ.mem m') {A : Nat → KState}
    (h : St4 m (W σ) A) {r k w : Nat} (hr : r < 25) (hk : k < 4) (hw8 : 8 * w + 8 ≤ L σ) {x y : BitVec 64}
    (hx : x = m.readW (la (W σ) r k) 64) (hyval : y = m'.readW (laneP σ k + BitVec.ofNat 64 (8 * w)) 64) :
    St4 (m.writeW (la (W σ) r k) (x ^^^ y)) (W σ)
      (fun k' => if k' = k then xorAt (A k') (8 * r) (chunk8 σ k w) else A k') :=
  st4_xorLane h hr hk (length_chunk8 k hw8) fun d hd => by
    rw [BitVec.extractLsb'_xor, hx, hyval, ← byte_readW _ _ hd, msg_word hp hf hk hw8 hd]

theorem lanePtr_ne {k : Nat} (hk : k < 4) : lanePtr k ≠ .x9 ∧ lanePtr k ≠ .x10 ∧ lanePtr k ≠ .x11 ∧
    lanePtr k ≠ .x12 ∧ lanePtr k ≠ .x24 ∧ lanePtr k ≠ .x25 ∧ lanePtr k ≠ .x26 ∧ lanePtr k ≠ .x27 ∧
    lanePtr k ≠ .x19 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> decide

theorem la_pair {p r : Nat} (hp2 : p < 2) (P : Addr) :
    P + BitVec.ofNat 64 (16 * r) + BitVec.ofNat 64 (oPair1 * p) = la P r (2 * p) ∧
    P + BitVec.ofNat 64 (16 * r) + BitVec.ofNat 64 (oPair1 * p) + BitVec.ofNat 64 (8) =
      la P r (2 * p + 1) := by
  rcases (show p = 0 ∨ p = 1 by omega_using [hp2]) with rfl | rfl <;>
    simp only [addOf, la] <;> simp [lo, oPair1, Nat.add_comm]


/-- The two states of pair `p` get their messages' next words XORed into
lane `r`. -/
theorem pair_ok (hp : Thash4Pre shakeFam n σ) {p : Nat} (hp2 : p < 2) {w r : Nat} (hw8 : 8 * w + 8 ≤ L σ) (hr : r < 17)
    {A : Nat → KState} {t : State} (hwr : t.wr = σ.wr) (h26 : t.gpr (.x26) = W σ + BitVec.ofNat 64 (16 * r))
    (hptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k) (h24 : t.gpr .x24 = BitVec.ofNat 64 (8 * w))
    (hst : St4 t.mem (W σ) A) (hf : Frame (wk σ) σ.mem t.mem) :
    WP isa (.block (xorPair p)) t fun t' => (∀ g, g ≠ .x9 → g ≠ .x10 → g ≠ .x11 → g ≠ .x12 → t'.gpr g = t.gpr g) ∧
      t'.v = t.v ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      St4 t'.mem (W σ) (fun k' => if k' = 2 * p + 1 then xorAt (if k' = 2 * p then xorAt (A k') (8 * r) (chunk8 σ (2 * p) w)
          else A k') (8 * r) (chunk8 σ (2 * p + 1) w)
        else if k' = 2 * p then xorAt (A k') (8 * r) (chunk8 σ (2 * p) w) else A k') ∧
      Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  have hW := work_fit' hp
  have hle : L σ ≤ str σ := hp.len_le
  have k0 : 2 * p < 4 := by omega_using [hp2]
  have k1 : 2 * p + 1 < 4 := by omega_using [hp2]
  obtain ⟨n0, n0', n0'', -, n0₂₄, -, n0₂₆, -⟩ := lanePtr_ne k0
  obtain ⟨n1, n1', n1'', -, n1₂₄, -, n1₂₆, -⟩ := lanePtr_ne k1
  obtain ⟨ea, eb⟩ := la_pair (r := r) hp2 (W σ)
  have eb' : la (W σ) r (2 * p) + BitVec.ofNat 64 (8) = la (W σ) r (2 * p + 1) := by rw [← ea]; exact eb
  have hoff : lo r (2 * p) + 8 ≤ 800 := lo_lt (by omega_using [hr]) k0
  have hoff' : lo r (2 * p + 1) + 8 ≤ 800 := lo_lt (by omega_using [hr]) k1
  have hb : Reg.x26 ≠ .x9 ∧ Reg.x26 ≠ .x10 ∧ Reg.x26 ≠ .x11 ∧ Reg.x26 ≠ .x12 := by decide
  unfold xorPair
  refine wp_add fun s₁ u₁ => wp_ldr (a := laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) ⟨by decide, by decide⟩
    (by rw [u₁.gpr, hptr _ k0, h24, BitVec.add_zero]) (by rw [u₁.rd, u₁.wr]; exact rd_lane hp hwr k0 (by omega_using [hw8, hle]))
    fun s₂ u₂ => wp_add fun s₃ u₃ => wp_ldr (a := laneP σ (2 * p + 1) + BitVec.ofNat 64 (8 * w)) ⟨by decide, by decide⟩
    (by rw [u₃.gpr, u₂.other _ n1, u₁.other _ n1, hptr _ k1, u₂.other _ (by decide), u₁.other _ (by decide), h24,
      BitVec.add_zero]) (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact rd_lane hp hwr k1 (by omega_using [hw8, hle]))
    fun s₄ u₄ => wp_ldp2 (a := la (W σ) r (2 * p)) (by decide) ⟨by unfold oPair1; omega_using [], by unfold oPair1; omega_using [hp2]⟩
    (by rw [u₄.other _ hb.2.1, u₃.other _ hb.2.1, u₂.other _ hb.1, u₁.other _ hb.1, h26, ea])
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; rw [la]; exact rw_work hp hwr (by simp only [workLen]; omega_using [hoff]))
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr, eb']; rw [la]; exact rw_work hp hwr (by simp only [workLen]; omega_using [hoff']))
    fun s₅ s₆ u₅ u₆ => wp_eor fun s₇ u₇ => wp_eor fun s₈ u₈ => wp_stp2 (a := la (W σ) r (2 * p))
    ⟨by unfold oPair1; omega_using [], by unfold oPair1; omega_using [hp2]⟩
    (by rw [u₈.other _ hb.2.2.2, u₇.other _ hb.2.2.1, u₆.other _ hb.2.2.2, u₅.other _ hb.2.2.1,
      u₄.other _ hb.2.1, u₃.other _ hb.2.1, u₂.other _ hb.1, u₁.other _ hb.1, h26, ea])
    (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; rw [la]; exact wr_work hp hwr (by simp only [workLen]; omega_using [hoff]))
    (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, eb']; rw [la]; exact wr_work hp hwr (by simp only [workLen]; omega_using [hoff']))
    fun s₉ m₉ => wp_nil ?_
  have mem₈ : s₈.mem = t.mem := by
    rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have x11 : s₈.gpr .x11 = t.mem.readW (la (W σ) r (2 * p)) 64 ^^^ t.mem.readW (laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) 64 := by
    rw [u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide), u₅.gpr, u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have x12 : s₈.gpr .x12 = t.mem.readW (la (W σ) r (2 * p + 1)) 64 ^^^ t.mem.readW (laneP σ (2 * p + 1) + BitVec.ofNat 64 (8 * w)) 64 := by
    rw [u₈.gpr, u₇.other _ (by decide), u₆.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.gpr, u₃.mem, u₂.mem, u₁.mem, ← ea, eb, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hc0 : (⟨W σ, workUsed⟩ : Region).Contains (la (W σ) r (2 * p)) (64 / 8) :=
    Offset.contains_base _ (by simp only [workUsed]; omega_using [hoff]) (by omega_using [hoff])
  have hc1 : (⟨W σ, workUsed⟩ : Region).Contains (la (W σ) r (2 * p + 1)) (64 / 8) :=
    Offset.contains_base _ (by simp only [workUsed]; omega_using [hoff']) (by omega_using [hoff'])
  have st1 := xorWord (r := r) (k := 2 * p) (w := w) hp hf hst (by omega_using [hr]) k0 hw8 rfl rfl
  have f1 : Frame (wk σ) σ.mem (t.mem.writeW (la (W σ) r (2 * p))
      (t.mem.readW (la (W σ) r (2 * p)) 64 ^^^ t.mem.readW (laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) 64)) :=
    hf.writeW List.mem_cons_self _ hc0
  have e1 : (t.mem.writeW (la (W σ) r (2 * p)) (t.mem.readW (la (W σ) r (2 * p)) 64 ^^^
      t.mem.readW (laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) 64)).readW (la (W σ) r (2 * p + 1)) 64 =
      t.mem.readW (la (W σ) r (2 * p + 1)) 64 := by
    rw [la, la, Mem.readW_writeW_sep (Offset.sep _ (by right; rcases (show p = 0 ∨ p = 1 by omega_using [hp2]) with rfl | rfl <;> simp [lo] <;> omega_using []) (by omega_using [hoff'])
      (by omega_using [hoff])) (by decide)]
  have st2 := xorWord (r := r) (k := 2 * p + 1) (w := w) hp hf st1 (by omega_using [hr]) k1 hw8 e1.symm rfl
  refine ⟨fun g h9 h10 h11 h12 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m₉.gpr, u₈.other _ h12, u₇.other _ h11, u₆.other _ h12, u₅.other _ h11, u₄.other _ h10, u₃.other _ h10,
      u₂.other _ h9, u₁.other _ h9]
  · rw [m₉.vec, u₈.vec, u₇.vec, u₆.vec, u₅.vec, u₄.vec, u₃.vec, u₂.vec, u₁.vec]
  · rw [m₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [m₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  · rw [m₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]
  · rw [m₉.mem, mem₈, x11, x12, eb']; exact st2
  · rw [m₉.mem, mem₈, x11, x12, eb']
    have hd0 : (⟨W σ, 800⟩ : Region).Contains (la (W σ) r (2 * p)) (64 / 8) :=
      Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hoff])
    have hd1 : (⟨W σ, 800⟩ : Region).Contains (la (W σ) r (2 * p + 1)) (64 / 8) :=
      Offset.contains_base _ (by omega_using [hoff']) (by omega_using [hoff'])
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ hd0).writeW (List.mem_singleton_self _) _ hd1

/-- After a row of the loop from `Inv two σ w`. -/
structure RowPost (two : Bool) (σ : State) (w : Nat) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  x19 : t.gpr .x19 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  pos : t.gpr .x24 = BitVec.ofNat 64 (8 * (w + 1))
  left : t.gpr .x25 = BitVec.ofNat 64 (L σ - 8 * (w + 1))
  row : t.gpr .x26 = W σ + BitVec.ofNat 64 (16 * (w % 17) + 16)
  cnt : t.gpr .x27 = BitVec.ofNat 64 (16 - w % 17)
  st : St4 t.mem (W σ) (fun k => xorAt (rows two σ k w) (8 * (w % 17)) (chunk8 σ k w))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  x28 : t.gpr .x28 = σ.gpr .x28
  ra : t.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  vk : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

theorem row_eq : row = xorPair 0 ++ (xorPair 1 ++ ([.addImm .x .x24 .x24 8, .addImm .x .x26 .x26 16,
    .subImm .x .x25 .x25 8, .subImm .x .x27 .x27 1] : List Instr)) := by
  simp only [row, List.append_assoc]

theorem frame800 {m m' : Mem} (h : Frame [⟨W σ, 800⟩] m m') : Frame (wk σ) m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩

theorem frame928 {m m' : Mem} (h : Frame [⟨W σ, 928⟩, below σ.sp t4Stack] m m') : Frame (wk σ) m m' :=
  h.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩

theorem frame800_928 {m m' : Mem} (h : Frame [⟨W σ, 800⟩] m m') : Frame [⟨W σ, 928⟩] m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩

theorem sv_frame (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (h : Frame [⟨W σ, 928⟩, below σ.sp t4Stack] m m')
    (hs : ∀ p ∈ saved, m.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1) :
    ∀ p ∈ saved, m'.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1 := fun p hp' => by
  obtain ⟨i, hi, rfl⟩ := mem_saved hp'
  rw [readW_frame h fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact slot_disj hp hi
    · exact (hp.stk_work.sub_right (Offset.sub_base _ (by simp only [oSave, workLen]; omega_using [hi]))).symm]
  exact hs _ hp'

theorem frame800_s {m m' : Mem} (h : Frame [⟨W σ, 800⟩] m m') : Frame [⟨W σ, 928⟩, below σ.sp t4Stack] m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩

theorem row_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State} (hI : Inv two σ w s) :
    WP isa (.block (row)) s (RowPost two σ w) := by
  have hL := len_eq hp
  have hw8 : 8 * w + 8 ≤ L σ := by omega_using [hL, hw]
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  rw [row_eq]
  refine WP.block_append (WP.mono (pair_ok hp (p := 0) (by decide) hw8 hr hI.wr hI.row hI.ptr hI.pos hI.st hI.frame)
    fun t₀ ⟨g₀, v₀, r₀, w₀, p₀, l₀, f₀⟩ => ?_)
  have g₀' : ∀ g, g ≠ .x9 → g ≠ .x10 → g ≠ .x11 → g ≠ .x12 → t₀.gpr g = s.gpr g := g₀
  refine WP.block_append (WP.mono (pair_ok hp (p := 1) (by decide) hw8 hr (by rw [w₀, hI.wr])
    (by rw [g₀' _ (by decide) (by decide) (by decide) (by decide), hI.row])
    (fun k hk => by obtain ⟨h9, h10, h11, h12, -⟩ := lanePtr_ne hk; rw [g₀' _ h9 h10 h11 h12, hI.ptr k hk])
    (by rw [g₀' _ (by decide) (by decide) (by decide) (by decide), hI.pos]) l₀ (hI.frame.trans (frame800 f₀)))
    fun t₁ ⟨g₁, v₁, r₁, w₁, p₁, l₁, f₁⟩ => ?_)
  have g : ∀ r, r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → t₁.gpr r = s.gpr r := fun r h9 h10 h11 h12 => by
    rw [g₁ _ h9 h10 h11 h12, g₀' _ h9 h10 h11 h12]
  refine wp_addImm (by decide) fun u₄ v₄ => wp_addImm (by decide) fun u₅ v₅ => wp_subImm (by decide) fun u₆ v₆ =>
    wp_subImm (by decide) fun u₇ v₇ => wp_nil ?_
  have hm : u₇.mem = t₁.mem := by rw [v₇.mem, v₆.mem, v₅.mem, v₄.mem]
  have fT : Frame [⟨W σ, 800⟩] s.mem u₇.mem := by rw [hm]; exact f₀.trans f₁
  refine ⟨by rw [v₇.rd, v₆.rd, v₅.rd, v₄.rd, r₁, r₀, hI.rd], by rw [v₇.wr, v₆.wr, v₅.wr, v₄.wr, w₁, w₀, hI.wr],
    by rw [v₇.sp, v₆.sp, v₅.sp, v₄.sp, p₁, p₀, hI.sp], ?_, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.x19]
  · obtain ⟨h9, h10, h11, h12, h24, h25, h26, h27, -⟩ := lanePtr_ne hk
    rw [v₇.other _ h27, v₆.other _ h25, v₅.other _ h26, v₄.other _ h24, g _ h9 h10 h11 h12, hI.ptr k hk]
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr,
      g _ (by decide) (by decide) (by decide) (by decide), hI.pos, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [v₇.other _ (by decide), v₆.gpr, v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.left, Proof.Sha3.sub_ofNat (by omega_using [hw8])]
    congr 1
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.gpr, v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.row, addOf]
  · rw [v₇.gpr, v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.cnt, Proof.Sha3.sub_ofNat (by omega_using [hr])]
    congr 1; omega_using []
  · rw [hm]
    refine st4_congr l₁ fun k hk => ?_
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> simp
  · exact hI.frame.trans (frame800 fT)
  · exact sv_frame hp (frame800_s fT) hI.sv
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.x28]
  · exact ra_frame hp (frame800_s fT) hI.ra
  · intro r hr'
    rw [v₇.vec, v₆.vec, v₅.vec, v₄.vec, v₁, v₀, hI.vk r hr']

/-! ## The permutation -/

theorem pairAt_frame {m m' : Mem} {p : Addr} {A B : KState} (h : PairAt m p A B) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (pairR p).Disjoint r) : PairAt m' p A B := fun i hi => by
  rw [hf.read (Proof.Sha3.AArch64.Neon.pair_contains p hi) hd (by decide)]
  exact h i hi

theorem cov (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    Covers [⟨W σ + BitVec.ofNat 64 d, k⟩] s.wr := Covers.one (wr_work hp hw h)

theorem cov0 (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {k : Nat} (h : k ≤ workLen) :
    Covers [⟨W σ, k⟩] s.wr := by
  have := cov hp hw (d := 0) (k := k) (by omega_using [h])
  simpa using this

abbrev volatile : List Reg := Proof.Sha3.AArch64.Neon.X2.volatile

/-- A call of the permutation of the pair at `x0`. -/
theorem permute_ok (sha3 apple : Bool) {s : State} {p q : Addr} {A B : KState} (h0 : s.gpr .x0 = p) (h1 : s.gpr .x1 = q)
    (hd : (pairR p).Disjoint (scrR q)) (hsp : 48 ≤ s.sp.toNat) (hpk : (pairR p).Disjoint ⟨s.sp - 48, 48⟩)
    (hqk : (scrR q).Disjoint ⟨s.sp - 48, 48⟩) (hP : PairAt s.mem p A B) (hc : Covers [pairR p, scrR q] s.wr) :
    WP isa (permute sha3 apple) s fun t => RegKeep (.x30 :: volatile) s t ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) ∧
      Frame [pairR p, scrR q, ⟨s.sp - 48, 48⟩] s.mem t.mem ∧ PairAt t.mem p (keccakF A) (keccakF B) := by
  have e0 : s.callEntry.gpr .x0 = p := by rw [State.callEntry_gpr _ (by decide), h0]
  have e1 : s.callEntry.gpr .x1 = q := by rw [State.callEntry_gpr _ (by decide), h1]
  have depth : ∀ sha3 apple, (Impl.Sha3.AArch64.Neon.X2.code sha3 apple).aarch64Depth ≤ 3 := by
    intro sha3 apple; cases apple <;> cases sha3 <;> lit_decide
  refine Proof.Sha3.AArch64.callVD (k := Proof.Sha3.AArch64.Neon.X2.x2K) (Proof.Sha3.AArch64.Neon.X2.codeWith_ok sha3 apple)
    (rd := []) (wr := [pairR p, scrR q])
    ⟨rfl, by simp only [State.withRegions_wr, State.withRegions_gpr, e0, e1], by
      simp only [State.withRegions_gpr, e0, e1]; exact hd, by
      simp only [State.withRegions_sp, State.callEntry_sp]; exact hsp, by
      simp only [State.withRegions_sp, State.callEntry_sp, State.withRegions_gpr, e0]; exact hpk, by
      simp only [State.withRegions_sp, State.callEntry_sp, State.withRegions_gpr, e1]; exact hqk⟩
    (fun a n h => let ⟨R, hR, hh⟩ := hc a n h; ⟨R, List.mem_append_right _ hR, hh⟩) hc (D := 48)
    (by have := depth sha3 apple; omega) (by decide) (fun t rd wr sp f g v post => ?_)
  simp only [Proof.Sha3.AArch64.Neon.X2.x2K, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, e0] at post
  have hA := stateX2_of_pairAt hP
  rw [hA.1, hA.2] at post
  refine ⟨⟨fun r hr => ?_, rd, wr, sp⟩, v, f, ?_⟩
  · rw [List.mem_cons, not_or] at hr
    rcases Proof.Sha3.AArch64.Neon.X2.volatile_or r hr.2 with h | h
    · exact absurd h hr.1
    · exact g r h.1 h.2.1
  · rw [← post.1, ← post.2]; exact pairAt_stateX2 _ _

theorem oX2_add (a : Addr) : a + BitVec.ofNat 64 (oX2 / 2) + BitVec.ofNat 64 (oX2 / 2) = a + BitVec.ofNat 64 oX2 := addOf _ _ _

/-- Permute the first pair and, when requested, the second. -/
theorem perm_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) (sha3 apple : Bool) {u : State} (hwr : u.wr = σ.wr) (h19 : u.gpr .x19 = W σ)
    (h0 : u.gpr .x0 = W σ) (h1 : u.gpr .x1 = W σ + BitVec.ofNat 64 oX2)
    {X : Nat → KState} (hst : St4 u.mem (W σ) X) (hsp : u.sp = σ.sp) :
    WP isa (perm sha3 apple two) u fun v => St4 v.mem (W σ) (fun k => turn two k (X k)) ∧
      Frame [⟨W σ, 928⟩, below σ.sp t4Stack] u.mem v.mem ∧
      v.rd = u.rd ∧ v.wr = u.wr ∧ v.sp = u.sp ∧ (∀ r, r ∉ .x30 :: volatile → v.gpr r = u.gpr r) ∧
      ∀ r ∈ preservedV, (v.v r).extractLsb' 0 64 = (u.v r).extractLsb' 0 64 := by
  have hW := work_fit' hp
  obtain ⟨P0, P1⟩ := pairs_of_st4 hst
  have d0 : (pairR (W σ)).Disjoint (scrR (W σ + BitVec.ofNat 64 oX2)) :=
    Offset.base_disjoint _ (by decide) (by simp only [oX2]; omega_using [hW])
  have d1 : (pairR (W σ + BitVec.ofNat 64 oPair1)).Disjoint
      (scrR (W σ + BitVec.ofNat 64 oX2)) :=
    Offset.disjoint _ (Or.inl (by decide)) (by simp only [oPair1]; omega_using [hW]) (by simp only [oX2]; omega_using [hW])
  have d01 : (pairR (W σ)).Disjoint (pairR (W σ + BitVec.ofNat 64 oPair1)) :=
    Offset.base_disjoint _ (by decide) (by simp only [oPair1]; omega_using [hW])
  have d1c : (pairR (W σ + BitVec.ofNat 64 oPair1)).Disjoint (pairR (W σ)) := d01.symm
  have sub : ∀ p, p = W σ ∨ p = W σ + BitVec.ofNat 64 oPair1 → ∀ r ∈ [pairR p,
      scrR (W σ + BitVec.ofNat 64 oX2)], r.Sub ⟨W σ, 928⟩ := by
    rintro p hp' r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases hp' with rfl | rfl
      · exact Region.sub_prefix (by decide)
      · exact Offset.sub_base _ (by simp only [oPair1]; omega_using [])
    · exact Offset.sub_base _ (by simp only [oX2]; omega_using [])
  have k928 : Region.Disjoint ⟨W σ, 928⟩ ⟨σ.sp - 48, 48⟩ :=
    (hp.stk_work.sub_right (Region.sub_prefix (by decide))).symm
  have dk : ∀ p, p = W σ ∨ p = W σ + BitVec.ofNat 64 oPair1 → ∀ r ∈ [pairR p,
      scrR (W σ + BitVec.ofNat 64 oX2)], r.Disjoint ⟨σ.sp - 48, 48⟩ :=
    fun p hp' r hr => k928.sub_left (sub p hp' r hr)
  have dc : ∀ R, R = pairR (W σ + BitVec.ofNat 64 oPair1) →
      ∀ r ∈ [pairR (W σ), scrR (W σ + BitVec.ofNat 64 oX2), ⟨σ.sp - 48, 48⟩],
        R.Disjoint r := by
    rintro R rfl r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact d1c
    · exact d1
    · exact dk _ (.inr rfl) _ List.mem_cons_self
  have fr : ∀ p, p = W σ ∨ p = W σ + BitVec.ofNat 64 oPair1 → ∀ r ∈ [pairR p,
      scrR (W σ + BitVec.ofNat 64 oX2), ⟨σ.sp - 48, 48⟩],
      ∃ r' ∈ [(⟨W σ, 928⟩ : Region), below σ.sp t4Stack], r.Sub r' := by
    rintro p hp' r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, sub p hp' _ List.mem_cons_self⟩
    · exact ⟨_, List.mem_cons_self, sub p hp' _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
  have hsp48 : 48 ≤ σ.sp.toNat := hp.sp_le
  have first := permute_ok sha3 apple h0 h1 d0
    (by rw [hsp]; exact hsp48) (by rw [hsp]; exact dk _ (.inl rfl) _ List.mem_cons_self)
    (by rw [hsp]; exact dk _ (.inl rfl) _ (List.mem_cons_of_mem _ List.mem_cons_self)) P0
    (Covers.pair (cov0 hp hwr (by decide)) (cov hp hwr (by decide)))
  unfold perm
  cases two
  case true =>
    refine WP.mono first fun t ⟨kt, vt, ft, Pt⟩ => ?_
    rw [hsp] at ft
    exact ⟨st4_of_pairs (A := fun k => turn true k (X k)) Pt (pairAt_frame P1 ft (dc _ rfl)),
      ft.sub (fr _ (.inl rfl)), kt.rd, kt.wr, kt.sp, kt.gpr, vt⟩
  refine WP.seq (WP.mono first fun t ⟨kt, vt, ft, Pt⟩ => ?_)
  rw [hsp] at ft
  refine WP.seq (wp_addImm (by decide) fun a₁ b₁ => wp_addImm (by decide) fun a₂ b₂ => wp_addImm (by decide) fun t₁ b₃ => wp_nil ?_)
  have t19 : t.gpr .x19 = W σ := by rw [kt.gpr _ (by decide), h19]
  have um : t₁.mem = t.mem := by rw [b₃.mem, b₂.mem, b₁.mem]
  have uv : t₁.v = t.v := by rw [b₃.vec, b₂.vec, b₁.vec]
  have ur : t₁.rd = t.rd := by rw [b₃.rd, b₂.rd, b₁.rd]
  have uw : t₁.wr = t.wr := by rw [b₃.wr, b₂.wr, b₁.wr]
  have sp₁ : t₁.sp = σ.sp := by rw [b₃.sp, b₂.sp, b₁.sp, kt.sp, hsp]
  have P1t : PairAt t₁.mem (W σ + BitVec.ofNat 64 oPair1) (X 2) (X 3) := by
    rw [um]; exact pairAt_frame P1 ft (dc _ rfl)
  refine WP.mono (permute_ok sha3 apple (p := W σ + BitVec.ofNat 64 oPair1) (q := W σ + BitVec.ofNat 64 oX2)
    (by rw [b₃.gpr, b₂.other _ (by decide), b₁.other _ (by decide), t19]; rfl)
    (by rw [b₃.other _ (by decide), b₂.gpr, b₁.gpr, t19, oX2_add]) d1
    (by rw [sp₁]; exact hsp48) (by rw [sp₁]; exact dk _ (.inr rfl) _ List.mem_cons_self)
    (by rw [sp₁]; exact dk _ (.inr rfl) _ (List.mem_cons_of_mem _ List.mem_cons_self)) P1t
    (Covers.pair (cov hp (by rw [uw, kt.wr, hwr]) (by decide)) (cov hp (by rw [uw, kt.wr, hwr]) (by decide))))
    fun v ⟨kv, vv, fv, Pv⟩ => ?_
  rw [sp₁] at fv
  have P0v : PairAt v.mem (W σ) (keccakF (X 0)) (keccakF (X 1)) := by
    refine pairAt_frame (m := t₁.mem) (by rw [um]; exact Pt) fv fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact d01
    · exact d0
    · exact dk _ (.inl rfl) _ List.mem_cons_self
  refine ⟨st4_of_pairs (A := fun k => turn false k (X k)) P0v Pv, ?_, by rw [kv.rd, ur, kt.rd],
    by rw [kv.wr, uw, kt.wr], by rw [kv.sp, b₃.sp, b₂.sp, b₁.sp, kt.sp], fun r hr => ?_, fun r hr => ?_⟩
  · rw [← um] at ft
    exact (ft.sub (fr _ (.inl rfl))).trans (fv.sub (fr _ (.inr rfl)))
  · have h0 : r ≠ .x0 := fun e => hr (by rw [e]; decide)
    have h1 : r ≠ .x1 := fun e => hr (by rw [e]; decide)
    rw [kv.gpr r hr, b₃.other _ h0, b₂.other _ h1, b₁.other _ h1, kt.gpr r hr]
  · rw [vv r hr, uv, vt r hr]

theorem rep_step {w : Nat} (hw8 : 8 * w + 8 ≤ L σ) (k : Nat) :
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

theorem rows_eq (hp : Thash4Pre shakeFam n σ) {two : Bool} {k w : Nat}
    (hk : two = false ∨ k < 2) (hw : w ≤ nw σ) :
    rows two σ k w = Rep 136 ((msg σ k).take (8 * w)) := by
  induction w with
  | zero => simp [rows]
  | succ w ih =>
    have hL := len_eq hp
    rw [rows, rep_step (by omega_using [hw, hL]), ih (by omega_using [hw])]
    rcases hk with h | h
    · simp [turn, h, part, chunk8]
    · simp [turn, Nat.not_le.mpr h, part, chunk8]

/-! ## The padding -/

/-- Writing lane `i` of state `k`, its bytes those of the lane with `b`
XORed into byte `d₀`. -/
theorem st4_xorByte {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {i k d₀ : Nat}
    (hi : i < 25) (hk : k < 4) (hd₀ : d₀ < 8) {v : BitVec 64} {b : Byte}
    (hv : ∀ d < 8, v.extractLsb' (8 * d) 8 = m (la p i k + BitVec.ofNat 64 d) ^^^ (if d = d₀ then b else 0)) :
    St4 (m.writeW (la p i k) v) p (fun k' => if k' = k then xorByte (A k') (8 * i + d₀) b else A k') := by
  refine st4_of_bytes fun k' hk' q hq => ?_
  by_cases c : k' = k ∧ q / 8 = i
  · obtain ⟨rfl, hqi⟩ := c
    have e : ba p k' q = la p i k' + BitVec.ofNat 64 (q % 8) := by
      rw [la_byte _ (by omega_using []), ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using []]
    rw [e, writeW_in _ _ _ (by omega_using []), hv _ (by omega_using []), la_byte _ (by omega_using []),
      ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using [], byte_of_st4 h hk hq, ite_eq_left rfl,
      byteOf_xorByte _ _ _ hq]
    by_cases e2 : q % 8 = d₀
    · rw [ite_eq_left e2, ite_eq_left (by omega_using [e2])]
    · rw [ite_eq_right e2, ite_eq_right (by omega_using [e2])]; exact BitVec.xor_zero
  · have hne := lane_sep p hi hk hk' hq c
    rw [writeW_out _ _ _ hne, byte_of_st4 h hk' hq]
    by_cases e : k' = k
    · subst e
      rw [ite_eq_left rfl, byteOf_xorByte _ _ _ hq, ite_eq_right (by omega_using [c, hd₀])]
    · rw [ite_eq_right e]

/-- One lane of the padding. -/
def padL (b : Reg) (o : Nat) : List Instr := [.ldr .x .x9 b o, .logic .eor .x .x9 .x9 .x10, .str .x .x9 b o]

theorem padAll_ok (hp : Thash4Pre shakeFam n σ) {b : Nat → Reg} (hb9 : ∀ k, b k ≠ .x9) {off : Nat → Nat} {r d₀ : Nat} (hr : r < 25)
    (hd₀ : d₀ < 8) {byte : Byte} {c : BitVec 64}
    (hc : ∀ d < 8, c.extractLsb' (8 * d) 8 = if d = d₀ then byte else 0)
    (ho : ∀ k < 4, off k % 8 = 0 ∧ off k < 4096 * 8) :
    ∀ j ≤ 4, ∀ (t : State) (A : Nat → KState), t.gpr .x10 = c → t.wr = σ.wr →
      (∀ k < 4, t.gpr (b k) + BitVec.ofNat 64 (off k) = la (W σ) r k) → St4 t.mem (W σ) A →
      WP isa (.block ((List.range j).flatMap fun k => padL (b k) (off k))) t fun t' =>
        St4 t'.mem (W σ) (fun k => if k < j then xorByte (A k) (8 * r + d₀) byte else A k) ∧
        (∀ g, g ≠ .x9 → t'.gpr g = t.gpr g) ∧ t'.v = t.v ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
        Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  intro j
  induction j with
  | zero =>
    intro _ t A _ _ _ hst
    exact wp_nil ⟨st4_congr hst fun k _ => by simp, fun _ _ => rfl, rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  | succ j ih =>
    intro hj t A h10 hw hb hst
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t A h10 hw hb hst)
      fun t₁ ⟨l₁, g₁, v₁, r₁, w₁, p₁, f₁⟩ => ?_)
    have hj4 : j < 4 := by omega_using [hj]
    have hoff := lo_lt (i := r) (k := j) hr hj4
    have ha : t₁.gpr (b j) + BitVec.ofNat 64 (off j) = la (W σ) r j := by rw [g₁ _ (hb9 j), hb j hj4]
    refine wp_ldr (a := la (W σ) r j) (ho j hj4) ha
      (by rw [r₁, w₁, la]; exact rw_work hp hw (by simp only [workLen]; omega_using [hoff])) fun t₂ u₂ => ?_
    refine wp_eor fun t₃ u₃ => wp_str (a := la (W σ) r j) (ho j hj4)
      (by rw [u₃.other _ (hb9 j), u₂.other _ (hb9 j), ha])
      (by rw [u₃.wr, u₂.wr, w₁, la]; exact wr_work hp hw (by simp only [workLen]; omega_using [hoff])) fun t₄ m₄ => wp_nil ?_
    have x9 : t₃.gpr .x9 = t₁.mem.readW (la (W σ) r j) 64 ^^^ c := by
      rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), g₁ _ (by decide), h10]
    have hm : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
    refine ⟨?_, fun g hg => by rw [m₄.gpr, u₃.other _ hg, u₂.other _ hg, g₁ _ hg], by rw [m₄.vec, u₃.vec, u₂.vec, v₁],
      by rw [m₄.rd, u₃.rd, u₂.rd, r₁], by rw [m₄.wr, u₃.wr, u₂.wr, w₁], by rw [m₄.sp, u₃.sp, u₂.sp, p₁], ?_⟩
    · rw [m₄.mem, hm, x9]
      refine st4_congr (st4_xorByte l₁ hr hj4 hd₀ fun d hd => by
        rw [BitVec.extractLsb'_xor, ← byte_readW _ _ hd, hc d hd]) fun k hk => ?_
      by_cases e : k = j
      · subst e; simp
      · rw [ite_eq_right e]
        simp only [show (k < j) = (k < j + 1) from propext ⟨fun h => by omega_using [h], fun h => by omega_using [h, e]⟩]
    · rw [m₄.mem, hm]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hoff]))

theorem pad_eq : pad = .movz .x .x10 0x1f 0 :: ((List.range 4).flatMap fun k => padL .x26 (lo 0 k)) ++
    .movz .x .x10 0x8000 3 :: ((List.range 4).flatMap fun k => padL .x19 (lo 16 k)) := rfl

theorem bytes_1f : ∀ d < 8, ((0x1f : BitVec 16).setWidth 64).extractLsb' (8 * d) 8 =
    if d = 0 then (0x1f : Byte) else 0 := by decide

theorem bytes_80 : ∀ d < 8, ((0x8000 : BitVec 16).setWidth 64 <<< 48).extractLsb' (8 * d) 8 =
    if d = 7 then (0x80 : Byte) else 0 := by decide

theorem lo_ok : ∀ i < 25, ∀ k < 4, lo i k % 8 = 0 ∧ lo i k < 4096 * 8 := by decide

/-- The padded states, whose permutation's first bytes are the outputs. -/
abbrev padded (two : Bool) (σ : State) (k : Nat) : KState :=
  xorByte (xorByte (rows two σ k (nw σ)) (L σ % 136) 0x1f) 135 0x80

/-- After the padding. -/
structure PadPost (two : Bool) (σ : State) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  x19 : t.gpr .x19 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  cnt : t.gpr .x27 ≠ 0
  st : St4 t.mem (W σ) (fun k => padded two σ k)
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  x28 : t.gpr .x28 = σ.gpr .x28
  ra : t.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  vk : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

theorem pad_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) {s : State} (hI : Inv two σ (nw σ) s) : WP isa (.block (pad)) s (PadPost two σ) := by
  have hL := len_eq hp
  rw [pad_eq]
  have hr : nw σ % 17 < 17 := Nat.mod_lt _ (by decide)
  refine wp_movz fun s₁ u₁ => ?_
  rw [List.append_eq, WP.block_append_iff]
  refine WP.mono (padAll_ok hp (b := fun _ => .x26) (fun _ => by decide) (off := fun k => lo 0 k) (r := nw σ % 17) (d₀ := 0)
    (by omega_using [hr]) (by decide) bytes_1f (fun k hk => lo_ok 0 (by decide) k hk) 4 (Nat.le_refl _) s₁ (fun k => rows two σ k (nw σ)) u₁.gpr
    (by rw [u₁.wr, hI.wr]) (fun k hk => by
      rw [u₁.other _ (by decide), hI.row, addOf, la]
      congr 2; simp only [lo]; omega_using []) (by rw [u₁.mem]; exact hI.st))
    fun t₁ ⟨l₁, g₁, v₁, r₁, w₁, p₁, f₁⟩ => ?_
  refine wp_movz3 fun s₂ u₂ => ?_
  refine WP.mono (padAll_ok hp (b := fun _ => .x19) (fun _ => by decide) (off := fun k => lo 16 k) (r := 16) (d₀ := 7)
    (by decide) (by decide) bytes_80 (fun k hk => lo_ok 16 (by decide) k hk) 4 (Nat.le_refl _) s₂
    (fun k => if k < 4 then xorByte (rows two σ k (nw σ)) (8 * (nw σ % 17) + 0) 0x1f
      else rows two σ k (nw σ)) u₂.gpr
    (by rw [u₂.wr, w₁, u₁.wr, hI.wr]) (fun k hk => by
      rw [u₂.other _ (by decide), g₁ _ (by decide), u₁.other _ (by decide), hI.x19]) (by rw [u₂.mem]; exact l₁))
    fun t₂ ⟨l₂, g₂, v₂, r₂, w₂, p₂, f₂⟩ => ?_
  have g : ∀ r, r ≠ .x9 → r ≠ .x10 → t₂.gpr r = s.gpr r := fun r h9 h10 => by
    rw [g₂ _ h9, u₂.other _ h10, g₁ _ h9, u₁.other _ h10]
  have fT : Frame [⟨W σ, 800⟩] s.mem t₂.mem := by
    rw [u₁.mem] at f₁; rw [u₂.mem] at f₂; exact f₁.trans f₂
  refine ⟨by rw [r₂, u₂.rd, r₁, u₁.rd, hI.rd], by rw [w₂, u₂.wr, w₁, u₁.wr, hI.wr], by rw [p₂, u₂.sp, p₁, u₁.sp, hI.sp],
    by rw [g _ (by decide) (by decide), hI.x19], fun k hk => ?_, ?_, ?_, hI.frame.trans (frame800 fT),
    sv_frame hp (frame800_s fT) hI.sv, by rw [g _ (by decide) (by decide), hI.x28],
    ra_frame hp (frame800_s fT) hI.ra, fun r hr' => by rw [v₂, u₂.vec, v₁, u₁.vec, hI.vk r hr']⟩
  · obtain ⟨h9, h10, -⟩ := lanePtr_ne hk
    rw [g _ h9 h10, hI.ptr k hk]
  · rw [g _ (by decide) (by decide), hI.cnt]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this
    change _ = 0 at this
    omega_using [this, hr]
  · refine st4_congr l₂ fun k hk => ?_
    rw [ite_eq_left hk, ite_eq_left hk, padded, hL, show 8 * 16 + 7 = 135 from rfl,
      show 8 * nw σ % 136 = 8 * (nw σ % 17) + 0 by omega_using []]

/-! ## A block -/

/-- `t` differs from `s` only in registers the invariants are not about. -/
structure Same (s t : State) : Prop where
  gpr : ∀ r ∈ [Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x28], t.gpr r = s.gpr r
  mem : t.mem = s.mem
  v : t.v = s.v
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem lanePtr_same : ∀ k < 4, lanePtr k ∈ [Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x28] := by decide

theorem Same.call (s : State) : Same s s.callEntry :=
  ⟨fun r hr => State.callEntry_gpr s (by revert r; decide), rfl, rfl, rfl, rfl, rfl⟩

theorem Between.same {two : Bool} {w : Nat} {s t : State} (h : Between two σ w s) (e : Same s t) : Between two σ w t :=
  ⟨e.rd.trans h.rd, e.wr.trans h.wr, e.sp.trans h.sp, (e.gpr _ (by decide)).trans h.x19,
    fun k hk => (e.gpr _ (lanePtr_same k hk)).trans (h.ptr k hk), (e.gpr _ (by decide)).trans h.pos,
    (e.gpr _ (by decide)).trans h.left, by rw [e.mem]; exact h.st, by rw [e.mem]; exact h.frame, by rw [e.mem]; exact h.sv,
    (e.gpr _ (by decide)).trans h.x28, by rw [e.mem]; exact h.ra, by rw [e.v]; exact h.vk⟩

/-- After a block's 17th row. -/
structure Full (two : Bool) (σ : State) (w : Nat) (t : State) : Prop where
  row : ∃ r, r % 17 = 16 ∧ r + 1 = w ∧ w ≤ nw σ ∧
    St4 t.mem (W σ) (fun k => xorAt (rows two σ k r) (8 * (r % 17)) (chunk8 σ k r))
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  x19 : t.gpr .x19 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  pos : t.gpr .x24 = BitVec.ofNat 64 (8 * w)
  left : t.gpr .x25 = BitVec.ofNat 64 (L σ - 8 * w)
  cnt : t.gpr .x27 = 0
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  x28 : t.gpr .x28 = σ.gpr .x28
  ra : t.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  vk : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

theorem Full.same {two : Bool} {w : Nat} {s t : State} (h : Full two σ w s) (e : Same s t) : Full two σ w t :=
  ⟨by rw [e.mem]; exact h.row, e.rd.trans h.rd, e.wr.trans h.wr, e.sp.trans h.sp, (e.gpr _ (by decide)).trans h.x19,
    fun k hk => (e.gpr _ (lanePtr_same k hk)).trans (h.ptr k hk), (e.gpr _ (by decide)).trans h.pos,
    (e.gpr _ (by decide)).trans h.left, (e.gpr _ (by decide)).trans h.cnt, by rw [e.mem]; exact h.frame,
    by rw [e.mem]; exact h.sv, (e.gpr _ (by decide)).trans h.x28, by rw [e.mem]; exact h.ra, by rw [e.v]; exact h.vk⟩

theorem PadPost.same {two : Bool} {s t : State} (h : PadPost two σ s) (e : Same s t) : PadPost two σ t :=
  ⟨e.rd.trans h.rd, e.wr.trans h.wr, e.sp.trans h.sp, (e.gpr _ (by decide)).trans h.x19,
    fun k hk => (e.gpr _ (lanePtr_same k hk)).trans (h.ptr k hk), by rw [e.gpr _ (by decide)]; exact h.cnt,
    by rw [e.mem]; exact h.st, by rw [e.mem]; exact h.frame, by rw [e.mem]; exact h.sv,
    (e.gpr _ (by decide)).trans h.x28, by rw [e.mem]; exact h.ra, by rw [e.v]; exact h.vk⟩

/-- A row, and `x9`: 0 if it completed the block, else the bytes left. -/
theorem rowStep_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State} (hI : Inv two σ w s) :
    WP isa step s fun t => (w % 17 = 16 ∧ t.gpr .x9 = 0 ∧ Full two σ (w + 1) t) ∨
      (w % 17 ≠ 16 ∧ t.gpr .x9 = BitVec.ofNat 64 (L σ - 8 * (w + 1)) ∧ Inv two σ (w + 1) t) := by
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  unfold step
  refine WP.seq (WP.mono (row_ok two hp hw hI) fun t ht => ?_)
  refine WP.ite (decide (w % 17 = 16)) (by
      rw [show isa.eval (.zero .x .x27) t = _ from eval_zero t .x27, ht.cnt, Proof.Sha3.ofNat_beq_zero (by omega_using [hr])]
      congr 1; simp only [decide_eq_decide]; omega_using [hr]) (fun hb => ?_) (fun hb => ?_)
  · have h16 : w % 17 = 16 := of_decide_eq_true hb
    refine wp_movz fun u d => wp_nil (.inl ⟨h16, d.gpr, ⟨w, h16, rfl, hw, by rw [d.mem]; exact ht.st⟩, d.rd.trans ht.rd,
      d.wr.trans ht.wr, d.sp.trans ht.sp, (d.other _ (by decide)).trans ht.x19,
      fun k hk => (d.other _ (lanePtr_ne hk).1).trans (ht.ptr k hk), (d.other _ (by decide)).trans ht.pos,
      (d.other _ (by decide)).trans ht.left, ?_, by rw [d.mem]; exact ht.frame, by rw [d.mem]; exact ht.sv,
      (d.other _ (by decide)).trans ht.x28, by rw [d.mem]; exact ht.ra, by rw [d.vec]; exact ht.vk⟩)
    rw [d.other _ (by decide), ht.cnt, h16]; rfl
  · have h16 : ¬ w % 17 = 16 := fun h => by simp [h] at hb
    refine wp_mov' fun u d => wp_nil (.inr ⟨h16, d.gpr.trans ht.left, d.rd.trans ht.rd,
      d.wr.trans ht.wr, d.sp.trans ht.sp, (d.other _ (by decide)).trans ht.x19,
      fun k hk => (d.other _ (lanePtr_ne hk).1).trans (ht.ptr k hk), (d.other _ (by decide)).trans ht.pos,
      (d.other _ (by decide)).trans ht.left, ?_, ?_, ?_, by rw [d.mem]; exact ht.frame, by rw [d.mem]; exact ht.sv,
      (d.other _ (by decide)).trans ht.x28, by rw [d.mem]; exact ht.ra, by rw [d.vec]; exact ht.vk⟩)
    · rw [d.other _ (by decide), ht.row, show 16 * ((w + 1) % 17) = 16 * (w % 17) + 16 by omega_using [h16]]
    · rw [d.other _ (by decide), ht.cnt, show 17 - (w + 1) % 17 = 16 - w % 17 by omega_using [h16, hr]]
    · rw [d.mem]; exact st4_congr ht.st fun k _ => by rw [rows, ite_eq_right h16]

/-- After the rows of the block that starts at word `w`. -/
def Rows (two : Bool) (σ : State) (w : Nat) (t : State) : Prop :=
  Full two σ (w + 17) t ∨ (Inv two σ (nw σ) t)

theorem rowSteps_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) {w₀ : Nat} (h₀ : w₀ % 17 = 0) (hlt : w₀ + 1 ≤ nw σ) {s : State}
    (hI : Inv two σ w₀ s) : WP isa (.loop step (.nonzero .x .x9)) s (Rows two σ w₀) := by
  have hL := len_eq hp
  refine WP.loop (M := isa) (Q := Rows two σ w₀)
    (fun (m : Nat) (t : State) => ∃ w, m = nw σ - w ∧ w₀ ≤ w ∧ w < w₀ + 17 ∧ w + 1 ≤ nw σ ∧ Inv two σ w t) ?_ (nw σ - w₀) s
    ⟨w₀, rfl, Nat.le_refl _, by omega_using [], hlt, hI⟩
  rintro m t ⟨w, rfl, hle, hw17, hw, hIw⟩
  refine WP.mono (rowStep_ok two hp hw hIw) fun t' h => ?_
  rcases h with ⟨h16, h9, hF⟩ | ⟨h16, h9, hI'⟩
  · refine .inl ⟨by rw [show isa.eval (.nonzero .x .x9) t' = _ from eval_nonzero t' .x9, h9]; rfl, .inl ?_⟩
    rw [show w₀ + 17 = w + 1 by omega_using [h₀, h16, hle, hw17]]; exact hF
  · have hlt : L σ - 8 * (w + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (σ.gpr .x2).isLt
    have ev : isa.eval (.nonzero .x .x9) t' = some (decide (w + 1 ≠ nw σ)) := by
      rw [show isa.eval (.nonzero .x .x9) t' = _ from eval_nonzero t' .x9, h9]
      have := Proof.Sha3.ofNat_beq_zero hlt
      simp only [bne, this]
      congr 1; rw [← decide_not]; simp only [decide_eq_decide]; omega_using [hL, hw]
    by_cases e : w + 1 = nw σ
    · exact .inl ⟨by rw [ev]; simp [e], .inr (e ▸ hI')⟩
    · exact .inr ⟨by rw [ev]; simp [e], _, by omega_using [hw, e], w + 1, rfl, by omega_using [hle],
        by omega_using [h₀, h16, hle, hw17], by omega_using [hw, e], hI'⟩

/-- After the function that absorbs the block at word `w`. -/
structure Absorbed (two : Bool) (σ : State) (w : Nat) (t : State) : Prop where
  x0 : t.gpr .x0 = W σ
  x1 : t.gpr .x1 = W σ + BitVec.ofNat 64 oX2
  st : Full two σ (w + 17) t ∨ PadPost two σ t

theorem absorb_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) {w : Nat} (h₀ : w % 17 = 0) (hw : w ≤ nw σ) {s : State}
    (hM : Between two σ w s) : WP isa absorb s (Absorbed two σ w) := by
  have hL := len_eq hp
  unfold absorb
  refine WP.seq (wp_mov' fun a u => wp_movz fun b v => wp_nil ?_)
  have hI : Inv two σ w b := by
    have g : ∀ r, r ≠ .x26 → r ≠ .x27 → b.gpr r = s.gpr r := fun r h h' => by rw [v.other _ h', u.other _ h]
    refine ⟨by rw [v.rd, u.rd, hM.rd], by rw [v.wr, u.wr, hM.wr], by rw [v.sp, u.sp, hM.sp], by rw [g _ (by decide) (by decide), hM.x19],
      fun k hk => ?_, by rw [g _ (by decide) (by decide), hM.pos], by rw [g _ (by decide) (by decide), hM.left], ?_, ?_,
      by rw [v.mem, u.mem]; exact hM.st, by rw [v.mem, u.mem]; exact hM.frame, by rw [v.mem, u.mem]; exact hM.sv,
      by rw [g _ (by decide) (by decide), hM.x28], by rw [v.mem, u.mem]; exact hM.ra, by rw [v.vec, u.vec]; exact hM.vk⟩
    · obtain ⟨-, -, -, -, -, -, h26, h27, -⟩ := lanePtr_ne hk
      rw [g _ h26 h27, hM.ptr k hk]
    · rw [v.other _ (by decide), u.gpr, hM.x19, h₀]; simp
    · rw [v.gpr, h₀]; rfl
  have hlt : L σ - 8 * w < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (σ.gpr .x2).isLt
  have rowsOk : WP isa (.ite (.zero .x .x25) (.block []) (.loop step (.nonzero .x .x9))) b (Rows two σ w) := by
    refine WP.ite (decide (w = nw σ)) (by
        rw [show isa.eval (.zero .x .x25) b = _ from eval_zero b .x25, hI.left, Proof.Sha3.ofNat_beq_zero hlt]
        congr 1; simp only [decide_eq_decide]; omega_using [hL, hw]) (fun hb => ?_) (fun hb => ?_)
    · have e := of_decide_eq_true hb
      exact wp_nil (.inr (e ▸ hI))
    · have e : w ≠ nw σ := of_decide_eq_false hb
      exact rowSteps_ok two hp h₀ (by omega_using [e, hw]) hI
  have padOk : ∀ c, Rows two σ w c → WP isa (.ite (.zero .x .x27) (.block []) (.block pad)) c
      fun t => Full two σ (w + 17) t ∨ PadPost two σ t := fun c hc => by
    refine WP.ite (c.gpr .x27 == 0) (eval_zero c .x27) (fun hb => ?_) (fun hb => ?_)
    · refine wp_nil (hc.imp id fun h => absurd hb ?_)
      have hr : nw σ % 17 < 17 := Nat.mod_lt _ (by decide)
      rw [h.cnt, Proof.Sha3.ofNat_beq_zero (by omega_using [hr])]
      simp only [decide_eq_true_eq]; omega_using [hr]
    · rcases hc with h | h
      · rw [h.cnt] at hb; exact absurd hb (by decide)
      · exact WP.mono (pad_ok two hp h) fun _ h => .inr h
  refine WP.seq (WP.mono rowsOk fun c hc => WP.seq (WP.mono (padOk c hc) fun d hd => ?_))
  have x19 : d.gpr .x19 = W σ := hd.elim (·.x19) (·.x19)
  refine wp_addImm (by decide) fun e₁ u₁ => wp_addImm (by decide) fun e₂ u₂ => wp_addImm (by decide) fun e₃ u₃ => wp_nil ?_
  have S : Same d e₃ := ⟨fun r hr => by
      have h0 : r ≠ .x0 := by rintro rfl; revert hr; decide
      have h1 : r ≠ .x1 := by rintro rfl; revert hr; decide
      rw [u₃.other _ h0, u₂.other _ h1, u₁.other _ h1],
    by rw [u₃.mem, u₂.mem, u₁.mem], by rw [u₃.vec, u₂.vec, u₁.vec], by rw [u₃.rd, u₂.rd, u₁.rd],
    by rw [u₃.wr, u₂.wr, u₁.wr], by rw [u₃.sp, u₂.sp, u₁.sp]⟩
  refine ⟨?_, ?_, hd.imp (·.same S) (·.same S)⟩
  · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), x19]; exact BitVec.add_zero _
  · rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, x19, oX2_add]

theorem absorb_leaf : CallLink.Leaf [] absorb := by constructor <;> decide

/-- After the last permutation. -/
structure Fin (two : Bool) (σ : State) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  x19 : t.gpr .x19 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  cnt : t.gpr .x27 ≠ 0
  st : St4 t.mem (W σ) (fun k => turn two k (padded two σ k))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  x28 : t.gpr .x28 = σ.gpr .x28
  ra : t.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  vk : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

theorem Fin.same {two : Bool} {s t : State} (h : Fin two σ s) (e : Same s t) : Fin two σ t :=
  ⟨e.rd.trans h.rd, e.wr.trans h.wr, e.sp.trans h.sp, (e.gpr _ (by decide)).trans h.x19,
    fun k hk => (e.gpr _ (lanePtr_same k hk)).trans (h.ptr k hk), by rw [e.gpr _ (by decide)]; exact h.cnt,
    by rw [e.mem]; exact h.st, by rw [e.mem]; exact h.frame, by rw [e.mem]; exact h.sv,
    (e.gpr _ (by decide)).trans h.x28, by rw [e.mem]; exact h.ra, by rw [e.v]; exact h.vk⟩

theorem lanePtr_keep : ∀ k < 4, lanePtr k ∉ .x30 :: volatile := by decide

theorem body_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) (sha3 apple : Bool) {w : Nat} (h₀ : w % 17 = 0) (hw : w ≤ nw σ) {s : State}
    (hM : Between two σ w s) : WP isa (body sha3 apple two) s fun t =>
      (t.gpr .x27 = 0 ∧ w + 17 ≤ nw σ ∧ Between two σ (w + 17) t) ∨ Fin two σ t := by
  unfold body
  refine WP.seq (WP.mono (CallLink.WP.callLeaf absorb_leaf (absorb_ok two hp h₀ hw (hM.same (.call s)))) fun u ⟨⟨x0, x1, h⟩, _⟩ => ?_)
  rcases h with h | h
  · obtain ⟨r, h16, e, hr, st⟩ := h.row
    refine WP.mono (perm_ok two hp sha3 apple h.wr h.x19 x0 x1 st h.sp) fun v ⟨lv, fv, rv, wv, pv, gv, vv⟩ => .inl ?_
    refine ⟨(gv _ (by decide)).trans h.cnt, hr, rv.trans h.rd, wv.trans h.wr, pv.trans h.sp, (gv _ (by decide)).trans h.x19,
      fun k hk => (gv _ (lanePtr_keep k hk)).trans (h.ptr k hk), (gv _ (by decide)).trans h.pos,
      (gv _ (by decide)).trans h.left, ?_, h.frame.trans (frame928 fv), sv_frame hp fv h.sv, (gv _ (by decide)).trans h.x28,
      ra_frame hp fv h.ra, fun q hq => (vv q hq).trans (h.vk q hq)⟩
    rw [← e]
    exact st4_congr lv fun k _ => by rw [rows, ite_eq_left h16]
  · refine WP.mono (perm_ok two hp sha3 apple h.wr h.x19 x0 x1 h.st h.sp) fun v ⟨lv, fv, rv, wv, pv, gv, vv⟩ => .inr ?_
    exact ⟨rv.trans h.rd, wv.trans h.wr, pv.trans h.sp, (gv _ (by decide)).trans h.x19,
      fun k hk => (gv _ (lanePtr_keep k hk)).trans (h.ptr k hk), by rw [gv _ (by decide)]; exact h.cnt,
      lv, h.frame.trans (frame928 fv), sv_frame hp fv h.sv, (gv _ (by decide)).trans h.x28,
      ra_frame hp fv h.ra, fun q hq => (vv q hq).trans (h.vk q hq)⟩

theorem loop_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) (sha3 apple : Bool) {s : State} (hM : Between two σ 0 s) :
    WP isa (.loop (body sha3 apple two) (.zero .x .x27)) s (Fin two σ) := by
  refine WP.loop (M := isa) (Q := Fin two σ)
    (fun (m : Nat) (t : State) => ∃ w, m = nw σ - w ∧ w % 17 = 0 ∧ w ≤ nw σ ∧ Between two σ w t) ?_ (nw σ) s
    ⟨0, rfl, rfl, Nat.zero_le _, hM⟩
  rintro m t ⟨w, rfl, h₀, hw, h⟩
  refine WP.mono (body_ok two hp sha3 apple h₀ hw h) fun u hu => ?_
  have ev : isa.eval (.zero .x .x27) u = some (u.gpr .x27 == 0) := eval_zero u .x27
  rcases hu with ⟨c, hw', h'⟩ | h'
  · exact .inr ⟨by rw [ev, c]; rfl, _, by omega_using [hw, hw'], w + 17, rfl, by omega_using [h₀], hw', h'⟩
  · exact .inl ⟨by rw [ev, beq_eq_false_iff_ne.mpr h'.cnt], h'⟩

/-! ## The outputs -/

/-- Word `i` of output `k`. -/
abbrev oaddr (σ : State) (n k i : Nat) : Addr := inp σ + BitVec.ofNat 64 (k * str σ + (n + 32) + 8 * i)

theorem outAt_word (hp : Thash4Pre shakeFam n σ) (k i : Nat) : outAt σ k + BitVec.ofNat 64 (8 * i) = oaddr σ n k i := by
  rw [outAt, hp.out_eq, addOf, addOf]
  exact congrArg (fun x => σ.gpr .x0 + BitVec.ofNat 64 x) (by simp only [str]; omega_using [])

theorem laneP_word (k i : Nat) : laneP σ k + BitVec.ofNat 64 (n + 32 + 8 * i) = oaddr σ n k i := by
  rw [laneP, addOf]
  exact congrArg (fun x => inp σ + BitVec.ofNat 64 x) (by omega_using [])

theorem out_off (hp : Thash4Pre shakeFam n σ) {k i : Nat} (hk : k < 4) (hi : 8 * i + 8 ≤ n) :
    k * str σ + (n + 32) + 8 * i + 8 ≤ 4 * str σ ∧ 4 * str σ ≤ 2 ^ 64 := by
  have h := hp.out_fit
  have h2 := kstr_le (σ := σ) hk
  exact ⟨by simp only [str] at h h2 ⊢; omega_using [h, h2, hi], str_lt hp⟩

theorem lanes_work (hp : Thash4Pre shakeFam n σ) {k i : Nat} (hk : k < 4) (hi : 8 * i + 8 ≤ n) :
    Region.Disjoint ⟨oaddr σ n k i, 8⟩ ⟨W σ, workUsed⟩ := by
  obtain ⟨h1, h2⟩ := out_off hp hk hi
  exact (hp.lanes_work.sub_left (Offset.sub_base _ h1)).sub_right (Region.sub_prefix (by decide))

/-- The regions of the outputs. -/
abbrev outsR (σ : State) (n : Nat) : List Region := (List.range 4).map fun k => ⟨outAt σ k, n⟩

theorem out_mem {k : Nat} (hk : k < 4) : (⟨outAt σ k, n⟩ : Region) ∈ outsR σ n :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

theorem out_contains (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) {k i : Nat} (hi : 8 * i + 8 ≤ n) :
    (⟨outAt σ k, n⟩ : Region).Contains (oaddr σ n k i) (64 / 8) := by
  rw [← outAt_word hp]; exact Offset.contains_base _ hi (by omega_using [hi, hn])

/-- Outputs `k` and `k'` are different words. -/
theorem out_sep (hp : Thash4Pre shakeFam n σ) {k k' i i' : Nat} (hk : k < 4) (hk' : k' < 4) (hi : 8 * i + 8 ≤ n)
    (hi' : 8 * i' + 8 ≤ n) (h : k ≠ k' ∨ i ≠ i') : Mem.Sep (oaddr σ n k i) 8 (oaddr σ n k' i') 8 := by
  obtain ⟨a1, a2⟩ := out_off hp hk hi
  obtain ⟨b1, -⟩ := out_off hp hk' hi'
  have hf := hp.out_fit
  refine Offset.sep _ ?_ (by omega_using [a1, a2]) (by omega_using [b1, a2])
  by_cases e : k = k'
  · subst e; rcases h with h | h
    · exact absurd rfl h
    · omega_using [h]
  · have h : k ≠ k' := e
    rcases Nat.lt_or_gt_of_ne h with c | c
    · have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ k' by omega_using [c])
      rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi, hi']
    · have := Nat.mul_le_mul_right (str σ) (show k' + 1 ≤ k by omega_using [c])
      rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi, hi']

/-- The output words written so far. -/
def OutW (σ : State) (n : Nat) (F : Nat → KState) (m : Mem) (k j : Nat) : Prop :=
  ∀ i < j, m.readW (oaddr σ n k i) 64 = (F k)[i]!

theorem extractPair_ok (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) (hn8 : n % 8 = 0) {p : Nat} (hp2 : p < 2) {F : Nat → KState} :
    ∀ j ≤ n / 8, ∀ t : State, t.gpr .x19 = W σ → (∀ k < 4, t.gpr (lanePtr k) = laneP σ k) → t.wr = σ.wr →
      St4 t.mem (W σ) F →
      WP isa (.block ((List.range j).flatMap fun i => ([.ldp .x9 .x10 .x19 (oPair1 * p + 16 * i), .str .x .x9 (lanePtr (2 * p)) (n + 32 + 8 * i), .str .x .x10 (lanePtr (2 * p + 1)) (n + 32 + 8 * i)] : List Instr))) t
        fun t' => (∀ g, g ≠ .x9 → g ≠ .x10 → t'.gpr g = t.gpr g) ∧ t'.v = t.v ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
          t'.sp = t.sp ∧ OutW σ n F t'.mem (2 * p) j ∧ OutW σ n F t'.mem (2 * p + 1) j ∧
          Frame [⟨outAt σ (2 * p), n⟩, ⟨outAt σ (2 * p + 1), n⟩] t.mem t'.mem := by
  have k0 : 2 * p < 4 := by omega_using [hp2]
  have k1 : 2 * p + 1 < 4 := by omega_using [hp2]
  obtain ⟨n0, n0', -⟩ := lanePtr_ne k0
  obtain ⟨n1, n1', -⟩ := lanePtr_ne k1
  intro j
  induction j with
  | zero =>
    intro _ t _ _ _ _
    exact wp_nil ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []),
      fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h19 hptr hw hst
    have hj8 : 8 * j + 8 ≤ n := by omega_using [hj]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h19 hptr hw hst)
      fun t₁ ⟨g₁, v₁, r₁, w₁, p₁, o₁, o₁', f₁⟩ => ?_)
    obtain ⟨ea, eb⟩ := la_pair (r := j) hp2 (W σ)
    have eb' : la (W σ) j (2 * p) + BitVec.ofNat 64 (8) = la (W σ) j (2 * p + 1) := by rw [← ea]; exact eb
    have hoff : lo j (2 * p) + 8 ≤ 800 := lo_lt (by omega_using [hj, hn]) k0
    have hoff' : lo j (2 * p + 1) + 8 ≤ 800 := lo_lt (by omega_using [hj, hn]) k1
    have hd1 : ∀ r ∈ [(⟨outAt σ (2 * p), n⟩ : Region), ⟨outAt σ (2 * p + 1), n⟩], Region.Disjoint ⟨W σ, 800⟩ r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hk : ∀ k < 4, Region.Disjoint ⟨W σ, 800⟩ ⟨outAt σ k, n⟩ := fun k hk =>
        ((hp.lanes_work.sub_left (by
          have hf := hp.out_fit
          have h2 := kstr_le (σ := σ) hk
          rw [outAt, hp.out_eq, addOf, Nat.add_comm (n + 32)]
          exact Offset.sub_base _ (by simp only [str] at hf h2 ⊢; omega_using [hf, h2]))).sub_right (Region.sub_prefix (by decide))).symm
      rcases hr with rfl | rfl
      · exact hk _ k0
      · exact hk _ k1
    have st₁ : St4 t₁.mem (W σ) F := st4_frame hst f₁ hd1
    have x19₁ : t₁.gpr .x19 = W σ := by rw [g₁ _ (by decide) (by decide), h19]
    refine wp_ldp2 (a := la (W σ) j (2 * p)) (by decide)
      (by unfold oPair1; omega_using [hp2, hj, hn])
      (by rw [x19₁, ← ea, addOf, Nat.add_comm (16 * j)])
      (by rw [r₁, w₁, la]; exact rw_work hp hw (by simp only [workLen]; omega_using [hoff]))
      (by rw [r₁, w₁, eb', la]; exact rw_work hp hw (by simp only [workLen]; omega_using [hoff'])) fun s₁ s₂ u₁ u₂ => ?_
    have l0 := lanePtr_ne k0
    have l1 := lanePtr_ne k1
    refine wp_str (a := oaddr σ n (2 * p) j) ⟨by omega_using [hn8], by omega_using [hj8, hn]⟩
      (by rw [u₂.other _ l0.2.1, u₁.other _ l0.1, g₁ _ l0.1 l0.2.1, hptr _ k0, laneP_word])
      (by
        rw [u₂.wr, u₁.wr, w₁]
        obtain ⟨R, hR, hc⟩ := wr_lane hp hw k0 (d := n + 32 + 8 * j) (by have := hp.out_fit; simp only [str] at this ⊢; omega_using [this, hj8])
        exact ⟨R, hR, by rw [← laneP_word]; exact hc⟩) fun s₃ m₃ => ?_
    refine wp_str (a := oaddr σ n (2 * p + 1) j) ⟨by omega_using [hn8], by omega_using [hj8, hn]⟩
      (by rw [m₃.gpr, u₂.other _ l1.2.1, u₁.other _ l1.1, g₁ _ l1.1 l1.2.1, hptr _ k1, laneP_word])
      (by
        rw [m₃.wr, u₂.wr, u₁.wr, w₁]
        obtain ⟨R, hR, hc⟩ := wr_lane hp hw k1 (d := n + 32 + 8 * j) (by have := hp.out_fit; simp only [str] at this ⊢; omega_using [this, hj8])
        exact ⟨R, hR, by rw [← laneP_word]; exact hc⟩) fun s₄ m₄ => wp_nil ?_
    have v9 : s₃.gpr .x9 = (F (2 * p))[j]! := by
      rw [m₃.gpr, u₂.other _ (by decide), u₁.gpr, st₁ j (by omega_using [hj, hn]) _ k0]
    have v10 : s₃.gpr .x10 = (F (2 * p + 1))[j]! := by
      rw [m₃.gpr, u₂.gpr, eb', st₁ j (by omega_using [hj, hn]) _ k1]
    have mm : s₄.mem = (t₁.mem.writeW (oaddr σ n (2 * p) j) (F (2 * p))[j]!).writeW (oaddr σ n (2 * p + 1) j)
        (F (2 * p + 1))[j]! := by
      rw [m₄.mem, m₃.mem, v10, u₂.mem, u₁.mem, ← v9, m₃.gpr]
    have sep01 := out_sep hp k0 k1 hj8 hj8 (i := j) (i' := j) (.inl (by omega_using []))
    refine ⟨fun g h9 h10 => by rw [m₄.gpr, m₃.gpr, u₂.other _ h10, u₁.other _ h9, g₁ _ h9 h10],
      by rw [m₄.vec, m₃.vec, u₂.vec, u₁.vec, v₁], by rw [m₄.rd, m₃.rd, u₂.rd, u₁.rd, r₁],
      by rw [m₄.wr, m₃.wr, u₂.wr, u₁.wr, w₁], by rw [m₄.sp, m₃.sp, u₂.sp, u₁.sp, p₁], fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [mm, Mem.readW_writeW_sep (out_sep hp k0 k1 (by omega_using [hi, hj8]) hj8 (.inl (by omega_using [])))
        (by decide)]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (out_sep hp k0 k0 (by omega_using [hi, hj8]) hj8 (.inr (by omega_using [c])))
          (by decide), o₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [mm]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (out_sep hp k1 k1 (by omega_using [hi, hj8]) hj8 (.inr (by omega_using [c])))
          (by decide), Mem.readW_writeW_sep (out_sep hp k1 k0 (by omega_using [hi, hj8]) hj8 (.inl (by omega_using [])))
          (by decide), o₁' i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [mm]
      exact (f₁.writeW (List.mem_cons_self ..) _ (out_contains hp hn hj8)).writeW
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (out_contains hp hn hj8)

/-! ## The registers restored -/

theorem restore_eq : restore = ((List.range 8).map fun i => .ldr .x (sreg (i + 1)) .x19 (oSave + 8 * (i + 1))) ++
    ([.ldr .x .x19 .x19 oSave] : List Instr) := rfl

theorem sreg_ne : ∀ i < 8, sreg (i + 1) ≠ .x19 := by decide

theorem sreg_inj : ∀ i < 9, ∀ j < 9, sreg i = sreg j → i = j := by decide

theorem restores_ok (hp : Thash4Pre shakeFam n σ) : ∀ j ≤ 8, ∀ t : State, t.gpr .x19 = W σ → t.wr = σ.wr →
    (∀ i < 9, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (sreg i)) →
    WP isa (.block ((List.range j).map fun i => .ldr .x (sreg (i + 1)) .x19 (oSave + 8 * (i + 1)))) t fun t' =>
      (∀ i < j, t'.gpr (sreg (i + 1)) = σ.gpr (sreg (i + 1))) ∧
      (∀ g, (∀ i < j, g ≠ sreg (i + 1)) → t'.gpr g = t.gpr g) ∧
      t'.mem = t.mem ∧ t'.v = t.v ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp := by
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact wp_nil ⟨fun i hi => absurd hi (by omega_using []), fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    intro hj t h19 hw hs
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h19 hw hs) fun t₁ ⟨a₁, g₁, m₁, v₁, r₁, w₁, p₁⟩ => ?_)
    have x19 : t₁.gpr .x19 = W σ := by
      rw [g₁ _ fun i hi e => sreg_ne i (by omega_using [hi, hj]) e.symm, h19]
    refine wp_ldr (a := W σ + BitVec.ofNat 64 (oSave + 8 * (j + 1))) ⟨by simp only [oSave]; omega_using [],
      by simp only [oSave]; omega_using [hj]⟩ (by rw [x19]) (by rw [r₁, w₁]; exact rw_work hp hw (by
        simp only [oSave, workLen]; omega_using [hj])) fun t₂ u₂ => wp_nil ⟨fun i hi => ?_, fun g hg => ?_,
          by rw [u₂.mem, m₁], by rw [u₂.vec, v₁], by rw [u₂.rd, r₁], by rw [u₂.wr, w₁], by rw [u₂.sp, p₁]⟩
    · by_cases c : i < j
      · rw [u₂.other _ fun e => by have := sreg_inj _ (by omega_using [hi, hj]) _ (by omega_using [hj]) e; omega_using [this, c],
          a₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [u₂.gpr, m₁, hs _ (by omega_using [hj])]
    · rw [u₂.other _ (hg j (by omega_using [])), g₁ _ fun i hi => hg i (by omega_using [hi])]

/-! ## Correctness -/

theorem outAt_eq (hp : Thash4Pre shakeFam n σ) (k : Nat) : outAt σ k = inp σ + BitVec.ofNat 64 (k * str σ + (n + 32)) := by
  rw [outAt, hp.out_eq, addOf, Nat.add_comm]

theorem word_out_disj (hp : Thash4Pre shakeFam n σ) {k k' i : Nat} (hk : k < 4) (hk' : k' < 4) (hne : k ≠ k')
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

theorem outW_frame (hp : Thash4Pre shakeFam n σ) {F : Nat → KState} {m m' : Mem} {k : Nat} (hk : k < 4) {j : Nat}
    (hj : 8 * j ≤ n) (h : OutW σ n F m k j) {ks : List Nat} (hks : ∀ k' ∈ ks, k' < 4 ∧ k' ≠ k)
    (hf : Frame (ks.map fun k' => (⟨outAt σ k', n⟩ : Region)) m m') : OutW σ n F m' k j := fun i hi => by
  rw [readW_frame hf fun r hr => by
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
    exact word_out_disj hp hk (hks k' hk').1 (hks k' hk').2.symm (by omega_using [hi, hj])]
  exact h i hi

theorem extract_eq (n : Nat) : extract n = (List.range (n / 8)).flatMap (fun i => ([.ldp .x9 .x10 .x19 (oPair1 * 0 + 16 * i), .str .x .x9 (lanePtr (2 * 0)) (n + 32 + 8 * i), .str .x .x10 (lanePtr (2 * 0 + 1)) (n + 32 + 8 * i)] : List Instr)) ++
    (List.range (n / 8)).flatMap (fun i => ([.ldp .x9 .x10 .x19 (oPair1 * 1 + 16 * i), .str .x .x9 (lanePtr (2 * 1)) (n + 32 + 8 * i), .str .x .x10 (lanePtr (2 * 1 + 1)) (n + 32 + 8 * i)] : List Instr)) := rfl

theorem bytes_out (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) {F : Nat → KState} {m : Mem} {k : Nat}
    (h : OutW σ n F m k (n / 8)) (hn8 : n % 8 = 0) (M : List Byte) (hF : F k = finalState M) :
    bytesAt m (outAt σ k) n = Spec.Sha3.shake256 M n := by
  refine Proof.SlhDsa.shake256_ext (by omega_using [hn]) (by simp [bytesAt]) fun j hj => ?_
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [show j = 8 * (j / 8) + j % 8 by omega_using [], ← addOf, outAt_word hp, byte_readW m _ (j := j % 8) (by omega_using []),
    h _ (by omega_using [hj, hn8]), hF]
  simp only [byteOf]
  rw [show (8 * (j / 8) + j % 8) / 8 = j / 8 by omega_using [], show (8 * (j / 8) + j % 8) % 8 = j % 8 by omega_using []]

/-- After `finish`: the outputs, and the registers but the return address, which is still in its slot. -/
structure Done (n : Nat) (two : Bool) (σ : State) (t : State) : Prop where
  gpr : ∀ r ∈ preserved, r ≠ .x30 → t.gpr r = σ.gpr r
  x9 : t.gpr .x9 = W σ
  ra : t.mem.readW (W σ + BitVec.ofNat 64 oRet) 64 = σ.gpr .x30
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  vk : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64
  out : ∀ k < 4, two = false ∨ k < 2 → bytesAt t.mem (outAt σ k) n = shakeFam.th (key σ n) (msg σ k) n
  frame : Frame (thash4Changes n σ) σ.mem t.mem

theorem finish_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) (hn8 : n % 8 = 0) {s₄ : State} (h₃ : Fin two σ s₄) :
    WP isa (.block (finish n)) s₄ (Done n two σ) := by
  have l₄ := h₃.st
  have ptr₄ := h₃.ptr
  have x19₄ := h₃.x19
  have wr₄ := h₃.wr
  unfold finish
  rw [extract_eq, List.append_assoc, WP.block_append_iff]
  refine WP.mono (extractPair_ok hp hn hn8 (p := 0) (by decide) (n / 8) (Nat.le_refl _) s₄ x19₄ ptr₄ wr₄ l₄)
    fun s₅ ⟨g₅, v₅, r₅, w₅, p₅, o₅, o₅', f₅⟩ => ?_
  rw [WP.block_append_iff]
  have g₅' : ∀ g, g ≠ .x9 → g ≠ .x10 → s₅.gpr g = s₄.gpr g := g₅
  have st₅ : St4 s₅.mem (W σ) fun k => turn two k (padded two σ k) := by
    refine st4_frame l₄ f₅ fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
    · refine ((hp.lanes_work.sub_left ?_).sub_right (Region.sub_prefix (by decide))).symm
      have hf := hp.out_fit
      rw [outAt_eq hp]
      exact Offset.sub_base _ (by simp only [str] at hf ⊢; omega_using [hf])
  refine WP.mono (extractPair_ok hp hn hn8 (p := 1) (by decide) (n / 8) (Nat.le_refl _) s₅
    (by rw [g₅' _ (by decide) (by decide), x19₄])
    (fun k hk => by obtain ⟨h9, h10, -⟩ := lanePtr_ne hk; rw [g₅' _ h9 h10, ptr₄ k hk]) (by rw [w₅, wr₄]) st₅)
    fun s₆ ⟨g₆, v₆, r₆, w₆, p₆, o₆, o₆', f₆⟩ => ?_
  refine wp_mov' fun s₉ u₉ => ?_
  rw [restore_eq, WP.block_append_iff]
  have g₆' : ∀ g, g ≠ .x9 → g ≠ .x10 → s₆.gpr g = s₅.gpr g := g₆
  have sv₆ : ∀ i < 9, s₆.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (sreg i) := fun i hi => by
    have hs := h₃.sv (sreg i, oSave + 8 * i) (by rw [saved_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have hd : ∀ m m' : Mem, Frame [⟨outAt σ 0, n⟩, ⟨outAt σ 1, n⟩] m m' ∨ Frame [⟨outAt σ 2, n⟩, ⟨outAt σ 3, n⟩] m m' →
        m'.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = m.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 := by
      intro m m' hmm
      have hw : ∀ k < 4, Region.Disjoint ⟨W σ + BitVec.ofNat 64 (oSave + 8 * i), 8⟩ ⟨outAt σ k, n⟩ := fun k hk => by
        have hf := hp.out_fit
        have h2 := kstr_le (σ := σ) hk
        refine (hp.lanes_work.sub_left ?_).sub_right ?_ |>.symm
        · rw [outAt_eq hp]; exact Offset.sub_base _ (by simp only [str] at hf h2 ⊢; omega_using [hf, h2])
        · exact Offset.sub_base _ (by simp only [oSave, workLen]; omega_using [hi])
      rcases hmm with hmm | hmm
      · exact readW_frame hmm fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hw 0 (by decide)
          · exact hw 1 (by decide)
      · exact readW_frame hmm fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hw 2 (by decide)
          · exact hw 3 (by decide)
    rw [hd _ _ (.inr f₆), hd _ _ (.inl f₅)]; exact hs
  refine WP.mono (restores_ok hp 8 (Nat.le_refl _) s₉ (by rw [u₉.other _ (by decide), g₆' _ (by decide) (by decide), g₅' _ (by decide) (by decide), x19₄])
    (by rw [u₉.wr, w₆, w₅, wr₄]) (by rw [u₉.mem]; exact sv₆)) fun s₇ ⟨a₇, k₇, m₇, v₇, r₇, w₇, p₇⟩ => ?_
  refine wp_ldr (a := W σ + BitVec.ofNat 64 oSave) ⟨by decide, by decide⟩
    (by rw [k₇ _ fun i hi e => sreg_ne i hi e.symm, u₉.other _ (by decide), g₆' _ (by decide) (by decide), g₅' _ (by decide) (by decide), x19₄])
    (by rw [r₇, u₉.rd, r₆, r₅, h₃.rd, w₇, u₉.wr, w₆, w₅, wr₄]; exact rw_work hp rfl (d := oSave) (k := 8) (by decide)) fun s₈ u₈ => wp_nil ?_
  -- the registers
  have kg : ∀ g, g ≠ .x9 → g ≠ .x10 → g ≠ .x19 → (∀ i < 8, g ≠ sreg (i + 1)) →
      s₈.gpr g = s₄.gpr g := fun g h9 h10 h19 hs => by
    rw [u₈.other _ h19, k₇ _ hs, u₉.other _ h9, g₆' _ h9 h10, g₅' _ h9 h10]
  have m₈ : s₈.mem = s₆.mem := by rw [u₈.mem, m₇, u₉.mem]
  have ne9 : ∀ i < 8, Reg.x9 ≠ sreg (i + 1) := by decide
  have dra : ∀ k < 4, Region.Disjoint ⟨W σ + BitVec.ofNat 64 oRet, 8⟩ ⟨outAt σ k, n⟩ := fun k hk => by
    have hf := hp.out_fit
    have h2 := kstr_le (σ := σ) hk
    refine ((hp.lanes_work.sub_left ?_).sub_right (Offset.sub_base _ (by decide))).symm
    rw [outAt_eq hp]; exact Offset.sub_base _ (by simp only [str] at hf h2 ⊢; omega_using [hf, h2])
  have two' : ∀ a < 4, ∀ b < 4, ∀ r ∈ [(⟨outAt σ a, n⟩ : Region), ⟨outAt σ b, n⟩], Region.Disjoint ⟨W σ + BitVec.ofNat 64 oRet, 8⟩ r := by
    intro a ha b hb r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact dra a ha
    · exact dra b hb
  refine ⟨fun r hr h30 => ?_, by rw [u₈.other _ (by decide), k₇ _ ne9, u₉.gpr, g₆' _ (by decide) (by decide), g₅' _ (by decide) (by decide), x19₄],
    by rw [m₈, readW_frame f₆ (two' 2 (by decide) 3 (by decide)), readW_frame f₅ (two' 0 (by decide) 1 (by decide)), h₃.ra],
    by rw [u₈.rd, r₇, u₉.rd, r₆, r₅, h₃.rd], by rw [u₈.wr, w₇, u₉.wr, w₆, w₅, wr₄],
    by rw [u₈.sp, p₇, u₉.sp, p₆, p₅, h₃.sp], fun r hr => by
      rw [u₈.vec, v₇, u₉.vec, v₆, v₅, h₃.vk r hr], fun k hk huse => ?_, ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [u₈.gpr, m₇, u₉.mem]; exact sv₆ 0 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 0 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 1 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 2 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 3 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 4 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 5 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 6 (by decide)
    · rw [u₈.other _ (by decide)]; exact a₇ 7 (by decide)
    · rw [kg _ (by decide) (by decide) (by decide) (by decide), h₃.x28]
    · exact absurd rfl h30
  · rw [m₈]
    have o01 : ∀ k < 2, OutW σ n (fun k => turn two k (padded two σ k)) s₆.mem k (n / 8) := fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
      · exact outW_frame hp (by decide) (by omega_using []) o₅ (ks := [2, 3]) (by decide) f₆
      · exact outW_frame hp (by decide) (by omega_using []) o₅' (ks := [2, 3]) (by decide) f₆
    have out : OutW σ n (fun k => turn two k (padded two σ k)) s₆.mem k (n / 8) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
      · exact o01 0 (by decide)
      · exact o01 1 (by decide)
      · exact o₆
      · exact o₆'
    refine bytes_out hp hn out hn8 _ ?_
    have hl := len_eq hp
    rw [padded, rows_eq hp huse (Nat.le_refl _), List.take_of_length_le (by rw [length_msg]; omega_using [hl]),
      ← length_msg (σ := σ) k]
    rcases huse with h | h
    · rw [h]; rfl
    · simp only [turn, Nat.not_le.mpr h, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · rw [m₈]
    have sub : ∀ (rs : List Region), (∀ r ∈ rs, r ∈ thash4Changes n σ) → ∀ {m m'}, Frame rs m m' →
        Frame (thash4Changes n σ) m m' := fun rs h _ _ f => f.mono h
    refine (sub _ ?_ h₃.frame).trans ((sub _ ?_ f₅).trans (sub _ ?_ f₆))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact List.mem_append_left _ (out_mem (by decide))
      · exact List.mem_append_left _ (out_mem (by decide))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact List.mem_append_left _ (out_mem (by decide))
      · exact List.mem_append_left _ (out_mem (by decide))

theorem pro_leaf : CallLink.Leaf [] (.block pro) := by constructor <;> decide

theorem finish_leaf (hn : n = 16 ∨ n = 24 ∨ n = 32) : CallLink.Leaf [] (.block (finish n)) := by
  rcases hn with rfl | rfl | rfl <;> constructor <;> decide

theorem general_ok (two : Bool) (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple : Bool) :
    WP isa (general n sha3 apple two) σ fun s' => abiPreserved σ s' ∧
      (∀ k < 4, two = false ∨ k < 2 → bytesAt s'.mem (outAt σ k) n = shakeFam.th (key σ n) (msg σ k) n) ∧
      Frame (thash4Changes n σ) σ.mem s'.mem := by
  have hn32 : n ≤ 32 := by omega_using [hn]
  have hn8 : n % 8 = 0 := by omega_using [hn]
  unfold general
  refine WP.seq (wp_str (a := W σ + BitVec.ofNat 64 oRet) ⟨by decide, by decide⟩ rfl (wr_work hp rfl (by decide)) fun s₀ u₀ => wp_nil ?_)
  have E : Entry σ s₀.callEntry :=
    ⟨fun r h30 h16 h17 => by rw [State.callEntry_gpr _ (by simp [linkRegs, h30, h16, h17]), u₀.gpr], u₀.vec, u₀.rd, u₀.wr, u₀.sp,
      by rw [State.callEntry_mem, u₀.mem, Mem.readW_writeW_self64], by
      rw [State.callEntry_mem, u₀.mem]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)⟩
  refine WP.seq (WP.mono (CallLink.WP.callLeaf pro_leaf (pro_ok two hp E)) fun s₁ ⟨h₁, _⟩ => ?_)
  refine WP.seq (WP.mono (loop_ok two hp sha3 apple h₁) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (CallLink.WP.callLeaf (finish_leaf hn) (finish_ok two hp hn32 hn8 (h₂.same (.call s₂)))) fun s₃ ⟨h₃, _⟩ => ?_)
  refine wp_ldr (a := W σ + BitVec.ofNat 64 oRet) ⟨by decide, by decide⟩ (by rw [h₃.x9]) (by rw [h₃.rd, h₃.wr]; exact rw_work hp rfl (by decide))
    fun t u => wp_nil ⟨⟨fun r hr => ?_, u.sp.trans h₃.sp, fun r hr => by rw [u.vec]; exact h₃.vk r hr⟩, by rw [u.mem]; exact h₃.out,
      by rw [u.mem]; exact h₃.frame⟩
  by_cases e : r = .x30
  · subst e; rw [u.gpr, h₃.ra]
  · rw [u.other _ e, h₃.gpr r hr e]

end VG.Proof.SlhDsa.AArch64.Thash4
