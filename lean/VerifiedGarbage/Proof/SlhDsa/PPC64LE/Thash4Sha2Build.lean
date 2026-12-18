module

-- separate module: the pieces of the code, as AArch64's (`Proof/SlhDsa/AArch64/Thash4Sha2Build.lean`), apart from their composition (`Thash4Sha2Correct`)

public import VerifiedGarbage.Proof.SlhDsa.Thash4Sha2Spec
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4Sha2
public import VerifiedGarbage.Proof.X25519.PPC64LE.Instr
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Blocks
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE: SHA2's `thash4`, the pieces of the code

As AArch64's (`Proof/SlhDsa/AArch64/Thash4Sha2Build.lean`): the
instructions `Thash4Sha2.thash4` uses that `Proof/X25519/PPC64LE/Instr.lean`
and `Proof/SlhDsa/PPC64LE/Blocks.lean` do not step, what holds from the
prologue to the epilogue (`Base`), and the straight-line pieces and loops of
the code: the prologue (`pro_ok`), which saves the return address and the
registers and copies the caller's hash value after the key's block (the
table at `work + oTab`) to `work[MID]`; the
padding of the blocks (`padding_ok`); a lane's hash value and blocks
(`midCopy_ok`, `adrsC_ok`, `msgCopy_ok`), after which the blocks hold the
bytes of `tail X` (`tb X`, `Proof/SlhDsa/Thash4Sha2Spec.lean`); and its
output (`out_ok`). The bytes the code has stored so far at `B` are those of
a function `f` (`Cont`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Thash4Sha2

open VG VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.X25519.PPC64LE (Upd Mupd WP.cons wp_add wp_li wp_lis wp_ori wp_addi wp_subi wp_lsl wp_lsr wp_lw
  wp_sw wp_lbz wp_stb eval_nonzero ofNat_ne_zero)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_ld wp_std wp_stwbrx wp_stdbrx)
open VG.Proof.SlhDsa.PPC64LE (sha2Fam Thash4Pre thash4Changes msg outAt workLen workUsed t4Stack key)
open VG.Proof.Sha256 (md)

/-! ## Bytes in memory -/

/-- The `k` bytes at `B` are `f`'s. -/
def Cont (m : Mem) (B : Addr) (f : Nat → Byte) (k : Nat) : Prop :=
  ∀ j < k, m (B + BitVec.ofNat 64 j) = f j

theorem cont_zero (m : Mem) (B : Addr) (f : Nat → Byte) : Cont m B f 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem add_ofNat (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A store of `w` bytes at offset `o`, of which those before `k` are `f`'s,
after `f`'s first `o` bytes. -/
theorem cont_write {m : Mem} {B : Addr} {f : Nat → Byte} {o k w : Nat} {v : BitVec (8 * w)}
    (hc : Cont m B f o) (hok : o ≤ k) (hk : k ≤ o + w) (hfit : o + w < 2 ^ 64)
    (hv : ∀ i < w, o + i < k → v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.write (B + BitVec.ofNat 64 o) w v) B f k := by
  intro j hj
  simp only [Mem.write]
  rw [Offset.sub_toNat' B (d := o) (e := j) (by omega) (by omega)]
  by_cases h : o ≤ j
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    have := hv (j - o) (by omega) (by omega)
    rwa [show o + (j - o) = j by omega] at this
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    exact hc j (by omega)

theorem cont_writeW64 {m : Mem} {B : Addr} {f : Nat → Byte} {o k : Nat} {v : BitVec 64}
    (hc : Cont m B f o) (hok : o ≤ k) (hk : k ≤ o + 8) (hfit : o + 8 < 2 ^ 64)
    (hv : ∀ i < 8, o + i < k → v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f k :=
  cont_write (w := 8) (v := v.setWidth (8 * (64 / 8))) hc hok hk hfit fun i hi hik => by
    rw [← hv i hi hik]; rfl

theorem cont_writeW32 {m : Mem} {B : Addr} {f : Nat → Byte} {o k : Nat} {v : BitVec 32}
    (hc : Cont m B f o) (hok : o ≤ k) (hk : k ≤ o + 4) (hfit : o + 4 < 2 ^ 64)
    (hv : ∀ i < 4, o + i < k → v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f k :=
  cont_write (w := 4) (v := v.setWidth (8 * (32 / 8))) hc hok hk hfit fun i hi hik => by
    rw [← hv i hi hik]; rfl

theorem cont_writeW8 {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {v : BitVec 8}
    (hc : Cont m B f o) (hfit : o + 1 < 2 ^ 64) (hv : v = f o) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f (o + 1) :=
  cont_write (w := 1) (v := v.setWidth (8 * (8 / 8))) hc (by omega) (by omega) hfit fun i hi _ => by
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; rw [← hv]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj]

/-- Byte `i` of a doubleword or a word read. -/
theorem byte_readW64 (m : Mem) (a : Addr) {i : Nat} (hi : i < 8) :
    (m.readW a 64).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 8) hi]
  simp only [Mem.readW]
  rfl

theorem byte_readW32 (m : Mem) (a : Addr) {i : Nat} (hi : i < 4) :
    (m.readW a 32).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) :=
  (Mem.readW_byte m a hi).symm

theorem setWidth32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- An offset of `p` outside a region at another offset. -/
theorem not_contains_off (p : Addr) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a < 2 ^ 64) (hq : q < 2 ^ 64)
    (hn : a + n ≤ 2 ^ 64) : ¬ (⟨p + BitVec.ofNat 64 a, n⟩ : Region).Contains (p + BitVec.ofNat 64 q) 1 := by
  simp only [Region.Contains]; rw [Offset.sub_toNat' p ha hq]; split <;> omega

theorem sub_ofNat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; rw [show a = (a - b) + b by omega, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `mflr d`. -/
theorem wp_mflr {d : Reg} (k : ∀ s', Upd s s' d s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.mflr d :: is)) s Q :=
  WP.cons exec_mflr (k _ (Upd.write _ _ _))

/-- `mr d, n`. -/
theorem wp_mov' {d n : Reg} (hn : n ≠ .r0) (k : ∀ s', Upd s s' d (s.gpr n) → WP isa (.block is) s' Q) :
    WP isa (.block (mov d n :: is)) s Q :=
  wp_addi hn (by decide) fun s' u => k s' (by simpa using u)

end

/-! ## The entry state -/

section
variable (σ : State)

abbrev W : Addr := σ.gpr .r7
abbrev str : Nat := (σ.gpr .r4).toNat
abbrev len : Nat := (σ.gpr .r5).toNat
abbrev laneP (k : Nat) : Addr := σ.gpr .r3 + BitVec.ofNat 64 (k * str σ)
abbrev lanesR : Region := ⟨σ.gpr .r3, 4 * str σ⟩
abbrev nb : Nat := nbOf (len σ)

end

variable {σ : State}

/-- The sizes. -/
structure Dims (σ : State) : Prop where
  len_lo : 56 ≤ len σ
  len_hi : len σ ≤ 608
  len8 : len σ % 8 = 0
  len_str : len σ ≤ str σ
  str_lo : 64 ≤ str σ
  lanes_fit : (σ.gpr .r3).toNat + 4 * str σ ≤ 2 ^ 64
  work_fit : (W σ).toNat + workLen ≤ 2 ^ 64
  nb_lo : 1 ≤ nb σ
  nb_hi : nb σ ≤ 10
  nb_len : len σ ≤ 64 * nb σ + 17
  nb_len' : 64 * nb σ ≤ len σ + 46

theorem dims (hp : Thash4Pre sha2Fam 16 σ) : Dims σ := by
  have h1 : 16 + 40 ≤ len σ := hp.len_ok.1
  have h2 : len σ ≤ 16 + 592 := hp.len_ok.2
  have h5 : 16 + 32 + 16 ≤ str σ := hp.out_fit
  have h8 : len σ % 8 = 0 := hp.len_mod
  refine ⟨by omega, by omega, h8, hp.len_le, by omega, hp.lanes_fit, hp.work_fit, ?_, ?_, ?_, ?_⟩ <;>
    simp only [nb, nbOf] <;> omega

theorem wr_work (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions s.wr (W σ + BitVec.ofNat 64 d) k :=
  ⟨⟨W σ, workLen⟩, by rw [hw, hp.wr]; simp, Offset.contains_base _ h (by simp [workLen] at h ⊢; omega)⟩

theorem rw_work (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions (s.rd ++ s.wr) (W σ + BitVec.ofNat 64 d) k :=
  let ⟨r, hr, hc⟩ := wr_work hp hw h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem kstr_le {k : Nat} (hk : k < 4) : k * str σ + str σ ≤ 4 * str σ := by
  have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ 4 by omega)
  rw [Nat.succ_mul] at this; exact this

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = σ.gpr .r3 + BitVec.ofNat 64 (k * str σ + d) :=
  add_ofNat _ _ _

theorem wr_lane (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < 4)
    (hd : d + w ≤ str σ) (hw0 : 0 < w) : InRegions s.wr (laneP σ k + BitVec.ofNat 64 d) w := by
  have := (dims hp).lanes_fit
  refine ⟨lanesR σ, by rw [hw, hp.wr]; simp, ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega) (by omega)

theorem rd_lane (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < 4)
    (hd : d + w ≤ str σ) (hw0 : 0 < w) : InRegions (s.rd ++ s.wr) (laneP σ k + BitVec.ofNat 64 d) w :=
  let ⟨r, hr, hc⟩ := wr_lane hp hw hk hd hw0; ⟨r, List.mem_append_right _ hr, hc⟩

/-- Byte `j` of message `k`. -/
theorem msg_getD (k : Nat) {j : Nat} (hj : j < len σ) :
    (msg σ k).getD j 0 = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  simp [msg, Spec.Sha3.bytesAt, hj]

theorem length_msg (k : Nat) : (msg σ k).length = len σ := by simp [msg, Spec.Sha3.bytesAt]

theorem outAt_eq (hp : Thash4Pre sha2Fam 16 σ) (k : Nat) : outAt σ k = laneP σ k + BitVec.ofNat 64 48 := by
  simp only [outAt, hp.out_eq, laneP, str]
  rw [add_ofNat, add_ofNat, Nat.add_comm]

theorem laneP_succ (k : Nat) : laneP σ (k + 1) = laneP σ k + σ.gpr .r4 := by
  simp only [laneP, str]
  rw [Nat.succ_mul, ← add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The invariant -/

/-- The callee-saved registers the code does not use. -/
def others : List Reg := [.r2, .r14, .r15, .r16, .r17, .r18, .r19, .r25, .r26, .r27, .r28, .r29, .r30, .r31]

/-- What `work[SAVE]` holds: the registers the code saves, then the return address. -/
def sv (σ : State) (i : Nat) : BitVec 64 := if i < 5 then σ.gpr (saved.getD i .r24) else σ.lr

/-- What holds from the prologue to the epilogue: the regions and the stack
pointer, `work`, `stride`, `len` and `nb` in `r24` and `r21`–`r23`, the
callee-saved registers the code does not use, the saved registers and
return address in `work[SAVE]`, and the memory changed only where the
contract lets it. -/
structure Base (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  r24 : s.gpr .r24 = W σ
  r21 : s.gpr .r21 = σ.gpr .r4
  r22 : s.gpr .r22 = σ.gpr .r5
  r23 : s.gpr .r23 = BitVec.ofNat 64 (nb σ)
  others : ∀ r ∈ others, s.gpr r = σ.gpr r
  saved : ∀ i < 6, s.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = sv σ i
  frame : Frame (thash4Changes 16 σ) σ.mem s.mem

/-! ## Hash values in memory -/

/-- Byte `j` of the hash value `h` in memory: its words little-endian. -/
def hvB (h : Spec.Sha256.HashValue) (j : Nat) : Byte := (h.toList.getD (j / 4) 0).extractLsb' (8 * (j % 4)) 8

theorem stateAt_of_cont {m : Mem} {p : Addr} {h : Spec.Sha256.HashValue} (hc : Cont m p (hvB h) 32) :
    Spec.Sha256.stateAt m p = h := by
  apply Vector.ext
  intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW, Nat.reduceDiv]
  refine (Mem.read_eq_of_bytes (v := h[j].setWidth (8 * 4)) fun i hi => ?_).trans (BitVec.setWidth_eq _)
  rw [add_ofNat, hc _ (by omega), hvB, show (4 * j + i) / 4 = j by omega, show (4 * j + i) % 4 = i by omega]
  simp [List.getD_eq_getElem?_getD, hj]

theorem cont_of_stateAt {m : Mem} {p : Addr} {h : Spec.Sha256.HashValue} (hs : Spec.Sha256.stateAt m p = h) :
    Cont m p (hvB h) 32 := fun j hj => by
  have e := congrArg (fun v : Spec.Sha256.HashValue => (v.toList.getD (j / 4) 0).extractLsb' (8 * (j % 4)) 8) hs
  simp only [Spec.Sha256.stateAt] at e
  rw [hvB, ← e, Vector.toList_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [show j / 4 < 8 by omega, Option.getD_some, ↓reduceDIte]
  rw [← Mem.readW_byte m _ (by omega), add_ofNat, show 4 * (j / 4) + j % 4 = j by omega]

/-- What `lis` and `ori` build of SHA-256's initial hash value, a word at a time. -/
def h0w (k : Nat) : BitVec 64 :=
  ((Spec.Sha256.H0[k]!.extractLsb' 16 16 ++ (0 : BitVec 16)).signExtend 64) |||
    (Spec.Sha256.H0[k]!.extractLsb' 0 16).setWidth 64

/-- SHA-256's initial hash value as the code stores it, a word at a time. -/
theorem h0w_byte : ∀ k < 8, ∀ b < 4, ((h0w k).setWidth 32).extractLsb' (8 * b) 8 = hvB Spec.Sha256.H0 (4 * k + b) := by
  decide

/-! ## The prologue -/

/-- A byte of a lane, through a frame of `work`'s first `928` bytes. -/
theorem lane_work (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} (hf : Frame [⟨W σ, 928⟩] σ.mem m) {k j : Nat}
    (hk : k < 4) (hj : j < str σ) : m (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk
  refine hf _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  have hin : (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  exact hp.lanes_work _ hin (Region.sub_prefix (by simp only [workLen]; omega) _ hc)

/-- A doubleword of a lane, through a frame of `work`'s first `928` bytes. -/
theorem laneW_work (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} (hf : Frame [⟨W σ, 928⟩] σ.mem m) {k d : Nat}
    (hk : k < 4) (hd : d + 8 ≤ str σ) :
    m.readW (laneP σ k + BitVec.ofNat 64 d) 64 = σ.mem.readW (laneP σ k + BitVec.ofNat 64 d) 64 :=
  Mem.readW_congr fun i hi => by
    have := lane_work hp hf hk (j := d + i) (by omega)
    rwa [← add_ofNat] at this

theorem frame_work_store (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} (hf : Frame [⟨W σ, 928⟩] σ.mem m) {d w : Nat}
    (hd : d + w / 8 ≤ 928) (v : BitVec w) : Frame [⟨W σ, 928⟩] σ.mem (m.writeW (W σ + BitVec.ofNat 64 d) v) :=
  hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hd (by have := (dims hp).work_fit; simp only [workLen] at this; omega))

/-- The registers' saves, after the return address's. -/
theorem save_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (h7 : s.gpr .r7 = W σ) (hw : s.wr = σ.wr) : ∀ i ≤ 5,
    WP isa (.block ((List.range i).map fun i => .store .d (saved.getD i .r24) .r7 (oSave + 8 * i))) s
      (fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
        (∀ i' < i, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i')) 64 = s.gpr (saved.getD i' .r24)) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oSave, 40⟩] s.mem t.mem) := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, r, w, sp, b, f⟩ => ?_)
    refine wp_std (a := W σ + BitVec.ofNat 64 (oSave + 8 * i)) (by decide) ⟨by omega, by omega⟩ (by rw [g, h7])
      (by rw [w, hw]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨by rw [u₁.gpr, g], by rw [u₁.rd, r], by rw [u₁.wr, w], by rw [u₁.sp, sp], fun i' hi' => ?_, ?_⟩
    · rw [u₁.mem, g]
      by_cases c : i' < i
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), b i' c]
      · obtain rfl : i' = i := by omega
        rw [Mem.readW_writeW_self64]
    · rw [u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _
        (Offset.contains (W σ) (e := oSave) (d := oSave + 8 * i) (n := 64 / 8) (k := 40) (by omega) (by omega) (by omega))

/-- What the prologue's parts keep: the regions, the stack pointer, and
memory changes only in `work`'s first `928` bytes. -/
structure PKeep (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  frame : Frame [⟨W σ, 928⟩] σ.mem s.mem

theorem PKeep.upd {s s' : State} {d : Reg} {v : BitVec 64} (h : PKeep σ s) (u : Upd s s' d v) : PKeep σ s' :=
  ⟨by rw [u.rd, h.rd], by rw [u.wr, h.wr], by rw [u.sp, h.sp], by rw [u.mem]; exact h.frame⟩

theorem PKeep.store (hp : Thash4Pre sha2Fam 16 σ) {s s' : State} (h : PKeep σ s) {d w : Nat} {v : BitVec w}
    (hd : d + w / 8 ≤ 928) (u : Mupd s s' (s.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : PKeep σ s' :=
  ⟨by rw [u.rd, h.rd], by rw [u.wr, h.wr], by rw [u.sp, h.sp], by rw [u.mem]; exact frame_work_store hp h.frame hd _⟩

variable (σ) in
/-- The hash value after the key's block. -/
abbrev midHV : Spec.Sha256.HashValue :=
  md.compressList Spec.Sha256.H0 (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)) 1

variable (σ) in
/-- The caller's table: the hash value at `work + oTab`, the one after the
key's block when the table holds. -/
abbrev tabHV : Spec.Sha256.HashValue := md.stateAt σ.mem (W σ + BitVec.ofNat 64 oTab)

theorem tab_cont : Cont σ.mem (W σ + BitVec.ofNat 64 oTab) (hvB (tabHV σ)) 32 :=
  cont_of_stateAt rfl

/-- The table's doublewords to `work[MID]`. -/
theorem tabCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hk : PKeep σ s) (h24 : s.gpr .r24 = W σ) : ∀ i ≤ 4,
    WP isa (.block ((List.range i).flatMap fun i =>
        ([.load .d .r9 .r24 (oTab + 8 * i), .store .d .r9 .r24 (oMid + 8 * i)] : List Instr))) s
      (fun t => (∀ r, r ≠ .r9 → t.gpr r = s.gpr r) ∧ PKeep σ t ∧
        Cont t.mem (W σ + BitVec.ofNat 64 oMid) (hvB (tabHV σ)) (8 * i) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oMid, 32⟩] s.mem t.mem) := by
  have hW := (dims hp).work_fit
  have hT := hp.tab_fit
  have o : oMid = 736 := rfl
  have oT : oTab = 3152 := rfl
  have tO : VG.Proof.SlhDsa.PPC64LE.tabOff = 3152 := rfl
  have tL : VG.Proof.SlhDsa.PPC64LE.tabLen = 32 := rfl
  have tc := tab_cont (σ := σ)
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, hk, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, k, c, f⟩ => ?_)
    have hin : InRegions (t.rd ++ t.wr) (W σ + BitVec.ofNat 64 (oTab + 8 * i)) 8 := by
      refine ⟨VG.Proof.SlhDsa.PPC64LE.tabR (W σ), List.mem_append_left _ (by rw [k.rd, hp.rd]; simp [sha2Fam]), ?_⟩
      exact Offset.contains (W σ) (e := oTab) (d := oTab + 8 * i) (n := 8) (k := 32) (by omega) (by omega) (by omega)
    refine wp_ld (a := W σ + BitVec.ofNat 64 (oTab + 8 * i)) (by decide) ⟨by omega, by omega⟩
      (by rw [g _ (by decide), h24]) hin fun t₁ u₁ => ?_
    refine wp_std (a := W σ + BitVec.ofNat 64 oMid + BitVec.ofNat 64 (8 * i)) (by decide) ⟨by omega, by omega⟩
      (by rw [u₁.other _ (by decide), g _ (by decide), h24, add_ofNat])
      (by rw [u₁.wr, k.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₂ u₂ => WP.block_nil ?_
    refine ⟨fun r hr => by rw [u₂.gpr, u₁.other r hr, g r hr],
      (k.upd u₁).store hp (d := oMid + 8 * i) (w := 64) (by omega) (by rw [← add_ofNat]; exact u₂), ?_, ?_⟩
    · rw [u₂.mem, u₁.mem, show 8 * (i + 1) = 8 * i + 8 by omega]
      refine cont_writeW64 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [u₁.gpr, byte_readW64 _ _ hj, add_ofNat, ← tc (8 * i + j) (by omega), add_ofNat,
        show oTab + 8 * i + j = oTab + (8 * i + j) by omega]
      refine k.frame _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr; subst hr
      exact not_contains_off (W σ) (a := 0) (n := 928) (q := oTab + (8 * i + j)) (by omega) (by omega) (by omega)
        (by omega) (by simpa using hc)
    · rw [u₂.mem, u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (W σ) (e := oMid) (d := oMid + 8 * i) (n := 64 / 8) (k := 32) (by omega) (by omega) (by omega))

/-- What the prologue leaves: `Base`, lane 0's address in `r20`, the hash
value after the key's block at `work[MID]`, and memory changed only in
`work`'s first `928` bytes. -/
structure ProPost (σ : State) (t : State) : Prop where
  base : Base σ t
  r20 : t.gpr .r20 = laneP σ 0
  mid : Cont t.mem (W σ + BitVec.ofNat 64 oMid) (hvB (tabHV σ)) 32
  frame : Frame [⟨W σ, 928⟩] σ.mem t.mem

theorem frame_changes {m₀ m : Mem} (hf : Frame [⟨W σ, 928⟩] m₀ m) :
    Frame (thash4Changes 16 σ) m₀ m :=
  hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨σ.gpr .r7, workUsed⟩, by simp [thash4Changes], Region.sub_prefix (by decide)⟩

theorem save_eq : save ++ args ++ tabCopy = .mflr .r0 :: .store .d .r0 .r7 (oSave + 40) ::
    ((List.range 5).map (fun i => .store .d (saved.getD i .r24) .r7 (oSave + 8 * i)) ++ (args ++ tabCopy)) := by
  simp only [save, List.cons_append, List.nil_append, List.append_assoc]

theorem pro_ok (hp : Thash4Pre sha2Fam 16 σ) : WP isa (.block (save ++ args ++ tabCopy)) σ (ProPost σ) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hl := hd.len_hi
  have hs := hd.str_lo
  have o₀ : oSave = 880 := rfl
  rw [save_eq]
  refine wp_mflr fun t₀ u₀ => ?_
  refine wp_std (a := W σ + BitVec.ofNat 64 (oSave + 40)) (by decide) ⟨by decide, by decide⟩
    (by rw [u₀.other _ (by decide)]) (by rw [u₀.wr]; exact wr_work hp rfl (by simp only [workLen]; omega))
    fun t₀' u₀' => ?_
  have g₀ : ∀ r, r ≠ .r0 → t₀'.gpr r = σ.gpr r := fun r h => by rw [u₀'.gpr, u₀.other r h]
  refine WP.block_append (WP.mono (save_ok hp (s := t₀') (by rw [g₀ _ (by decide)]) (by rw [u₀'.wr, u₀.wr]) 5
    (Nat.le_refl _)) fun t ⟨g, r, w, sp, b, f⟩ => ?_)
  have r' : t.rd = σ.rd := by rw [r, u₀'.rd, u₀.rd]
  have w' : t.wr = σ.wr := by rw [w, u₀'.wr, u₀.wr]
  have sp' : t.sp = σ.sp := by rw [sp, u₀'.sp, u₀.sp]
  have f' : Frame [⟨W σ, 928⟩] σ.mem t.mem := by
    refine Frame.trans (m₂ := t₀'.mem) ?_ (f.sub fun r hr => ⟨⟨W σ, 928⟩, List.mem_singleton_self _, ?_⟩)
    · rw [u₀'.mem, u₀.mem]; exact frame_work_store hp (Frame.refl _ _) (by omega) _
    · simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by omega)
  have bsv : ∀ i < 6, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = sv σ i := by
    intro i hi
    by_cases c : i < 5
    · rw [b i c, g₀ _ (by revert i; decide), sv, ite_eq_left c]
    · obtain rfl : i = 5 := by omega
      have e : t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * 5)) 64 =
          t₀'.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * 5)) 64 :=
        Mem.readW_congr fun j hj => f _ fun r hr hc => by
          simp only [List.mem_singleton] at hr; subst hr
          rw [add_ofNat] at hc
          exact not_contains_off (W σ) (a := oSave) (n := 40) (q := oSave + 8 * 5 + j) (by omega) (by omega)
            (by omega) (by omega) hc
      rw [sv, ite_eq_right (by decide), e, u₀'.mem, Mem.readW_writeW_self64, u₀.gpr]
  simp only [args, List.cons_append, List.nil_append]
  refine wp_mov' (by decide) fun t₁ u₁ => wp_mov' (by decide) fun t₂ u₂ => wp_mov' (by decide) fun t₃ u₃ =>
    wp_mov' (by decide) fun t₄ u₄ => wp_addi (by decide) (by decide) fun t₅ u₅ => wp_lsr (by decide) fun t₆ u₆ => ?_
  have k₆ : PKeep σ t₆ := ⟨by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r'],
    by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w'],
    by rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, sp'],
    by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact f'⟩
  have hm₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have gt : ∀ r', r' ≠ .r0 → t.gpr r' = σ.gpr r' := fun r' h => by rw [g, g₀ r' h]
  have g₆ : ∀ r', r' ≠ .r0 → r' ≠ .r24 → r' ≠ .r20 → r' ≠ .r21 → r' ≠ .r22 → r' ≠ .r23 → t₆.gpr r' = σ.gpr r' :=
    fun r' h0 a b c d e => by
      rw [u₆.other _ e, u₅.other _ e, u₄.other _ d, u₃.other _ c, u₂.other _ b, u₁.other _ a, gt _ h0]
  have x24 : t₆.gpr .r24 = W σ := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, gt _ (by decide)]
  have x20 : t₆.gpr .r20 = laneP σ 0 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.other _ (by decide), gt _ (by decide)]
    simp [laneP]
  have x21 : t₆.gpr .r21 = σ.gpr .r4 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), gt _ (by decide)]
  have x22 : t₆.gpr .r22 = σ.gpr .r5 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), gt _ (by decide)]
  have x23 : t₆.gpr .r23 = BitVec.ofNat 64 (nb σ) := by
    rw [u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), gt _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [nb, nbOf, len] at hl ⊢; omega
  refine WP.mono (tabCopy_ok hp k₆ x24 4 (Nat.le_refl _)) fun t₇ ⟨g₇, k₇, c₇, f₇⟩ => ?_
  have o₂ : oMid = 736 := rfl
  have hsv : ∀ i < 6, t₇.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = sv σ i := by
    intro i hi
    rw [← bsv i hi, ← hm₆]
    refine Mem.readW_congr fun j hj => f₇ _ fun r hr hc => ?_
    simp only [List.mem_singleton] at hr; subst hr
    rw [add_ofNat] at hc
    exact not_contains_off (W σ) (a := oMid) (n := 32) (q := oSave + 8 * i + j) (by omega) (by omega) (by omega)
      (by omega) hc
  refine ⟨⟨k₇.rd, k₇.wr, k₇.sp, by rw [g₇ _ (by decide), x24], by rw [g₇ _ (by decide), x21],
    by rw [g₇ _ (by decide), x22], by rw [g₇ _ (by decide), x23], fun r' hr' => ?_,
    hsv, frame_changes k₇.frame⟩, by rw [g₇ _ (by decide), x20], c₇, k₇.frame⟩
  rw [g₇ _ (by revert r'; decide), g₆ _ (by revert r'; decide) (by revert r'; decide) (by revert r'; decide)
    (by revert r'; decide) (by revert r'; decide) (by revert r'; decide)]

/-! ## `Base` through instructions -/

/-- The registers `Base` names. -/
def baseRegs : List Reg := [.r24, .r21, .r22, .r23] ++ others

theorem Base.upd {s s' : State} (hb : Base σ s) {d : Reg} {v : BitVec 64} (u : Upd s s' d v) (hd : d ∉ baseRegs) :
    Base σ s' := by
  have g : ∀ r ∈ baseRegs, s'.gpr r = s.gpr r := fun r hr => u.other r fun h => hd (h ▸ hr)
  exact ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [g _ (by decide), hb.r24],
    by rw [g _ (by decide), hb.r21], by rw [g _ (by decide), hb.r22], by rw [g _ (by decide), hb.r23],
    fun r hr => by rw [g r (by revert r; decide), hb.others r hr],
    by rw [u.mem]; exact hb.saved, by rw [u.mem]; exact hb.frame⟩

/-- A store to `work` before the saved registers. -/
theorem Base.store (hp : Thash4Pre sha2Fam 16 σ) {s s' : State} (hb : Base σ s) {d w : Nat} {v : BitVec w}
    (hd : d + w / 8 ≤ 880) (u : Mupd s s' (s.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : Base σ s' := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  refine ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [u.gpr, hb.r24],
    by rw [u.gpr, hb.r21], by rw [u.gpr, hb.r22], by rw [u.gpr, hb.r23], fun r hr => by rw [u.gpr, hb.others r hr],
    fun i hi => ?_, ?_⟩
  · rw [u.mem, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), hb.saved i hi]
  · rw [u.mem]
    exact hb.frame.writeW (r := ⟨σ.gpr .r7, workUsed⟩) (List.mem_append_right _ (List.mem_cons_self ..)) _
      (Offset.contains_base _ (by simp only [workUsed]; omega) (by omega))

/-! ## Loops on a counter in `r10` -/

theorem count_loop {body : Prog isa} {N : Nat} (hN : 1 ≤ N) (hN64 : N < 2 ^ 64) {P : Nat → State → Prop}
    (hstep : ∀ i < N, ∀ t, P i t → t.gpr .r10 = BitVec.ofNat 64 (N - i) →
      WP isa body t (fun t' => P (i + 1) t' ∧ t'.gpr .r10 = BitVec.ofNat 64 (N - (i + 1))))
    {s : State} (h0 : P 0 s) (hx : s.gpr .r10 = BitVec.ofNat 64 N) : WP isa (.loop body (.nonzero .d .r10)) s (P N) := by
  refine WP.loop (M := isa) (Q := P N)
    (fun (m : Nat) (t : State) => ∃ i, m = N - i ∧ i < N ∧ P i t ∧ t.gpr .r10 = BitVec.ofNat 64 (N - i)) ?_ N s
    ⟨0, rfl, hN, h0, by rw [hx, Nat.sub_zero]⟩
  rintro m t ⟨i, rfl, hi, hP, hx'⟩
  refine WP.mono (hstep i hi t hP hx') fun t' ⟨h1, h2⟩ => ?_
  have ev : isa.eval (.nonzero .d .r10) t' = some (decide (i + 1 ≠ N)) := by
    rw [eval_nonzero, h2, ofNat_ne_zero (by omega)]
    congr 1; simp only [decide_eq_decide]; omega
  by_cases e : i + 1 = N
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], _, by omega, i + 1, rfl, by omega, h1, h2⟩

/-! ## The padding -/

/-- Byte `i` of a byte-reversed doubleword. -/
theorem rev64_byte (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (rev64 x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (7 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, rev64, BitVec.getLsbD_append]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +arith [hj] <;> (try intro h) <;>
    (try exact absurd h (by omega))

theorem ofNat_shl (a n : Nat) (h : a * 2 ^ n < 2 ^ 64) : BitVec.ofNat 64 a <<< n = BitVec.ofNat 64 (a * 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have : a ≤ a * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt h]

theorem add_sub_ofNat (p : Addr) {a b : Nat} (h : b ≤ a) :
    p + BitVec.ofNat 64 a - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  rw [← sub_ofNat h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- A byte through a write of `n` bytes at an offset. -/
theorem write_off (m : Mem) (p : Addr) {o n j : Nat} (v : BitVec (8 * n)) (ho : o + n ≤ 2 ^ 64) (hj : j < 2 ^ 64) :
    m.write (p + BitVec.ofNat 64 o) n v (p + BitVec.ofNat 64 j) =
      if o ≤ j ∧ j < o + n then v.extractLsb' (8 * (j - o)) 8 else m (p + BitVec.ofNat 64 j) := by
  by_cases hn : n = 0
  · subst hn; simp only [Mem.write]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Mem.write]
  rw [Offset.sub_toNat' p (by omega) hj]
  by_cases h : o ≤ j
  · rw [ite_eq_left h]
    by_cases h' : j < o + n
    · rw [ite_eq_left (by omega), ite_eq_left ⟨h, h'⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]

variable (σ) in
/-- The padding's bytes, from `len − 26` to the end of the blocks: `0x80`,
zeros, and the bit length `8·(len + 38)` big-endian. -/
def padB (j : Nat) : Byte :=
  if j = len σ - 26 then 0x80
  else if j < 64 * nb σ - 8 then 0
  else (BitVec.ofNat 64 (8 * (len σ + 38))).extractLsb' (8 * (64 * nb σ - 1 - j)) 8

/-- The blocks' padding is in place. -/
def PadOk (σ : State) (m : Mem) : Prop :=
  ∀ j, len σ - 26 ≤ j → j < 64 * nb σ → m (W σ + BitVec.ofNat 64 (oBuf + j)) = padB σ j

/-- The bytes of `tail X` from `len − 26` on are the padding's. -/
theorem tb_padB {X : List Byte} (hX : X.length = len σ) (h48 : 48 ≤ len σ) {j : Nat} (h : len σ - 26 ≤ j) :
    tb X j = padB σ j := by
  simp only [tb, padB, hX, nb]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem padding_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) :
    WP isa padding s (fun t => Base σ t ∧ t.gpr .r20 = s.gpr .r20 ∧ PadOk σ t.mem ∧
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hn := hd.nb_hi
  have hn1 := hd.nb_lo
  have hl := hd.len_hi
  have hl' := hd.len_lo
  have hnl := hd.nb_len
  have o : oBuf = 0 := rfl
  unfold padding
  have hA : WP isa (.block [.li .r9 0, .addi .r12 .r24 oBuf, .lsl .r10 .r23 3]) s
      (fun t₃ => Base σ t₃ ∧ t₃.gpr .r20 = s.gpr .r20 ∧ t₃.gpr .r9 = 0 ∧ t₃.gpr .r12 = W σ ∧
        t₃.gpr .r10 = BitVec.ofNat 64 (8 * nb σ) ∧ t₃.mem = s.mem) :=
    wp_li (by decide) fun t₁ u₁ => wp_addi (by decide) (by decide) fun t₂ u₂ => wp_lsl (by decide) fun t₃ u₃ => WP.block_nil (by
      refine ⟨((hb.upd u₁ (by decide)).upd u₂ (by decide)).upd u₃ (by decide),
        by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)],
        by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl, ?_, ?_, by rw [u₃.mem, u₂.mem, u₁.mem]⟩
      · rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.r24, o]; simp
      · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hb.r23, ofNat_shl _ _ (by omega)]
        congr 1; omega)
  refine WP.seq (WP.mono hA fun t₃ ⟨b₃, x20₃, x9₃, x12₃, x10₃, m₃⟩ => ?_)
  refine WP.seq (WP.mono (count_loop (N := 8 * nb σ) (by omega) (by omega)
    (P := fun i t => Base σ t ∧ t.gpr .r20 = s.gpr .r20 ∧ t.gpr .r9 = 0 ∧ t.gpr .r12 = W σ + BitVec.ofNat 64 (8 * i) ∧
      Cont t.mem (W σ) (fun _ => 0) (8 * i) ∧ Frame [⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) ?_
    ⟨b₃, x20₃, x9₃, by rw [x12₃]; simp, cont_zero _ _ _, by rw [m₃]; exact Frame.refl _ _⟩ x10₃)
    fun t₄ ⟨b₄, x20₄, _, _, c₄, f₄⟩ => ?_)
  · intro i hi t ⟨bt, x20t, x9t, x12t, ct, ft⟩ x10t
    refine wp_std (a := W σ + BitVec.ofNat 64 (8 * i)) (by decide) ⟨by decide, by decide⟩ (by rw [x12t]; simp)
      (by rw [bt.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₄ u₄ => ?_
    refine wp_addi (by decide) (by decide) fun t₅ u₅ => wp_subi (by decide) (by decide) fun t₆ u₆ => WP.block_nil ?_
    have b₄ := bt.store hp (w := 64) (d := 8 * i) (by omega) u₄
    refine ⟨⟨(b₄.upd u₅ (by decide)).upd u₆ (by decide), by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr,
      x20t], by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, x9t], ?_, ?_, ?_⟩, ?_⟩
    · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, x12t, add_ofNat]; congr 2
    · rw [u₆.mem, u₅.mem, u₄.mem, x9t, show 8 * (i + 1) = 8 * i + 8 by omega]
      have := cont_writeW64 (m := t.mem) (B := W σ) (f := fun _ => 0) (o := 8 * i) (k := 8 * i + 8) (v := 0) ct
        (by omega) (by omega) (by omega) fun _ _ _ => by simp
      simpa using this
    · rw [u₆.mem, u₅.mem, u₄.mem]
      exact ft.writeW (List.mem_singleton_self _) _
        (by rw [o]; simp only [BitVec.add_zero]; exact Offset.contains_base _ (by omega) (by omega))
    · rw [u₆.gpr, u₅.other _ (by decide), u₄.gpr, x10t, sub_ofNat (by omega)]
      congr 1
  · have hlen : len σ < 2 ^ 64 := (σ.gpr .r5).isLt
    have hx2 : σ.gpr .r5 = BitVec.ofNat 64 (len σ) := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine wp_add fun t₅ u₅ => wp_subi (by decide) (by decide) fun t₆ u₆ => wp_li (by decide) fun t₇ u₇ => ?_
    have x12₆ : t₆.gpr .r12 = W σ + BitVec.ofNat 64 (len σ - 26) := by
      rw [u₆.gpr, u₅.gpr, b₄.r24, b₄.r22, o, Nat.sub_zero, hx2]
      exact add_sub_ofNat _ (by omega)
    have b₇ := ((b₄.upd u₅ (by decide)).upd u₆ (by decide)).upd u₇ (by decide)
    refine wp_stb (a := W σ + BitVec.ofNat 64 (len σ - 26)) (by decide) (by decide)
      (by rw [u₇.other _ (by decide), x12₆]; simp)
      (by rw [b₇.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₈ u₈ => ?_
    have b₈ := b₇.store hp (w := 8) (d := len σ - 26) (by omega) u₈
    refine wp_lsl (by decide) fun t₉ u₉ => wp_add fun t₁₀ u₁₀ => wp_subi (by decide) (by decide) fun t₁₁ u₁₁ => ?_
    have x12₁₁ : t₁₁.gpr .r12 = W σ + BitVec.ofNat 64 (64 * nb σ - 8) := by
      rw [u₁₁.gpr, u₁₀.gpr, u₉.gpr, u₉.other _ (by decide), b₈.r24, b₈.r23, o, Nat.sub_zero,
        ofNat_shl _ _ (by omega), show nb σ * 2 ^ 6 = 64 * nb σ by omega]
      exact add_sub_ofNat _ (by omega)
    have b₁₁ := ((b₈.upd u₉ (by decide)).upd u₁₀ (by decide)).upd u₁₁ (by decide)
    refine wp_addi (by decide) (by decide) fun t₁₂ u₁₂ => wp_lsl (by decide) fun t₁₃ u₁₃ =>
      wp_li (by decide) fun t₁₄ u₁₄ => ?_
    have x9₁₃ : t₁₃.gpr .r9 = BitVec.ofNat 64 (8 * (len σ + 38)) := by
      rw [u₁₃.gpr, u₁₂.gpr, b₁₁.r22, hx2, ← BitVec.ofNat_add, ofNat_shl _ _ (by omega),
        show (len σ + 38) * 2 ^ 3 = 8 * (len σ + 38) by omega]
    have b₁₄ := ((b₁₁.upd u₁₂ (by decide)).upd u₁₃ (by decide)).upd u₁₄ (by decide)
    refine wp_stdbrx (ea := W σ + BitVec.ofNat 64 (64 * nb σ - 8)) (by decide)
      (by rw [u₁₄.gpr, u₁₄.other _ (by decide), u₁₃.other _ (by decide), u₁₂.other _ (by decide), x12₁₁]; simp)
      (by rw [b₁₄.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁₅ u₁₅ => WP.block_nil ?_
    have hm₁₄ : t₁₄.mem = t₈.mem := by rw [u₁₄.mem, u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
    have hm₇ : t₇.mem = t₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
    have x9₇ : t₇.gpr .r9 = 0x80 := by rw [u₇.gpr]; rfl
    have x9₁₄ : t₁₄.gpr .r9 = BitVec.ofNat 64 (8 * (len σ + 38)) := by rw [u₁₄.other _ (by decide), x9₁₃]
    refine ⟨b₁₄.store hp (w := 64) (d := 64 * nb σ - 8) (by omega) u₁₅, ?_, fun j h₁ h₂ => ?_, ?_⟩
    · rw [u₁₅.gpr, u₁₄.other _ (by decide), u₁₃.other _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide),
        u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide),
        u₅.other _ (by decide), x20₄]
    · rw [u₁₅.mem, hm₁₄, u₈.mem, hm₇, x9₁₄, x9₇, o, Nat.zero_add]
      simp only [Mem.writeW]
      rw [write_off _ _ _ (by omega) (by omega), write_off _ _ _ (by omega) (by omega)]
      simp only [padB]
      by_cases e₁ : j = len σ - 26
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left e₁, show j - (len σ - 26) = 0 by omega, Nat.mul_zero]; decide
      · rw [ite_eq_right e₁, ite_eq_right (by omega : ¬ (len σ - 26 ≤ j ∧ j < len σ - 26 + 8 / 8))]
        by_cases e₂ : j < 64 * nb σ - 8
        · rw [ite_eq_right (by omega), ite_eq_left e₂]
          exact c₄ j (by omega)
        · rw [ite_eq_left (by omega), ite_eq_right e₂]
          have := rev64_byte (BitVec.ofNat 64 (8 * (len σ + 38))) (i := j - (64 * nb σ - 8)) (by omega)
          rw [← show (64 * nb σ - 1 - j) = 7 - (j - (64 * nb σ - 8)) by omega] at this
          rw [← this]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [hb]
    · rw [u₁₅.mem, hm₁₄, u₈.mem, hm₇]
      refine (f₄.writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_
      · rw [o]; simp only [BitVec.add_zero]; exact Offset.contains_base _ (by omega) (by omega)
      · rw [o]; simp only [BitVec.add_zero]; exact Offset.contains_base _ (by omega) (by omega)

/-! ## A lane's hash value and blocks -/

/-- What a part of a lane keeps from `s` to `t`: `Base`, the lane's address,
and memory but the lane's hash value and blocks. -/
structure LKeep (σ : State) (s t : State) : Prop where
  base : Base σ t
  r20 : t.gpr .r20 = s.gpr .r20
  frame : Frame [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem

theorem LKeep.refl {s : State} (hb : Base σ s) : LKeep σ s s := ⟨hb, rfl, Frame.refl _ _⟩

theorem LKeep.upd {s t u : State} (h : LKeep σ s t) {d : Reg} {v : BitVec 64} (hu : Upd t u d v) (hd : d ∉ baseRegs)
    (h20 : d ≠ .r20) : LKeep σ s u :=
  ⟨h.base.upd hu hd, by rw [hu.other _ (Ne.symm h20), h.r20], by rw [hu.mem]; exact h.frame⟩

theorem LKeep.store (hp : Thash4Pre sha2Fam 16 σ) {s t u : State} (h : LKeep σ s t) {d w : Nat} {v : BitVec w}
    (hd : (oSt ≤ d ∧ d + w / 8 ≤ oSt + 32) ∨ (oBuf ≤ d ∧ d + w / 8 ≤ oBuf + 640))
    (hu : Mupd t u (t.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : LKeep σ s u := by
  have hW := (dims hp).work_fit
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  refine ⟨h.base.store hp (by omega) hu, by rw [hu.gpr, h.r20], ?_⟩
  rw [hu.mem]
  rcases hd with hd | hd
  · exact h.frame.writeW (List.mem_cons_self ..) _ (Offset.contains _ hd.1 (by omega) (by omega))
  · exact h.frame.writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (Offset.contains _ hd.1 (by omega) (by omega))

theorem LKeep.trans {s t u : State} (h₁ : LKeep σ s t) (h₂ : LKeep σ t u) : LKeep σ s u :=
  ⟨h₂.base, by rw [h₂.r20, h₁.r20], h₁.frame.trans h₂.frame⟩

/-- A byte of `work` outside the lane's hash value and blocks, through a part of a lane. -/
theorem LKeep.work (hp : Thash4Pre sha2Fam 16 σ) {s t : State} (h : LKeep σ s t) {q : Nat}
    (hq : (oSt + 32 ≤ q ∨ q < oSt) ∧ oBuf + 640 ≤ q) (hq' : q < workLen) :
    t.mem (W σ + BitVec.ofNat 64 q) = s.mem (W σ + BitVec.ofNat 64 q) := by
  have hW := (dims hp).work_fit
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  refine h.frame _ fun r hr hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [workLen] at hq'
  rcases hr with rfl | rfl
  · exact not_contains_off (W σ) (a := oSt) (n := 32) (q := q) (by omega) (by omega) (by omega) (by omega) hc
  · exact not_contains_off (W σ) (a := oBuf) (n := 640) (q := q) (by omega) (by omega) (by omega) (by omega) hc

/-- A byte of a lane through a part of a lane. -/
theorem LKeep.lane (hp : Thash4Pre sha2Fam 16 σ) {s t : State} (h : LKeep σ s t) {k j : Nat} (hk4 : k < 4)
    (hj : j < str σ) : t.mem (laneP σ k + BitVec.ofNat 64 j) = s.mem (laneP σ k + BitVec.ofNat 64 j) := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hW := hd.work_fit
  have h2 := kstr_le (σ := σ) hk4
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  refine h.frame _ fun r hr hc => ?_
  have hin : (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) (by simp only [workLen]; omega) _ hc)
  · exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) (by simp only [workLen]; omega) _ hc)

/-- The hash value after the key's block to `work[ST]`. -/
theorem midCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) {f : Nat → Byte}
    (hm : Cont s.mem (W σ + BitVec.ofNat 64 oMid) f 32) : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap fun i =>
        [.load .d .r9 .r24 (oMid + 8 * i), .store .d .r9 .r24 (oSt + 8 * i)])) s
      (fun t => LKeep σ s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 oSt) f (8 * i) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oSt, 32⟩] s.mem t.mem) := by
  have hW := (dims hp).work_fit
  have o₁ : oSt = 704 := rfl
  have o₂ : oMid = 736 := rfl
  have o₃ : oBuf = 0 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨LKeep.refl hb, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨hk, c, fr⟩ => ?_)
    refine wp_ld (a := W σ + BitVec.ofNat 64 (oMid + 8 * i)) (by decide) ⟨by omega, by omega⟩ (by rw [hk.base.r24])
      (by rw [hk.base.rd, hk.base.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => ?_
    refine wp_std (a := W σ + BitVec.ofNat 64 oSt + BitVec.ofNat 64 (8 * i)) (by decide) ⟨by omega, by omega⟩
      (by rw [u₁.other _ (by decide), hk.base.r24, add_ofNat])
      (by rw [u₁.wr, hk.base.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega))
      fun t₂ u₂ => WP.block_nil ⟨(hk.upd u₁ (by decide) (by decide)).store hp (d := oSt + 8 * i) (w := 64)
        (.inl ⟨by omega, by omega⟩) (by rw [← add_ofNat]; exact u₂), ?_, ?_⟩
    swap
    · rw [u₂.mem, u₁.mem]
      exact fr.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (W σ) (e := oSt) (d := oSt + 8 * i) (n := 64 / 8) (k := 32) (by omega)
          (by omega) (by omega))
    rw [u₂.mem, u₁.gpr, u₁.mem, show 8 * (i + 1) = 8 * i + 8 by omega]
    refine cont_writeW64 c (by omega) (by omega) (by omega) fun j hj _ => ?_
    rw [byte_readW64 _ _ hj, add_ofNat, hk.work hp (q := oMid + 8 * i + j) (by omega) (by simp only [workLen]; omega),
      ← hm (8 * i + j) (by omega),
      add_ofNat, Nat.add_assoc]

/-- The ADRS bytes' indices are the specification's. -/
theorem adrsIdx_eq : Impl.SlhDsa.PPC64LE.Thash4Sha2.adrsIdx = Proof.SlhDsa.Thash4Sha2.adrsIdx := rfl

theorem tb_adrs (X : List Byte) {j : Nat} (hj : j < 22) :
    tb X j = X.getD (Impl.SlhDsa.PPC64LE.Thash4Sha2.adrsIdx j) 0 := by
  simp only [tb, hj, ↓reduceIte, adrsIdx_eq]

theorem lbz_setWidth8 (x : Byte) : (BitVec.ofNat 64 x.toNat).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
    Nat.mod_eq_of_lt x.isLt]

theorem adrsIdx_q1 : ∀ i < 8, Impl.SlhDsa.PPC64LE.Thash4Sha2.adrsIdx (1 + i) = 24 + i := by decide
theorem adrsIdx_w : ∀ i < 4, Impl.SlhDsa.PPC64LE.Thash4Sha2.adrsIdx (10 + i) = 36 + i := by decide
theorem adrsIdx_q2 : ∀ i < 8, Impl.SlhDsa.PPC64LE.Thash4Sha2.adrsIdx (14 + i) = 40 + i := by decide

/-- `ADRSᶜ` of lane `k` to `work[BUF]`. -/
theorem adrsC_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) {k : Nat} (hk4 : k < 4)
    (h20 : s.gpr .r20 = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j)) :
    WP isa (.block Impl.SlhDsa.PPC64LE.Thash4Sha2.adrsC) s
      (fun t => LKeep σ s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 22 ∧
        Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.str_lo
  have hl0 := hd.len_lo
  have o₂ : oBuf = 0 := rfl
  -- the lane's bytes, as `tb` of the message
  have rd : ∀ u : State, LKeep σ s u → ∀ j < 48, u.mem (laneP σ k + BitVec.ofNat 64 j) = (msg σ k).getD j 0 :=
    fun u hu j hj => by rw [msg_getD k (by omega), hu.lane hp hk4 (by omega), hl _ (by omega)]
  have inL : ∀ u : State, LKeep σ s u → ∀ {d w : Nat}, d + w ≤ 48 → 0 < w →
      InRegions (u.rd ++ u.wr) (laneP σ k + BitVec.ofNat 64 d) w := fun u hu d w h h0 => by
    rw [hu.base.rd, hu.base.wr]; exact rd_lane hp rfl hk4 (by omega) h0
  have inW : ∀ u : State, LKeep σ s u → ∀ {o w : Nat}, o + w ≤ 22 →
      InRegions u.wr (W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 o) w := fun u hu o w h => by
    rw [hu.base.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)
  have fw : ∀ {m : Mem}, Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem m → ∀ {o w : Nat} (v : BitVec w),
      o + w / 8 ≤ 22 → Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem (m.writeW (W σ + BitVec.ofNat 64 oBuf +
        BitVec.ofNat 64 o) v) := fun hf o w v h =>
    hf.writeW (List.mem_singleton_self _) _ (by
      rw [add_ofNat]; exact Offset.contains (W σ) (e := oBuf) (d := oBuf + o) (n := w / 8) (k := 22) (by omega)
        (by omega) (by omega))
  have st : ∀ {t u : State}, LKeep σ s t → ∀ {o w : Nat} {v : BitVec w}, o + w / 8 ≤ 22 →
      Mupd t u (t.mem.writeW (W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 o) v) → LKeep σ s u :=
    fun ht o w v h hu => ht.store hp (d := oBuf + o) (w := w) (.inr ⟨by omega, by omega⟩) (by rw [← add_ofNat]; exact hu)
  have k₀ := LKeep.refl hb
  unfold Impl.SlhDsa.PPC64LE.Thash4Sha2.adrsC
  -- byte 0
  refine wp_lbz (a := laneP σ k + BitVec.ofNat 64 19) (by decide) (by decide) (by rw [h20])
    (inL s k₀ (by decide) (by decide)) fun t₁ u₁ => ?_
  have k₁ := k₀.upd u₁ (by decide) (by decide)
  refine wp_stb (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 0) (by decide) (by decide)
    (by rw [u₁.other _ (by decide), hb.r24, BitVec.add_zero]) (inW t₁ k₁ (by decide)) fun t₂ u₂ => ?_
  have k₂ := st k₁ (o := 0) (by decide) u₂
  have c₂ : Cont t₂.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 1 := by
    rw [u₂.mem, u₁.gpr, u₁.mem, lbz_setWidth8]
    exact cont_writeW8 (cont_zero _ _ _) (by omega) (by rw [tb_adrs _ (by decide), rd s k₀ _ (by decide)]; rfl)
  have f₂ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₂.mem := by
    rw [u₂.mem, u₁.mem]; exact fw (Frame.refl _ _) _ (by decide)
  -- bytes 1–8
  refine wp_ld (a := laneP σ k + BitVec.ofNat 64 24) (by decide) ⟨by decide, by decide⟩
    (by rw [u₂.gpr, u₁.other _ (by decide), h20]) (inL t₂ k₂ (by decide) (by decide)) fun t₃ u₃ => ?_
  have k₃ := k₂.upd u₃ (by decide) (by decide)
  refine wp_addi (by decide) (by decide) fun t₄ u₄ => ?_
  have k₄ := k₃.upd u₄ (by decide) (by decide)
  refine wp_std (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 1) (by decide) ⟨by decide, by decide⟩
    (by rw [u₄.gpr, u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.r24, BitVec.add_zero, add_ofNat])
    (inW t₄ k₄ (by decide)) fun t₅ u₅ => ?_
  have k₅ := st k₄ (o := 1) (by decide) u₅
  have c₅ : Cont t₅.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 9 := by
    rw [u₅.mem, u₄.other _ (by decide), u₃.gpr, u₄.mem, u₃.mem]
    refine cont_writeW64 c₂ (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW64 _ _ hi, add_ofNat, rd t₂ k₂ _ (by omega), tb_adrs _ (by omega), adrsIdx_q1 i hi]
  have f₅ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₅.mem := by
    rw [u₅.mem, u₄.mem, u₃.mem]; exact fw f₂ _ (by decide)
  -- byte 9
  refine wp_lbz (a := laneP σ k + BitVec.ofNat 64 35) (by decide) (by decide)
    (by rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h20])
    (inL t₅ k₅ (by decide) (by decide)) fun t₆ u₆ => ?_
  have k₆ := k₅.upd u₆ (by decide) (by decide)
  refine wp_stb (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 9) (by decide) (by decide)
    (by rw [u₆.other _ (by decide), k₅.base.r24, add_ofNat]) (inW t₆ k₆ (by decide)) fun t₇ u₇ => ?_
  have k₇ := st k₆ (o := 9) (by decide) u₇
  have c₇ : Cont t₇.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 10 := by
    rw [u₇.mem, u₆.gpr, u₆.mem, lbz_setWidth8]
    exact cont_writeW8 c₅ (by omega) (by rw [tb_adrs _ (by decide), rd t₅ k₅ _ (by decide)]; rfl)
  have f₇ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₇.mem := by
    rw [u₇.mem, u₆.mem]; exact fw f₅ _ (by decide)
  -- bytes 10–13
  refine wp_lw (a := laneP σ k + BitVec.ofNat 64 36) (by decide) (by decide)
    (by rw [u₇.gpr, k₆.r20, k₀.r20, h20]) (inL t₇ k₇ (by decide) (by decide)) fun t₈ u₈ => ?_
  have k₈ := k₇.upd u₈ (by decide) (by decide)
  refine wp_sw (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 10) (by decide) (by decide)
    (by rw [u₈.other _ (by decide), k₇.base.r24, add_ofNat]) (inW t₈ k₈ (by decide)) fun t₉ u₉ => ?_
  have k₉ := st k₈ (o := 10) (by decide) u₉
  have c₉ : Cont t₉.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 14 := by
    rw [u₉.mem, u₈.gpr, setWidth32, u₈.mem]
    refine cont_writeW32 c₇ (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW32 _ _ hi, add_ofNat, rd t₇ k₇ _ (by omega), tb_adrs _ (by omega), adrsIdx_w i hi]
  have f₉ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₉.mem := by
    rw [u₉.mem, u₈.mem]; exact fw f₇ _ (by decide)
  -- bytes 14–21
  refine wp_ld (a := laneP σ k + BitVec.ofNat 64 40) (by decide) ⟨by decide, by decide⟩
    (by rw [u₉.gpr, k₈.r20, k₀.r20, h20]) (inL t₉ k₉ (by decide) (by decide)) fun t₁₀ u₁₀ => ?_
  have k₁₀ := k₉.upd u₁₀ (by decide) (by decide)
  refine wp_addi (by decide) (by decide) fun t₁₁ u₁₁ => ?_
  have k₁₁ := k₁₀.upd u₁₁ (by decide) (by decide)
  refine wp_std (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 14) (by decide) ⟨by decide, by decide⟩
    (by rw [u₁₁.gpr, u₁₀.other _ (by decide), k₉.base.r24, BitVec.add_zero, add_ofNat])
    (inW t₁₁ k₁₁ (by decide)) fun t₁₂ u₁₂ => WP.block_nil ⟨st k₁₁ (o := 14) (by decide) u₁₂, ?_, ?_⟩
  · rw [u₁₂.mem, u₁₁.other _ (by decide), u₁₀.gpr, u₁₁.mem, u₁₀.mem]
    refine cont_writeW64 c₉ (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW64 _ _ hi, add_ofNat, rd t₉ k₉ _ (by omega), tb_adrs _ (by omega), adrsIdx_q2 i hi]
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem]; exact fw f₉ _ (by decide)

theorem tb_msg (X : List Byte) {j : Nat} (h₁ : 22 ≤ j) (h₂ : j < X.length - 26) : tb X j = X.getD (26 + j) 0 := by
  simp only [tb]; rw [ite_eq_right (by omega), ite_eq_left h₂]

/-- `M`, a doubleword at a time, to `work[BUF + 22]`. -/
theorem msgCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) {k : Nat} (hk4 : k < 4)
    (h20 : s.gpr .r20 = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j))
    (hc : Cont s.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 22) :
    WP isa msgCopy s (fun t => LKeep σ s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (len σ - 26) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.len_str
  have hl0 := hd.len_lo
  have hl1 := hd.len_hi
  have h8 := hd.len8
  have hlf := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk4
  have o₂ : oBuf = 0 := rfl
  have hX := length_msg (σ := σ) k
  have hlen : len σ < 2 ^ 64 := (σ.gpr .r5).isLt
  have hx2 : σ.gpr .r5 = BitVec.ofNat 64 (len σ) := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold msgCopy
  have hA : WP isa (.block [.subi .r10 .r22 48, .lsr .d .r10 .r10 3, .addi .r11 .r20 48,
      .addi .r12 .r24 (oBuf + 22)]) s (fun t => LKeep σ s t ∧ t.gpr .r10 = BitVec.ofNat 64 ((len σ - 48) / 8) ∧
      t.gpr .r11 = laneP σ k + BitVec.ofNat 64 48 ∧ t.gpr .r12 = W σ + BitVec.ofNat 64 (oBuf + 22) ∧ t.mem = s.mem) :=
    wp_subi (by decide) (by decide) fun t₁ u₁ => wp_lsr (by decide) fun t₂ u₂ => wp_addi (by decide) (by decide) fun t₃ u₃ =>
      wp_addi (by decide) (by decide) fun t₄ u₄ => WP.block_nil (by
        refine ⟨(((((LKeep.refl hb).upd u₁ (by decide) (by decide)).upd u₂
          (by decide) (by decide)).upd u₃ (by decide) (by decide)).upd u₄ (by decide) (by decide)), ?_, ?_, ?_,
          by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]⟩
        · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, hb.r22, hx2, sub_ofNat (by omega)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h20]
        · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.r24])
  refine WP.seq (WP.mono hA fun t ht => ?_)
  obtain ⟨hk₀, x10, x11, x12, hm₀⟩ := ht
  have hN : 1 ≤ (len σ - 48) / 8 := by omega
  refine WP.mono (count_loop (N := (len σ - 48) / 8) hN (by omega)
    (P := fun i u => LKeep σ s u ∧ u.gpr .r11 = laneP σ k + BitVec.ofNat 64 (48 + 8 * i) ∧
      u.gpr .r12 = W σ + BitVec.ofNat 64 (oBuf + 22 + 8 * i) ∧ Cont u.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (22 + 8 * i) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem u.mem)
    ?_ ⟨hk₀, by rw [x11], by rw [x12], by rw [hm₀]; exact hc, by rw [hm₀]; exact Frame.refl _ _⟩ x10)
    fun u ⟨hku, _, _, cu, fu⟩ => ⟨hku, by rw [show len σ - 26 = 22 + 8 * ((len σ - 48) / 8) by omega]; exact cu, fu⟩
  intro i hi u ⟨hku, x11u, x12u, cu, fu⟩ x10u
  refine wp_ld (a := laneP σ k + BitVec.ofNat 64 (48 + 8 * i)) (by decide) ⟨by decide, by decide⟩ (by rw [x11u]; simp)
    (by rw [hku.base.rd, hku.base.wr]; exact rd_lane hp rfl hk4 (by omega) (by decide)) fun u₁ v₁ => ?_
  refine wp_std (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i)) (by decide) ⟨by decide, by decide⟩
    (by rw [v₁.other _ (by decide), x12u, add_ofNat, add_ofNat]; congr 2; omega)
    (by rw [v₁.wr, hku.base.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun u₂ v₂ => ?_
  refine wp_addi (by decide) (by decide) fun u₃ v₃ => wp_addi (by decide) (by decide) fun u₄ v₄ =>
    wp_subi (by decide) (by decide) fun u₅ v₅ =>
    WP.block_nil ⟨⟨((((hku.upd v₁ (by decide) (by decide)).store hp (d := oBuf + (22 + 8 * i)) (w := 64)
      (.inr ⟨by omega, by omega⟩) (by rw [← add_ofNat]; exact v₂)).upd v₃ (by decide) (by decide)).upd v₄ (by decide)
      (by decide)).upd v₅ (by decide) (by decide), ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.gpr, v₁.other _ (by decide), x11u, add_ofNat]
    congr 2
  · rw [v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), x12u, add_ofNat]
    congr 2
  · rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.gpr, v₁.mem, show 22 + 8 * (i + 1) = 22 + 8 * i + 8 by omega]
    refine cont_writeW64 cu (by omega) (by omega) (by omega) fun j hj _ => ?_
    rw [byte_readW64 _ _ hj, add_ofNat, hku.lane hp hk4 (by omega), hl _ (by omega), ← msg_getD k (by omega),
      tb_msg _ (by omega) (by rw [hX]; omega)]
    congr 1; omega
  · rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
    exact fu.writeW (List.mem_singleton_self _) _ (by
      rw [add_ofNat]; exact Offset.contains (W σ) (e := oBuf) (d := oBuf + (22 + 8 * i)) (n := 64 / 8) (k := len σ - 26)
        (by omega) (by omega) (by omega))
  · rw [v₅.gpr, v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), x10u]
    exact (sub_ofNat (by omega)).trans (by congr 1)

/-! ## The output -/

/-- The first 16 bytes of the digest of the hash value at `p`. -/
theorem digest_take16 (m : Mem) (p : Addr) :
    (Proof.Sha256.md.digest (Proof.Sha256.md.stateAt m p)).take 16 =
      (List.range 16).map fun j => (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8 := by
  rw [Proof.Sha256.digest_eq]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, VG.Proof.MdStream.bytes32, List.append_nil]
  rfl

/-- Byte `j` of the output, from the hash value at `p`. -/
abbrev outByte (m : Mem) (p : Addr) (j : Nat) : Byte :=
  (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8

/-- The first four words of `work[ST]`, big-endian, to lane `k`'s output. -/
theorem out_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {t : State} (h20 : t.gpr .r20 = laneP σ k)
    (h24 : t.gpr .r24 = W σ) (hw : t.wr = σ.wr) (hr : t.rd = σ.rd) : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap fun i =>
        [.load .w .r10 .r24 (oSt + 4 * i), .li .r9 (48 + 4 * i), .storeRev .w .r10 .r20 .r9])) t
      (fun u => (∀ r, r ≠ .r9 → r ≠ .r10 → u.gpr r = t.gpr r) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.sp = t.sp ∧
        Cont u.mem (laneP σ k + BitVec.ofNat 64 48) (outByte t.mem (W σ + BitVec.ofNat 64 oSt)) (4 * i) ∧
        Frame [⟨laneP σ k + BitVec.ofNat 64 48, 16⟩] t.mem u.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hl := hd.lanes_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk4
  have o₁ : oSt = 704 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ _ => rfl, rfl, rfl, rfl, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨g, r, w, sp, c, f⟩ => ?_)
    refine wp_lw (a := W σ + BitVec.ofNat 64 (oSt + 4 * i)) (by decide) (by omega) (by rw [g _ (by decide) (by decide), h24])
      (by rw [r, w, hr, hw]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun u₁ v₁ => ?_
    refine wp_li (by omega) fun u₂ v₂ => ?_
    refine wp_stwbrx (ea := laneP σ k + BitVec.ofNat 64 48 + BitVec.ofNat 64 (4 * i)) (by decide)
      (by rw [v₂.gpr, v₂.other _ (by decide), v₁.other _ (by decide), g _ (by decide) (by decide), h20,
        add_ofNat (laneP σ k) 48 (4 * i), BitVec.add_assoc, ← BitVec.ofNat_add])
      (by rw [v₂.wr, v₁.wr, w, hw, add_ofNat (laneP σ k) 48 (4 * i)]
          exact wr_lane hp rfl hk4 (by omega) (by omega)) fun u₃ v₃ => ?_
    refine WP.block_nil ⟨fun r' h9 h10 => by rw [v₃.gpr, v₂.other _ h9, v₁.other _ h10, g _ h9 h10],
      by rw [v₃.rd, v₂.rd, v₁.rd, r], by rw [v₃.wr, v₂.wr, v₁.wr, w], by rw [v₃.sp, v₂.sp, v₁.sp, sp], ?_, ?_⟩
    · rw [v₃.mem, v₂.other _ (by decide), v₁.gpr, v₂.mem, v₁.mem, setWidth32]
      refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [Blocks.rev32_byte _ j hj, outByte, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega,
        add_ofNat (W σ) oSt (4 * i)]
      congr 1
      refine Mem.readW_congr fun q hq => f _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr
      subst hr
      rw [laneP_off] at hc
      refine hp.lanes_work _ ((Offset.sub_base (σ.gpr .r3) (d := k * str σ + 48) (n := 16) (k := 4 * str σ)
        (by omega)) _ hc) ?_
      rw [add_ofNat (W σ) (oSt + 4 * i) q]
      exact Offset.contains_base (W σ) (d := oSt + 4 * i + q) (n := 1) (k := workLen) (by simp only [workLen]; omega)
        (by omega)
    · rw [v₃.mem, v₂.mem, v₁.mem]
      refine f.writeW (List.mem_singleton_self _) _ ?_
      rw [add_ofNat (laneP σ k) 48 (4 * i)]
      exact Offset.contains (laneP σ k) (d := 48 + 4 * i) (e := 48) (by omega) (by omega) (by omega)

end VG.Proof.SlhDsa.PPC64LE.Thash4Sha2
