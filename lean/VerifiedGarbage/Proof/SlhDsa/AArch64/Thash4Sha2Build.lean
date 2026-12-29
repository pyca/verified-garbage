module

public import VerifiedGarbage.Proof.SlhDsa.Thash4Sha2Spec
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4Sha2
public import VerifiedGarbage.Proof.Sha3.AArch64.Permute
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.MdStream.AArch64.Common
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# SLH-DSA on AArch64: SHA2's `thash4`, the pieces of the code

The instructions `Thash4Sha2.thash4` uses that `Proof/Sha3/AArch64/Permute.lean`
does not step, what holds from the prologue to the epilogue (`Base`), and the
straight-line pieces and loops of the code: the prologue (`pro_ok`), which
stores the key's block and SHA-256's initial hash value; the padding of the
blocks (`padding_ok`); a lane's hash value and blocks (`laneHead_ok`,
`msgCopy_ok`), after which the blocks hold the bytes of `tail X` (`tb X`,
`Proof/SlhDsa/Thash4Sha2Spec.lean`); and its output (`out_ok`). The bytes the
code has stored so far at `B` are those of a function `f` (`Cont`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4Sha2

open VG VG.AArch64
open VG.Impl.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.Sha3.AArch64 (Upd Mupd WP.cons wp_addImm wp_subImm wp_movz wp_add wp_lsr wp_ldr wp_str wp_ldrb
  wp_strb wp_nil eval_nonzero)
open VG.Proof.SlhDsa.AArch64 (sha2Fam Thash4Pre thash4Changes msg outAt workLen workUsed t4Stack key)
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

/-- `Cont` through a store elsewhere. -/
theorem cont_write_sep {m : Mem} {B a : Addr} {f : Nat → Byte} {k w : Nat} {v : BitVec (8 * w)}
    (hc : Cont m B f k) (hs : Mem.Sep a w B k) (hk : k ≤ 2 ^ 64) : Cont (m.write a w v) B f k := by
  intro j hj
  rw [Mem.write_apply fun h => hs _ h (by rw [Mem.sub_ofNat_toNat B (by omega_using [hj, hk])]; exact hj)]
  exact hc j hj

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

theorem cont_writeW_sep {m : Mem} {B a : Addr} {f : Nat → Byte} {k w : Nat} {v : BitVec w}
    (hc : Cont m B f k) (hs : Mem.Sep a (w / 8) B k) (hk : k ≤ 2 ^ 64) : Cont (m.writeW a v) B f k :=
  cont_write_sep hc hs hk

/-- Byte `i` of a quadword or a word read. -/
theorem byte_readW64 (m : Mem) (a : Addr) {i : Nat} (hi : i < 8) :
    (m.readW a 64).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 8) hi]
  simp only [Mem.readW]
  rfl

theorem byte_readW32 (m : Mem) (a : Addr) {i : Nat} (hi : i < 4) :
    (m.readW a 32).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) :=
  (Mem.readW_byte m a hi).symm

/-- An offset of `p` outside a region at another offset. -/
theorem not_contains_off (p : Addr) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a < 2 ^ 64) (hq : q < 2 ^ 64)
    (hn : a + n ≤ 2 ^ 64) : ¬ (⟨p + BitVec.ofNat 64 a, n⟩ : Region).Contains (p + BitVec.ofNat 64 q) 1 := by
  simp only [Region.Contains]; rw [Offset.sub_toNat' p ha hq]; split <;> omega

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_lsl {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Upd s s' d (s.gpr n <<< sh) → WP isa (.block is) s' Q) :
    WP isa (.block (.lsl .x d n sh :: is)) s Q :=
  WP.cons (s' := s.write .x d (s.gpr n <<< sh)) (by simp [reduceExec, h, State.read]) (k _ (Upd.write64 _ _ _))

theorem wp_movk {d : Reg} {imm : BitVec 16} {hw : Nat} (h : 16 * hw < 64)
    (k : ∀ s', Upd s s' d ((s.gpr d &&& ~~~((0xFFFF : BitVec 64) <<< (16 * hw))) ||| (imm.setWidth 64 <<< (16 * hw))) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.movk .x d imm hw :: is)) s Q :=
  WP.cons (s' := s.write .x d ((s.gpr d &&& ~~~((0xFFFF : BitVec 64) <<< (16 * hw))) ||| (imm.setWidth 64 <<< (16 * hw))))
    (by simp [reduceExec, h, State.read]) (k _ (Upd.write64 _ _ _))

theorem wp_rev {d n : Reg} (k : ∀ s', Upd s s' d (rev64 (s.gpr n)) → WP isa (.block is) s' Q) :
    WP isa (.block (.rev d n :: is)) s Q :=
  WP.cons (s' := s.write .x d (rev64 (s.gpr n))) (by simp [reduceExec, State.read]) (k _ (Upd.write64 _ _ _))

theorem wp_rev32 {d n : Reg} (k : ∀ s', Upd s s' d ((rev32 ((s.gpr n).setWidth 32)).setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.rev32 d n :: is)) s Q :=
  WP.cons (s' := s.write .w d (rev32 ((s.gpr n).setWidth 32))) (by simp [reduceExec, State.read]) (k _ (Upd.write _ _ _ _))

theorem wp_ldrw {t n : Reg} {off : Nat} {a : Addr} (ho : off % 4 = 0 ∧ off < 4096 * 4)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hin : InRegions (s.rd ++ s.wr) a 4)
    (k : ∀ s', Upd s s' t ((s.mem.readW a 32).setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.ldr .w t n off :: is)) s Q := by
  refine WP.cons (s' := s.write .w t (s.mem.readW a 32)) ?_ (k _ (Upd.write _ _ _ _))
  simp only [reduceExec, addr, Size.bytes, ho, and_self, ite_true, ha, Option.bind_some, State.load, hin,
    Option.map_some, Mem.readW]
  try rfl

theorem wp_strw {t n : Reg} {off : Nat} {a : Addr} (ho : off % 4 = 0 ∧ off < 4096 * 4)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hout : InRegions s.wr a 4)
    (k : ∀ s', Mupd s s' (s.mem.writeW a ((s.gpr t).setWidth 32)) → WP isa (.block is) s' Q) :
    WP isa (.block (.str .w t n off :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a ((s.gpr t).setWidth 32) }) ?_ (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [reduceExec, addr, Size.bytes, ho, and_self, ite_true, ha, Option.bind_some, State.store, hout,
    Mem.writeW, State.read]
  try rfl

end

/-! ## The entry state -/

section
variable (σ : State)

abbrev W : Addr := σ.gpr .x4
abbrev str : Nat := (σ.gpr .x1).toNat
abbrev len : Nat := (σ.gpr .x2).toNat
abbrev laneP (k : Nat) : Addr := σ.gpr .x0 + BitVec.ofNat 64 (k * str σ)
abbrev lanesR : Region := ⟨σ.gpr .x0, 4 * str σ⟩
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
  lanes_fit : (σ.gpr .x0).toNat + 4 * str σ ≤ 2 ^ 64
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

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = σ.gpr .x0 + BitVec.ofNat 64 (k * str σ + d) :=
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

theorem out_sub (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk : k < 4) :
    Region.Sub ⟨outAt σ k, 16⟩ (lanesR σ) := by
  have hd := (dims hp).str_lo
  have h2 := kstr_le (σ := σ) hk
  rw [outAt_eq hp, laneP_off]
  exact Offset.sub_base _ (by omega)

theorem laneP_succ (k : Nat) : laneP σ (k + 1) = laneP σ k + σ.gpr .x1 := by
  simp only [laneP, str]
  rw [Nat.succ_mul, ← add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The invariant -/

/-- The callee-saved registers the code does not use. -/
def others : List Reg := [.x25, .x26, .x27, .x28]

/-- What holds from the prologue to the epilogue: the regions and the stack
pointer, `work`, `stride`, `len` and `nb` in `x19` and `x21`–`x23`, the
callee-saved registers the code does not use and the low halves of
`v8`–`v15`, the saved registers in `work[SAVE]`, and the memory changed only
where the contract lets it. -/
structure Base (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x19 : s.gpr .x19 = W σ
  x21 : s.gpr .x21 = σ.gpr .x1
  x22 : s.gpr .x22 = σ.gpr .x2
  x23 : s.gpr .x23 = BitVec.ofNat 64 (nb σ)
  others : ∀ r ∈ others, s.gpr r = σ.gpr r
  vec : ∀ r ∈ preservedV, (s.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64
  saved : ∀ i < 7, s.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .x19)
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

/-! ## The prologue -/

/-- A byte of a lane, through a frame of `work`'s first `936` bytes. -/
theorem lane_work (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} (hf : Frame [⟨W σ, 936⟩] σ.mem m) {k j : Nat}
    (hk : k < 4) (hj : j < str σ) : m (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk
  refine hf _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  have hin : (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  exact hp.lanes_work _ hin (Region.sub_prefix (by simp only [workLen]; omega) _ hc)

/-- A quadword of a lane, through a frame of `work`'s first `936` bytes. -/
theorem laneW_work (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} (hf : Frame [⟨W σ, 936⟩] σ.mem m) {k d : Nat}
    (hk : k < 4) (hd : d + 8 ≤ str σ) :
    m.readW (laneP σ k + BitVec.ofNat 64 d) 64 = σ.mem.readW (laneP σ k + BitVec.ofNat 64 d) 64 :=
  Mem.readW_congr fun i hi => by
    have := lane_work hp hf hk (j := d + i) (by omega)
    rwa [← add_ofNat] at this

theorem frame_work_store (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} (hf : Frame [⟨W σ, 936⟩] σ.mem m) {d w : Nat}
    (hd : d + w / 8 ≤ 936) (v : BitVec w) : Frame [⟨W σ, 936⟩] σ.mem (m.writeW (W σ + BitVec.ofNat 64 d) v) :=
  hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hd (by have := (dims hp).work_fit; simp only [workLen] at this; omega))

theorem save_ok (hp : Thash4Pre sha2Fam 16 σ) : ∀ i ≤ 7,
    WP isa (.block ((List.range i).map fun i => .str .x (saved.getD i .x19) .x4 (oSave + 8 * i))) σ
      (fun t => t.gpr = σ.gpr ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧ t.sp = σ.sp ∧ t.v = σ.v ∧
        (∀ i' < i, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i')) 64 = σ.gpr (saved.getD i' .x19)) ∧
        Frame [⟨W σ, 936⟩] σ.mem t.mem) := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, r, w, sp, v, b, f⟩ => ?_)
    refine wp_str (a := W σ + BitVec.ofNat 64 (oSave + 8 * i)) ⟨by omega, by omega⟩ (by rw [g])
      (by rw [w]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨by rw [u₁.gpr, g], by rw [u₁.rd, r], by rw [u₁.wr, w], by rw [u₁.sp, sp], by rw [u₁.vec, v],
      fun i' hi' => ?_, ?_⟩
    · rw [u₁.mem, g]
      by_cases c : i' < i
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), b i' c]
      · obtain rfl : i' = i := by omega
        rw [Mem.readW_writeW_self64]
    · rw [u₁.mem]; exact frame_work_store hp f (by omega) _

theorem wp_mov' {is : List Instr} {s : State} {Q : State → Prop} {d n : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n) → WP isa (.block is) s' Q) :
    WP isa (.block (mov d n :: is)) s Q :=
  wp_addImm (by decide) fun s' u => k s' (by simpa using u)

/-- What the prologue's parts keep: the registers but `x9` and those it
sets, the regions, the stack pointer and the vector registers; and memory
changes only in `work`'s first `936` bytes. -/
structure PKeep (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  vec : s.v = σ.v
  frame : Frame [⟨W σ, 936⟩] σ.mem s.mem

theorem PKeep.upd {s s' : State} {d : Reg} {v : BitVec 64} (h : PKeep σ s) (u : Upd s s' d v) : PKeep σ s' :=
  ⟨by rw [u.rd, h.rd], by rw [u.wr, h.wr], by rw [u.sp, h.sp], by rw [u.vec, h.vec], by rw [u.mem]; exact h.frame⟩

theorem PKeep.store (hp : Thash4Pre sha2Fam 16 σ) {s s' : State} (h : PKeep σ s) {d w : Nat} {v : BitVec w}
    (hd : d + w / 8 ≤ 936) (u : Mupd s s' (s.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : PKeep σ s' :=
  ⟨by rw [u.rd, h.rd], by rw [u.wr, h.wr], by rw [u.sp, h.sp], by rw [u.vec, h.vec],
    by rw [u.mem]; exact frame_work_store hp h.frame hd _⟩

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

/-- The table's quadwords to `work[MID]`. -/
theorem tabCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hk : PKeep σ s) (h19 : s.gpr .x19 = W σ) : ∀ i ≤ 4,
    WP isa (.block ((List.range i).flatMap fun i =>
        ([.ldr .x .x9 .x19 (oTab + 8 * i), .str .x .x9 .x19 (oMid + 8 * i)] : List Instr))) s
      (fun t => (∀ r, r ≠ .x9 → t.gpr r = s.gpr r) ∧ PKeep σ t ∧
        Cont t.mem (W σ + BitVec.ofNat 64 oMid) (hvB (tabHV σ)) (8 * i) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oMid, 32⟩] s.mem t.mem) := by
  have hW := (dims hp).work_fit
  have hT := hp.tab_fit
  have o : oMid = 736 := rfl
  have oT : oTab = 3072 := rfl
  have tO : VG.Proof.SlhDsa.AArch64.tabOff = 3072 := rfl
  have tL : VG.Proof.SlhDsa.AArch64.tabLen = 32 := rfl
  have tc := tab_cont (σ := σ)
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, hk, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, k, c, f⟩ => ?_)
    have hin : InRegions (t.rd ++ t.wr) (W σ + BitVec.ofNat 64 (oTab + 8 * i)) 8 := by
      refine ⟨VG.Proof.SlhDsa.AArch64.tabR (W σ), List.mem_append_left _ (by rw [k.rd, hp.rd]; simp [sha2Fam]), ?_⟩
      exact Offset.contains (W σ) (e := oTab) (d := oTab + 8 * i) (n := 8) (k := 32) (by omega) (by omega) (by omega)
    refine wp_ldr (a := W σ + BitVec.ofNat 64 (oTab + 8 * i)) ⟨by omega, by omega⟩ (by rw [g _ (by decide), h19]) hin
      fun t₁ u₁ => ?_
    refine wp_str (a := W σ + BitVec.ofNat 64 oMid + BitVec.ofNat 64 (8 * i)) ⟨by omega, by omega⟩
      (by rw [u₁.other _ (by decide), g _ (by decide), h19, add_ofNat])
      (by rw [u₁.wr, k.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₂ u₂ => WP.block_nil ?_
    refine ⟨fun r hr => by rw [u₂.gpr, u₁.other r hr, g r hr],
      (k.upd u₁).store hp (d := oMid + 8 * i) (w := 64) (by omega) (by rw [← add_ofNat]; exact u₂), ?_, ?_⟩
    · rw [u₂.mem, u₁.mem, show 8 * (i + 1) = 8 * i + 8 by omega]
      refine cont_writeW64 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [u₁.gpr, byte_readW64 _ _ hj, add_ofNat, ← tc (8 * i + j) (by omega), add_ofNat,
        show oTab + 8 * i + j = oTab + (8 * i + j) by omega]
      refine k.frame _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr; subst hr
      exact not_contains_off (W σ) (a := 0) (n := 936) (q := oTab + (8 * i + j)) (by omega) (by omega) (by omega)
        (by omega) (by simpa using hc)
    · rw [u₂.mem, u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (W σ) (e := oMid) (d := oMid + 8 * i) (n := 64 / 8) (k := 32) (by omega) (by omega) (by omega))

/-- What the prologue leaves: `Base`, lane 0's address in `x20`, the hash
value after the key's block at `work[MID]`, and memory changed only in
`work`'s first `936` bytes. -/
structure ProPost (σ : State) (t : State) : Prop where
  base : Base σ t
  x20 : t.gpr .x20 = laneP σ 0
  mid : Cont t.mem (W σ + BitVec.ofNat 64 oMid) (hvB (tabHV σ)) 32
  frame : Frame [⟨W σ, 936⟩] σ.mem t.mem

theorem frame_changes {m₀ m : Mem} (hf : Frame [⟨W σ, 936⟩] m₀ m) :
    Frame (thash4Changes 16 σ) m₀ m :=
  hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨σ.gpr .x4, workUsed⟩, by simp [thash4Changes], Region.sub_prefix (by decide)⟩

theorem pro_ok (hp : Thash4Pre sha2Fam 16 σ) : WP isa (.block (save ++ args ++ midCopy)) σ (ProPost σ) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hl := hd.len_hi
  have hs := hd.str_lo
  rw [show save = (List.range 7).map fun i => .str .x (saved.getD i .x19) .x4 (oSave + 8 * i) from rfl,
    List.append_assoc]
  refine WP.block_append (WP.mono (save_ok hp 7 (Nat.le_refl _)) fun t ⟨g, r, w, sp, v, b, f⟩ => ?_)
  simp only [args, List.cons_append, List.nil_append]
  refine wp_mov' fun t₁ u₁ => wp_mov' fun t₂ u₂ => wp_mov' fun t₃ u₃ => wp_mov' fun t₄ u₄ =>
    wp_addImm (by decide) fun t₅ u₅ => wp_lsr (by decide) fun t₆ u₆ => ?_
  have k₆ : PKeep σ t₆ := ⟨by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r], by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w],
    by rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, sp], by rw [u₆.vec, u₅.vec, u₄.vec, u₃.vec, u₂.vec, u₁.vec, v],
    by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact f⟩
  have hm₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have g₆ : ∀ r', r' ≠ .x19 → r' ≠ .x20 → r' ≠ .x21 → r' ≠ .x22 → r' ≠ .x23 → t₆.gpr r' = σ.gpr r' := fun r' a b c d e => by
    rw [u₆.other _ e, u₅.other _ e, u₄.other _ d, u₃.other _ c, u₂.other _ b, u₁.other _ a, g]
  have x19 : t₆.gpr .x19 = W σ := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, g]
  have x20 : t₆.gpr .x20 = laneP σ 0 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.other _ (by decide), g]
    simp [laneP]
  have x21 : t₆.gpr .x21 = σ.gpr .x1 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), g]
  have x22 : t₆.gpr .x22 = σ.gpr .x2 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), g]
  have x23 : t₆.gpr .x23 = BitVec.ofNat 64 (nb σ) := by
    rw [u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [nb, nbOf, len] at hl ⊢; omega
  refine WP.mono (tabCopy_ok hp k₆ x19 4 (Nat.le_refl _)) fun t₇ ⟨g₇, k₇, c₇, f₇⟩ => ?_
  have o₂ : oMid = 736 := rfl
  have o₃ : oSave = 880 := rfl
  have hsv : ∀ i < 7, t₇.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .x19) := by
    intro i hi
    rw [← b i hi, ← hm₆]
    refine Mem.readW_congr fun j hj => f₇ _ fun r hr hc => ?_
    simp only [List.mem_singleton] at hr; subst hr
    rw [add_ofNat] at hc
    exact not_contains_off (W σ) (a := oMid) (n := 32) (q := oSave + 8 * i + j) (by omega) (by omega) (by omega)
      (by omega) hc
  refine ⟨⟨k₇.rd, k₇.wr, k₇.sp, by rw [g₇ _ (by decide), x19], by rw [g₇ _ (by decide), x21],
    by rw [g₇ _ (by decide), x22], by rw [g₇ _ (by decide), x23], fun r' hr' => ?_, fun r' _ => by rw [k₇.vec],
    hsv, frame_changes k₇.frame⟩, by rw [g₇ _ (by decide), x20], c₇, k₇.frame⟩
  rw [g₇ _ (by revert r'; decide), g₆ _ (by revert r'; decide) (by revert r'; decide) (by revert r'; decide)
    (by revert r'; decide) (by revert r'; decide)]

/-! ## `Base` through instructions -/

/-- The registers `Base` names. -/
def baseRegs : List Reg := [.x19, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]

theorem Base.upd {s s' : State} (hb : Base σ s) {d : Reg} {v : BitVec 64} (u : Upd s s' d v) (hd : d ∉ baseRegs) :
    Base σ s' := by
  have g : ∀ r ∈ baseRegs, s'.gpr r = s.gpr r := fun r hr => u.other r fun h => hd (h ▸ hr)
  exact ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [g _ (by decide), hb.x19],
    by rw [g _ (by decide), hb.x21], by rw [g _ (by decide), hb.x22], by rw [g _ (by decide), hb.x23],
    fun r hr => by rw [g r (by revert r; decide), hb.others r hr], fun r hr => by rw [u.vec, hb.vec r hr],
    by rw [u.mem]; exact hb.saved, by rw [u.mem]; exact hb.frame⟩

/-- A store to `work` before the saved registers. -/
theorem Base.store (hp : Thash4Pre sha2Fam 16 σ) {s s' : State} (hb : Base σ s) {d w : Nat} {v : BitVec w}
    (hd : d + w / 8 ≤ 880) (u : Mupd s s' (s.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : Base σ s' := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  refine ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [u.gpr, hb.x19],
    by rw [u.gpr, hb.x21], by rw [u.gpr, hb.x22], by rw [u.gpr, hb.x23], fun r hr => by rw [u.gpr, hb.others r hr],
    fun r hr => by rw [u.vec, hb.vec r hr], fun i hi => ?_, ?_⟩
  · rw [u.mem, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), hb.saved i hi]
  · rw [u.mem]
    exact hb.frame.writeW (r := ⟨σ.gpr .x4, workUsed⟩) (List.mem_append_right _ (List.mem_cons_self ..)) _
      (Offset.contains_base _ (by simp only [workUsed]; omega) (by omega))

/-! ## Loops on a counter in `x10` -/

theorem count_loop (counter : Reg) {body : Prog isa} {N : Nat} (hN : 1 ≤ N) (hN64 : N < 2 ^ 64) {P : Nat → State → Prop}
    (hstep : ∀ i < N, ∀ t, P i t → t.gpr counter = BitVec.ofNat 64 (N - i) →
      WP isa body t (fun t' => P (i + 1) t' ∧ t'.gpr counter = BitVec.ofNat 64 (N - (i + 1))))
    {s : State} (h0 : P 0 s) (hx : s.gpr counter = BitVec.ofNat 64 N) : WP isa (.loop body (.nonzero .x counter)) s (P N) := by
  refine WP.loop (M := isa) (Q := P N)
    (fun (m : Nat) (t : State) => ∃ i, m = N - i ∧ i < N ∧ P i t ∧ t.gpr counter = BitVec.ofNat 64 (N - i)) ?_ N s
    ⟨0, rfl, hN, h0, by rw [hx, Nat.sub_zero]⟩
  rintro m t ⟨i, rfl, hi, hP, hx'⟩
  refine WP.mono (hstep i hi t hP hx') fun t' ⟨h1, h2⟩ => ?_
  have ev : isa.eval (.nonzero .x counter) t' = some (decide (i + 1 ≠ N)) := by
    rw [show isa.eval (.nonzero .x counter) t' = _ from eval_nonzero t' counter, h2]
    have := Proof.Sha3.ofNat_beq_zero (k := N - (i + 1)) (by omega)
    simp only [bne, this]
    congr 1; rw [← decide_not]; simp only [decide_eq_decide]; omega
  by_cases e : i + 1 = N
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], _, by omega, i + 1, rfl, by omega, h1, h2⟩

/-! ## The padding -/

/-- Byte `i` of a byte-reversed quadword or word. -/
theorem rev64_byte (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (rev64 x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (7 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, rev64, BitVec.getLsbD_append]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +arith [hj] <;> (try intro h) <;>
    (try exact absurd h (by omega))

theorem rev32_byte (x : BitVec 32) {i : Nat} (hi : i < 4) :
    (rev32 x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (3 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, rev32, BitVec.getLsbD_append]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp +arith [hj] <;>
    (try intro h) <;> (try exact absurd h (by omega))

theorem ofNat_shl (a n : Nat) (h : a * 2 ^ n < 2 ^ 64) : BitVec.ofNat 64 a <<< n = BitVec.ofNat 64 (a * 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have : a ≤ a * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt h]

theorem add_sub_ofNat (p : Addr) {a b : Nat} (h : b ≤ a) :
    p + BitVec.ofNat 64 a - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  rw [← Proof.MdStream.AArch64.sub_ofNat h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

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
    WP isa padding s (fun t => Base σ t ∧ t.gpr .x20 = s.gpr .x20 ∧ PadOk σ t.mem ∧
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
  have hA : WP isa (.block [.movz .x .x9 0 0, .addImm .x .x12 .x19 oBuf, .lsl .x .x10 .x23 3]) s
      (fun t₃ => Base σ t₃ ∧ t₃.gpr .x20 = s.gpr .x20 ∧ t₃.gpr .x9 = 0 ∧ t₃.gpr .x12 = W σ ∧
        t₃.gpr .x10 = BitVec.ofNat 64 (8 * nb σ) ∧ t₃.mem = s.mem) :=
    wp_movz fun t₁ u₁ => wp_addImm (by decide) fun t₂ u₂ => wp_lsl (by decide) fun t₃ u₃ => WP.block_nil (by
      refine ⟨((hb.upd u₁ (by decide)).upd u₂ (by decide)).upd u₃ (by decide),
        by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)],
        by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl, ?_, ?_, by rw [u₃.mem, u₂.mem, u₁.mem]⟩
      · rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.x19, o]; simp
      · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hb.x23, ofNat_shl _ _ (by omega)]
        congr 1; omega)
  refine WP.seq (WP.mono hA fun t₃ ⟨b₃, x20₃, x9₃, x12₃, x10₃, m₃⟩ => ?_)
  refine WP.seq (WP.mono (count_loop .x10 (N := 8 * nb σ) (by omega) (by omega)
    (P := fun i t => Base σ t ∧ t.gpr .x20 = s.gpr .x20 ∧ t.gpr .x9 = 0 ∧ t.gpr .x12 = W σ + BitVec.ofNat 64 (8 * i) ∧
      Cont t.mem (W σ) (fun _ => 0) (8 * i) ∧ Frame [⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) ?_
    ⟨b₃, x20₃, x9₃, by rw [x12₃]; simp, cont_zero _ _ _, by rw [m₃]; exact Frame.refl _ _⟩ x10₃)
    fun t₄ ⟨b₄, x20₄, _, _, c₄, f₄⟩ => ?_)
  · intro i hi t ⟨bt, x20t, x9t, x12t, ct, ft⟩ x10t
    refine wp_str (a := W σ + BitVec.ofNat 64 (8 * i)) ⟨by decide, by decide⟩ (by rw [x12t]; simp)
      (by rw [bt.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₄ u₄ => ?_
    refine wp_addImm (by decide) fun t₅ u₅ => wp_subImm (by decide) fun t₆ u₆ => WP.block_nil ?_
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
    · rw [u₆.gpr, u₅.other _ (by decide), u₄.gpr, x10t, Proof.MdStream.AArch64.sub_ofNat (by omega)]
      congr 1
  · have hlen : len σ < 2 ^ 64 := (σ.gpr .x2).isLt
    have hx2 : σ.gpr .x2 = BitVec.ofNat 64 (len σ) := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine wp_add fun t₅ u₅ => wp_subImm (by decide) fun t₆ u₆ => wp_movz fun t₇ u₇ => ?_
    have x12₆ : t₆.gpr .x12 = W σ + BitVec.ofNat 64 (len σ - 26) := by
      rw [u₆.gpr, u₅.gpr, b₄.x19, b₄.x22, o, Nat.sub_zero, hx2]
      exact add_sub_ofNat _ (by omega)
    have b₇ := ((b₄.upd u₅ (by decide)).upd u₆ (by decide)).upd u₇ (by decide)
    refine wp_strb (a := W σ + BitVec.ofNat 64 (len σ - 26)) (by decide)
      (by rw [u₇.other _ (by decide), x12₆]; simp)
      (by rw [b₇.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₈ u₈ => ?_
    have b₈ := b₇.store hp (w := 8) (d := len σ - 26) (by omega) u₈
    refine wp_lsl (by decide) fun t₉ u₉ => wp_add fun t₁₀ u₁₀ => wp_subImm (by decide) fun t₁₁ u₁₁ => ?_
    have x12₁₁ : t₁₁.gpr .x12 = W σ + BitVec.ofNat 64 (64 * nb σ - 8) := by
      rw [u₁₁.gpr, u₁₀.gpr, u₉.gpr, u₉.other _ (by decide), b₈.x19, b₈.x23, o, Nat.sub_zero,
        ofNat_shl _ _ (by omega), show nb σ * 2 ^ 6 = 64 * nb σ by omega]
      exact add_sub_ofNat _ (by omega)
    have b₁₁ := ((b₈.upd u₉ (by decide)).upd u₁₀ (by decide)).upd u₁₁ (by decide)
    refine wp_addImm (by decide) fun t₁₂ u₁₂ => wp_lsl (by decide) fun t₁₃ u₁₃ => wp_rev fun t₁₄ u₁₄ => ?_
    have x9₁₃ : t₁₃.gpr .x9 = BitVec.ofNat 64 (8 * (len σ + 38)) := by
      rw [u₁₃.gpr, u₁₂.gpr, b₁₁.x22, hx2, ← BitVec.ofNat_add, ofNat_shl _ _ (by omega),
        show (len σ + 38) * 2 ^ 3 = 8 * (len σ + 38) by omega]
    have x9₁₄ : t₁₄.gpr .x9 = rev64 (BitVec.ofNat 64 (8 * (len σ + 38))) := by rw [u₁₄.gpr, x9₁₃]
    have b₁₄ := ((b₁₁.upd u₁₂ (by decide)).upd u₁₃ (by decide)).upd u₁₄ (by decide)
    refine wp_str (a := W σ + BitVec.ofNat 64 (64 * nb σ - 8)) ⟨by decide, by decide⟩
      (by rw [u₁₄.other _ (by decide), u₁₃.other _ (by decide), u₁₂.other _ (by decide), x12₁₁]; simp)
      (by rw [b₁₄.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁₅ u₁₅ => WP.block_nil ?_
    have hm₁₄ : t₁₄.mem = t₈.mem := by rw [u₁₄.mem, u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
    have hm₇ : t₇.mem = t₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
    have x9₇ : t₇.gpr .x9 = 0x80 := by rw [u₇.gpr]; rfl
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
  x20 : t.gpr .x20 = s.gpr .x20
  x24 : t.gpr .x24 = s.gpr .x24
  frame : Frame [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem

theorem LKeep.refl {s : State} (hb : Base σ s) : LKeep σ s s := ⟨hb, rfl, rfl, Frame.refl _ _⟩

theorem LKeep.upd {s t u : State} (h : LKeep σ s t) {d : Reg} {v : BitVec 64} (hu : Upd t u d v) (hd : d ∉ baseRegs)
    (h20 : d ≠ .x20) : LKeep σ s u :=
  ⟨h.base.upd hu hd, by rw [hu.other _ (Ne.symm h20), h.x20],
    by rw [hu.other _ (fun e => hd (e ▸ (by decide : Reg.x24 ∈ baseRegs))), h.x24], by rw [hu.mem]; exact h.frame⟩

theorem LKeep.store (hp : Thash4Pre sha2Fam 16 σ) {s t u : State} (h : LKeep σ s t) {d w : Nat} {v : BitVec w}
    (hd : (oSt ≤ d ∧ d + w / 8 ≤ oSt + 32) ∨ (oBuf ≤ d ∧ d + w / 8 ≤ oBuf + 640))
    (hu : Mupd t u (t.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : LKeep σ s u := by
  have hW := (dims hp).work_fit
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  refine ⟨h.base.store hp (by omega) hu, by rw [hu.gpr, h.x20], by rw [hu.gpr, h.x24], ?_⟩
  rw [hu.mem]
  rcases hd with hd | hd
  · exact h.frame.writeW (List.mem_cons_self ..) _ (Offset.contains _ hd.1 (by omega) (by omega))
  · exact h.frame.writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (Offset.contains _ hd.1 (by omega) (by omega))

theorem LKeep.trans {s t u : State} (h₁ : LKeep σ s t) (h₂ : LKeep σ t u) : LKeep σ s u :=
  ⟨h₂.base, by rw [h₂.x20, h₁.x20], by rw [h₂.x24, h₁.x24], h₁.frame.trans h₂.frame⟩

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
    (hm : Cont s.mem (W σ + BitVec.ofNat 64 oMid) f 32) : ∀ i ≤ 2, WP isa (.block ((List.range i).flatMap fun i =>
        [.ldrq .v16 .x19 (oMid + 16 * i), .strq .v16 .x19 (oSt + 16 * i)])) s
      (fun t => LKeep σ s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 oSt) f (16 * i) ∧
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
    refine Proof.MlKem.AArch64.wp_ldrq (a := W σ + BitVec.ofNat 64 (oMid + 16 * i)) ⟨by omega, by omega⟩ (by rw [hk.base.x19])
      (by rw [hk.base.rd, hk.base.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => ?_
    refine Proof.MlKem.AArch64.wp_strq (a := W σ + BitVec.ofNat 64 oSt + BitVec.ofNat 64 (16 * i)) ⟨by omega, by omega⟩
      (by rw [u₁.gpr, hk.base.x19, add_ofNat])
      (by rw [u₁.wr, hk.base.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega))
      fun t₂ u₂ => ?_
    have hk₁ : LKeep σ s t₁ := by
      have h := hk.base
      refine ⟨⟨by rw [u₁.rd, h.rd], by rw [u₁.wr, h.wr], by rw [u₁.sp, h.sp], by rw [u₁.gpr, h.x19],
        by rw [u₁.gpr, h.x21], by rw [u₁.gpr, h.x22], by rw [u₁.gpr, h.x23], by rw [u₁.gpr]; exact h.others,
        fun r hr => by rw [u₁.other r (by revert r; decide), h.vec r hr], by rw [u₁.mem]; exact h.saved,
        by rw [u₁.mem]; exact h.frame⟩, by rw [u₁.gpr, hk.x20], by rw [u₁.gpr, hk.x24], by rw [u₁.mem]; exact hk.frame⟩
    refine WP.block_nil ⟨hk₁.store hp (d := oSt + 16 * i) (w := 128) (v := t₁.v .v16)
        (.inl ⟨by omega, by omega⟩) (by
          rw [← add_ofNat]
          exact ⟨u₂.gpr, by simpa only [Mem.writeW, Nat.reduceDiv, Nat.reduceMul, BitVec.setWidth_eq] using u₂.mem,
            u₂.rd, u₂.wr, u₂.sp, u₂.v⟩), ?_, ?_⟩
    swap
    · rw [u₂.mem, u₁.mem]
      exact fr.write (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (W σ) (e := oSt) (d := oSt + 16 * i) (n := 16) (k := 32) (by omega)
          (by omega) (by omega))
    rw [u₂.mem, u₁.v, u₁.mem, show 16 * (i + 1) = 16 * i + 16 by omega]
    refine cont_write c (by omega) (by omega) (by omega) fun j hj _ => ?_
    rw [Mem.extractLsb'_read _ _ hj, add_ofNat, hk.work hp (q := oMid + 16 * i + j) (by omega) (by simp only [workLen]; omega),
      ← hm (16 * i + j) (by omega),
      add_ofNat, Nat.add_assoc]

/-- The ADRS bytes' indices are the specification's. -/
theorem adrsIdx_eq : Impl.SlhDsa.AArch64.Thash4Sha2.adrsIdx = Proof.SlhDsa.Thash4Sha2.adrsIdx := rfl

theorem tb_adrs (X : List Byte) {j : Nat} (hj : j < 22) :
    tb X j = X.getD (Impl.SlhDsa.AArch64.Thash4Sha2.adrsIdx j) 0 := by
  simp only [tb, hj, ↓reduceIte, adrsIdx_eq]

theorem adrsIdx_lt {j : Nat} (hj : j < 22) : Impl.SlhDsa.AArch64.Thash4Sha2.adrsIdx j < 48 := by
  simp only [Impl.SlhDsa.AArch64.Thash4Sha2.adrsIdx]; split <;> (try split) <;> (try split) <;> omega

theorem setWidth8 (x : Byte) : ((x.setWidth 64).setWidth 8) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

theorem adrsIdx_q1 : ∀ i < 8, Impl.SlhDsa.AArch64.Thash4Sha2.adrsIdx (1 + i) = 24 + i := by decide
theorem adrsIdx_w : ∀ i < 4, Impl.SlhDsa.AArch64.Thash4Sha2.adrsIdx (10 + i) = 36 + i := by decide
theorem adrsIdx_q2 : ∀ i < 8, Impl.SlhDsa.AArch64.Thash4Sha2.adrsIdx (14 + i) = 40 + i := by decide

theorem setWidth_32_64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- `ADRSᶜ` of lane `k` to `work[BUF]`. -/
theorem adrsC_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) {k : Nat} (hk4 : k < 4)
    (h20 : s.gpr .x20 = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j)) :
    WP isa (.block Impl.SlhDsa.AArch64.Thash4Sha2.adrsC) s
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
  unfold Impl.SlhDsa.AArch64.Thash4Sha2.adrsC
  -- byte 0
  refine wp_ldrb (a := laneP σ k + BitVec.ofNat 64 19) (by decide) (by rw [h20])
    (inL s (LKeep.refl hb) (by decide) (by decide)) fun t₁ u₁ => ?_
  have k₁ := (LKeep.refl hb).upd u₁ (by decide) (by decide)
  refine wp_strb (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 0) (by decide)
    (by rw [u₁.other _ (by decide), hb.x19, BitVec.add_zero]) (inW t₁ k₁ (by decide)) fun t₂ u₂ => ?_
  have k₂ := st k₁ (o := 0) (by decide) u₂
  have c₂ : Cont t₂.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 1 := by
    rw [u₂.mem, u₁.gpr, u₁.mem, setWidth8]
    exact cont_writeW8 (cont_zero _ _ _) (by omega) (by rw [tb_adrs _ (by decide), rd s (LKeep.refl hb) _ (by decide)]; rfl)
  have f₂ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₂.mem := by
    rw [u₂.mem, u₁.mem]; exact fw (Frame.refl _ _) _ (by decide)
  -- bytes 1–8
  refine wp_ldr (a := laneP σ k + BitVec.ofNat 64 24) ⟨by decide, by decide⟩
    (by rw [u₂.gpr, u₁.other _ (by decide), h20]) (inL t₂ k₂ (by decide) (by decide)) fun t₃ u₃ => ?_
  have k₃ := k₂.upd u₃ (by decide) (by decide)
  refine wp_addImm (by decide) fun t₄ u₄ => ?_
  have k₄ := k₃.upd u₄ (by decide) (by decide)
  refine wp_str (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 1) ⟨by decide, by decide⟩
    (by rw [u₄.gpr, u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.x19, BitVec.add_zero, add_ofNat])
    (inW t₄ k₄ (by decide)) fun t₅ u₅ => ?_
  have k₅ := st k₄ (o := 1) (by decide) u₅
  have c₅ : Cont t₅.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 9 := by
    rw [u₅.mem, u₄.other _ (by decide), u₃.gpr, u₄.mem, u₃.mem]
    refine cont_writeW64 c₂ (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW64 _ _ hi, add_ofNat, rd t₂ k₂ _ (by omega), tb_adrs _ (by omega), adrsIdx_q1 i hi]
  have f₅ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₅.mem := by
    rw [u₅.mem, u₄.mem, u₃.mem]; exact fw f₂ _ (by decide)
  -- byte 9
  refine wp_ldrb (a := laneP σ k + BitVec.ofNat 64 35) (by decide)
    (by rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h20])
    (inL t₅ k₅ (by decide) (by decide)) fun t₆ u₆ => ?_
  have k₆ := k₅.upd u₆ (by decide) (by decide)
  refine wp_strb (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 9) (by decide)
    (by rw [u₆.other _ (by decide), k₅.base.x19, add_ofNat]) (inW t₆ k₆ (by decide)) fun t₇ u₇ => ?_
  have k₇ := st k₆ (o := 9) (by decide) u₇
  have c₇ : Cont t₇.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 10 := by
    rw [u₇.mem, u₆.gpr, u₆.mem, setWidth8]
    exact cont_writeW8 c₅ (by omega) (by rw [tb_adrs _ (by decide), rd t₅ k₅ _ (by decide)]; rfl)
  have f₇ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₇.mem := by
    rw [u₇.mem, u₆.mem]; exact fw f₅ _ (by decide)
  -- bytes 10–13
  refine wp_ldrw (a := laneP σ k + BitVec.ofNat 64 36) ⟨by decide, by decide⟩
    (by rw [u₇.gpr, u₆.other _ (by decide), k₅.x20, h20]) (inL t₇ k₇ (by decide) (by decide)) fun t₈ u₈ => ?_
  have k₈ := k₇.upd u₈ (by decide) (by decide)
  refine wp_addImm (by decide) fun t₉ u₉ => ?_
  have k₉ := k₈.upd u₉ (by decide) (by decide)
  refine wp_strw (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 10) ⟨by decide, by decide⟩
    (by rw [u₉.gpr, u₈.other _ (by decide), k₇.base.x19, BitVec.add_zero, add_ofNat])
    (inW t₉ k₉ (by decide)) fun t₁₀ u₁₀ => ?_
  have k₁₀ := st k₉ (o := 10) (by decide) u₁₀
  have c₁₀ : Cont t₁₀.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 14 := by
    rw [u₁₀.mem, u₉.other _ (by decide), u₈.gpr, setWidth_32_64, u₉.mem, u₈.mem]
    refine cont_writeW32 c₇ (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW32 _ _ hi, add_ofNat, rd t₇ k₇ _ (by omega), tb_adrs _ (by omega), adrsIdx_w i hi]
  have f₁₀ : Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t₁₀.mem := by
    rw [u₁₀.mem, u₉.mem, u₈.mem]; exact fw f₇ _ (by decide)
  -- bytes 14–21
  refine wp_ldr (a := laneP σ k + BitVec.ofNat 64 40) ⟨by decide, by decide⟩
    (by rw [u₁₀.gpr, k₉.x20, h20]) (inL t₁₀ k₁₀ (by decide) (by decide)) fun t₁₁ u₁₁ => ?_
  have k₁₁ := k₁₀.upd u₁₁ (by decide) (by decide)
  refine wp_addImm (by decide) fun t₁₂ u₁₂ => ?_
  have k₁₂ := k₁₁.upd u₁₂ (by decide) (by decide)
  refine wp_str (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 14) ⟨by decide, by decide⟩
    (by rw [u₁₂.gpr, u₁₁.other _ (by decide), k₁₀.base.x19, BitVec.add_zero, add_ofNat])
    (inW t₁₂ k₁₂ (by decide)) fun t₁₃ u₁₃ => WP.block_nil ⟨st k₁₂ (o := 14) (by decide) u₁₃, ?_, ?_⟩
  · rw [u₁₃.mem, u₁₂.other _ (by decide), u₁₁.gpr, u₁₂.mem, u₁₁.mem]
    refine cont_writeW64 c₁₀ (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW64 _ _ hi, add_ofNat, rd t₁₀ k₁₀ _ (by omega), tb_adrs _ (by omega), adrsIdx_q2 i hi]
  · rw [u₁₃.mem, u₁₂.mem, u₁₁.mem]; exact fw f₁₀ _ (by decide)

theorem tb_msg (X : List Byte) {j : Nat} (h₁ : 22 ≤ j) (h₂ : j < X.length - 26) : tb X j = X.getD (26 + j) 0 := by
  simp only [tb]; rw [ite_eq_right (by omega), ite_eq_left h₂]

/-- `M`, a quadword at a time, to `work[BUF + 22]`. -/
theorem msgCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) {k : Nat} (hk4 : k < 4)
    (h20 : s.gpr .x20 = laneP σ k)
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
  have hlen : len σ < 2 ^ 64 := (σ.gpr .x2).isLt
  have hx2 : σ.gpr .x2 = BitVec.ofNat 64 (len σ) := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold msgCopy
  have hA : WP isa (.block [.subImm .x .x10 .x22 48, .lsr .x .x10 .x10 3, .addImm .x .x11 .x20 48,
      .addImm .x .x12 .x19 (oBuf + 22)]) s (fun t => LKeep σ s t ∧ t.gpr .x10 = BitVec.ofNat 64 ((len σ - 48) / 8) ∧
      t.gpr .x11 = laneP σ k + BitVec.ofNat 64 48 ∧ t.gpr .x12 = W σ + BitVec.ofNat 64 (oBuf + 22) ∧ t.mem = s.mem) :=
    wp_subImm (by decide) fun t₁ u₁ => wp_lsr (by decide) fun t₂ u₂ => wp_addImm (by decide) fun t₃ u₃ =>
      wp_addImm (by decide) fun t₄ u₄ => WP.block_nil (by
        refine ⟨(((((LKeep.refl hb).upd u₁ (by decide) (by decide)).upd u₂
          (by decide) (by decide)).upd u₃ (by decide) (by decide)).upd u₄ (by decide) (by decide)), ?_, ?_, ?_,
          by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]⟩
        · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, hb.x22, hx2,
            Proof.MdStream.AArch64.sub_ofNat (by omega)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h20]
        · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.x19])
  refine WP.seq (WP.mono hA fun t ht => ?_)
  obtain ⟨hk₀, x10, x11, x12, hm₀⟩ := ht
  have hN : 1 ≤ (len σ - 48) / 8 := by omega
  refine WP.mono (count_loop .x10 (N := (len σ - 48) / 8) hN (by omega)
    (P := fun i u => LKeep σ s u ∧ u.gpr .x11 = laneP σ k + BitVec.ofNat 64 (48 + 8 * i) ∧
      u.gpr .x12 = W σ + BitVec.ofNat 64 (oBuf + 22 + 8 * i) ∧ Cont u.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (22 + 8 * i) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem u.mem)
    ?_ ⟨hk₀, by rw [x11], by rw [x12], by rw [hm₀]; exact hc, by rw [hm₀]; exact Frame.refl _ _⟩ x10)
    fun u ⟨hku, _, _, cu, fu⟩ => ⟨hku, by rw [show len σ - 26 = 22 + 8 * ((len σ - 48) / 8) by omega]; exact cu, fu⟩
  intro i hi u ⟨hku, x11u, x12u, cu, fu⟩ x10u
  refine wp_ldr (a := laneP σ k + BitVec.ofNat 64 (48 + 8 * i)) ⟨by decide, by decide⟩ (by rw [x11u]; simp)
    (by rw [hku.base.rd, hku.base.wr]; exact rd_lane hp rfl hk4 (by omega) (by decide)) fun u₁ v₁ => ?_
  refine wp_str (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i)) ⟨by decide, by decide⟩
    (by rw [v₁.other _ (by decide), x12u, add_ofNat, add_ofNat]; congr 2; omega)
    (by rw [v₁.wr, hku.base.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun u₂ v₂ => ?_
  refine wp_addImm (by decide) fun u₃ v₃ => wp_addImm (by decide) fun u₄ v₄ => wp_subImm (by decide) fun u₅ v₅ =>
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
    exact (Proof.MdStream.AArch64.sub_ofNat (by omega)).trans (by congr 1)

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

theorem setWidth32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- The first four words of `work[ST]`, big-endian, to lane `k`'s output. -/
theorem out_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {t : State} (h20 : t.gpr .x20 = laneP σ k)
    (h19 : t.gpr .x19 = W σ) (hw : t.wr = σ.wr) (hr : t.rd = σ.rd) : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap fun i =>
        [.ldr .w .x9 .x19 (oSt + 4 * i), .rev32 .x9 .x9, .str .w .x9 .x20 (48 + 4 * i)])) t
      (fun u => (∀ r, r ≠ .x9 → u.gpr r = t.gpr r) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.sp = t.sp ∧ u.v = t.v ∧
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
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨g, r, w, sp, v, c, f⟩ => ?_)
    refine wp_ldrw (a := W σ + BitVec.ofNat 64 (oSt + 4 * i)) ⟨by omega, by omega⟩ (by rw [g _ (by decide), h19])
      (by rw [r, w, hr, hw]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun u₁ v₁ => ?_
    refine wp_rev32 fun u₂ v₂ => ?_
    refine wp_strw (a := laneP σ k + BitVec.ofNat 64 48 + BitVec.ofNat 64 (4 * i)) ⟨by omega, by omega⟩
      (by rw [v₂.other _ (by decide), v₁.other _ (by decide), g _ (by decide), h20, add_ofNat (laneP σ k) 48 (4 * i)])
      (by rw [v₂.wr, v₁.wr, w, hw, add_ofNat (laneP σ k) 48 (4 * i)]
          exact wr_lane hp rfl hk4 (by omega) (by omega)) fun u₃ v₃ => ?_
    refine WP.block_nil ⟨fun r' hr' => by rw [v₃.gpr, v₂.other _ hr', v₁.other _ hr', g _ hr'],
      by rw [v₃.rd, v₂.rd, v₁.rd, r], by rw [v₃.wr, v₂.wr, v₁.wr, w], by rw [v₃.sp, v₂.sp, v₁.sp, sp],
      by rw [v₃.vec, v₂.vec, v₁.vec, v], ?_, ?_⟩
    · rw [v₃.mem, v₂.gpr, v₁.gpr, v₂.mem, v₁.mem, setWidth32, setWidth32]
      refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [rev32_byte _ hj, outByte, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega, add_ofNat (W σ) oSt (4 * i)]
      congr 1
      refine Mem.readW_congr fun q hq => f _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr
      subst hr
      rw [laneP_off] at hc
      refine hp.lanes_work _ ((Offset.sub_base (σ.gpr .x0) (d := k * str σ + 48) (n := 16) (k := 4 * str σ)
        (by omega)) _ hc) ?_
      rw [add_ofNat (W σ) (oSt + 4 * i) q]
      exact Offset.contains_base (W σ) (d := oSt + 4 * i + q) (n := 1) (k := workLen) (by simp only [workLen]; omega)
        (by omega)
    · rw [v₃.mem, v₂.mem, v₁.mem]
      refine f.writeW (List.mem_singleton_self _) _ ?_
      rw [add_ofNat (laneP σ k) 48 (4 * i)]
      exact Offset.contains (laneP σ k) (d := 48 + 4 * i) (e := 48) (by omega) (by omega) (by omega)

end VG.Proof.SlhDsa.AArch64.Thash4Sha2
