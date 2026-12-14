module

public import VerifiedGarbage.Proof.SlhDsa.Thash4Sha2Spec
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.Bytes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block

/-!
# SLH-DSA on ARMv7: SHA2's `thash4`, the pieces of the code

The instructions `Thash4Sha2.thash4` uses that `Proof/Framework/Arm/Steps.lean`
does not step, what holds from the prologue to the epilogue (`Base`), and the
prologue (`pro_ok`), which saves the caller's registers, keeps the arguments
and stores the key's block and SHA-256's initial hash value. The bytes the
code has stored so far at `B` are those of a function `f` (`Cont`), as on
AArch64 (`Proof/SlhDsa/AArch64/Thash4Sha2Build.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4Sha2

open VG VG.Arm VG.Arm.Steps VG.Arm.RegUpd
open VG.Impl.SlhDsa.Arm.Thash4Sha2 (oBuf oKey oSt oMid oScr oSave saved save restore args keyBlock padding)
open VG.Impl.SlhDsa.Arm (copyWords zeroWords movI)
open VG.Proof.SlhDsa.Thash4Sha2 (nbOf tb)
open VG.Proof.SlhDsa.Arm (sha2Fam Thash4Pre thash4Changes workLen workUsed)

/-! ## Bytes in memory -/

/-- The `k` bytes at `B` are `f`'s. -/
def Cont (m : Mem) (B : Addr) (f : Nat → Byte) (k : Nat) : Prop :=
  ∀ j < k, m (B + BitVec.ofNat 64 j) = f j

theorem cont_zero (m : Mem) (B : Addr) (f : Nat → Byte) : Cont m B f 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem add_ofNat (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add32 (p : BitVec 32) (a b : Nat) : p + BitVec.ofNat 32 a + BitVec.ofNat 32 b = p + BitVec.ofNat 32 (a + b) := by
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

/-- Byte `i` of a word read. -/
theorem byte_readW32 (m : Mem) (a : Addr) {i : Nat} (hi : i < 4) :
    (m.readW a 32).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) :=
  (Mem.readW_byte m a hi).symm

/-- An offset of `p` outside a region at another offset. -/
theorem not_contains_off (p : Addr) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a < 2 ^ 64) (hq : q < 2 ^ 64)
    (hn : a + n ≤ 2 ^ 64) : ¬ (⟨p + BitVec.ofNat 64 a, n⟩ : Region).Contains (p + BitVec.ofNat 64 q) 1 := by
  simp only [Region.Contains]; rw [Offset.sub_toNat' p ha hq]; split <;> omega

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

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_lsr {d m : Reg} {n : Nat} (h : 1 ≤ n ∧ n ≤ 31)
    (k : ∀ s', Upd s s' d (s.gpr m >>> n) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.shifted m .lsr n) :: is)) s Q :=
  WP.cons (s' := s.setReg d (s.gpr m >>> n)) (by simp only [reduceExec, Op2.eval, h, and_self, ↓reduceIte,
    Option.map_some]) (k _ (Upd.setReg _ _ _))

theorem wp_lsl {d m : Reg} {n : Nat} (h : 1 ≤ n ∧ n ≤ 31)
    (k : ∀ s', Upd s s' d (s.gpr m <<< n) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.shifted m .lsl n) :: is)) s Q :=
  WP.cons (s' := s.setReg d (s.gpr m <<< n)) (by simp only [reduceExec, Op2.eval, h, and_self, ↓reduceIte,
    Option.map_some]) (k _ (Upd.setReg _ _ _))

/-- `add d, n, m, lsl #sh`. -/
theorem wp_addLsl {d n m : Reg} {sh : Nat} (h : 1 ≤ sh ∧ sh ≤ 31)
    (k : ∀ s', Upd s s' d (s.gpr n + s.gpr m <<< sh) → WP isa (.block is) s' Q) :
    WP isa (.block (.dp .add d n (.shifted m .lsl sh) :: is)) s Q :=
  WP.cons (s' := s.setReg d (s.gpr n + s.gpr m <<< sh)) (by simp only [reduceExec, Op2.eval, h, and_self,
    ↓reduceIte, Option.map_some]) (k _ (Upd.setReg _ _ _))

theorem wp_mvni {d : Reg} {v : BitVec 32} (h : encodable v = true)
    (k : ∀ s', Upd s s' d (~~~v) → WP isa (.block is) s' Q) : WP isa (.block (.mvn d (.imm v) :: is)) s Q :=
  WP.cons (s' := s.setReg d (~~~v)) (by simp only [reduceExec, Op2.eval, h, ↓reduceIte, Option.map_some])
    (k _ (Upd.setReg _ _ _))

theorem wp_movw {d : Reg} {v : BitVec 16}
    (k : ∀ s', Upd s s' d (v.setWidth 32) → WP isa (.block is) s' Q) : WP isa (.block (.movw d v :: is)) s Q :=
  WP.cons (s' := s.setReg d (v.setWidth 32)) (by simp only [reduceExec]) (k _ (Upd.setReg _ _ _))

theorem wp_movt {d : Reg} {v : BitVec 16}
    (k : ∀ s', Upd s s' d (v ++ (s.gpr d).extractLsb' 0 16 : BitVec 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movt d v :: is)) s Q :=
  WP.cons (s' := s.setReg d (v ++ (s.gpr d).extractLsb' 0 16 : BitVec 32)) (by simp only [reduceExec])
    (k _ (Upd.setReg _ _ _))

theorem wp_rev {d m : Reg} (k : ∀ s', Upd s s' d (rev (s.gpr m)) → WP isa (.block is) s' Q) :
    WP isa (.block (.rev d m :: is)) s Q :=
  WP.cons (s' := s.setReg d (rev (s.gpr m))) (by simp only [reduceExec]) (k _ (Upd.setReg _ _ _))

/-- `subs d, n, #v`. -/
theorem wp_subsi {d n : Reg} {v : BitVec 32} (h : encodable v = true)
    (k : ∀ s', UpdF s s' d (s.gpr n - v) (s.gpr n) v → WP isa (.block is) s' Q) :
    WP isa (.block (.subs d n (.imm v) :: is)) s Q :=
  WP.cons (s' := (subFlags s (s.gpr n) v).setReg d (s.gpr n - v))
    (by simp only [reduceExec, Op2.eval, h, ↓reduceIte, Option.map_some])
    (k _ ⟨gpr_setReg_self _ _ _, fun _ h => gpr_setReg_of_ne _ _ h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)

theorem wp_ldrb {t n : Reg} {off : Nat} {a : Addr} (ho : off < 4096)
    (ha : State.addr (s.gpr n + BitVec.ofNat 32 off) = a) (hin : InRegions (s.rd ++ s.wr) a 1)
    (k : ∀ s', Upd s s' t ((s.mem a).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.ldrb t n off :: is)) s Q := by
  subst ha
  exact WP.cons (s' := s.setReg t ((s.mem _).setWidth 32))
    (by simp only [reduceExec, ho, ite_true, State.load8, hin, Option.map_some]) (k _ (Upd.setReg _ _ _))

theorem wp_strb {t n : Reg} {off : Nat} {a : Addr} (ho : off < 4096)
    (ha : State.addr (s.gpr n + BitVec.ofNat 32 off) = a) (hout : InRegions s.wr a 1)
    (k : ∀ s', Mupd s s' (s.mem.writeW a ((s.gpr t).setWidth 8)) → WP isa (.block is) s' Q) :
    WP isa (.block (.strb t n off :: is)) s Q := by
  subst ha
  exact WP.cons (s' := { s with mem := s.mem.writeW _ ((s.gpr t).setWidth 8) })
    (by simp only [reduceExec, ho, ite_true, State.store8, hout]) (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem wp_mov' {d m : Reg} (k : ∀ s', Upd s s' d (s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.mov d m :: is)) s Q := wp_movr k

/-- A 32-bit constant, `movI`. -/
theorem movI_ok {d : Reg} {v : Nat} (hv : v < 2 ^ 32)
    (k : ∀ s', Upd s s' d (BitVec.ofNat 32 v) → WP isa (.block is) s' Q) :
    WP isa (.block (movI d v ++ is)) s Q := by
  unfold movI
  by_cases h₁ : encodable (BitVec.ofNat 32 v) = true
  · rw [ite_eq_left h₁]; exact wp_movi h₁ k
  rw [ite_eq_right h₁]
  by_cases h₂ : encodable (~~~BitVec.ofNat 32 v) = true
  · rw [ite_eq_left h₂]; exact wp_mvni h₂ fun s' u => k s' (by rwa [BitVec.not_not] at u)
  rw [ite_eq_right h₂]
  have hlo : ((BitVec.ofNat 32 v).extractLsb' 0 16).setWidth 32 = BitVec.ofNat 32 (v % 65536) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega
  by_cases h₃ : v / 65536 % 65536 = 0
  · rw [ite_eq_left h₃]
    exact wp_movw fun s' u => k s' (by
      rw [hlo, show v % 65536 = v by omega] at u; exact u)
  · rw [ite_eq_right h₃]
    refine wp_movw fun s₁ u₁ => wp_movt fun s₂ u₂ => k s₂ ?_
    have e : ((BitVec.ofNat 32 v).extractLsb' 16 16 ++ (s₁.gpr d).extractLsb' 0 16 : BitVec 32) = BitVec.ofNat 32 v := by
      rw [u₁.gpr]; exact movw_movt _
    exact ⟨by rw [u₂.gpr, e], fun r h => by rw [u₂.other r h, u₁.other r h], by rw [u₂.sp, u₁.sp],
      by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], by rw [u₂.syms, u₁.syms],
      by rw [u₂.z, u₁.z], by rw [u₂.c, u₁.c]⟩

end

/-! ## The entry state -/

section
variable (σ : State)

abbrev W : BitVec 32 := σ.gpr .r4
abbrev WA : Addr := State.addr (σ.gpr .r4)
abbrev str : Nat := (σ.gpr .r1).toNat
abbrev len : Nat := (σ.gpr .r2).toNat
abbrev cnt : Nat := (σ.gpr .r3).toNat
/-- Lane `k`'s address, as the code's registers hold it. -/
abbrev laneR (k : Nat) : BitVec 32 := σ.gpr .r0 + BitVec.ofNat 32 (k * str σ)
/-- Lane `k`'s address (`laneAt`). -/
abbrev laneP (k : Nat) : Addr := State.addr (σ.gpr .r0) + BitVec.ofNat 64 (k * str σ)
abbrev lanesR : Region := ⟨State.addr (σ.gpr .r0), 4 * str σ⟩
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
  lanes_fit : (σ.gpr .r0).toNat + 4 * str σ ≤ 2 ^ 32
  work_fit : (W σ).toNat + 1024 ≤ 2 ^ 32
  nb_lo : 1 ≤ nb σ
  nb_hi : nb σ ≤ 10
  nb_len : len σ ≤ 64 * nb σ + 17
  nb_len' : 64 * nb σ ≤ len σ + 46
  cnt_pos : 0 < cnt σ
  cnt_le : cnt σ ≤ 4

theorem dims (hp : Thash4Pre sha2Fam 16 σ) : Dims σ := by
  have h1 : 16 + 40 ≤ len σ := hp.len_ok.1
  have h2 : len σ ≤ 16 + 592 := hp.len_ok.2
  have h5 : 16 + 32 + 16 ≤ str σ := hp.out_fit
  have h8 : len σ % 8 = 0 := hp.len_mod
  refine ⟨by omega, by omega, h8, hp.len_le, by omega, hp.lanes_fit, hp.work_fit, ?_, ?_, ?_, ?_, hp.count_pos,
    hp.count_le⟩ <;> simp only [nb, nbOf] <;> omega

theorem kstr_le {k : Nat} (hk : k < 4) : k * str σ + str σ ≤ 4 * str σ := by
  have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ 4 by omega)
  rw [Nat.succ_mul] at this; exact this

/-- An address in `work`. -/
theorem addrW (hp : Thash4Pre sha2Fam 16 σ) {d : Nat} (h : d < 1024) :
    State.addr (W σ + BitVec.ofNat 32 d) = WA σ + BitVec.ofNat 64 d :=
  addr_add (by have := (dims hp).work_fit; omega)

/-- An address in lane `k`. -/
theorem addrL (hp : Thash4Pre sha2Fam 16 σ) {k o : Nat} (hk : k < 4) (ho : o < str σ) :
    State.addr (laneR σ k + BitVec.ofNat 32 o) = laneP σ k + BitVec.ofNat 64 o := by
  have := (dims hp).lanes_fit
  have := kstr_le (σ := σ) hk
  rw [laneR, add32, addr_add (by omega), add_ofNat]

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = State.addr (σ.gpr .r0) + BitVec.ofNat 64 (k * str σ + d) :=
  add_ofNat _ _ _

theorem laneR_zero : laneR σ 0 = σ.gpr .r0 := by simp [laneR]

theorem laneR_succ (k : Nat) : laneR σ (k + 1) = laneR σ k + σ.gpr .r1 := by
  simp only [laneR, str]
  rw [Nat.succ_mul, ← add32, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wr_work (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ 1024) :
    InRegions s.wr (WA σ + BitVec.ofNat 64 d) k :=
  ⟨⟨WA σ, workLen⟩, by rw [hw, hp.wr]; simp, Offset.contains_base _ h (by omega)⟩

theorem rw_work (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ 1024) :
    InRegions (s.rd ++ s.wr) (WA σ + BitVec.ofNat 64 d) k :=
  let ⟨r, hr, hc⟩ := wr_work hp hw h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem wr_lane (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < 4)
    (hd : d + w ≤ str σ) : InRegions s.wr (laneP σ k + BitVec.ofNat 64 d) w := by
  have := (dims hp).lanes_fit
  refine ⟨lanesR σ, by rw [hw, hp.wr]; simp, ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega) (by omega)

theorem rd_lane (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < 4)
    (hd : d + w ≤ str σ) : InRegions (s.rd ++ s.wr) (laneP σ k + BitVec.ofNat 64 d) w :=
  let ⟨r, hr, hc⟩ := wr_lane hp hw hk hd; ⟨r, List.mem_append_right _ hr, hc⟩

/-- Byte `j` of message `k`. -/
theorem msg_getD (k : Nat) {j : Nat} (hj : j < len σ) :
    (Proof.SlhDsa.Arm.msg σ k).getD j 0 = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  simp [Proof.SlhDsa.Arm.msg, Spec.Sha3.bytesAt, hj, Proof.SlhDsa.Arm.laneAt]

theorem length_msg (k : Nat) : (Proof.SlhDsa.Arm.msg σ k).length = len σ := by
  simp [Proof.SlhDsa.Arm.msg, Spec.Sha3.bytesAt]

theorem outAt_eq (k : Nat) : Proof.SlhDsa.Arm.outAt σ 16 k = laneP σ k + BitVec.ofNat 64 48 := rfl

/-- A byte of a lane is not in `work`'s first `a + n ≤ 1024` bytes from `a`. -/
theorem nc_lane_work (hp : Thash4Pre sha2Fam 16 σ) {k j : Nat} (hk : k < 4) (hj : j < str σ) {a n : Nat}
    (h : a + n ≤ 1024) : ¬ (⟨WA σ + BitVec.ofNat 64 a, n⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk
  intro hc
  have hin : (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) (by simp only [workLen]; omega) _ hc)

/-- A byte of `work` is not in lane `k`'s output. -/
theorem nc_work_out (hp : Thash4Pre sha2Fam 16 σ) {k q : Nat} (hk : k < 4) (hq : q < 1024) :
    ¬ (⟨laneP σ k + BitVec.ofNat 64 48, 16⟩ : Region).Contains (WA σ + BitVec.ofNat 64 q) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hW := hd.work_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk
  intro hc
  rw [laneP_off] at hc
  exact hp.lanes_work _ ((Offset.sub_base (State.addr (σ.gpr .r0)) (d := k * str σ + 48) (n := 16) (k := 4 * str σ)
    (by omega)) _ hc) (Offset.contains_base _ (by simp only [workLen]; omega) (by omega))

theorem nc_work_work (_hp : Thash4Pre sha2Fam 16 σ) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a + n ≤ 1024)
    (hq : q < 1024) : ¬ (⟨WA σ + BitVec.ofNat 64 a, n⟩ : Region).Contains (WA σ + BitVec.ofNat 64 q) 1 :=
  not_contains_off _ h (by omega) (by omega) (by omega)

theorem nc_lane_out (hp : Thash4Pre sha2Fam 16 σ) {k k' j : Nat} (hk : k < 4) (hk' : k' < 4) (hne : k' ≠ k)
    (hj : j < str σ) : ¬ (⟨laneP σ k' + BitVec.ofNat 64 48, 16⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk
  have h2' := kstr_le (σ := σ) hk'
  rw [laneP_off, laneP_off]
  refine not_contains_off _ ?_ (by omega) (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have := Nat.mul_le_mul_right (str σ) (show k' + 1 ≤ k by omega); rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ k' by omega); rw [Nat.succ_mul] at this; omega

/-- A byte of a lane, through a frame of `work`'s first `workUsed` bytes. -/
theorem lane_work (hp : Thash4Pre sha2Fam 16 σ) {m m' : Mem} (hf : Frame [⟨WA σ, workUsed⟩] m m') {k j : Nat}
    (hk : k < 4) (hj : j < str σ) : m' (laneP σ k + BitVec.ofNat 64 j) = m (laneP σ k + BitVec.ofNat 64 j) := by
  refine hf _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  have := nc_lane_work hp hk hj (a := 0) (n := workUsed) (by simp only [workUsed]; omega)
  simp only [BitVec.add_zero] at this
  exact this hc

/-! ## The invariant -/

/-- What holds from the prologue to the epilogue: the regions and the stack
pointer, `work`, `stride`, `len` and `nb` in `r4` and `r6`–`r8`, the
callee-saved registers the code does not use, the saved registers in
`work[SAVE]`, and the memory changed only where the contract lets it. -/
structure Base (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  r4 : s.gpr .r4 = W σ
  r6 : s.gpr .r6 = σ.gpr .r1
  r7 : s.gpr .r7 = σ.gpr .r2
  r8 : s.gpr .r8 = BitVec.ofNat 32 (nb σ)
  r10 : s.gpr .r10 = σ.gpr .r10
  r11 : s.gpr .r11 = σ.gpr .r11
  saved : ∀ i < 6, s.mem.readW (WA σ + BitVec.ofNat 64 (oSave + 4 * i)) 32 = σ.gpr (saved.getD i .r5)
  frame : Frame (thash4Changes 16 σ) σ.mem s.mem

/-- The registers `Base` names. -/
def baseRegs : List Reg := [.r4, .r6, .r7, .r8, .r10, .r11]

theorem Base.upd {s s' : State} (hb : Base σ s) {d : Reg} {v : BitVec 32} (u : Upd s s' d v) (hd : d ∉ baseRegs) :
    Base σ s' := by
  have g : ∀ r ∈ baseRegs, s'.gpr r = s.gpr r := fun r hr => u.other r fun h => hd (h ▸ hr)
  exact ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [g _ (by decide), hb.r4],
    by rw [g _ (by decide), hb.r6], by rw [g _ (by decide), hb.r7], by rw [g _ (by decide), hb.r8],
    by rw [g _ (by decide), hb.r10], by rw [g _ (by decide), hb.r11],
    by rw [u.mem]; exact hb.saved, by rw [u.mem]; exact hb.frame⟩

theorem Base.updF {s s' : State} (hb : Base σ s) {d : Reg} {v x y : BitVec 32} (u : UpdF s s' d v x y)
    (hd : d ∉ baseRegs) : Base σ s' := by
  have g : ∀ r ∈ baseRegs, s'.gpr r = s.gpr r := fun r hr => u.other r fun h => hd (h ▸ hr)
  exact ⟨by rw [u.fl.rd, hb.rd], by rw [u.fl.wr, hb.wr], by rw [u.fl.sp, hb.sp], by rw [g _ (by decide), hb.r4],
    by rw [g _ (by decide), hb.r6], by rw [g _ (by decide), hb.r7], by rw [g _ (by decide), hb.r8],
    by rw [g _ (by decide), hb.r10], by rw [g _ (by decide), hb.r11],
    by rw [u.fl.mem]; exact hb.saved, by rw [u.fl.mem]; exact hb.frame⟩

/-- A store to `work` before the saved registers. -/
theorem Base.store (hp : Thash4Pre sha2Fam 16 σ) {s s' : State} (hb : Base σ s) {d w : Nat} {v : BitVec w}
    (hd : d + w / 8 ≤ 880) (u : Mupd s s' (s.mem.writeW (WA σ + BitVec.ofNat 64 d) v)) : Base σ s' := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  refine ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [u.gpr, hb.r4],
    by rw [u.gpr, hb.r6], by rw [u.gpr, hb.r7], by rw [u.gpr, hb.r8], by rw [u.gpr, hb.r10], by rw [u.gpr, hb.r11],
    fun i hi => ?_, ?_⟩
  · rw [u.mem, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), hb.saved i hi]
  · rw [u.mem]
    exact hb.frame.writeW (r := ⟨State.addr (σ.gpr .r4), workUsed⟩) (List.mem_append_right _ (List.mem_cons_self ..)) _
      (Offset.contains_base _ (by simp only [workUsed]; omega) (by omega))

theorem frame_changes {m₀ m : Mem} (hf : Frame [⟨WA σ, workUsed⟩] m₀ m) :
    Frame (thash4Changes 16 σ) m₀ m :=
  hf.mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    simp [thash4Changes]

/-! ## The prologue -/

/-- What the prologue's parts keep: the regions and the stack pointer; and
memory changes only in `work`'s first `workUsed` bytes. -/
structure PKeep (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  frame : Frame [⟨WA σ, workUsed⟩] σ.mem s.mem

theorem PKeep.upd {s s' : State} {d : Reg} {v : BitVec 32} (h : PKeep σ s) (u : Upd s s' d v) : PKeep σ s' :=
  ⟨by rw [u.rd, h.rd], by rw [u.wr, h.wr], by rw [u.sp, h.sp], by rw [u.mem]; exact h.frame⟩

theorem frame_work_store (hp : Thash4Pre sha2Fam 16 σ) {m m' : Mem} (hf : Frame [⟨WA σ, workUsed⟩] m m') {d w : Nat}
    (hd : d + w / 8 ≤ workUsed) (v : BitVec w) :
    Frame [⟨WA σ, workUsed⟩] m (m'.writeW (WA σ + BitVec.ofNat 64 d) v) :=
  hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hd (by
    have := (dims hp).work_fit; simp only [workUsed] at hd; omega))

theorem PKeep.store (hp : Thash4Pre sha2Fam 16 σ) {s s' : State} (h : PKeep σ s) {d w : Nat} {v : BitVec w}
    (hd : d + w / 8 ≤ workUsed) (u : Mupd s s' (s.mem.writeW (WA σ + BitVec.ofNat 64 d) v)) : PKeep σ s' :=
  ⟨by rw [u.rd, h.rd], by rw [u.wr, h.wr], by rw [u.sp, h.sp], by rw [u.mem]; exact frame_work_store hp h.frame hd _⟩

theorem save_eq : save = (List.range 6).map fun i => .str (saved.getD i .r5) .r4 (oSave + 4 * i) := rfl

theorem save_ok (hp : Thash4Pre sha2Fam 16 σ) : ∀ i ≤ 6,
    WP isa (.block ((List.range i).map fun i => .str (saved.getD i .r5) .r4 (oSave + 4 * i))) σ
      (fun t => t.gpr = σ.gpr ∧ PKeep σ t ∧
        (∀ i' < i, t.mem.readW (WA σ + BitVec.ofNat 64 (oSave + 4 * i')) 32 = σ.gpr (saved.getD i' .r5))) := by
  have o : oSave = 880 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, ⟨rfl, rfl, rfl, Frame.refl _ _⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, k, b⟩ => ?_)
    refine wp_str (a := WA σ + BitVec.ofNat 64 (oSave + 4 * i)) (by omega) (by rw [g]; exact addrW hp (by omega))
      (by rw [k.wr]; exact wr_work hp rfl (by omega)) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨by rw [u₁.gpr, g], k.store hp (w := 32) (by simp only [workUsed]; omega) u₁, fun i' hi' => ?_⟩
    rw [u₁.mem, g]
    by_cases c : i' < i
    · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), b i' c]
    · obtain rfl : i' = i := by omega
      rw [Mem.readW_writeW_self32]

/-- The key's block: lane 0's first 16 bytes, then zeros. -/
abbrev keyB (σ : State) (j : Nat) : Byte := if j < 16 then σ.mem (laneP σ 0 + BitVec.ofNat 64 j) else 0

/-- The key's first 16 bytes, a word at a time. -/
theorem keyCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hk : PKeep σ s) (h4 : s.gpr .r4 = W σ)
    (h5 : s.gpr .r5 = σ.gpr .r0) : ∀ i ≤ 4, WP isa (.block (copyWords .r4 oKey .r5 0 i)) s
      (fun t => (∀ r, r ≠ .r12 → t.gpr r = s.gpr r) ∧ PKeep σ t ∧ Cont t.mem (WA σ + BitVec.ofNat 64 oKey) (keyB σ) (4 * i) ∧
        Frame [⟨WA σ + BitVec.ofNat 64 oKey, 64⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.str_lo
  have o : oKey = 640 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, hk, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    simp only [copyWords] at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, k, c, f⟩ => ?_)
    have e5 : t.gpr .r5 = laneR σ 0 := by rw [g _ (by decide), h5, laneR_zero]
    refine wp_ldr (a := laneP σ 0 + BitVec.ofNat 64 (0 + 4 * i)) (by omega) (by rw [e5]; exact addrL hp (by decide) (by omega))
      (by rw [k.rd, k.wr]; exact rd_lane hp rfl (by decide) (by omega)) fun t₁ u₁ => ?_
    refine wp_str (a := WA σ + BitVec.ofNat 64 oKey + BitVec.ofNat 64 (4 * i)) (by omega)
      (by rw [u₁.other _ (by decide), g _ (by decide), h4, add_ofNat]; exact addrW hp (by omega))
      (by rw [u₁.wr, k.wr, add_ofNat]; exact wr_work hp rfl (by omega)) fun t₂ u₂ => WP.block_nil ?_
    refine ⟨fun r hr => by rw [u₂.gpr, u₁.other r hr, g r hr],
      (k.upd u₁).store hp (d := oKey + 4 * i) (w := 32) (by simp only [workUsed]; omega) (by rw [← add_ofNat]; exact u₂),
      ?_, ?_⟩
    · rw [u₂.mem, u₁.gpr, u₁.mem, show 4 * (i + 1) = 4 * i + 4 by omega]
      refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [byte_readW32 _ _ hj, add_ofNat, lane_work hp k.frame (by decide) (by omega), keyB, ite_eq_left (by omega),
        Nat.zero_add]
    · rw [u₂.mem, u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (WA σ) (e := oKey) (d := oKey + 4 * i) (n := 32 / 8) (k := 64)
          (by omega) (by omega) (by omega))

/-- The zeros of the key's block. -/
theorem keyZeros_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hk : PKeep σ s) (h4 : s.gpr .r4 = W σ)
    (h12 : s.gpr .r12 = 0) (hc : Cont s.mem (WA σ + BitVec.ofNat 64 oKey) (keyB σ) 16) : ∀ i ≤ 12,
    WP isa (.block ((List.range i).map fun i => .str .r12 .r4 (oKey + 16 + 4 * i))) s
      (fun t => t.gpr = s.gpr ∧ PKeep σ t ∧ Cont t.mem (WA σ + BitVec.ofNat 64 oKey) (keyB σ) (16 + 4 * i) ∧
        Frame [⟨WA σ + BitVec.ofNat 64 oKey, 64⟩] s.mem t.mem) := by
  have hW := (dims hp).work_fit
  have o : oKey = 640 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, hk, hc, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, k, c, f⟩ => ?_)
    refine wp_str (a := WA σ + BitVec.ofNat 64 oKey + BitVec.ofNat 64 (16 + 4 * i)) (by omega)
      (by rw [g, h4, add_ofNat, ← Nat.add_assoc]; exact addrW hp (by omega))
      (by rw [k.wr, add_ofNat]; exact wr_work hp rfl (by omega)) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨by rw [u₁.gpr, g], k.store hp (d := oKey + (16 + 4 * i)) (w := 32) (by simp only [workUsed]; omega)
      (by rw [← add_ofNat]; exact u₁), ?_, ?_⟩
    · rw [u₁.mem, show 16 + 4 * (i + 1) = 16 + 4 * i + 4 by omega]
      refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [g, h12, keyB, ite_eq_right (by omega)]; simp
    · rw [u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (WA σ) (e := oKey) (d := oKey + (16 + 4 * i)) (n := 32 / 8) (k := 64)
          (by omega) (by omega) (by omega))

/-- SHA-256's initial hash value, as the code stores it. -/
theorem h0_word : ∀ i < 8, ∀ b < 4,
    (BitVec.ofNat 32 Spec.Sha256.H0[i]!.toNat).extractLsb' (8 * b) 8 = hvB Spec.Sha256.H0 (4 * i + b) := by
  decide

theorem h0_lt : ∀ i < 8, Spec.Sha256.H0[i]!.toNat < 2 ^ 32 := fun i _ => (Spec.Sha256.H0[i]!).isLt

/-- SHA-256's initial hash value. -/
theorem keyH0_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hk : PKeep σ s) (h4 : s.gpr .r4 = W σ) : ∀ i ≤ 8,
    WP isa (.block ((List.range i).flatMap fun i => movI .r12 Spec.Sha256.H0[i]!.toNat ++
      ([.str .r12 .r4 (oMid + 4 * i)] : List Instr))) s
      (fun t => (∀ r, r ≠ .r12 → t.gpr r = s.gpr r) ∧ PKeep σ t ∧
        Cont t.mem (WA σ + BitVec.ofNat 64 oMid) (hvB Spec.Sha256.H0) (4 * i) ∧
        Frame [⟨WA σ + BitVec.ofNat 64 oMid, 32⟩] s.mem t.mem) := by
  have hW := (dims hp).work_fit
  have o : oMid = 736 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, hk, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, k, c, f⟩ => ?_)
    refine movI_ok (h0_lt i (by omega)) fun t₁ u₁ => ?_
    refine wp_str (a := WA σ + BitVec.ofNat 64 oMid + BitVec.ofNat 64 (4 * i)) (by omega)
      (by rw [u₁.other _ (by decide), g _ (by decide), h4, add_ofNat]; exact addrW hp (by omega))
      (by rw [u₁.wr, k.wr, add_ofNat]; exact wr_work hp rfl (by omega)) fun t₂ u₂ => WP.block_nil ?_
    refine ⟨fun r hr => by rw [u₂.gpr, u₁.other r hr, g r hr],
      (k.upd u₁).store hp (d := oMid + 4 * i) (w := 32) (by simp only [workUsed]; omega) (by rw [← add_ofNat]; exact u₂),
      ?_, ?_⟩
    · rw [u₂.mem, u₁.mem, show 4 * (i + 1) = 4 * i + 4 by omega]
      refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [u₁.gpr, h0_word i (by omega) j hj]
    · rw [u₂.mem, u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (WA σ) (e := oMid) (d := oMid + 4 * i) (n := 32 / 8) (k := 32)
          (by omega) (by omega) (by omega))

/-- What the prologue leaves: `Base`, lane 0's address in `r5`, the count in
`r9`, the key's block at `work[KEY]` and SHA-256's initial hash value at
`work[MID]`, and memory changed only in `work`'s first `workUsed` bytes. -/
structure ProPost (σ : State) (t : State) : Prop where
  base : Base σ t
  r5 : t.gpr .r5 = σ.gpr .r0
  r9 : t.gpr .r9 = σ.gpr .r3
  key : Cont t.mem (WA σ + BitVec.ofNat 64 oKey) (keyB σ) 64
  h0 : Cont t.mem (WA σ + BitVec.ofNat 64 oMid) (hvB Spec.Sha256.H0) 32
  frame : Frame [⟨WA σ, workUsed⟩] σ.mem t.mem

theorem nb_eq (hp : Thash4Pre sha2Fam 16 σ) :
    (σ.gpr .r2 + 46) >>> 6 = BitVec.ofNat 32 (nb σ) := by
  have hl := (dims hp).len_hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [nb, nbOf, len] at hl ⊢
  rw [show (46 : BitVec 32).toNat = 46 from rfl]
  omega

theorem pro_ok (hp : Thash4Pre sha2Fam 16 σ) : WP isa (.block (save ++ args ++ keyBlock)) σ (ProPost σ) := by
  have hd := dims hp
  have hW := hd.work_fit
  rw [save_eq, List.append_assoc]
  refine WP.block_append (WP.mono (save_ok hp 6 (Nat.le_refl _)) fun t ⟨g, k, b⟩ => ?_)
  simp only [args, List.cons_append, List.nil_append]
  refine wp_mov' fun t₁ u₁ => wp_mov' fun t₂ u₂ => wp_mov' fun t₃ u₃ => wp_addi (by decide) fun t₄ u₄ =>
    wp_lsr (by decide) fun t₅ u₅ => wp_mov' fun t₆ u₆ => ?_
  have k₆ : PKeep σ t₆ := (((((k.upd u₁).upd u₂).upd u₃).upd u₄).upd u₅).upd u₆
  have hm₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have g₆ : ∀ r', r' ≠ .r5 → r' ≠ .r6 → r' ≠ .r7 → r' ≠ .r8 → r' ≠ .r9 → t₆.gpr r' = σ.gpr r' := fun r' a b c d e => by
    rw [u₆.other _ e, u₅.other _ d, u₄.other _ d, u₃.other _ c, u₂.other _ b, u₁.other _ a, g]
  have r4 : t₆.gpr .r4 = W σ := g₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 : t₆.gpr .r5 = σ.gpr .r0 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, g]
  have r6 : t₆.gpr .r6 = σ.gpr .r1 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.other _ (by decide), g]
  have r7 : t₆.gpr .r7 = σ.gpr .r2 := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), g]
  have r8 : t₆.gpr .r8 = BitVec.ofNat 32 (nb σ) := by
    rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), g, nb_eq hp]
  have r9 : t₆.gpr .r9 = σ.gpr .r3 := by rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g]
  unfold keyBlock
  rw [List.append_assoc]
  refine WP.block_append (WP.mono (keyCopy_ok hp k₆ r4 r5 4 (Nat.le_refl _)) fun t₇ ⟨g₇, k₇, c₇, f₇⟩ => ?_)
  simp only [zeroWords, List.cons_append]
  refine wp_movi (by decide) fun t₈ u₈ => ?_
  refine WP.block_append (WP.mono (keyZeros_ok hp (k₇.upd u₈) (by rw [u₈.other _ (by decide), g₇ _ (by decide), r4])
    (by rw [u₈.gpr]) (by rw [u₈.mem]; exact c₇) 12 (Nat.le_refl _)) fun t₉ ⟨g₉, k₉, c₉, f₉⟩ => ?_)
  refine WP.mono (keyH0_ok hp k₉ (by rw [g₉, u₈.other _ (by decide), g₇ _ (by decide), r4]) 8 (Nat.le_refl _))
    fun t₁₀ ⟨g₁₀, k₁₀, c₁₀, f₁₀⟩ => ?_
  have gg : ∀ r', r' ≠ .r12 → t₁₀.gpr r' = t₆.gpr r' := fun r' h => by
    rw [g₁₀ r' h, g₉, u₈.other _ h, g₇ r' h]
  have o₁ : oKey = 640 := rfl
  have o₂ : oMid = 736 := rfl
  have o₃ : oSave = 880 := rfl
  have F : Frame [⟨WA σ + BitVec.ofNat 64 oKey, 64⟩, ⟨WA σ + BitVec.ofNat 64 oMid, 32⟩] t₆.mem t₁₀.mem := by
    have e : t₈.mem = t₇.mem := u₈.mem
    exact ((f₇.trans (e ▸ f₉)).mono fun r hr => by simp at hr ⊢; exact .inl hr).trans
      (f₁₀.mono fun r hr => by simp at hr ⊢; exact .inr hr)
  have hsv : ∀ i < 6, t₁₀.mem.readW (WA σ + BitVec.ofNat 64 (oSave + 4 * i)) 32 = σ.gpr (saved.getD i .r5) := by
    intro i hi
    rw [← b i hi, ← hm₆]
    refine Mem.readW_congr fun j hj => F _ fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [add_ofNat] at hc
    rcases hr with rfl | rfl
    · exact not_contains_off (WA σ) (a := oKey) (n := 64) (q := oSave + 4 * i + j) (by omega) (by omega) (by omega)
        (by omega) hc
    · exact not_contains_off (WA σ) (a := oMid) (n := 32) (q := oSave + 4 * i + j) (by omega) (by omega) (by omega)
        (by omega) hc
  refine ⟨⟨k₁₀.rd, k₁₀.wr, k₁₀.sp, by rw [gg _ (by decide), r4], by rw [gg _ (by decide), r6],
    by rw [gg _ (by decide), r7], by rw [gg _ (by decide), r8],
    by rw [gg _ (by decide), g₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [gg _ (by decide), g₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)],
    hsv, frame_changes k₁₀.frame⟩, by rw [gg _ (by decide), r5], by rw [gg _ (by decide), r9], ?_, c₁₀, k₁₀.frame⟩
  intro j hj
  rw [← c₉ j hj]
  refine f₁₀ _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  rw [add_ofNat] at hc
  exact not_contains_off (WA σ) (a := oMid) (n := 32) (q := oKey + j) (by omega) (by omega) (by omega) (by omega) hc

/-! ## Loops on a counter that `subs` decrements -/

/-- A loop whose body ends with the flags of a count down to zero, after
`N` iterations. -/
theorem count_loop {body : Prog isa} {N : Nat} (hN : 1 ≤ N) {P : Nat → State → Prop}
    (hstep : ∀ i < N, ∀ t, P i t → WP isa body t (fun t' => P (i + 1) t' ∧ t'.z = decide (i + 1 = N)))
    {s : State} (h0 : P 0 s) : WP isa (.loop body .ne) s (P N) := by
  refine WP.loop (M := isa) (Q := P N) (fun (m : Nat) (t : State) => ∃ i, m = N - i ∧ i < N ∧ P i t) ?_ N s
    ⟨0, rfl, hN, h0⟩
  rintro m t ⟨i, rfl, hi, hP⟩
  refine WP.mono (hstep i hi t hP) fun t' ⟨h1, h2⟩ => ?_
  have ev : isa.eval .ne t' = some (!decide (i + 1 = N)) := by rw [← h2]; rfl
  by_cases e : i + 1 = N
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], _, by omega, i + 1, rfl, by omega, h1⟩

/-- The Z flag of `subs r, r, #1` on a count. -/
theorem z_sub1 {a : Nat} (h1 : 1 ≤ a) (h : a < 2 ^ 32) : (BitVec.ofNat 32 a - 1 == 0) = decide (a = 1) := by
  by_cases e : a = 1
  · subst e; rfl
  · simp only [e, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    simp at this
    omega

theorem sub1_ofNat {a : Nat} (h1 : 1 ≤ a) : BitVec.ofNat 32 a - 1 = BitVec.ofNat 32 (a - 1) := by
  conv => lhs; rw [show a = (a - 1) + 1 by omega, BitVec.ofNat_add]
  rw [show BitVec.ofNat 32 1 = 1 from rfl, BitVec.add_sub_cancel]

/-! ## The padding -/

/-- Byte `i` of a byte-reversed word. -/
theorem rev_byte (x : BitVec 32) {i : Nat} (hi : i < 4) :
    (rev x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (3 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  exact rev_bit x hi hj

/-- The bytes of the bit length, a 32-bit value, as 64-bit big-endian. -/
theorem len_byte {n : Nat} (hn : n < 2 ^ 32) {b : Nat} (hb : b < 8) :
    (BitVec.ofNat 64 n).extractLsb' (8 * b) 8 = if b < 4 then (BitVec.ofNat 32 n).extractLsb' (8 * b) 8 else 0 := by
  apply BitVec.eq_of_toNat_eq
  split
  · simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n) (by omega)]
  · simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have : 2 ^ 32 ≤ 2 ^ (8 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.div_eq_of_lt (by omega)]
    rfl

variable (σ) in
/-- The padding's bytes, from `len − 26` to the end of the blocks: `0x80`,
zeros, and the bit length `8·(len + 38)` big-endian. -/
def padB (j : Nat) : Byte :=
  if j = len σ - 26 then 0x80
  else if j < 64 * nb σ - 8 then 0
  else (BitVec.ofNat 64 (8 * (len σ + 38))).extractLsb' (8 * (64 * nb σ - 1 - j)) 8

/-- The blocks' padding is in place. -/
def PadOk (σ : State) (m : Mem) : Prop :=
  ∀ j, len σ - 26 ≤ j → j < 64 * nb σ → m (WA σ + BitVec.ofNat 64 (oBuf + j)) = padB σ j

/-- The bytes of `tail X` from `len − 26` on are the padding's. -/
theorem tb_padB {X : List Byte} (hX : X.length = len σ) (h48 : 48 ≤ len σ) {j : Nat} (h : len σ - 26 ≤ j) :
    tb X j = padB σ j := by
  simp only [tb, padB, hX, nb]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ofNat_shl (a n : Nat) (h : a * 2 ^ n < 2 ^ 32) : BitVec.ofNat 32 a <<< n = BitVec.ofNat 32 (a * 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have : a ≤ a * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt h]

theorem sub_ofNat32 (p : BitVec 32) {a b : Nat} (h : b ≤ a) :
    p + BitVec.ofNat 32 a - BitVec.ofNat 32 b = p + BitVec.ofNat 32 (a - b) := by
  rw [show BitVec.ofNat 32 a = BitVec.ofNat 32 (a - b) + BitVec.ofNat 32 b by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h], ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem r2_eq : σ.gpr .r2 = BitVec.ofNat 32 (len σ) := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The padding's zeroing loop. -/
theorem zeroLoop_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) (h12 : s.gpr .r12 = 0)
    (h0 : s.gpr .r0 = W σ) (h1 : s.gpr .r1 = BitVec.ofNat 32 (16 * nb σ)) :
    WP isa (.loop (.block [.str .r12 .r0 0, .dp .add .r0 .r0 (.imm 4), .subs .r1 .r1 (.imm 1)]) .ne) s
      (fun t => Base σ t ∧ t.gpr .r5 = s.gpr .r5 ∧ t.gpr .r9 = s.gpr .r9 ∧ Cont t.mem (WA σ) (fun _ => 0) (64 * nb σ) ∧
        Frame [⟨WA σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hn := hd.nb_hi
  have hn1 := hd.nb_lo
  have o : oBuf = 0 := rfl
  refine WP.mono (count_loop (N := 16 * nb σ) (by omega)
    (P := fun i t => Base σ t ∧ t.gpr .r5 = s.gpr .r5 ∧ t.gpr .r9 = s.gpr .r9 ∧ t.gpr .r12 = 0 ∧
      t.gpr .r0 = W σ + BitVec.ofNat 32 (4 * i) ∧ t.gpr .r1 = BitVec.ofNat 32 (16 * nb σ - i) ∧
      Cont t.mem (WA σ) (fun _ => 0) (4 * i) ∧ Frame [⟨WA σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) ?_
    ⟨hb, rfl, rfl, h12, by rw [h0]; simp, by rw [h1, Nat.sub_zero], cont_zero _ _ _, Frame.refl _ _⟩)
    fun t ⟨b, r5, r9, _, _, _, c, f⟩ => ⟨b, r5, r9, by rw [show 64 * nb σ = 4 * (16 * nb σ) by omega]; exact c, f⟩
  intro i hi t ⟨bt, r5, r9, r12, r0, r1, ct, ft⟩
  refine wp_str (a := WA σ + BitVec.ofNat 64 (4 * i)) (by decide) (by rw [r0, add32]; exact addrW hp (by omega))
    (by rw [bt.wr]; exact wr_work hp rfl (by omega)) fun t₄ u₄ => ?_
  refine wp_addi (by decide) fun t₅ u₅ => wp_subsi (by decide) fun t₆ u₆ => WP.block_nil ?_
  have b₄ := bt.store hp (w := 32) (d := 4 * i) (by omega) u₄
  refine ⟨⟨(b₄.upd u₅ (by decide)).updF u₆ (by decide), by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, r5],
    by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, r9],
    by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, r12], ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, r0, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, add32]; congr 2
  · rw [u₆.gpr, u₅.other _ (by decide), u₄.gpr, r1, sub1_ofNat (by omega)]; congr 1
  · rw [u₆.fl.mem, u₅.mem, u₄.mem, r12, show 4 * (i + 1) = 4 * i + 4 by omega]
    have := cont_writeW32 (m := t.mem) (B := WA σ) (f := fun _ => 0) (o := 4 * i) (k := 4 * i + 4) (v := 0) ct
      (by omega) (by omega) (by omega) fun _ _ _ => by simp
    simpa using this
  · rw [u₆.fl.mem, u₅.mem, u₄.mem]
    exact ft.writeW (List.mem_singleton_self _) _
      (by rw [o]; simp only [BitVec.add_zero]; exact Offset.contains_base _ (by omega) (by omega))
  · rw [u₆.fl.z, u₅.other _ (by decide), u₄.gpr, r1, z_sub1 (by omega) (by omega)]
    simp only [decide_eq_decide]; omega

theorem padding_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s) :
    WP isa padding s (fun t => Base σ t ∧ t.gpr .r5 = s.gpr .r5 ∧ t.gpr .r9 = s.gpr .r9 ∧ PadOk σ t.mem ∧
      Frame [⟨WA σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hn := hd.nb_hi
  have hn1 := hd.nb_lo
  have hl := hd.len_hi
  have hl' := hd.len_lo
  have hnl := hd.nb_len
  have o : oBuf = 0 := rfl
  unfold padding
  refine WP.seq (wp_movi (by decide) fun t₁ u₁ => wp_mov' fun t₂ u₂ => wp_lsl (by decide) fun t₃ u₃ => WP.block_nil ?_)
  have b₃ := ((hb.upd u₁ (by decide)).upd u₂ (by decide)).upd u₃ (by decide)
  refine WP.seq (WP.mono (zeroLoop_ok hp b₃ (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr])
    (by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.r4])
    (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hb.r8, ofNat_shl _ _ (by omega)]; congr 1; omega))
    fun t₄ ⟨b₄, r5₄, r9₄, c₄, f₄⟩ => ?_)
  have hlen : len σ < 2 ^ 32 := (σ.gpr .r2).isLt
  refine wp_addr fun t₅ u₅ => wp_subi (by decide) fun t₆ u₆ => wp_movi (by decide) fun t₇ u₇ => ?_
  have r0₆ : t₆.gpr .r0 = W σ + BitVec.ofNat 32 (len σ - 26) := by
    rw [u₆.gpr, u₅.gpr, b₄.r4, b₄.r7, r2_eq]
    exact sub_ofNat32 _ (by omega)
  have b₇ := ((b₄.upd u₅ (by decide)).upd u₆ (by decide)).upd u₇ (by decide)
  refine wp_strb (a := WA σ + BitVec.ofNat 64 (len σ - 26)) (by decide)
    (by rw [u₇.other _ (by decide), r0₆, add32]; exact addrW hp (by omega))
    (by rw [b₇.wr]; exact wr_work hp rfl (by omega)) fun t₈ u₈ => ?_
  have b₈ := b₇.store hp (w := 8) (d := len σ - 26) (by omega) u₈
  refine wp_addLsl (by decide) fun t₉ u₉ => wp_subi (by decide) fun t₁₀ u₁₀ => ?_
  have r0₁₀ : t₁₀.gpr .r0 = W σ + BitVec.ofNat 32 (64 * nb σ - 4) := by
    rw [u₁₀.gpr, u₉.gpr, b₈.r4, b₈.r8, ofNat_shl _ _ (by omega), show nb σ * 2 ^ 6 = 64 * nb σ by omega]
    exact sub_ofNat32 _ (by omega)
  have b₁₀ := (b₈.upd u₉ (by decide)).upd u₁₀ (by decide)
  refine wp_addi (by decide) fun t₁₁ u₁₁ => wp_lsl (by decide) fun t₁₂ u₁₂ => wp_rev fun t₁₃ u₁₃ => ?_
  have r12₁₃ : t₁₃.gpr .r12 = rev (BitVec.ofNat 32 (8 * (len σ + 38))) := by
    rw [u₁₃.gpr, u₁₂.gpr, u₁₁.gpr, b₁₀.r7, r2_eq, show (38 : BitVec 32) = BitVec.ofNat 32 38 from rfl,
      ← BitVec.ofNat_add, ofNat_shl _ _ (by omega), show (len σ + 38) * 2 ^ 3 = 8 * (len σ + 38) by omega]
  have b₁₃ := ((b₁₀.upd u₁₁ (by decide)).upd u₁₂ (by decide)).upd u₁₃ (by decide)
  refine wp_str (a := WA σ + BitVec.ofNat 64 (64 * nb σ - 4)) (by decide)
    (by rw [u₁₃.other _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), r0₁₀, add32]
        exact addrW hp (by omega))
    (by rw [b₁₃.wr]; exact wr_work hp rfl (by omega)) fun t₁₄ u₁₄ => WP.block_nil ?_
  have hm₁₃ : t₁₃.mem = t₈.mem := by rw [u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
  have hm₇ : t₇.mem = t₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have r12₇ : t₇.gpr .r12 = 0x80 := u₇.gpr
  refine ⟨b₁₃.store hp (w := 32) (d := 64 * nb σ - 4) (by omega) u₁₄, ?_, ?_, fun j h₁ h₂ => ?_, ?_⟩
  · rw [u₁₄.gpr, u₁₃.other _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
      u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), r5₄,
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₁₄.gpr, u₁₃.other _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide),
      u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), r9₄,
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₁₄.mem, hm₁₃, u₈.mem, hm₇, r12₁₃, r12₇, o, Nat.zero_add]
    simp only [Mem.writeW]
    rw [write_off _ _ _ (by omega) (by omega), write_off _ _ _ (by omega) (by omega)]
    simp only [padB]
    by_cases e₁ : j = len σ - 26
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left e₁, show j - (len σ - 26) = 0 by omega,
        Nat.mul_zero]; decide
    · rw [ite_eq_right e₁, ite_eq_right (by omega : ¬ (len σ - 26 ≤ j ∧ j < len σ - 26 + 8 / 8))]
      have hb8 : 64 * nb σ - 1 - j < 8 ∨ j < 64 * nb σ - 8 := by omega
      by_cases e₂ : j < 64 * nb σ - 4
      · rw [ite_eq_right (by omega)]
        have hc := c₄ j (by omega)
        by_cases e₃ : j < 64 * nb σ - 8
        · rw [ite_eq_left e₃]; exact hc
        · rw [ite_eq_right e₃, len_byte (by omega) (by omega), ite_eq_right (by omega)]; exact hc
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), len_byte (by omega) (by omega), ite_eq_left (by omega)]
        have := rev_byte (BitVec.ofNat 32 (8 * (len σ + 38))) (i := j - (64 * nb σ - 4)) (by omega)
        rw [← show (64 * nb σ - 1 - j) = 3 - (j - (64 * nb σ - 4)) by omega] at this
        rw [← this]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [hb]
  · have hm₃ : t₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
    rw [u₁₄.mem, hm₁₃, u₈.mem, hm₇, ← hm₃]
    refine (f₄.writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_
    · rw [o]; simp only [BitVec.add_zero]; exact Offset.contains_base _ (by omega) (by omega)
    · rw [o]; simp only [BitVec.add_zero]; exact Offset.contains_base _ (by omega) (by omega)

end VG.Proof.SlhDsa.Arm.Thash4Sha2
