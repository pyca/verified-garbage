module

-- separate module: the prologue, padding and a lane's parts build in parallel with the literals (`Thash4Sha2Lit`)

public import VerifiedGarbage.Proof.SlhDsa.Thash4Sha2Spec
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
public import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Sha256.Stream

/-!
# SLH-DSA on RISC-V: SHA2's `thash`, the pieces of the code

As AArch64's (`Proof/SlhDsa/AArch64/Thash4Sha2Build.lean`), for the RISC-V
code (`Impl/SlhDsa/RISCV64/Thash4Sha2.lean`) of `L` lanes: what holds from
the prologue to the epilogue (`Base`), and the straight-line pieces and loops
of the code: the prologue (`pro_ok`), which saves the registers; the padding
of the blocks (`padding_ok`); a lane's hash value and blocks (`midCopy_ok`,
`adrsC_ok`, `msgCopy_ok`), after which the blocks hold the bytes of `tail X`
(`tb X`, `Proof/SlhDsa/Thash4Sha2Spec.lean`); and its output (`out_ok`). The
bytes the code has stored so far at `B` are those of a function `f`
(`Cont`). Unlike AArch64's, the code does not compute the hash value after
the key's block: it reads it from `work[MID]` (`Thash4Fam.Ready`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Thash4Sha2

open VG VG.RISCV64 VG.RISCV64.Steps
open VG.Impl.SlhDsa.RISCV64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.SlhDsa.RISCV64 (sha2Fam Thash4Pre thash4Changes msg outAt workLen workUsed t4Stack key)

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

theorem cont_writeW16 {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {v : BitVec 16}
    (hc : Cont m B f o) (hfit : o + 2 < 2 ^ 64)
    (hv : ∀ i < 2, v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f (o + 2) :=
  cont_write (w := 2) (v := v.setWidth (8 * (16 / 8))) hc (by omega) (by omega) hfit fun i hi _ => by
    rw [← hv i hi]; rfl

theorem cont_writeW8 {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {v : BitVec 8}
    (hc : Cont m B f o) (hfit : o + 1 < 2 ^ 64) (hv : v = f o) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f (o + 1) :=
  cont_write (w := 1) (v := v.setWidth (8 * (8 / 8))) hc (by omega) (by omega) hfit fun i hi _ => by
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; rw [← hv]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj]

/-- A run of bytes written at `B + o`, after `f`'s first `o` bytes. -/
theorem cont_writeBytes {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {xs : List Byte}
    (hc : Cont m B f o) (hfit : o + xs.length < 2 ^ 64) (hv : ∀ i < xs.length, xs.getD i 0 = f (o + i)) :
    Cont (WriteBytes.writeBytes m (B + BitVec.ofNat 64 o) xs) B f (o + xs.length) := by
  intro j hj
  simp only [WriteBytes.writeBytes]
  rw [Offset.sub_toNat' B (d := o) (e := j) (by omega) (by omega)]
  by_cases h : o ≤ j
  · rw [ite_eq_left h, ite_eq_left (by omega), hv (j - o) (by omega), show o + (j - o) = j by omega]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    exact hc j (by omega)

/-- A byte through `writeBytes` at an offset. -/
theorem writeBytes_off (m : Mem) (p : Addr) {o j : Nat} (xs : List Byte) (ho : o + xs.length < 2 ^ 64)
    (hj : j < 2 ^ 64) :
    WriteBytes.writeBytes m (p + BitVec.ofNat 64 o) xs (p + BitVec.ofNat 64 j) =
      if o ≤ j ∧ j < o + xs.length then xs.getD (j - o) 0 else m (p + BitVec.ofNat 64 j) := by
  simp only [WriteBytes.writeBytes]
  rw [Offset.sub_toNat' p (by omega) hj]
  by_cases h : o ≤ j
  · rw [ite_eq_left h]
    by_cases h' : j < o + xs.length
    · rw [ite_eq_left (by omega), ite_eq_left ⟨h, h'⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A byte within `n` bytes of `p + o` is within a region at `p + e` that holds them. -/
theorem contains_of_sub {p x : Addr} {o n e k : Nat} (h : (x - (p + BitVec.ofNat 64 o)).toNat < n) (h1 : e ≤ o)
    (h2 : o + n ≤ e + k) (h3 : e + k < 2 ^ 64) : (⟨p + BitVec.ofNat 64 e, k⟩ : Region).Contains x 1 := by
  have hx : x = p + BitVec.ofNat 64 (o + (x - (p + BitVec.ofNat 64 o)).toNat) := by
    rw [← add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (p + _), BitVec.sub_add_cancel]
  rw [hx]; exact Offset.contains p (by omega) (by omega) h3

/-- Byte `i` of a doubleword or a word read. -/
theorem byte_readW64 (m : Mem) (a : Addr) {i : Nat} (hi : i < 8) :
    (m.readW a 64).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 8) hi]
  simp only [Mem.readW]
  rfl

/-- An offset of `p` outside a region at another offset. -/
theorem not_contains_off (p : Addr) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a < 2 ^ 64) (hq : q < 2 ^ 64)
    (hn : a + n ≤ 2 ^ 64) : ¬ (⟨p + BitVec.ofNat 64 a, n⟩ : Region).Contains (p + BitVec.ofNat 64 q) 1 := by
  simp only [Region.Contains]; rw [Offset.sub_toNat' p ha hq]; split <;> omega

theorem toNat_off {p : Addr} {d : Nat} (h : p.toNat + d < 2 ^ 64) : (p + BitVec.ofNat 64 d).toNat = p.toNat + d := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt h]

theorem al_off {p : Addr} {d a : Nat} (h : p.toNat + d < 2 ^ 64) (hp : p.toNat % a = 0) (hd : d % a = 0) :
    (p + BitVec.ofNat 64 d).toNat % a = 0 := by
  rw [toNat_off h, Nat.add_mod, hp, hd]; simp

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `sh t, off(n)`. -/
theorem wp_sh {t n : Reg} {off : Nat} {a : Addr} (ho : off < 2048)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hal : a.toNat % 2 = 0) (hout : InRegions s.wr a 2)
    (k : ∀ s', Mupd s s' (s.mem.writeW a ((s.gpr t).setWidth 16)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store .h t n off :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a ((s.gpr t).setWidth 16) }) ?_
    (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)
  subst ha
  simp only [exec, addr_eq (bytes := 2) ho hal, Option.bind_some, State.store, Width.bytes, hout,
    ite_true, Mem.writeW]
  rfl

end

/-! ## The entry state -/

section
variable (σ : State)

abbrev W : Addr := σ.gpr .a4
abbrev str : Nat := (σ.gpr .a1).toNat
abbrev len : Nat := (σ.gpr .a2).toNat
abbrev laneP (k : Nat) : Addr := σ.gpr .a0 + BitVec.ofNat 64 (k * str σ)
abbrev nb : Nat := nbOf (len σ)

end

variable {σ : State} {L : Nat}

/-- The sizes. -/
structure Dims (L : Nat) (σ : State) : Prop where
  len_lo : 56 ≤ len σ
  len_hi : len σ ≤ 608
  len8 : len σ % 8 = 0
  len_str : len σ ≤ str σ
  str_lo : 64 ≤ str σ
  lanes_fit : (σ.gpr .a0).toNat + L * str σ ≤ 2 ^ 64
  work_fit : (W σ).toNat + workLen ≤ 2 ^ 64
  nb_lo : 1 ≤ nb σ
  nb_hi : nb σ ≤ 10
  nb_len : len σ ≤ 64 * nb σ + 17
  nb_len' : 64 * nb σ ≤ len σ + 46
  in_al : (σ.gpr .a0).toNat % 8 = 0
  str_al : str σ % 8 = 0
  w_al : (W σ).toNat % 8 = 0

theorem dims (hp : Thash4Pre sha2Fam L 16 σ) : Dims L σ := by
  have h1 : 16 + 40 ≤ len σ := hp.len_ok.1
  have h2 : len σ ≤ 16 + 592 := hp.len_ok.2
  have h5 : 16 + 32 + 16 ≤ str σ := hp.out_fit
  have h8 : len σ % 8 = 0 := hp.len_mod
  refine ⟨by omega, by omega, h8, hp.len_le, by omega, hp.lanes_fit, hp.work_fit, ?_, ?_, ?_, ?_, hp.in_al,
    hp.stride_al, hp.work_al⟩ <;> simp only [nb, nbOf] <;> omega

theorem wr_work (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions s.wr (W σ + BitVec.ofNat 64 d) k :=
  ⟨⟨W σ, workLen⟩, by rw [hw, hp.wr]; simp, Offset.contains_base _ h (by simp [workLen] at h ⊢; omega)⟩

theorem rw_work (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions (s.rd ++ s.wr) (W σ + BitVec.ofNat 64 d) k :=
  let ⟨r, hr, hc⟩ := wr_work hp hw h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem w_al_off (hp : Thash4Pre sha2Fam L 16 σ) {d a : Nat} (hd : d < workLen) (ha : 8 % a = 0) (hda : d % a = 0) :
    (W σ + BitVec.ofNat 64 d).toNat % a = 0 := by
  have h := dims hp
  have hw := h.work_fit
  have hw8 := h.w_al
  simp only [workLen] at hw hd
  refine al_off (by omega) ?_ hda
  rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ha), hw8, Nat.zero_mod]

theorem kstr_le {k : Nat} (hk : k < L) : k * str σ + str σ ≤ L * str σ := by
  have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ L by omega)
  rw [Nat.succ_mul] at this; exact this

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = σ.gpr .a0 + BitVec.ofNat 64 (k * str σ + d) :=
  add_ofNat _ _ _

theorem wr_lane (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < L)
    (hd : d + w ≤ str σ) (hw0 : 0 < w) : InRegions s.wr (laneP σ k + BitVec.ofNat 64 d) w := by
  have := (dims hp).lanes_fit
  refine ⟨⟨σ.gpr .a0, L * str σ⟩, by rw [hw, hp.wr]; simp, ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega) (by omega)

theorem rd_lane (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < L)
    (hd : d + w ≤ str σ) (hw0 : 0 < w) : InRegions (s.rd ++ s.wr) (laneP σ k + BitVec.ofNat 64 d) w :=
  let ⟨r, hr, hc⟩ := wr_lane hp hw hk hd hw0; ⟨r, List.mem_append_right _ hr, hc⟩

theorem lane_al (hp : Thash4Pre sha2Fam L 16 σ) {k d : Nat} (hk : k < L) (hd : d + 8 ≤ str σ) (hd8 : d % 8 = 0) :
    (laneP σ k + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have h := dims hp
  have := h.lanes_fit
  have h2 := kstr_le (σ := σ) hk
  have hk8 : k * str σ % 8 = 0 := by rw [Nat.mul_mod, h.str_al]; simp
  rw [laneP_off]
  exact al_off (by omega) h.in_al (by omega)

/-- Byte `j` of message `k`. -/
theorem msg_getD (k : Nat) {j : Nat} (hj : j < len σ) :
    (msg σ k).getD j 0 = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  simp [msg, Spec.Sha3.bytesAt, hj]

theorem length_msg (k : Nat) : (msg σ k).length = len σ := by simp [msg, Spec.Sha3.bytesAt]

theorem outAt_eq (hp : Thash4Pre sha2Fam L 16 σ) (k : Nat) : outAt σ k = laneP σ k + BitVec.ofNat 64 48 := by
  simp only [outAt, hp.out_eq, laneP, str]
  rw [add_ofNat, add_ofNat, Nat.add_comm]

theorem laneP_succ (k : Nat) : laneP σ (k + 1) = laneP σ k + σ.gpr .a1 := by
  simp only [laneP, str]
  rw [Nat.succ_mul, ← add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The invariant -/

/-- The callee-saved registers the code does not use. -/
def others : List Reg := [.s0, .s1, .s7, .s8, .s9, .s10, .s11]

/-- What holds from the prologue to the epilogue: the regions and the stack
pointer, `work`, `stride`, `len` and `nb` in `s2` and `s4`–`s6`, the
callee-saved registers the code does not use, the saved registers in
`work[SAVE]`, and the memory changed only within `work`'s first `workUsed`
bytes and the outputs. -/
structure Base (L : Nat) (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  s2 : s.gpr .s2 = W σ
  s4 : s.gpr .s4 = σ.gpr .a1
  s5 : s.gpr .s5 = σ.gpr .a2
  s6 : s.gpr .s6 = BitVec.ofNat 64 (nb σ)
  others : ∀ r ∈ others, s.gpr r = σ.gpr r
  saved : ∀ i < 6, s.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .s2)
  frame : Frame (thash4Changes L 16 σ) σ.mem s.mem

/-- The registers `Base` names. -/
def baseRegs : List Reg := [.s2, .s4, .s5, .s6, .s0, .s1, .s7, .s8, .s9, .s10, .s11]

theorem Base.upd {s s' : State} (hb : Base L σ s) {d : Reg} {v : BitVec 64} (u : Upd s s' d v) (hd : d ∉ baseRegs) :
    Base L σ s' := by
  have g : ∀ r ∈ baseRegs, s'.gpr r = s.gpr r := fun r hr => u.other r fun h => hd (h ▸ hr)
  exact ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [g _ (by decide), hb.s2],
    by rw [g _ (by decide), hb.s4], by rw [g _ (by decide), hb.s5], by rw [g _ (by decide), hb.s6],
    fun r hr => by rw [g r (by revert r; decide), hb.others r hr],
    by rw [u.mem]; exact hb.saved, by rw [u.mem]; exact hb.frame⟩

/-- A store to `work` before the saved registers. -/
theorem Base.store (hp : Thash4Pre sha2Fam L 16 σ) {s s' : State} (hb : Base L σ s) {d w : Nat} {v : BitVec w}
    (hd : d + w / 8 ≤ 848) (u : Mupd s s' (s.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : Base L σ s' := by
  have hW := (dims hp).work_fit
  have o : oSave = 848 := rfl
  refine ⟨by rw [u.rd, hb.rd], by rw [u.wr, hb.wr], by rw [u.sp, hb.sp], by rw [u.gpr, hb.s2],
    by rw [u.gpr, hb.s4], by rw [u.gpr, hb.s5], by rw [u.gpr, hb.s6], fun r hr => by rw [u.gpr, hb.others r hr],
    fun i hi => ?_, ?_⟩
  · simp only [workLen] at hW
    rw [u.mem, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), hb.saved i hi]
  · rw [u.mem]
    exact hb.frame.writeW (r := ⟨σ.gpr .a4, workUsed⟩)
      (List.mem_append_right _ (List.mem_cons_self ..)) _
      (Offset.contains_base _ (by simp only [workUsed]; omega) (by simp only [workLen] at hW; omega))

theorem frame_changes {m₀ m : Mem} (hf : Frame [⟨W σ, workUsed⟩] m₀ m) :
    Frame (thash4Changes L 16 σ) m₀ m :=
  hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨σ.gpr .a4, workUsed⟩, by simp [thash4Changes], fun _ h => h⟩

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

theorem save_ok (hp : Thash4Pre sha2Fam L 16 σ) : ∀ i ≤ 6,
    WP isa (.block ((List.range i).map fun i => .store .d (saved.getD i .s2) .a4 (oSave + 8 * i))) σ
      (fun t => t.gpr = σ.gpr ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧ t.sp = σ.sp ∧
        (∀ i' < i, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i')) 64 = σ.gpr (saved.getD i' .s2)) ∧
        Frame [⟨W σ, workUsed⟩] σ.mem t.mem) := by
  have hW := (dims hp).work_fit
  simp only [workLen] at hW
  have o : oSave = 848 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, r, w, sp, b, f⟩ => ?_)
    refine wp_sd (a := W σ + BitVec.ofNat 64 (oSave + 8 * i)) (by omega) (by rw [g])
      (w_al_off hp (by simp only [workLen]; omega) (by decide) (by omega))
      (by rw [w]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨by rw [u₁.gpr, g], by rw [u₁.rd, r], by rw [u₁.wr, w], by rw [u₁.sp, sp], fun i' hi' => ?_, ?_⟩
    · rw [u₁.mem, g]
      by_cases c : i' < i
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), b i' c]
      · obtain rfl : i' = i := by omega
        rw [Mem.readW_writeW_self64]
    · rw [u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by simp only [workUsed]; omega) (by omega))

/-- What the prologue leaves: `Base`, lane 0's address in `s3`, and memory
changed only in `work`'s first `workUsed` bytes. -/
structure ProPost (L : Nat) (σ : State) (t : State) : Prop where
  base : Base L σ t
  s3 : t.gpr .s3 = laneP σ 0
  frame : Frame [⟨W σ, workUsed⟩] σ.mem t.mem

theorem pro_ok (hp : Thash4Pre sha2Fam L 16 σ) : WP isa (.block (save ++ args)) σ (ProPost L σ) := by
  have hd := dims hp
  have hl := hd.len_hi
  rw [show save = (List.range 6).map fun i => .store .d (saved.getD i .s2) .a4 (oSave + 8 * i) from rfl]
  refine WP.block_append (WP.mono (save_ok hp 6 (Nat.le_refl _)) fun t ⟨g, r, w, sp, b, f⟩ => ?_)
  simp only [args, mov]
  refine wp_mv fun t₁ u₁ => wp_mv fun t₂ u₂ => wp_mv fun t₃ u₃ => wp_mv fun t₄ u₄ =>
    wp_addi (by decide) fun t₅ u₅ => wp_srl (by decide) fun t₆ u₆ => WP.block_nil ?_
  have hm₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have s2 : t₆.gpr .s2 = W σ := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, g]
  refine ⟨⟨by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r], by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w],
    by rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, sp], s2, ?_, ?_, ?_, fun r' hr' => ?_,
    by rw [hm₆]; exact b, by rw [hm₆]; exact frame_changes f⟩, ?_, by rw [hm₆]; exact f⟩
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), g]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), g]
  · rw [u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [nb, nbOf, len] at hl ⊢; omega
  · have : r' ≠ .s2 ∧ r' ≠ .s3 ∧ r' ≠ .s4 ∧ r' ≠ .s5 ∧ r' ≠ .s6 := by revert r'; decide
    rw [u₆.other _ this.2.2.2.2, u₅.other _ this.2.2.2.2, u₄.other _ this.2.2.2.1, u₃.other _ this.2.2.1,
      u₂.other _ this.2.1, u₁.other _ this.1, g]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.other _ (by decide), g]
    simp [laneP]

/-! ## Loops on a counter in `t2` -/

theorem count_loop {body : Prog isa} {N : Nat} (hN : 1 ≤ N) (hN64 : N < 2 ^ 64) {P : Nat → State → Prop}
    (hstep : ∀ i < N, ∀ t, P i t → t.gpr .t2 = BitVec.ofNat 64 (N - i) →
      WP isa body t (fun t' => P (i + 1) t' ∧ t'.gpr .t2 = BitVec.ofNat 64 (N - (i + 1))))
    {s : State} (h0 : P 0 s) (hx : s.gpr .t2 = BitVec.ofNat 64 N) : WP isa (.loop body (.nonzero .t2)) s (P N) := by
  refine WP.loop (M := isa) (Q := P N)
    (fun (m : Nat) (t : State) => ∃ i, m = N - i ∧ i < N ∧ P i t ∧ t.gpr .t2 = BitVec.ofNat 64 (N - i)) ?_ N s
    ⟨0, rfl, hN, h0, by rw [hx, Nat.sub_zero]⟩
  rintro m t ⟨i, rfl, hi, hP, hx'⟩
  refine WP.mono (hstep i hi t hP hx') fun t' ⟨h1, h2⟩ => ?_
  have ev : isa.eval (.nonzero .t2) t' = some (decide (N - (i + 1) ≠ 0)) :=
    eval_nonzero_ofNat t' .t2 (by omega) h2
  by_cases e : i + 1 = N
  · exact Or.inl ⟨by rw [ev]; simp only [Option.some.injEq, decide_eq_false_iff_not]; omega, e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp only [Option.some.injEq, decide_eq_true_eq]; omega, _, by omega, i + 1, rfl,
      by omega, h1, h2⟩

theorem sub_ofNat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; rw [show a = (a - b) + b by omega, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

theorem add_sub_ofNat (p : Addr) {a b : Nat} (h : b ≤ a) :
    p + BitVec.ofNat 64 a - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  rw [← sub_ofNat h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem ofNat_shl (a n : Nat) (h : a * 2 ^ n < 2 ^ 64) : BitVec.ofNat 64 a <<< n = BitVec.ofNat 64 (a * 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have : a ≤ a * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt h]

/-! ## The padding -/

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

/-- The bytes `storeBE 8` writes, for the bit length. -/
theorem beBytes8_getD (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (ByteLoad.beBytes 8 x).getD i 0 = x.extractLsb' (8 * (7 - i)) 8 := by
  simp only [ByteLoad.beBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hb, decide_true,
    Bool.true_and]

theorem padding_ok (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hb : Base L σ s) :
    WP isa padding s (fun t => Base L σ t ∧ t.gpr .s3 = s.gpr .s3 ∧ PadOk σ t.mem ∧
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hn := hd.nb_hi
  have hn1 := hd.nb_lo
  have hl := hd.len_hi
  have hl' := hd.len_lo
  have hnl := hd.nb_len
  have hw8 := hd.w_al
  simp only [workLen] at hW
  have o : oBuf = 0 := rfl
  unfold padding
  have hA : WP isa (.block [.li .t0 0, .addi .t4 .s2 oBuf, .shift .sll .d .t2 .s6 3]) s
      (fun t₃ => Base L σ t₃ ∧ t₃.gpr .s3 = s.gpr .s3 ∧ t₃.gpr .t0 = 0 ∧ t₃.gpr .t4 = W σ ∧
        t₃.gpr .t2 = BitVec.ofNat 64 (8 * nb σ) ∧ t₃.mem = s.mem) :=
    wp_li (imm := 0) (by decide) fun t₁ u₁ => wp_addi (by decide) fun t₂ u₂ => wp_sll (by decide) fun t₃ u₃ =>
      WP.block_nil (by
      refine ⟨((hb.upd u₁ (by decide)).upd u₂ (by decide)).upd u₃ (by decide),
        by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)],
        by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl, ?_, ?_, by rw [u₃.mem, u₂.mem, u₁.mem]⟩
      · rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.s2, o]; simp
      · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hb.s6, ofNat_shl _ _ (by omega)]
        congr 1; omega)
  refine WP.seq (WP.mono hA fun t₃ ⟨b₃, s3₃, t0₃, t4₃, t2₃, m₃⟩ => ?_)
  refine WP.seq (WP.mono (count_loop (N := 8 * nb σ) (by omega) (by omega)
    (P := fun i t => Base L σ t ∧ t.gpr .s3 = s.gpr .s3 ∧ t.gpr .t0 = 0 ∧ t.gpr .t4 = W σ + BitVec.ofNat 64 (8 * i) ∧
      Cont t.mem (W σ) (fun _ => 0) (8 * i) ∧ Frame [⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem) ?_
    ⟨b₃, s3₃, t0₃, by rw [t4₃]; simp, cont_zero _ _ _, by rw [m₃]; exact Frame.refl _ _⟩ t2₃)
    fun t₄ ⟨b₄, s3₄, _, _, c₄, f₄⟩ => ?_)
  · intro i hi t ⟨bt, s3t, t0t, t4t, ct, ft⟩ t2t
    refine wp_sd (a := W σ + BitVec.ofNat 64 (8 * i)) (by decide) (by rw [t4t]; simp)
      (al_off (by omega) hw8 (by omega))
      (by rw [bt.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₄ u₄ => ?_
    refine wp_addi (by decide) fun t₅ u₅ => wp_subi (by decide) fun t₆ u₆ => WP.block_nil ?_
    have b₄ := bt.store hp (w := 64) (d := 8 * i) (by omega) u₄
    refine ⟨⟨(b₄.upd u₅ (by decide)).upd u₆ (by decide), by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr,
      s3t], by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, t0t], ?_, ?_, ?_⟩, ?_⟩
    · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, t4t, add_ofNat, show 8 * i + 8 = 8 * (i + 1) by omega]
    · rw [u₆.mem, u₅.mem, u₄.mem, t0t, show 8 * (i + 1) = 8 * i + 8 by omega]
      have := cont_writeW64 (m := t.mem) (B := W σ) (f := fun _ => 0) (o := 8 * i) (k := 8 * i + 8) (v := 0) ct
        (by omega) (by omega) (by omega) fun _ _ _ => by simp
      simpa using this
    · rw [u₆.mem, u₅.mem, u₄.mem]
      exact ft.writeW (List.mem_singleton_self _) _
        (by rw [o]; simp only [BitVec.add_zero]; exact Offset.contains_base _ (by omega) (by omega))
    · rw [u₆.gpr, u₅.other _ (by decide), u₄.gpr, t2t, sub_ofNat (by omega)]
      congr 1
  · have hlen : len σ < 2 ^ 64 := (σ.gpr .a2).isLt
    have hx2 : σ.gpr .a2 = BitVec.ofNat 64 (len σ) := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine wp_add fun t₅ u₅ => wp_subi (by decide) fun t₆ u₆ => wp_li (by decide) fun t₇ u₇ => ?_
    have t4₆ : t₆.gpr .t4 = W σ + BitVec.ofNat 64 (len σ - 26) := by
      rw [u₆.gpr, u₅.gpr, b₄.s2, b₄.s5, hx2]
      exact add_sub_ofNat _ (by omega)
    have b₇ := ((b₄.upd u₅ (by decide)).upd u₆ (by decide)).upd u₇ (by decide)
    refine wp_sb (a := W σ + BitVec.ofNat 64 (len σ - 26)) (by decide)
      (by rw [u₇.other _ (by decide), t4₆]; simp)
      (by rw [b₇.wr]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₈ u₈ => ?_
    have b₈ := b₇.store hp (w := 8) (d := len σ - 26) (by omega) u₈
    refine wp_sll (by decide) fun t₉ u₉ => wp_add fun t₁₀ u₁₀ => wp_subi (by decide) fun t₁₁ u₁₁ => ?_
    have t4₁₁ : t₁₁.gpr .t4 = W σ + BitVec.ofNat 64 (64 * nb σ - 8) := by
      rw [u₁₁.gpr, u₁₀.gpr, u₉.gpr, u₉.other _ (by decide), b₈.s2, b₈.s6,
        ofNat_shl _ _ (by omega), show nb σ * 2 ^ 6 = 64 * nb σ by omega]
      exact add_sub_ofNat _ (by omega)
    have b₁₁ := ((b₈.upd u₉ (by decide)).upd u₁₀ (by decide)).upd u₁₁ (by decide)
    refine wp_addi (by decide) fun t₁₂ u₁₂ => wp_sll (by decide) fun t₁₃ u₁₃ => ?_
    have t0₁₃ : t₁₃.gpr .t0 = BitVec.ofNat 64 (8 * (len σ + 38)) := by
      rw [u₁₃.gpr, u₁₂.gpr, b₁₁.s5, hx2, ← BitVec.ofNat_add, ofNat_shl _ _ (by omega),
        show (len σ + 38) * 2 ^ 3 = 8 * (len σ + 38) by omega]
    have b₁₃ := (b₁₁.upd u₁₂ (by decide)).upd u₁₃ (by decide)
    have hbase : t₁₃.gpr .t4 + BitVec.ofNat 64 0 = W σ + BitVec.ofNat 64 (64 * nb σ - 8) := by
      rw [u₁₃.other _ (by decide), u₁₂.other _ (by decide), t4₁₁, BitVec.add_zero]
    refine WP.mono (ByteLoad.storeBE_ok (s := t₁₃) (v := .t0) (tmp := .t2) (n := .t4) (off := 0) (w := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) fun j hj => ?_) fun t₁₄ e => ?_
    · rw [Nat.zero_add, u₁₃.other _ (by decide), u₁₂.other _ (by decide), t4₁₁, add_ofNat, b₁₃.wr]
      exact wr_work hp rfl (by simp only [workLen]; omega)
    have hm₁₃ : t₁₃.mem = t₈.mem := by rw [u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
    have hm₇ : t₇.mem = t₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
    have t0₇ : t₇.gpr .t0 = 0x80 := by rw [u₇.gpr]; rfl
    subst e
    rw [hbase]
    have hwb : ∀ q, q < workLen → (q < 64 * nb σ - 8 ∨ 64 * nb σ ≤ q) →
        WriteBytes.writeBytes t₁₃.mem (W σ + BitVec.ofNat 64 (64 * nb σ - 8)) (ByteLoad.beBytes 8 (t₁₃.gpr .t0))
          (W σ + BitVec.ofNat 64 q) = t₁₃.mem (W σ + BitVec.ofNat 64 q) := fun q hq hq' => by
      simp only [workLen] at hq
      rw [writeBytes_off _ _ _ (by rw [ByteLoad.beBytes_length]; omega) (by omega), ByteLoad.beBytes_length,
        ite_eq_right (by omega)]
    have hwbx : ∀ x, ¬ (⟨W σ + BitVec.ofNat 64 (64 * nb σ - 8), 8⟩ : Region).Contains x 1 →
        WriteBytes.writeBytes t₁₃.mem (W σ + BitVec.ofNat 64 (64 * nb σ - 8)) (ByteLoad.beBytes 8 (t₁₃.gpr .t0)) x =
          t₁₃.mem x := fun x hx => by
      simp only [WriteBytes.writeBytes, ByteLoad.beBytes_length]
      exact ite_eq_right fun h => hx h
    refine ⟨?_, ?_, fun j h₁ h₂ => ?_, ?_⟩
    · refine Base.upd (s := { t₁₃ with mem := _ }) ?_ (Upd.write _ _ _) (by decide)
      refine ⟨b₁₃.rd, b₁₃.wr, b₁₃.sp, b₁₃.s2, b₁₃.s4, b₁₃.s5, b₁₃.s6, b₁₃.others, fun i hi => ?_, ?_⟩
      · rw [← b₁₃.saved i hi]
        refine Mem.readW_congr fun q hq => ?_
        simp only
        rw [add_ofNat, hwb _ (by simp only [workLen, oSave]; omega) (by simp only [oSave]; omega)]
      · intro x hx
        simp only
        rw [hwbx x fun hc => hx _ (by simp [thash4Changes]) ((Offset.sub_base (W σ) (d := 64 * nb σ - 8) (n := 8)
          (k := workUsed) (by simp only [workUsed]; omega)) x hc)]
        exact b₁₃.frame x hx
    · simp only [VG.RISCV64.RegUpd.gpr_write_of_ne _ _ (show Reg.s3 ≠ .t2 by decide)]
      rw [u₁₃.other _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide),
        u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide),
        u₅.other _ (by decide), s3₄]
    · show WriteBytes.writeBytes _ _ _ _ = _
      rw [o, Nat.zero_add, writeBytes_off _ _ _ (by rw [ByteLoad.beBytes_length]; omega) (by omega),
        ByteLoad.beBytes_length, hm₁₃, u₈.mem, hm₇, t0₇, t0₁₃]
      simp only [Mem.writeW]
      rw [write_off _ _ _ (by omega) (by omega)]
      simp only [padB]
      by_cases e₂ : j < 64 * nb σ - 8
      · rw [ite_eq_right (by omega)]
        by_cases e₁ : j = len σ - 26
        · rw [ite_eq_left (by omega), ite_eq_left e₁, show j - (len σ - 26) = 0 by omega, Nat.mul_zero]; decide
        · rw [ite_eq_right e₁, ite_eq_right (by omega : ¬ (len σ - 26 ≤ j ∧ j < len σ - 26 + 8 / 8)), ite_eq_left e₂]
          exact c₄ j (by omega)
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right e₂,
          beBytes8_getD _ (by omega), show 7 - (j - (64 * nb σ - 8)) = 64 * nb σ - 1 - j by omega]
    · intro x hx
      show WriteBytes.writeBytes _ _ _ _ = _
      rw [hwbx x fun hc => hx _ (List.mem_singleton_self _) (by
          rw [o]; simp only [BitVec.add_zero]
          exact (Offset.sub_base (W σ) (d := 64 * nb σ - 8) (n := 8) (k := 640) (by omega)) x hc),
        hm₁₃, u₈.mem, hm₇]
      refine (Mem.write_apply (fun hc => hx _ (List.mem_singleton_self _) ?_)).trans (f₄ x hx)
      rw [o]; simp only [BitVec.add_zero]
      exact (Offset.sub_base (W σ) (d := len σ - 26) (n := 1) (k := 640) (by omega)) x hc


/-! ## A lane's hash value and blocks -/

/-- What a part of a lane keeps from `s` to `t`: `Base`, the lane's address,
and memory but the lane's hash value and blocks. -/
structure LKeep (L : Nat) (σ : State) (s t : State) : Prop where
  base : Base L σ t
  s3 : t.gpr .s3 = s.gpr .s3
  frame : Frame [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf, 640⟩] s.mem t.mem

theorem LKeep.refl {s : State} (hb : Base L σ s) : LKeep L σ s s := ⟨hb, rfl, Frame.refl _ _⟩

theorem LKeep.upd {s t u : State} (h : LKeep L σ s t) {d : Reg} {v : BitVec 64} (hu : Upd t u d v) (hd : d ∉ baseRegs)
    (h3 : d ≠ .s3) : LKeep L σ s u :=
  ⟨h.base.upd hu hd, by rw [hu.other _ (Ne.symm h3), h.s3], by rw [hu.mem]; exact h.frame⟩

theorem LKeep.store (hp : Thash4Pre sha2Fam L 16 σ) {s t u : State} (h : LKeep L σ s t) {d w : Nat} {v : BitVec w}
    (hd : (oSt ≤ d ∧ d + w / 8 ≤ oSt + 32) ∨ (oBuf ≤ d ∧ d + w / 8 ≤ oBuf + 640))
    (hu : Mupd t u (t.mem.writeW (W σ + BitVec.ofNat 64 d) v)) : LKeep L σ s u := by
  have hW := (dims hp).work_fit
  simp only [workLen] at hW
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  refine ⟨h.base.store hp (by omega) hu, by rw [hu.gpr, h.s3], ?_⟩
  rw [hu.mem]
  rcases hd with hd | hd
  · exact h.frame.writeW (List.mem_cons_self ..) _ (Offset.contains _ hd.1 (by omega) (by omega))
  · exact h.frame.writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (Offset.contains _ hd.1 (by omega) (by omega))

theorem LKeep.trans {s t u : State} (h₁ : LKeep L σ s t) (h₂ : LKeep L σ t u) : LKeep L σ s u :=
  ⟨h₂.base, by rw [h₂.s3, h₁.s3], h₁.frame.trans h₂.frame⟩

/-- A byte of `work` outside the lane's hash value and blocks, through a part of a lane. -/
theorem LKeep.work (hp : Thash4Pre sha2Fam L 16 σ) {s t : State} (h : LKeep L σ s t) {q : Nat}
    (hq : (oSt + 32 ≤ q ∨ q < oSt) ∧ oBuf + 640 ≤ q) (hq' : q < workLen) :
    t.mem (W σ + BitVec.ofNat 64 q) = s.mem (W σ + BitVec.ofNat 64 q) := by
  have hW := (dims hp).work_fit
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  refine h.frame _ fun r hr hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [workLen] at hq' hW
  rcases hr with rfl | rfl
  · exact not_contains_off (W σ) (a := oSt) (n := 32) (q := q) (by omega) (by omega) (by omega) (by omega) hc
  · exact not_contains_off (W σ) (a := oBuf) (n := 640) (q := q) (by omega) (by omega) (by omega) (by omega) hc

/-- A byte of a lane through a part of a lane. -/
theorem LKeep.lane (hp : Thash4Pre sha2Fam L 16 σ) {s t : State} (h : LKeep L σ s t) {k j : Nat} (hk : k < L)
    (hj : j < str σ) : t.mem (laneP σ k + BitVec.ofNat 64 j) = s.mem (laneP σ k + BitVec.ofNat 64 j) := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hW := hd.work_fit
  have h2 := kstr_le (σ := σ) hk
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  refine h.frame _ fun r hr hc => ?_
  have hin : (⟨σ.gpr .a0, L * str σ⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) (by simp only [workLen]; omega) _ hc)
  · exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) (by simp only [workLen]; omega) _ hc)

/-- The hash value after the key's block to `work[ST]`. -/
theorem midCopy_ok (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hb : Base L σ s) {f : Nat → Byte}
    (hm : Cont s.mem (W σ + BitVec.ofNat 64 oMid) f 32) : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap fun i =>
        [.load .d .t0 .s2 (oMid + 8 * i), .store .d .t0 .s2 (oSt + 8 * i)])) s
      (fun t => LKeep L σ s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 oSt) f (8 * i) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oSt, 32⟩] s.mem t.mem) := by
  have hW := (dims hp).work_fit
  simp only [workLen] at hW
  have o₁ : oSt = 704 := rfl
  have o₂ : oMid = 1408 := rfl
  have o₃ : oBuf = 0 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨LKeep.refl hb, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨hk, c, fr⟩ => ?_)
    refine wp_ld (a := W σ + BitVec.ofNat 64 (oMid + 8 * i)) (by omega) (by rw [hk.base.s2])
      (w_al_off hp (by simp only [workLen]; omega) (by decide) (by omega))
      (by rw [hk.base.rd, hk.base.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => ?_
    refine wp_sd (a := W σ + BitVec.ofNat 64 oSt + BitVec.ofNat 64 (8 * i)) (by omega)
      (by rw [u₁.other _ (by decide), hk.base.s2, add_ofNat])
      (by rw [add_ofNat]; exact w_al_off hp (by simp only [workLen]; omega) (by decide) (by omega))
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
      ← hm (8 * i + j) (by omega), add_ofNat, Nat.add_assoc]

/-- The ADRS bytes' indices are the specification's. -/
theorem adrsIdx_eq : Impl.SlhDsa.RISCV64.Thash4Sha2.adrsIdx = Proof.SlhDsa.Thash4Sha2.adrsIdx := rfl

theorem tb_adrs (X : List Byte) {j : Nat} (hj : j < 22) :
    tb X j = X.getD (Impl.SlhDsa.RISCV64.Thash4Sha2.adrsIdx j) 0 := by
  simp only [tb, hj, ↓reduceIte, adrsIdx_eq]

theorem adrsIdx_lt {j : Nat} (hj : j < 22) : Impl.SlhDsa.RISCV64.Thash4Sha2.adrsIdx j < 48 := by
  simp only [Impl.SlhDsa.RISCV64.Thash4Sha2.adrsIdx]; split <;> (try split) <;> (try split) <;> omega

theorem setWidth8 (x : Byte) : ((x.setWidth 64).setWidth 8) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- `ADRSᶜ` of lane `k`, a byte at a time, to `work[BUF]`. -/
theorem adrsC_ok (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hb : Base L σ s) {k : Nat} (hk4 : k < L)
    (h3 : s.gpr .s3 = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j)) :
    ∀ i ≤ 22, WP isa (.block ((List.range i).flatMap fun j =>
        [.load .b .t0 .s3 (Impl.SlhDsa.RISCV64.Thash4Sha2.adrsIdx j), .store .b .t0 .s2 (oBuf + j)])) s
      (fun t => LKeep L σ s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) i ∧
        Frame [⟨W σ + BitVec.ofNat 64 oBuf, 22⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  simp only [workLen] at hW
  have hs := hd.str_lo
  have hl0 := hd.len_lo
  have o₂ : oBuf = 0 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨LKeep.refl hb, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨hk, c, fr⟩ => ?_)
    have hai := adrsIdx_lt (j := i) (by omega)
    refine wp_lbu (a := laneP σ k + BitVec.ofNat 64 (Impl.SlhDsa.RISCV64.Thash4Sha2.adrsIdx i)) (by omega)
      (by rw [hk.s3, h3]) (by rw [hk.base.rd, hk.base.wr]; exact rd_lane hp rfl hk4 (by omega) (by decide))
      fun t₁ u₁ => ?_
    refine wp_sb (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 i) (by omega)
      (by rw [u₁.other _ (by decide), hk.base.s2, add_ofNat])
      (by rw [u₁.wr, hk.base.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega))
      fun t₂ u₂ => WP.block_nil ⟨(hk.upd u₁ (by decide) (by decide)).store hp (d := oBuf + i) (w := 8)
        (.inr ⟨by omega, by omega⟩) (by rw [← add_ofNat]; exact u₂), ?_, ?_⟩
    swap
    · rw [u₂.mem, u₁.mem]
      exact fr.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains (W σ) (e := oBuf) (d := oBuf + i) (n := 8 / 8) (k := 22) (by omega)
          (by omega) (by omega))
    rw [u₂.mem, u₁.gpr, u₁.mem, setWidth8]
    refine cont_writeW8 c (by omega) ?_
    rw [tb_adrs _ (by omega), msg_getD k (by omega), hk.lane hp hk4 (by omega), hl _ (by omega)]

theorem tb_msg (X : List Byte) {j : Nat} (h₁ : 22 ≤ j) (h₂ : j < X.length - 26) : tb X j = X.getD (26 + j) 0 := by
  simp only [tb]; rw [ite_eq_right (by omega), ite_eq_left h₂]

/-- Byte `b` of halfword `j` of a doubleword. -/
theorem half_byte (x : BitVec 64) (j : Nat) {b : Nat} (hb : b < 2) :
    ((x >>> (16 * j)).setWidth 16).extractLsb' (8 * b) 8 = x.extractLsb' (8 * (2 * j + b)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
    Bool.true_and]
  have : 8 * b + i < 16 := by omega
  simp only [this, decide_true, Bool.true_and]
  congr 1; omega

theorem half_byte' (x : BitVec 64) {sh j : Nat} (h : sh = 16 * j) {b : Nat} (hb : b < 2) :
    ((x >>> sh).setWidth 16).extractLsb' (8 * b) 8 = x.extractLsb' (8 * (2 * j + b)) 8 := by
  subst h; exact half_byte x j hb

/-- `M`, a doubleword at a time as four halfwords, to `work[BUF + 22]`. -/
theorem msgCopy_ok (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hb : Base L σ s) {k : Nat} (hk4 : k < L)
    (h3 : s.gpr .s3 = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j))
    (hc : Cont s.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 22) :
    WP isa msgCopy s (fun t => LKeep L σ s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (len σ - 26) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem t.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  simp only [workLen] at hW
  have hs := hd.len_str
  have hl0 := hd.len_lo
  have hl1 := hd.len_hi
  have h8 := hd.len8
  have hlf := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk4
  have o₂ : oBuf = 0 := rfl
  have hX := length_msg (σ := σ) k
  have hlen : len σ < 2 ^ 64 := (σ.gpr .a2).isLt
  have hx2 : σ.gpr .a2 = BitVec.ofNat 64 (len σ) := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold msgCopy
  have hA : WP isa (.block [.addi .t2 .s5 (-48), .shift .srl .d .t2 .t2 3, .addi .t3 .s3 48,
      .addi .t4 .s2 (oBuf + 22)]) s (fun t => LKeep L σ s t ∧ t.gpr .t2 = BitVec.ofNat 64 ((len σ - 48) / 8) ∧
      t.gpr .t3 = laneP σ k + BitVec.ofNat 64 48 ∧ t.gpr .t4 = W σ + BitVec.ofNat 64 (oBuf + 22) ∧ t.mem = s.mem) :=
    wp_subi (by decide) fun t₁ u₁ => wp_srl (by decide) fun t₂ u₂ => wp_addi (by decide) fun t₃ u₃ =>
      wp_addi (imm := oBuf + 22) (by decide) fun t₄ u₄ => WP.block_nil (by
        refine ⟨(((((LKeep.refl hb).upd u₁ (by decide) (by decide)).upd u₂
          (by decide) (by decide)).upd u₃ (by decide) (by decide)).upd u₄ (by decide) (by decide)), ?_, ?_, ?_,
          by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]⟩
        · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, hb.s5, hx2, sub_ofNat (by omega)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h3]
        · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.s2])
  refine WP.seq (WP.mono hA fun t ht => ?_)
  obtain ⟨hk₀, t2₀, t3₀, t4₀, hm₀⟩ := ht
  have hN : 1 ≤ (len σ - 48) / 8 := by omega
  refine WP.mono (count_loop (N := (len σ - 48) / 8) hN (by omega)
    (P := fun i u => LKeep L σ s u ∧ u.gpr .t3 = laneP σ k + BitVec.ofNat 64 (48 + 8 * i) ∧
      u.gpr .t4 = W σ + BitVec.ofNat 64 (oBuf + 22 + 8 * i) ∧ Cont u.mem (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (22 + 8 * i) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem u.mem)
    ?_ ⟨hk₀, by rw [t3₀], by rw [t4₀], by rw [hm₀]; exact hc, by rw [hm₀]; exact Frame.refl _ _⟩ t2₀)
    fun u ⟨hku, _, _, cu, fu⟩ => ⟨hku, by rw [show len σ - 26 = 22 + 8 * ((len σ - 48) / 8) by omega]; exact cu, fu⟩
  intro i hi u ⟨hku, t3u, t4u, cu, fu⟩ t2u
  -- the doubleword
  refine wp_ld (a := laneP σ k + BitVec.ofNat 64 (48 + 8 * i)) (by decide) (by rw [t3u]; simp)
    (lane_al hp hk4 (by omega) (by omega))
    (by rw [hku.base.rd, hku.base.wr]; exact rd_lane hp rfl hk4 (by omega) (by decide)) fun u₁ v₁ => ?_
  have hx : ∀ b < 8, (u₁.gpr .t0).extractLsb' (8 * b) 8 = tb (msg σ k) (22 + 8 * i + b) := fun b hb => by
    rw [v₁.gpr, byte_readW64 _ _ hb, add_ofNat, hku.lane hp hk4 (by omega), hl _ (by omega), ← msg_getD k (by omega),
      tb_msg _ (by omega) (by rw [hX]; omega)]
    congr 1; omega
  have t4₁ : u₁.gpr .t4 = W σ + BitVec.ofNat 64 (oBuf + 22 + 8 * i) := by rw [v₁.other _ (by decide), t4u]
  have hB : ∀ j < 4, u₁.gpr .t4 + BitVec.ofNat 64 (2 * j) = W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * j) :=
    fun j _ => by rw [t4₁, add_ofNat, add_ofNat]; congr 2; omega
  have hal : ∀ j < 4, (W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * j)).toNat % 2 = 0 := fun j _ => by
    rw [add_ofNat]; exact w_al_off hp (by simp only [workLen]; omega) (by decide) (by omega)
  have hin : ∀ j < 4, ∀ {t : State}, t.wr = u₁.wr →
      InRegions t.wr (W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * j)) 2 := fun j _ t ht => by
    rw [ht, v₁.wr, hku.base.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)
  have hF : ∀ j < 4, ∀ {m : Mem} (v : BitVec 16), Frame [⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem m →
      Frame [⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem
        (m.writeW (W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * j)) v) := fun j _ m v f =>
    f.writeW (List.mem_singleton_self _) _ (by
      rw [add_ofNat]; exact Offset.contains (W σ) (e := oBuf) (d := oBuf + (22 + 8 * i + 2 * j)) (n := 16 / 8)
        (k := len σ - 26) (by omega) (by omega) (by omega))
  have hK : ∀ j < 4, ∀ {t t' : State} (v : BitVec 16), LKeep L σ s t →
      Mupd t t' (t.mem.writeW (W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * j)) v) → LKeep L σ s t' :=
    fun j _ t t' v h u => h.store hp (d := oBuf + (22 + 8 * i + 2 * j)) (w := 16) (.inr ⟨by omega, by omega⟩)
      (by rw [← add_ofNat]; exact u)
  have k₁ := hku.upd v₁ (by decide) (by decide)
  refine wp_sh (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * 0)) (by decide)
    (by rw [← hB 0 (by decide)]) (hal 0 (by decide)) (hin 0 (by decide) rfl) fun u₂ v₂ => ?_
  refine wp_srl (by decide) fun u₃ v₃ => ?_
  refine wp_sh (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * 1)) (by decide)
    (by rw [v₃.other _ (by decide), v₂.gpr, ← hB 1 (by decide)]) (hal 1 (by decide))
    (hin 1 (by decide) (by rw [v₃.wr, v₂.wr])) fun u₄ v₄ => ?_
  refine wp_srl (by decide) fun u₅ v₅ => ?_
  refine wp_sh (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * 2)) (by decide)
    (by rw [v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr, ← hB 2 (by decide)]) (hal 2 (by decide))
    (hin 2 (by decide) (by rw [v₅.wr, v₄.wr, v₃.wr, v₂.wr])) fun u₆ v₆ => ?_
  refine wp_srl (by decide) fun u₇ v₇ => ?_
  refine wp_sh (a := W σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 8 * i + 2 * 3)) (by decide)
    (by rw [v₇.other _ (by decide), v₆.gpr, v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr,
      ← hB 3 (by decide)]) (hal 3 (by decide))
    (hin 3 (by decide) (by rw [v₇.wr, v₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr])) fun u₈ v₈ => ?_
  refine wp_addi (by decide) fun u₉ v₉ => wp_addi (by decide) fun u₁₀ v₁₀ => wp_subi (by decide) fun u₁₁ v₁₁ =>
    WP.block_nil ?_
  have k₈ : LKeep L σ s u₈ :=
    hK 3 (by decide) _ (((hK 2 (by decide) _ ((hK 1 (by decide) _ ((hK 0 (by decide) _ k₁ v₂).upd v₃ (by decide)
      (by decide)) v₄).upd v₅ (by decide) (by decide)) v₆).upd v₇ (by decide) (by decide))) v₈
  have t0₇ : u₇.gpr .t0 = u₁.gpr .t0 := by
    rw [v₇.other _ (by decide), v₆.gpr, v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr]
  have t0₅ : u₅.gpr .t0 = u₁.gpr .t0 := by rw [v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr]
  have t0₃ : u₃.gpr .t0 = u₁.gpr .t0 := by rw [v₃.other _ (by decide), v₂.gpr]
  refine ⟨⟨((k₈.upd v₉ (by decide) (by decide)).upd v₁₀ (by decide) (by decide)).upd v₁₁ (by decide) (by decide),
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [v₁₁.other _ (by decide), v₁₀.other _ (by decide), v₉.gpr, v₈.gpr, v₇.other _ (by decide), v₆.gpr,
      v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), t3u, add_ofNat]
    congr 2
  · rw [v₁₁.other _ (by decide), v₁₀.gpr, v₉.other _ (by decide), v₈.gpr, v₇.other _ (by decide), v₆.gpr,
      v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr, t4₁, add_ofNat]
    congr 2
  · rw [v₁₁.mem, v₁₀.mem, v₉.mem, v₈.mem, v₇.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem,
      v₇.gpr, v₅.gpr, v₃.gpr, v₆.gpr, v₄.gpr, v₂.gpr, show u₅.gpr .t0 = u₁.gpr .t0 from t0₅,
      show u₃.gpr .t0 = u₁.gpr .t0 from t0₃]
    have e0 : (u₁.gpr .t0).setWidth 16 = ((u₁.gpr .t0) >>> (16 * 0)).setWidth 16 := by simp
    rw [e0, show 22 + 8 * (i + 1) = 22 + 8 * i + 2 * 0 + 2 + 2 + 2 + 2 by omega]
    refine cont_writeW16 (cont_writeW16 (cont_writeW16 (cont_writeW16 cu ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
    all_goals first
      | omega
      | (intro b hb
         first
           | rw [half_byte' _ (j := 0) (by decide) hb]
           | rw [half_byte' _ (j := 1) (by decide) hb]
           | rw [half_byte' _ (j := 2) (by decide) hb]
           | rw [half_byte' _ (j := 3) (by decide) hb]
         rw [hx _ (by omega)]; congr 1; omega)
  · rw [v₁₁.mem, v₁₀.mem, v₉.mem, v₈.mem, v₇.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
    exact hF 3 (by decide) _ (hF 2 (by decide) _ (hF 1 (by decide) _ (hF 0 (by decide) _ fu)))
  · rw [v₁₁.gpr, v₁₀.other _ (by decide), v₉.other _ (by decide), v₈.gpr, v₇.other _ (by decide), v₆.gpr,
      v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), t2u]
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

theorem beBytes4_getD (x : BitVec 32) {b : Nat} (hb : b < 4) :
    (ByteLoad.beBytes 4 (x.setWidth 64)).getD b 0 = x.extractLsb' (8 * (3 - b)) 8 := by
  simp only [ByteLoad.beBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb,
    Option.map_some, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and]
  by_cases c : 8 * (4 - 1 - b) + i < 32
  · simp [c, show 8 * (4 - 1 - b) + i < 64 by omega]
  · omega

/-- The first four words of `work[ST]`, big-endian, to lane `k`'s output. -/
theorem out_ok (hp : Thash4Pre sha2Fam L 16 σ) {k : Nat} (hk4 : k < L) {t : State} (h3 : t.gpr .s3 = laneP σ k)
    (h2 : t.gpr .s2 = W σ) (hw : t.wr = σ.wr) (hr : t.rd = σ.rd) : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap fun i =>
        (.load .w .t0 .s2 (oSt + 4 * i) : Instr) :: Impl.Words.RISCV64.storeBE 4 .t0 .t1 .s3 (48 + 4 * i))) t
      (fun u => (∀ r, r ≠ .t0 → r ≠ .t1 → u.gpr r = t.gpr r) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.sp = t.sp ∧
        Cont u.mem (laneP σ k + BitVec.ofNat 64 48) (outByte t.mem (W σ + BitVec.ofNat 64 oSt)) (4 * i) ∧
        Frame [⟨laneP σ k + BitVec.ofNat 64 48, 16⟩] t.mem u.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  simp only [workLen] at hW
  have hl := hd.lanes_fit
  have hs := hd.str_lo
  have h2' := kstr_le (σ := σ) hk4
  have o₁ : oSt = 704 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ _ => rfl, rfl, rfl, rfl, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨g, r, w, sp, c, f⟩ => ?_)
    refine wp_lwu (a := W σ + BitVec.ofNat 64 (oSt + 4 * i)) (by omega) (by rw [g _ (by decide) (by decide), h2])
      (w_al_off hp (by simp only [workLen]; omega) (by decide) (by omega))
      (by rw [r, w, hr, hw]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun u₁ v₁ => ?_
    have hin : ∀ j < 4, InRegions u₁.wr (u₁.gpr .s3 + BitVec.ofNat 64 (48 + 4 * i + j)) 1 := fun j hj => by
      rw [v₁.other _ (by decide), g _ (by decide) (by decide), h3, v₁.wr, w, hw]
      exact wr_lane hp rfl hk4 (by omega) (by omega)
    refine WP.mono (ByteLoad.storeBE_ok (s := u₁) (v := .t0) (tmp := .t1) (n := .s3) (off := 48 + 4 * i) (w := 4)
      (by decide) (by decide) (by decide) (by decide) (by omega) hin) fun u₂ e => ?_
    subst e
    have s3₁ : u₁.gpr .s3 = laneP σ k := by rw [v₁.other _ (by decide), g _ (by decide) (by decide), h3]
    rw [s3₁]
    refine ⟨fun r' h₀ h₁ => ?_, v₁.rd.trans r, v₁.wr.trans w, v₁.sp.trans sp, ?_, ?_⟩
    · simp only [VG.RISCV64.RegUpd.gpr_write_of_ne _ _ h₁]
      rw [v₁.other _ h₀, g _ h₀ h₁]
    · show Cont (WriteBytes.writeBytes _ _ _) _ _ _
      rw [v₁.mem, v₁.gpr, ← add_ofNat (laneP σ k) 48 (4 * i)]
      have hc4 := cont_writeBytes (xs := ByteLoad.beBytes 4 ((u.mem.readW (W σ + BitVec.ofNat 64 (oSt + 4 * i)) 32).setWidth 64))
        c (by rw [ByteLoad.beBytes_length]; omega) fun j hj => ?_
      · rwa [ByteLoad.beBytes_length, show 4 * i + 4 = 4 * (i + 1) by omega] at hc4
      rw [ByteLoad.beBytes_length] at hj
      rw [beBytes4_getD _ hj, outByte, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega,
        add_ofNat (W σ) oSt (4 * i)]
      congr 1
      refine Mem.readW_congr fun q hq => f _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr
      subst hr
      rw [laneP_off] at hc
      refine hp.lanes_work _ ((Offset.sub_base (σ.gpr .a0) (d := k * str σ + 48) (n := 16) (k := L * str σ)
        (by omega)) _ hc) ?_
      rw [add_ofNat (W σ) (oSt + 4 * i) q]
      exact Offset.contains_base (W σ) (d := oSt + 4 * i + q) (n := 1) (k := workLen) (by simp only [workLen]; omega)
        (by omega)
    · show Frame _ _ (WriteBytes.writeBytes _ _ _)
      rw [v₁.mem]
      intro x hx
      simp only [WriteBytes.writeBytes, ByteLoad.beBytes_length]
      rw [ite_eq_right fun hlt => hx _ (List.mem_singleton_self _)
        (contains_of_sub (p := laneP σ k) (o := 48 + 4 * i) (n := 4) (e := 48) (k := 16) hlt (by omega) (by omega)
          (by omega))]
      exact f x hx

end VG.Proof.SlhDsa.RISCV64.Thash4Sha2
