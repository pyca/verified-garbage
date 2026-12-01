module

public import VerifiedGarbage.Proof.Camellia.Common
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
public import VerifiedGarbage.Proof.Camellia.AArch64.Crypt8
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Impl.Camellia.AArch64.Ecb
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Camellia.AArch64.Linear

/-! ### `Camellia.AArch64.Keys`, which this module and modules that import it used -/

section

/-! ### `Camellia.AArch64.KeyChecks`, which only this module used -/

section

/-!
# Bitslicing a subkey on AArch64, by evaluation

As on x86-64: `keyOne` loads the subkey at `x0` into all eight
state registers, bitslices them as `toBs` does eight blocks' halves
(`keyLoad`), and stores the planes to the entry at `kp` (`keyStore`). Both
are checked over the lane domain: the subkey is the input word at `x0`, and
the planes are input words `0 … 7` of the stores.
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64

open VG VG.AArch64 VG.AArch64.Straight VG.Bitslice VG.Impl.Camellia.AArch64
open VG.Impl.Aes.AArch64 (q sb t0 t1 kp movR)
open VG.Proof.Camellia (pos)

/-- The masks' slots below the table; the subkey at `x0`. -/
def keyCfg : Cfg := { base := sb, slots := keySlot, ext := .x0, exts := 1 }

def keyLoad : List Instr :=
  [.ldr .x (q 0) .x0 0] ++ ((List.range 7).map fun i => movR (q (i + 1)) (q 0)) ++ toBs

def keyStore : List Instr := (List.range 8).map fun j => .str .x (q j) kp (8 * j)

theorem keyOne_eq : keyOne = keyLoad ++ keyStore ++ ([.addImm .x kp kp 64] : List Instr) := by
  simp only [keyOne, keyLoad, keyStore, List.append_assoc]

def keyEnv : Env (Nat × Nat) := linEnvG [] [] layerMasks

/-- Plane `j` of the subkey: bit `8 c + b` is bit `j` of its byte `pos c`. -/
def keyBsG (j p : Nat) : List Nat := [64 * 0 + 8 * pos (p / 8) + j]

theorem keyLoad_check :
    check (lanes 64 7) keyCfg (linExt 0) keyLoad keyEnv
      (linPostG 7 (qOuts keyBsG) [] maskSlots keyEnv) = true := by
  decide +kernel

/-- The entry at `kp`. -/
def entryCfg : Cfg := { base := kp, slots := 8, ext := kp, exts := 0 }

def entryEnv : Env (Nat × Nat) := linEnvG qIns [] []

theorem keyStore_check :
    check (lanes 64 9) entryCfg (linExt 0) keyStore entryEnv
      (linPostG 9 [] ((List.range 8).map fun j => (j, fun p => [64 * j + p])) [] entryEnv) = true := by
  decide +kernel

end VG.Proof.Camellia.AArch64

end

end

/-!
# The table of bitsliced subkeys on AArch64

As on x86-64: `keyOne_step`: `keyOne` bitslices the subkey at `x0`
(its eight bytes, the most significant first: `wordAt`) into the table's
entry at `kp`, every block's copy of it alike, and steps `kp` to the next
entry. `encKeys_wp` and `decKeys_wp` build the table in the order the
rounds use the subkeys: for encryption the stored order, for decryption
`decPerm`'s.
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64

open VG VG.AArch64 VG.AArch64.Straight VG.Bitslice VG.Impl.Camellia.AArch64
open VG.Impl.Aes.AArch64 (q sb t0 t1 kp movR)
open VG.Proof.Camellia (HalfRel WordRel pos)

/-! ## Steps of the pointers and the counters -/

theorem addI_ok (s : State) (d n : Reg) {imm : Nat} (h : imm < 4096) :
    ∃ s', runBlock isa [.addImm .x d n imm] s = some s' ∧ s'.gpr d = s.gpr n + BitVec.ofNat 64 imm ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  ⟨s.write .x d (s.gpr n + BitVec.ofNat 64 imm), by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec_addImm_x h, read_x'],
    (RegUpd.gpr_write_self _ _ _ _).trans (BitVec.setWidth_eq _),
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl⟩

theorem subI_ok (s : State) (d n : Reg) {imm : Nat} (h : imm < 4096) :
    ∃ s', runBlock isa [.subImm .x d n imm] s = some s' ∧ s'.gpr d = s.gpr n - BitVec.ofNat 64 imm ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  ⟨s.write .x d (s.gpr n - BitVec.ofNat 64 imm), by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec_subImm_x h, read_x'],
    (RegUpd.gpr_write_self _ _ _ _).trans (BitVec.setWidth_eq _),
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl⟩

theorem movR_ok (s : State) (d n : Reg) :
    ∃ s', runBlock isa [movR d n] s = some s' ∧ s'.gpr d = s.gpr n ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨s', e', v', o', m', rd', wr'⟩ := addI_ok s d n (imm := 0) (by decide)
  exact ⟨s', e', by rw [v', BitVec.add_zero], o', m', rd', wr'⟩

theorem movz_ok (s : State) (d : Reg) {v : Nat} (hv : v < 65536) :
    ∃ s', runBlock isa [.movz .x d (BitVec.ofNat 16 v) 0] s = some s' ∧ s'.gpr d = BitVec.ofNat 64 v ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨s.write .x d ((BitVec.ofNat 16 v).setWidth 64 <<< (16 * 0)), ?_, ?_,
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl⟩
  · simp only [runBlock_cons]; rfl
  · rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_arith

/-! ## One subkey -/

/-- The table's entry `e` holds `k` for every block. -/
abbrev EntryOk (m : Mem) (b : Addr) (e : Nat) (k : BitVec 64) : Prop := HalfRel (entryW m b e) fun _ => k

theorem keyOne_step {s : State} {b : Addr} {e : Nat}
    (hb : s.gpr sb = b) (hscr : (⟨b, 8 * slots⟩ : Region) ∈ s.wr)
    (hkp : s.gpr kp = b + BitVec.ofNat 64 (8 * keySlot + 64 * e)) (he : e < 34)
    (hx0 : ∀ k < 1, InRegions (s.rd ++ s.wr) (wordAddr (s.gpr .x0) k) 8)
    (hsep : ∀ k < keySlot, ∀ j < 1, Mem.Sep (wordAddr b k) 8 (wordAddr (s.gpr .x0) j) 8)
    (hm : MasksOk s) :
    ∃ s', runBlock isa keyOne s = some s' ∧
      s'.gpr kp = s.gpr kp + BitVec.ofNat 64 64 ∧ (∀ r, r ∉ layerWrites → r ≠ kp → s'.gpr r = s.gpr r) ∧
      s'.gpr t1 = s.gpr t1 ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ MasksOk s' ∧
      Frame [⟨b, 8 * keySlot⟩, ⟨b + BitVec.ofNat 64 (8 * keySlot + 64 * e), 64⟩] s.mem s'.mem ∧
      EntryOk s'.mem b e (Spec.Camellia.wordAt s.mem (s.gpr .x0 + BitVec.ofNat 64 0)) := by
  rw [slots_eq] at hscr
  obtain hok : Ok keyCfg s :=
    { slotIn := fun k hk => ⟨_, hscr, by
        simp only [keyCfg, keySlot_eq] at hk ⊢
        rw [hb]; exact VG.Offset.contains_base b (by omega_arith) (by omega_arith)⟩
      extIn := fun k hk => hx0 k (by simpa [keyCfg] using hk)
      slots := by simp [keyCfg, keySlot_eq]
      sep := fun k hk j hj => by
        simp only [keyCfg] at hk hj ⊢; rw [hb]; exact hsep k hk j hj }
  have hchk := keyLoad_check
  unfold keyEnv at hchk
  obtain ⟨s₁, e₁, ho₁, -, hkp₁, rd₁, wr₁, -, o₁, f₁, hb₁, -⟩ := linG_ok hchk hok
    (fun k => s.mem.readW (wordAddr (s.gpr .x0) k) 64)
    (fun r i hri => by simp at hri) (fun j i hji => by simp at hji)
    (fun kv hkv => ⟨by simp only [keyCfg]; exact mask_lt hkv, by
      simp only [keyCfg]; exact hm kv hkv⟩)
    (fun j hj => ⟨by simp only [keyCfg] at hj; omega_arith, by simp only [keyCfg, Nat.zero_add]⟩)
  simp only [keyCfg] at hb₁ hkp₁ f₁
  obtain hall₁ : ∀ r, r ∉ layerWrites → (keyLoad.all fun i => !clobbers i r) = true := fun r hr => by
    obtain h := not_layerWrites r hr
    have : (layerKeep.all fun r => keyLoad.all fun i => !clobbers i r) = true := by decide +kernel
    exact List.all_eq_true.mp this r h
  obtain k₁ : ∀ r, r ∉ layerWrites → s₁.gpr r = s.gpr r := fun r hr => o₁ r (hall₁ r hr)
  -- The planes of the subkey.
  obtain hQ : HalfRel (Qs s₁) (fun _ => Spec.Camellia.wordAt s.mem (s.gpr .x0 + BitVec.ofNat 64 0)) := by
    obtain hw := wordRel_key s.mem (s.gpr .x0 + BitVec.ofNat 64 0)
    refine Camellia.half_of_words (W := fun _ => s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 0) 64)
      (fun j hj p hp => ?_) hw
    have := Camellia.pos_lt (show p / 8 < 8 by omega_arith)
    rw [Qs, ho₁ (q j) (keyBsG j) (by simp only [qOuts, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩)
      p hp, keyBsG, xorBits_cons, xorBits_nil, Bool.xor_false, Nat.add_assoc, bitOf_word _ _ _ (by omega_arith)]
  -- The stores.
  obtain hkp₁' : s₁.gpr kp = s.gpr kp := k₁ kp (by decide)
  obtain hok₂ : Ok entryCfg s₁ :=
    { slotIn := fun k hk => ⟨_, by rw [wr₁]; exact hscr, by
        simp only [entryCfg] at hk ⊢
        rw [hkp₁', hkp, wordAddr, addr_add]
        exact VG.Offset.contains_base b (by rw [keySlot_eq]; omega_arith) (by rw [keySlot_eq]; omega_arith)⟩
      extIn := fun k hk => by simp [entryCfg] at hk
      slots := by simp [entryCfg]
      sep := fun k _ j hj => by simp [entryCfg] at hj }
  have hchk₂ := keyStore_check
  unfold entryEnv at hchk₂
  obtain ⟨s₂, e₂, -, hso₂, -, rd₂, wr₂, -, o₂, f₂, hb₂, -⟩ := linG_ok hchk₂ hok₂ (Qs s₁)
    (fun r i hri => by
      simp only [qIns, List.mem_map, List.mem_range, Prod.mk.injEq] at hri
      obtain ⟨i, hi, rfl, rfl⟩ := hri
      exact ⟨by omega_arith, rfl⟩)
    (fun j i hji => by simp at hji) (fun kv hkv => by simp at hkv)
    (fun j hj => by simp [entryCfg] at hj)
  simp only [entryCfg] at hb₂ hso₂ f₂
  obtain hall₂ : ∀ r, (keyStore.all fun i => !clobbers i r) = true := fun r => by
    cases r <;> rfl
  obtain k₂ : ∀ r, s₂.gpr r = s₁.gpr r := fun r => o₂ r (hall₂ r)
  obtain ⟨s₃, e₃, kp₃, o₃, m₃, rd₃, wr₃⟩ := addKp_ok s₂ 64 (by decide)
  obtain he₂ : ∀ j < 8, entryW s₂.mem b e j = Qs s₁ j := fun j hj => BitVec.eq_of_getLsbD_eq fun p hp => by
    obtain h := hso₂ j (fun p => [64 * j + p]) (by simp only [List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩)
      hj p hp
    rw [xorBits_cons, xorBits_nil, Bool.xor_false, bitOf_word _ _ _ hp] at h
    rw [← h, entryW, wordAddr, hkp₁', hkp, addr_add]
  obtain ht1 : s₁.gpr t1 = s.gpr t1 := o₁ t1 (by decide +kernel)
  refine ⟨s₃, ?_, ?_, fun r h1 h2 => ?_, by rw [o₃ t1 (by decide), k₂, ht1], by rw [rd₃, rd₂, rd₁],
    by rw [wr₃, wr₂, wr₁], fun kv hkv => ?_, ?_, ?_⟩
  · rw [keyOne_eq, runBlock_append', runBlock_append', e₁, Option.bind_some, e₂, Option.bind_some]
    exact e₃
  · rw [kp₃, k₂, hkp₁']
  · rw [o₃ r h2, k₂, k₁ r h1]
  · have hk : kv.1 < keySlot := mask_lt hkv
    show s₃.mem.readW (wordAddr (s₃.gpr sb) kv.1) 64 = kv.2
    obtain h2 : s₂.mem.readW (wordAddr (s.gpr sb) kv.1) 64 = s₁.mem.readW (wordAddr (s.gpr sb) kv.1) 64 := by
      refine f₂.readW (r := ⟨wordAddr (s.gpr sb) kv.1, 8⟩) (Region.contains_self _ _) (fun r hr => ?_)
        (by decide)
      simp only [slotRegion, List.mem_singleton] at hr; subst hr
      rw [hkp₁', hkp, hb, wordAddr]
      exact VG.Offset.disjoint b (Or.inl (by rw [keySlot_eq] at hk ⊢; omega_arith)) (by rw [keySlot_eq] at hk; omega_arith)
        (by rw [keySlot_eq]; omega_arith)
    rw [m₃, o₃ sb (by decide), k₂, hb₁, h2, hkp₁ kv.1 (List.mem_map_of_mem hkv) hk]
    exact hm kv hkv
  · rw [m₃]
    refine (f₁.mono fun r hr => ?_).trans (f₂.mono fun r hr => ?_)
    · simp only [slotRegion, List.mem_singleton] at hr; subst hr; simp [hb]
    · simp only [slotRegion, List.mem_singleton] at hr; subst hr
      simp [hkp₁', hkp]
  · refine hQ.congr fun j hj => ?_
    show entryW s₃.mem b e j = _
    rw [m₃]; exact he₂ j hj

/-! ## The loops -/

/-- The scratch buffer at `b` and the schedule's 34 words at `sched`, apart. -/
structure KeyPre (s : State) (b sched : Addr) : Prop where
  base : s.gpr sb = b
  scr : (⟨b, 8 * slots⟩ : Region) ∈ s.wr
  fit : b.toNat + 8 * slots ≤ 2 ^ 64
  sch : (⟨sched, 272⟩ : Region) ∈ s.rd ++ s.wr
  schFit : sched.toNat + 272 ≤ 2 ^ 64
  sep : Region.Disjoint ⟨sched, 272⟩ ⟨b, 8 * slots⟩

theorem KeyPre.congr {s s' : State} {b sched : Addr} (h : KeyPre s b sched) (hb : s'.gpr sb = s.gpr sb)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : KeyPre s' b sched :=
  ⟨hb.trans h.base, hwr ▸ h.scr, h.fit, hrd ▸ hwr ▸ h.sch, h.schFit, h.sep⟩

theorem KeyPre.word {s : State} {b sched : Addr} (h : KeyPre s b sched) {w j : Nat} (hw : w + j < 34) :
    InRegions (s.rd ++ s.wr) (wordAddr (sched + BitVec.ofNat 64 (8 * w)) j) 8 :=
  ⟨_, h.sch, by rw [wordAddr, addr_add]; exact VG.Offset.contains_base sched (by omega_arith) (by omega_arith)⟩

theorem KeyPre.wsep {s : State} {b sched : Addr} (h : KeyPre s b sched) {w j : Nat} (hw : w + j < 34)
    {k : Nat} (hk : k < slots) :
    Mem.Sep (wordAddr b k) 8 (wordAddr (sched + BitVec.ofNat 64 (8 * w)) j) 8 := by
  have hf := h.fit
  rw [slots_eq] at hf hk
  refine h.sep.symm.sep (VG.Offset.contains_base b (by rw [slots_eq]; omega_arith) (by omega_arith)) ?_
  rw [wordAddr, addr_add]; exact VG.Offset.contains_base sched (by omega_arith) (by omega_arith)

/-- The schedule is outside the scratch buffer. -/
theorem KeyPre.wordAt_eq {s : State} {b sched : Addr} (h : KeyPre s b sched) {m m' : Mem} {n : Nat}
    (hn : n ≤ slots) (hf : Frame [⟨b, 8 * n⟩] m m') {w : Nat} (hw : w < 34) :
    Spec.Camellia.wordAt m' (sched + BitVec.ofNat 64 (8 * w)) =
      Spec.Camellia.wordAt m (sched + BitVec.ofNat 64 (8 * w)) := by
  refine wordAt_frame hf fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact (h.sep.sub_left (VG.Offset.sub_base _ (by omega_arith))).sub_right (Region.sub_prefix (by omega_arith))

/-- An entry outside a frame keeps its planes. -/
theorem entryW_frame {m m' : Mem} {b : Addr} {e i : Nat}
    (hf : Frame [⟨b, 8 * keySlot⟩, ⟨b + BitVec.ofNat 64 (8 * keySlot + 64 * e), 64⟩] m m')
    (hi : i < 34) (he : e < 34) (hie : i ≠ e) {j : Nat} (hj : j < 8) : entryW m' b i j = entryW m b i j := by
  refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact VG.Offset.disjoint_base b (by rw [keySlot_eq]; omega_arith) (by rw [keySlot_eq]; omega_arith)
  · exact VG.Offset.disjoint b (by rw [keySlot_eq]; omega_arith) (by rw [keySlot_eq]; omega_arith)
      (by rw [keySlot_eq]; omega_arith)

/-- What the loops keep, after `k` of their `N` iterations: the subkeys `F`
in the entries before `e₀ + k`, `x0` at word `wk k` of the schedule. -/
structure KeyInv (s₀ : State) (b sched : Addr) (e₀ N : Nat) (wk : Nat → Nat) (F : Nat → BitVec 64)
    (k : Nat) (s : State) : Prop where
  pre : KeyPre s b sched
  kpos : s.gpr kp = b + BitVec.ofNat 64 (8 * keySlot + 64 * (e₀ + k))
  x0 : s.gpr .x0 = sched + BitVec.ofNat 64 (8 * wk k)
  cnt : s.gpr t1 = BitVec.ofNat 64 (N - k)
  ent : ∀ i < e₀ + k, EntryOk s.mem b i (F i)
  masks : MasksOk s
  frame : Frame [⟨b, 8 * endSlot⟩] s₀.mem s.mem
  regs : ∀ r, r ∉ layerWrites → r ≠ kp → r ≠ .x0 → r ≠ .x3 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

private theorem keyLeaf : CallLink.Leaf [.x3] (.block keyOne) := ⟨by decide +kernel, by decide +kernel⟩

/-- `keyOne_step` within the construction of a table from `s₀`, by its call. -/
theorem keyCall_wp {s₀ s : State} {b sched : Addr} {e w : Nat}
    (hk : KeyPre s b sched) (hkp : s.gpr kp = b + BitVec.ofNat 64 (8 * keySlot + 64 * e)) (he : e < 34)
    (hx0 : s.gpr .x0 = sched + BitVec.ofNat 64 (8 * w)) (hw : w < 34) (hm : MasksOk s)
    (hf : Frame [⟨b, 8 * endSlot⟩] s₀.mem s.mem) :
    WP isa keyCall s fun s' => KeyPre s' b sched ∧
      s'.gpr kp = b + BitVec.ofNat 64 (8 * keySlot + 64 * (e + 1)) ∧
      (∀ r, r ∉ layerWrites → r ≠ kp → r ≠ .x3 → s'.gpr r = s.gpr r) ∧ s'.gpr t1 = s.gpr t1 ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ MasksOk s' ∧ Frame [⟨b, 8 * endSlot⟩] s₀.mem s'.mem ∧
      EntryOk s'.mem b e (Spec.Camellia.wordAt s₀.mem (sched + BitVec.ofNat 64 (8 * w))) ∧
      (∀ i < 34, i ≠ e → ∀ j < 8, entryW s'.mem b i j = entryW s.mem b i j) := by
  -- The state the callee starts in.
  let c := (s.write .x .x3 (s.gpr .x30)).callEntry
  obtain cg : ∀ r, r ≠ .x3 → r ∉ linkRegs → c.gpr r = s.gpr r := fun r h h' =>
    (State.callEntry_gpr _ h').trans (RegUpd.gpr_write_of_ne _ _ _ h)
  have cm : c.mem = s.mem := rfl
  have crd : c.rd = s.rd := rfl
  have cwr : c.wr = s.wr := rfl
  have ckp := (cg kp (by decide) (by decide)).trans hkp
  have cx0 := (cg .x0 (by decide) (by decide)).trans hx0
  have ck : KeyPre c b sched := hk.congr (cg _ (by decide) (by decide)) crd cwr
  obtain chm : MasksOk c := fun kv hkv => by
    show c.mem.readW (wordAddr (c.gpr sb) kv.1) 64 = kv.2
    rw [cm, cg _ (by decide) (by decide)]; exact hm kv hkv
  obtain ⟨u, e', k', o', t', rd', wr', m', f', E'⟩ := keyOne_step ck.base ck.scr ckp he
    (fun j hj => by rw [cx0]; exact ck.word (by omega_arith))
    (fun l hl j hj => by rw [cx0]; exact ck.wsep (by omega_arith) (by rw [slots_eq, keySlot_eq] at *; omega_arith)) chm
  refine CallLink.viaReg_wp keyLeaf (by decide) (Q := fun x => u = x) (WP.of_runBlock ⟨u, e', rfl⟩) ?_
  intro x hx
  rw [← hx]
  obtain g : ∀ r, r ≠ .x30 → (u.write .x .x30 (s.gpr .x30)).gpr r = u.gpr r := fun r hr =>
    RegUpd.gpr_write_of_ne _ _ _ hr
  refine ⟨ck.congr ((g _ (by decide)).trans (o' _ (by decide) (by decide))) rd' wr', ?_, fun r h1 h2 h3 => ?_, ?_,
    rd', wr', fun kv hkv => ?_, ?_, ?_, fun i hi hie j hj => entryW_frame f' hi he hie hj⟩
  · rw [g _ (by decide), k', ckp, addr_add,
      show 8 * keySlot + 64 * e + 64 = 8 * keySlot + 64 * (e + 1) by omega_arith]
  · by_cases h30 : r = .x30
    · subst h30; rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    · rw [g r h30, o' r h1 h2]
      exact cg r h3 fun h => by revert h1 h30 h; cases r <;> decide
  · rw [g _ (by decide), t', cg _ (by decide) (by decide)]
  · show u.mem.readW (wordAddr ((u.write .x .x30 (s.gpr .x30)).gpr sb) kv.1) 64 = kv.2
    rw [g _ (by decide)]; exact m' kv hkv
  · refine hf.trans (f'.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Region.sub_prefix (by rw [keySlot_eq, endSlot_eq]; omega_arith)
    · exact VG.Offset.sub_base b (by rw [keySlot_eq, endSlot_eq]; omega_arith)
  · have hw' : Spec.Camellia.wordAt c.mem (c.gpr .x0 + BitVec.ofNat 64 0) =
        Spec.Camellia.wordAt s₀.mem (sched + BitVec.ofNat 64 (8 * w)) := by
      rw [cx0, addr_add, Nat.add_zero]
      exact hk.wordAt_eq (by rw [endSlot_eq, slots_eq]; decide) hf hw
    rw [← hw']; exact E'

/-- The loop of `keyCall` and `op x0, x0, #8` (`f` on `x0`), counted down in `t1`. -/
theorem keyLoop_wp {s₀ s : State} {b sched : Addr} {e₀ N : Nat} {wk : Nat → Nat} {F : Nat → BitVec 64}
    {i₁ : Instr} {f : Addr → Addr}
    (hop : ∀ s : State, ∃ s', runBlock isa [i₁] s = some s' ∧
      s'.gpr .x0 = f (s.gpr .x0) ∧ (∀ r, r ≠ .x0 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr)
    (hN : e₀ + N ≤ 34)
    (hwk : ∀ k < N, wk k < 34)
    (hstep : ∀ k < N, f (sched + BitVec.ofNat 64 (8 * wk k)) = sched + BitVec.ofNat 64 (8 * wk (k + 1)))
    (hF : ∀ k < N, F (e₀ + k) = Spec.Camellia.wordAt s₀.mem (sched + BitVec.ofNat 64 (8 * wk k)))
    {k : Nat} (hk : k < N) (hs : KeyInv s₀ b sched e₀ N wk F k s) :
    WP isa (.loop (.seq keyCall (.block [i₁, .subImm .x t1 t1 1])) (.nonzero .x t1)) s
      (KeyInv s₀ b sched e₀ N wk F N) := by
  refine WP.loop (M := isa) (fun n s => ∃ k, n = N - k ∧ k < N ∧ KeyInv s₀ b sched e₀ N wk F k s)
    (fun n s hs => ?_) (N - k) s ⟨k, rfl, hk, hs⟩
  obtain ⟨k, rfl, hk, hi⟩ := hs
  have hfit := hi.pre.fit
  obtain hw := hwk k hk
  have hx0 := hi.x0
  refine WP.seq (WP.mono (keyCall_wp hi.pre hi.kpos (by omega_arith) hx0 hw hi.masks hi.frame)
    fun s₁ ⟨k₁, kp₁, o₁, t₁, rd₁, wr₁, m₁, f₁, E₁, P₁⟩ => ?_)
  obtain ⟨s₂, e₂, r₂, o₂, m₂, rd₂, wr₂⟩ := hop s₁
  obtain ⟨s₃, e₃, c₃, o₃, m₃, rd₃, wr₃⟩ := subI_ok s₂ t1 t1 (imm := 1) (by decide)
  refine WP.of_runBlock ⟨s₃, by
    rw [show ([i₁, .subImm .x t1 t1 1] : List Instr) = [i₁] ++ [.subImm .x t1 t1 1] from rfl,
      runBlock_append', e₂, Option.bind_some, e₃], ?_⟩
  obtain ht₂ : s₂.gpr t1 = BitVec.ofNat 64 (N - k) := by rw [o₂ _ (by decide), t₁, hi.cnt]
  obtain hc₃ : s₃.gpr t1 = BitVec.ofNat 64 (N - (k + 1)) := by
    rw [c₃, ht₂, VG.Offset.ofNat_sub_ofNat (by omega_arith), show N - k - 1 = N - (k + 1) by omega_arith]
  -- The new invariant.
  obtain hinv : KeyInv s₀ b sched e₀ N wk F (k + 1) s₃ := by
    have hmem : s₃.mem = s₁.mem := m₃.trans m₂
    refine ⟨k₁.congr ?_ (by rw [rd₃, rd₂]) (by rw [wr₃, wr₂]), ?_, ?_, hc₃, fun i hi' => ?_, fun kv hkv => ?_,
      by rw [hmem]; exact f₁, fun r h1 h2 h3 h4 => ?_,
      by rw [rd₃, rd₂, rd₁, hi.rd], by rw [wr₃, wr₂, wr₁, hi.wr]⟩
    · rw [o₃ _ (by decide), o₂ _ (by decide)]
    · rw [o₃ _ (by decide), o₂ _ (by decide), kp₁]; rfl
    · rw [o₃ _ (by decide), r₂, o₁ _ (by decide) (by decide) (by decide), hx0, hstep k hk]
    · rw [hmem]
      by_cases he : i = e₀ + k
      · subst he
        rw [hF k hk]; exact E₁
      · exact (hi.ent i (by omega_arith)).congr fun j hj => P₁ i (by omega_arith) he j hj
    · show s₃.mem.readW (wordAddr (s₃.gpr sb) kv.1) 64 = kv.2
      rw [hmem, o₃ _ (by decide), o₂ _ (by decide)]; exact m₁ kv hkv
    · rw [o₃ r (fun h => h1 (by subst h; decide)), o₂ r h3, o₁ r h1 h2 h4, hi.regs r h1 h2 h3 h4]
  obtain hz : (s₃.gpr t1 == 0) = decide (N - (k + 1) = 0) := by
    rw [hc₃, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega_arith
    · intro h; rw [h]
  by_cases hl : k + 1 = N
  · refine .inl ⟨(eval_nonzero s₃ t1).trans (by rw [hz]; simp; omega_arith),
      by rw [show k + 1 = N from hl] at hinv; exact hinv⟩
  · exact .inr ⟨(eval_nonzero s₃ t1).trans (by rw [hz]; simp; omega_arith), N - (k + 1), by omega_arith, k + 1, rfl,
      by omega_arith, hinv⟩

/-! ## The tables -/

/-- What the table's construction leaves: entry `i` holds word `perm i` of the schedule. -/
structure KeysPost (s₀ : State) (b sched : Addr) (g : Nat) (perm : Nat → Nat) (s : State) : Prop where
  pre : KeyPre s b sched
  ent : ∀ i < 8 * g + 2,
    EntryOk s.mem b i (Spec.Camellia.wordAt s₀.mem (sched + BitVec.ofNat 64 (8 * perm i)))
  masks : MasksOk s
  frame : Frame [⟨b, 8 * endSlot⟩] s₀.mem s.mem
  regs : ∀ r, r ∉ layerWrites → r ≠ kp → r ≠ .x0 → r ≠ .x3 → r ≠ .x4 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem add8 (x : Addr) {w : Nat} :
    x + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (8 * (w + 1)) := by
  rw [addr_add, show 8 * w + 8 = 8 * (w + 1) by omega_arith]

theorem sub8 (x : Addr) {w : Nat} :
    x + BitVec.ofNat 64 (8 * (w + 1)) - BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (8 * w) := by
  rw [VG.Offset.add_ofNat_sub _ (by omega_arith), show 8 * (w + 1) - 8 = 8 * w by omega_arith]

theorem encKeys_wp {s₀ : State} {b sched : Addr} {g : Nat} (hg : g = 3 ∨ g = 4) (hk : KeyPre s₀ b sched)
    (hx0 : s₀.gpr .x0 = sched) (ht1 : s₀.gpr t1 = BitVec.ofNat 64 (8 * g + 2)) (hm : MasksOk s₀) :
    WP isa encKeys s₀ fun s => KeysPost s₀ b sched g id s ∧ s.gpr .x4 = s₀.gpr .x4 := by
  obtain hg4 : g ≤ 4 := by omega_arith
  obtain ⟨s₁, e₁, k₁, o₁, m₁, rd₁, wr₁⟩ := setKp_ok s₀
  unfold encKeys
  refine WP.seq (WP.of_runBlock ⟨s₁, e₁, ?_⟩)
  obtain hinv : KeyInv s₀ b sched 0 (8 * g + 2) id (fun i => Spec.Camellia.wordAt s₀.mem
      (sched + BitVec.ofNat 64 (8 * i))) 0 s₁ := by
    refine ⟨hk.congr ?_ rd₁ wr₁, ?_, ?_, ?_, fun i hi => by omega_arith, fun kv hkv => ?_, ?_, fun r h1 h2 _ _ => o₁ r h2,
      rd₁, wr₁⟩
    · rw [o₁ _ (by decide)]
    · rw [k₁, hk.base]; simp
    · rw [o₁ _ (by decide), hx0]; simp
    · rw [o₁ _ (by decide), ht1, Nat.sub_zero]
    · show s₁.mem.readW (wordAddr (s₁.gpr sb) kv.1) 64 = kv.2
      rw [m₁, o₁ _ (by decide)]; exact hm kv hkv
    · rw [m₁]; exact Frame.refl _ _
  refine WP.mono (keyLoop_wp (e₀ := 0) (N := 8 * g + 2) (wk := id) (f := fun x => x + BitVec.ofNat 64 8)
    (fun s => addI_ok s .x0 .x0 (imm := 8) (by decide)) (by omega_arith) (fun k hk => by simp; omega_arith)
    (fun k _ => add8 sched) (fun k _ => by simp) (by omega_arith) hinv) fun s h => ?_
  exact ⟨⟨h.pre, fun i hi => h.ent i (by omega_arith), h.masks, h.frame, fun r h1 h2 h3 h4 _ => h.regs r h1 h2 h3 h4,
    h.rd, h.wr⟩, h.regs _ (by decide) (by decide) (by decide) (by decide)⟩

theorem decKeys_wp {s₀ : State} {b sched : Addr} {g : Nat} (hg : g = 3 ∨ g = 4) (hk : KeyPre s₀ b sched)
    (hx0 : s₀.gpr .x0 = sched + BitVec.ofNat 64 (8 * (8 * g))) (ht1 : s₀.gpr t1 = BitVec.ofNat 64 (8 * g - 2))
    (hm : MasksOk s₀) :
    WP isa decKeys s₀ fun s => KeysPost s₀ b sched g (Camellia.decPerm g) s ∧ s.gpr .x4 = s₀.gpr .x4 := by
  obtain hg4 : g ≤ 4 := by omega_arith
  obtain hg3 : 3 ≤ g := by omega_arith
  unfold decKeys
  -- `kw3`, `kw4` to entries 0 and 1.
  obtain ⟨s₂, e₂, k₂, o₂, m₂, rd₂, wr₂⟩ := setKp_ok s₀
  obtain hx0₂ : s₂.gpr .x0 = sched + BitVec.ofNat 64 (8 * (8 * g)) := by rw [o₂ _ (by decide), hx0]
  obtain hk₂ : KeyPre s₂ b sched := hk.congr (o₂ _ (by decide)) rd₂ wr₂
  obtain hm₂ : MasksOk s₂ := fun kv hkv => by
    show s₂.mem.readW (wordAddr (s₂.gpr sb) kv.1) 64 = kv.2
    rw [m₂, o₂ _ (by decide)]; exact hm kv hkv
  obtain hf₂ : Frame [⟨b, 8 * endSlot⟩] s₀.mem s₂.mem := by rw [m₂]; exact Frame.refl _ _
  obtain hkp₂ : s₂.gpr kp = b + BitVec.ofNat 64 (8 * keySlot + 64 * 0) := by
    rw [k₂, hk.base]; simp
  refine WP.seq (WP.of_runBlock ⟨s₂, e₂, ?_⟩)
  refine WP.seq (WP.mono (keyCall_wp hk₂ hkp₂ (by omega_arith) hx0₂ (by omega_arith) hm₂ hf₂)
    fun s₃ ⟨hk₃, kp₃, o₃, t₃, rd₃, wr₃, hm₃, hf₃, E₃, _⟩ => ?_)
  obtain ⟨s₃', e₃', r₃', o₃', m₃', rd₃', wr₃'⟩ := addI_ok s₃ .x0 .x0 (imm := 8) (by decide)
  refine WP.seq (WP.of_runBlock ⟨s₃', e₃', ?_⟩)
  obtain hx0₃ : s₃'.gpr .x0 = sched + BitVec.ofNat 64 (8 * (8 * g + 1)) := by
    rw [r₃', o₃ _ (by decide) (by decide) (by decide), hx0₂, add8]
  obtain hm₃' : MasksOk s₃' := fun kv hkv => by
    show s₃'.mem.readW (wordAddr (s₃'.gpr sb) kv.1) 64 = kv.2
    rw [m₃', o₃' _ (by decide)]; exact hm₃ kv hkv
  refine WP.seq (WP.mono (keyCall_wp (s₀ := s₀) (hk₃.congr (o₃' _ (by decide)) rd₃' wr₃')
    ((o₃' _ (by decide)).trans kp₃) (by omega_arith) hx0₃ (by omega_arith) hm₃' (by rw [m₃']; exact hf₃))
    fun s₄ ⟨hk₄, kp₄, o₄, t₄, rd₄, wr₄, hm₄, hf₄, E₄, P₄⟩ => ?_)
  obtain ⟨s₆, e₆, r₆, o₆, m₆, rd₆, wr₆⟩ := subI_ok s₄ .x0 .x0 (imm := 16) (by decide)
  obtain hx0₆ : s₆.gpr .x0 = sched + BitVec.ofNat 64 (8 * (8 * g - 1)) := by
    rw [r₆, o₄ _ (by decide) (by decide) (by decide), hx0₃, VG.Offset.add_ofNat_sub _ (by omega_arith),
      show 8 * (8 * g + 1) - 16 = 8 * (8 * g - 1) by omega_arith]
  obtain t₆ : s₆.gpr t1 = BitVec.ofNat 64 (8 * g - 2) := by
    rw [o₆ _ (by decide), t₄, o₃' _ (by decide), t₃, o₂ _ (by decide), ht1]
  refine WP.seq (WP.of_runBlock ⟨s₆, e₆, ?_⟩)
  -- The loop: entries 2 to `8 g - 1`.
  let F : Nat → BitVec 64 := fun i =>
    Spec.Camellia.wordAt s₀.mem (sched + BitVec.ofNat 64 (8 * Camellia.decPerm g i))
  obtain hF0 : F 0 = Spec.Camellia.wordAt s₀.mem (sched + BitVec.ofNat 64 (8 * (8 * g))) := by
    simp [F, Camellia.decPerm]
  obtain hF1 : F 1 = Spec.Camellia.wordAt s₀.mem (sched + BitVec.ofNat 64 (8 * (8 * g + 1))) := by
    simp [F, Camellia.decPerm]
  obtain hinv : KeyInv s₀ b sched 2 (8 * g - 2) (fun k => 8 * g - 1 - k) F 0 s₆ := by
    refine ⟨hk₄.congr ?_ ?_ ?_, ?_, by rw [hx0₆, Nat.sub_zero], by rw [t₆, Nat.sub_zero], fun i hi => ?_,
      fun kv hkv => ?_, by rw [m₆]; exact hf₄, fun r h1 h2 h3 h4 => ?_, by rw [rd₆, rd₄, rd₃', rd₃, rd₂],
      by rw [wr₆, wr₄, wr₃', wr₃, wr₂]⟩
    · rw [o₆ _ (by decide)]
    · rw [rd₆]
    · rw [wr₆]
    · rw [o₆ _ (by decide), kp₄]
    · have hmem : s₆.mem = s₄.mem := m₆
      rw [hmem]
      rcases (show i = 0 ∨ i = 1 by omega_arith) with rfl | rfl
      · rw [hF0]; exact E₃.congr fun j hj => by rw [P₄ 0 (by omega_arith) (by omega_arith) j hj, m₃']
      · rw [hF1]; exact E₄
    · show s₆.mem.readW (wordAddr (s₆.gpr sb) kv.1) 64 = kv.2
      rw [m₆, o₆ _ (by decide)]; exact hm₄ kv hkv
    · rw [o₆ r h3, o₄ r h1 h2 h4, o₃' r h3, o₃ r h1 h2 h4, o₂ r h2]
  refine WP.seq (WP.mono (keyLoop_wp (e₀ := 2) (N := 8 * g - 2) (wk := fun k => 8 * g - 1 - k)
    (f := fun x => x - BitVec.ofNat 64 8) (fun s => subI_ok s .x0 .x0 (imm := 8) (by decide)) (by omega_arith)
    (fun k hk => by omega_arith) (fun k hk => ?_) (fun k hk => ?_) (by omega_arith) hinv) fun s h => ?_)
  · have := sub8 sched (w := 8 * g - 1 - (k + 1))
    rwa [show 8 * g - 1 - (k + 1) + 1 = 8 * g - 1 - k by omega_arith] at this
  · simp only [F, Camellia.decPerm, show ¬ 2 + k < 2 by omega_arith, show 2 + k < 8 * g by omega_arith, ↓reduceIte,
      show 8 * g + 1 - (2 + k) = 8 * g - 1 - k by omega_arith]
  -- `kw1`, `kw2` to entries `8 g` and `8 g + 1`.
  have hk₇ := h.pre
  obtain ⟨s₇, e₇, r₇, o₇, m₇, rd₇, wr₇⟩ := subI_ok s .x0 .x0 (imm := 8) (by decide)
  obtain hx0₇ : s₇.gpr .x0 = sched + BitVec.ofNat 64 (8 * 0) := by
    rw [r₇, h.x0, show 8 * g - 1 - (8 * g - 2) = 0 + 1 by omega_arith, sub8]
  obtain hk₇' : KeyPre s₇ b sched := hk₇.congr (o₇ _ (by decide)) rd₇ wr₇
  obtain hm₇ : MasksOk s₇ := fun kv hkv => by
    show s₇.mem.readW (wordAddr (s₇.gpr sb) kv.1) 64 = kv.2
    rw [m₇, o₇ _ (by decide)]; exact h.masks kv hkv
  obtain hkp₇ : s₇.gpr kp = b + BitVec.ofNat 64 (8 * keySlot + 64 * (8 * g)) := by
    rw [o₇ _ (by decide), h.kpos, show 2 + (8 * g - 2) = 8 * g by omega_arith]
  refine WP.seq (WP.of_runBlock ⟨s₇, e₇, ?_⟩)
  refine WP.seq (WP.mono (keyCall_wp (s₀ := s₀) hk₇' hkp₇ (by omega_arith) hx0₇ (by omega_arith) hm₇
      (by rw [m₇]; exact h.frame)) fun s₈ ⟨hk₈, kp₈, o₈, _, rd₈, wr₈, hm₈, hf₈, E₈, P₈⟩ => ?_)
  obtain ⟨s₈', e₈', r₈', o₈', m₈', rd₈', wr₈'⟩ := addI_ok s₈ .x0 .x0 (imm := 8) (by decide)
  refine WP.seq (WP.of_runBlock ⟨s₈', e₈', ?_⟩)
  obtain hm₈' : MasksOk s₈' := fun kv hkv => by
    show s₈'.mem.readW (wordAddr (s₈'.gpr sb) kv.1) 64 = kv.2
    rw [m₈', o₈' _ (by decide)]; exact hm₈ kv hkv
  refine WP.mono (keyCall_wp (s₀ := s₀) (w := 1) (hk₈.congr (o₈' _ (by decide)) rd₈' wr₈')
      ((o₈' _ (by decide)).trans kp₈) (by omega_arith)
      (by rw [r₈', o₈ _ (by decide) (by decide) (by decide), hx0₇, add8]) (by omega_arith) hm₈'
      (by rw [m₈']; exact hf₈)) fun s₉ ⟨hk₉, _, o₉, _, rd₉, wr₉, hm₉, hf₉, E₉, P₉⟩ =>
    ⟨⟨hk₉, fun i hi => ?_, hm₉, hf₉, fun r h1 h2 h3 h4 _ => ?_, by rw [rd₉, rd₈', rd₈, rd₇, h.rd],
      by rw [wr₉, wr₈', wr₈, wr₇, h.wr]⟩, ?_⟩
  · rcases (show i < 8 * g ∨ i = 8 * g ∨ i = 8 * g + 1 by omega_arith) with hi' | rfl | rfl
    · refine (h.ent i (by omega_arith)).congr fun j hj => ?_
      rw [P₉ i (by omega_arith) (by omega_arith) j hj, m₈', P₈ i (by omega_arith) (by omega_arith) j hj, m₇]
    · have hp : Camellia.decPerm g (8 * g) = 0 := by
        unfold Camellia.decPerm
        simp only [show ¬ 8 * g < 2 by omega_arith, show ¬ 8 * g < 8 * g by omega_arith, ↓reduceIte]; omega_arith
      rw [hp]; exact E₈.congr fun j hj => by rw [P₉ _ (by omega_arith) (by omega_arith) j hj, m₈']
    · have hp : Camellia.decPerm g (8 * g + 1) = 1 := by
        unfold Camellia.decPerm
        simp only [show ¬ 8 * g + 1 < 2 by omega_arith, show ¬ 8 * g + 1 < 8 * g by omega_arith, ↓reduceIte]; omega_arith
      rw [hp]; exact E₉
  · rw [o₉ r h1 h2 h4, o₈' r h3, o₈ r h1 h2 h4, o₇ r h3, h.regs r h1 h2 h3 h4]
  · rw [o₉ _ (by decide) (by decide) (by decide), o₈' _ (by decide), o₈ _ (by decide) (by decide) (by decide), o₇ _ (by decide),
      h.regs _ (by decide) (by decide) (by decide) (by decide)]

end VG.Proof.Camellia.AArch64

end

end

/-! ### `Camellia.AArch64.Copy`, which this module and modules that import it used -/

section

/-!
# Copying blocks on AArch64

As on x86-64: `copyBlocks_bounded_wp`: the loop `copyBlocks` copies `c ≥ 1` blocks
of 16 bytes from `x14` to `x15` (areas that do not overlap), through `t0`,
counting down `x17`, and changes nothing else in memory.
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64

open VG VG.AArch64 VG.Impl.Camellia.AArch64
open VG.Impl.Aes.AArch64 (t0)

/-- `ldr t0, [x14, #d]; str t0, [x15, #d]`. -/
theorem copyWord_ok (s : State) {d : Nat} (hd : d % 8 = 0 ∧ d < 32768)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .x14 + BitVec.ofNat 64 d) 8)
    (hw : InRegions s.wr (s.gpr .x15 + BitVec.ofNat 64 d) 8) :
    ∃ s', runBlock isa [.ldr .x t0 .x14 d, .str .x t0 .x15 d] s = some s' ∧
      s'.mem = s.mem.writeW (s.gpr .x15 + BitVec.ofNat 64 d) (s.mem.readW (s.gpr .x14 + BitVec.ofNat 64 d) 64) ∧
      (∀ r, r ≠ t0 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  let v := s.mem.readW (s.gpr .x14 + BitVec.ofNat 64 d) 64
  let s₁ := s.write .x t0 v
  have h15 : s₁.gpr .x15 = s.gpr .x15 := RegUpd.gpr_write_of_ne _ _ _ (by decide)
  have ht : s₁.gpr t0 = v := (RegUpd.gpr_write_self _ _ _ _).trans (BitVec.setWidth_eq _)
  refine ⟨{ s₁ with mem := s₁.mem.writeW (s₁.gpr .x15 + BitVec.ofNat 64 d) (s₁.gpr t0) }, ?_, ?_,
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl⟩
  · have e1 : runBlock isa [.ldr .x t0 .x14 d] s = some s₁ := by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec_ldr_x hd hr]; rfl
    have e2 : runBlock isa [.str .x t0 .x15 d] s₁ =
        some { s₁ with mem := s₁.mem.writeW (s₁.gpr .x15 + BitVec.ofNat 64 d) (s₁.gpr t0) } := by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec_str_x hd (by rw [h15]; exact hw)]
    rw [show ([.ldr .x t0 .x14 d, .str .x t0 .x15 d] : List Instr) =
      [.ldr .x t0 .x14 d] ++ [.str .x t0 .x15 d] from rfl, runBlock_append', e1, Option.bind_some, e2]
  · show s.mem.writeW (s₁.gpr .x15 + BitVec.ofNat 64 d) (s₁.gpr t0) = _
    rw [h15, ht]

/-- Copying, after `j` of `c` blocks. -/
structure CopyInv (A B : Addr) (c : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  src : s.gpr .x14 = A + BitVec.ofNat 64 (16 * j)
  dst : s.gpr .x15 = B + BitVec.ofNat 64 (16 * j)
  cnt : s.gpr .x17 = BitVec.ofNat 64 (c - j)
  copied : ∀ t < 16 * j, s.mem (B + BitVec.ofNat 64 t) = s₀.mem (A + BitVec.ofNat 64 t)
  frame : Frame [⟨B, 16 * c⟩] s₀.mem s.mem
  regs : ∀ r, r ≠ .x14 → r ≠ .x15 → r ≠ .x17 → r ≠ t0 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem copyBlocks_bounded_wp {A B : Addr} {c : Nat} {s₀ : State} (hc : 0 < c) (hcBound : c ≤ 17)
    (hA : ∀ t < 2 * c, InRegions (s₀.rd ++ s₀.wr) (A + BitVec.ofNat 64 (8 * t)) 8)
    (hB : ∀ t < 2 * c, InRegions s₀.wr (B + BitVec.ofNat 64 (8 * t)) 8)
    (hsep : Region.Disjoint ⟨A, 16 * c⟩ ⟨B, 16 * c⟩) (hs : CopyInv A B c s₀ 0 s₀) :
    WP isa copyBlocks s₀ (CopyInv A B c s₀ c) := by
  refine WP.loop (M := isa) (fun n s => ∃ j, n = c - j ∧ j < c ∧ CopyInv A B c s₀ j s)
    (fun n s hs => ?_) c s₀ ⟨0, by omega_arith, hc, hs⟩
  obtain ⟨j, rfl, hj, hi⟩ := hs
  have hA0 := hA (2 * j) (by omega_arith)
  have hA1 := hA (2 * j + 1) (by omega_arith)
  have hB0 := hB (2 * j) (by omega_arith)
  have hB1 := hB (2 * j + 1) (by omega_arith)
  have hfA : Frame [⟨B, 16 * c⟩] s₀.mem s.mem := hi.frame
  have hAs : ∀ t < 16 * c, s.mem (A + BitVec.ofNat 64 t) = s₀.mem (A + BitVec.ofNat 64 t) := fun t ht =>
    hfA.bytes (R := ⟨A, 16 * c⟩) (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hsep)
      (by simp only; omega_arith) ht
  obtain ⟨s₁, e₁, m₁, g₁, rd₁, wr₁⟩ := copyWord_ok s (d := 0) (by decide)
    (by rw [hi.rd, hi.wr, hi.src, addr_add, show 16 * j + 0 = 8 * (2 * j) by omega_arith]; exact hA0)
    (by rw [hi.wr, hi.dst, addr_add, show 16 * j + 0 = 8 * (2 * j) by omega_arith]; exact hB0)
  obtain ⟨s₂, e₂, m₂, g₂, rd₂, wr₂⟩ := copyWord_ok s₁ (d := 8) (by decide)
    (by rw [rd₁, wr₁, hi.rd, hi.wr, g₁ _ (by decide), hi.src, addr_add,
      show 16 * j + 8 = 8 * (2 * j + 1) by omega_arith]; exact hA1)
    (by rw [wr₁, hi.wr, g₁ _ (by decide), hi.dst, addr_add, show 16 * j + 8 = 8 * (2 * j + 1) by omega_arith]; exact hB1)
  obtain ⟨s₃, e₃, a₃, o₃, m₃, rd₃, wr₃⟩ := addI_ok s₂ .x14 .x14 (imm := 16) (by decide)
  obtain ⟨s₄, e₄, a₄, o₄, m₄, rd₄, wr₄⟩ := addI_ok s₃ .x15 .x15 (imm := 16) (by decide)
  obtain ⟨s₅, e₅, c₅, o₅, m₅, rd₅, wr₅⟩ := subI_ok s₄ .x17 .x17 (imm := 1) (by decide)
  refine WP.of_runBlock ⟨s₅, by
    rw [show ([Instr.ldr .x t0 .x14 0, .str .x t0 .x15 0, .ldr .x t0 .x14 8, .str .x t0 .x15 8,
      .addImm .x .x14 .x14 16, .addImm .x .x15 .x15 16, .subImm .x .x17 .x17 1] : List Instr) =
      [.ldr .x t0 .x14 0, .str .x t0 .x15 0] ++ ([.ldr .x t0 .x14 8, .str .x t0 .x15 8] ++
      ([.addImm .x .x14 .x14 16] ++ ([.addImm .x .x15 .x15 16] ++ [.subImm .x .x17 .x17 1]))) from rfl,
      runBlock_append', e₁, Option.bind_some, runBlock_append', e₂, Option.bind_some, runBlock_append', e₃,
      Option.bind_some, runBlock_append', e₄, Option.bind_some, e₅], ?_⟩
  have hn : 16 * c < 2 ^ 64 := by omega_arith
  have r1 : s₁.gpr .x15 = B + BitVec.ofNat 64 (16 * j) := by rw [g₁ _ (by decide), hi.dst]
  have a1 : s₁.gpr .x14 = A + BitVec.ofNat 64 (16 * j) := by rw [g₁ _ (by decide), hi.src]
  have hm : s₅.mem = (s₁.mem.writeW (B + BitVec.ofNat 64 (16 * j + 8))
      (s₁.mem.readW (A + BitVec.ofNat 64 (16 * j + 8)) 64)) := by
    rw [m₅, m₄, m₃, m₂, r1, a1, addr_add, addr_add]
  have hm₁ : s₁.mem = s.mem.writeW (B + BitVec.ofNat 64 (16 * j))
      (s.mem.readW (A + BitVec.ofNat 64 (16 * j)) 64) := by
    rw [m₁, hi.dst, hi.src, addr_add, addr_add, Nat.add_zero]
  -- `s₁` and `s` agree on `A`'s area.
  have hA₁ : ∀ t < 16 * c, s₁.mem (A + BitVec.ofNat 64 t) = s.mem (A + BitVec.ofNat 64 t) := fun t ht => by
    rw [hm₁, writeW_readW_apply, ite_eq_right (not_in_of_disjoint hsep ht (by omega_arith) hn)]
  have hc₅ : s₅.gpr .x17 = BitVec.ofNat 64 (c - (j + 1)) := by
    rw [c₅, o₄ _ (by decide), o₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hi.cnt,
      VG.Offset.ofNat_sub_ofNat (by omega_arith), show c - j - 1 = c - (j + 1) by omega_arith]
  have hinv : CopyInv A B c s₀ (j + 1) s₅ := by
    refine ⟨?_, ?_, hc₅, fun t ht => ?_, hi.frame.trans fun x hx => ?_, fun r h1 h2 h3 h4 => ?_,
      by rw [rd₅, rd₄, rd₃, rd₂, rd₁, hi.rd], by rw [wr₅, wr₄, wr₃, wr₂, wr₁, hi.wr]⟩
    · rw [o₅ _ (by decide), o₄ _ (by decide), a₃, g₂ _ (by decide), a1, addr_add,
        show 16 * j + 16 = 16 * (j + 1) by omega_arith]
    · rw [o₅ _ (by decide), a₄, o₃ _ (by decide), g₂ _ (by decide), r1, addr_add,
        show 16 * j + 16 = 16 * (j + 1) by omega_arith]
    · rw [hm, writeW_readW_apply]
      by_cases h8 : 16 * j + 8 ≤ t
      · rw [ite_eq_left (by rw [off_sub_toNat B h8 (by omega_arith)]; omega_arith), off_sub_toNat B h8 (by omega_arith), addr_add,
          show 16 * j + 8 + (t - (16 * j + 8)) = t by omega_arith, hA₁ t (by omega_arith), hAs t (by omega_arith)]
      · rw [ite_eq_right (off_sub_not B (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith)), hm₁,
          writeW_readW_apply]
        by_cases h0 : 16 * j ≤ t
        · rw [ite_eq_left (by rw [off_sub_toNat B h0 (by omega_arith)]; omega_arith), off_sub_toNat B h0 (by omega_arith), addr_add,
            show 16 * j + (t - 16 * j) = t by omega_arith, hAs t (by omega_arith)]
        · rw [ite_eq_right (off_sub_not B (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith))]
          exact hi.copied t (by omega_arith)
    · have hout : ∀ e, e + 8 ≤ 16 * c → ¬ (x - (B + BitVec.ofNat 64 e)).toNat < 8 := fun e he h =>
        hx _ (List.mem_singleton_self _) (VG.Offset.sub_base B he _ (by simp only [Region.Contains]; omega_arith))
      rw [hm, writeW_readW_apply, ite_eq_right (hout _ (by omega_arith)), hm₁, writeW_readW_apply,
        ite_eq_right (hout _ (by omega_arith))]
    · rw [o₅ r h3, o₄ r h2, o₃ r h1, g₂ r h4, g₁ r h4, hi.regs r h1 h2 h3 h4]
  have hz : (s₅.gpr .x17 == 0) = decide (c - (j + 1) = 0) := by
    rw [hc₅, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega_arith
    · intro h; rw [h]
  by_cases hl : j + 1 = c
  · refine .inl ⟨(eval_nonzero s₅ .x17).trans (by rw [hz]; simp; omega_arith),
      by rw [show j + 1 = c from hl] at hinv; exact hinv⟩
  · exact .inr ⟨(eval_nonzero s₅ .x17).trans (by rw [hz]; simp; omega_arith), c - (j + 1), by omega_arith, j + 1, rfl,
      by omega_arith, hinv⟩

end VG.Proof.Camellia.AArch64

end

end

/-! ### `Camellia.AArch64.Prologue`, which this module and modules that import it used -/

section

/-!
# Camellia's prologue and epilogue on AArch64

Saving and restoring the callee-saved registers `x19`–`x28` in their slots
(`save_ok`, `restore_ok`, by symbolic execution of the stores and loads),
and setting the masks of the layers (`setSlots_ok`, by evaluation: the
masks are constants of the lane domain).
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64

open VG VG.AArch64 VG.AArch64.Straight VG.Bitslice VG.Impl.Camellia.AArch64
open VG.Impl.Aes.AArch64 (q sb t0 t1 kp movR ldS stS imm)

theorem savedSlot_eq : savedSlot = 368 := rfl

/-! ## Saving and restoring the callee-saved registers -/

/-- The callee-saved registers the code uses, in the order of `savedRegs`. -/
def sreg (i : Nat) : Reg := ((savedRegs.map (·.1))[i]?).getD .x19

theorem savedRegs_eq : savedRegs = (List.range 10).map fun i => (sreg i, savedSlot + i) := by decide

/-- The saved registers are in their slots. -/
def Saved (s₀ : State) (b : Addr) (m : Mem) : Prop :=
  ∀ i < 10, m.readW (wordAddr b (savedSlot + i)) 64 = s₀.gpr (sreg i)

/-- The saved registers' slots. -/
def savedRegion (b : Addr) : Region := ⟨b + BitVec.ofNat 64 (8 * savedSlot), 80⟩

theorem sreg_ne_sb : ∀ i < 10, sreg i ≠ sb := by decide

theorem save_ok {s : State} {b : Addr} (hw : (⟨b, 8 * slots⟩ : Region) ∈ s.wr) (hb : s.gpr sb = b) :
    ∃ s', runBlock isa saveRegs s = some s' ∧ Saved s b s'.mem ∧ s'.gpr = s.gpr ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame [savedRegion b] s.mem s'.mem ∧
      ∀ k, (k < savedSlot ∨ savedSlot + 10 ≤ k) → k < 2 ^ 58 → slotW s' k = slotW s k := by
  let L : List (Nat × Reg) := (List.range 10).map fun i => (savedSlot + i, sreg i)
  have hL : saveRegs = L.map fun x => stS x.1 x.2 := by
    rw [saveRegs, savedRegs_eq]; simp only [L, List.map_map]; rfl
  have hslots : L.map (·.1) = (List.range 10).map fun i => savedSlot + i := by
    simp only [L, List.map_map]; rfl
  rw [slots_eq] at hw
  obtain ⟨s', e', g', rd', wr', f', o', v'⟩ := stS_list_ok (savedRegion b) L s (by rw [hslots]; decide)
    (fun x hx => by
      simp only [L, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨by rw [savedSlot_eq]; omega, ⟨_, hw, ?_⟩, ?_⟩
      · rw [hb]; exact VG.Offset.contains_base b (by rw [savedSlot_eq]; omega) (by rw [savedSlot_eq]; omega)
      · rw [hb, savedRegion, wordAddr]
        exact VG.Offset.contains _ (by omega_using []) (by omega) (by rw [savedSlot_eq]; omega_using []))
  refine ⟨s', by rw [hL]; exact e', fun i hi => ?_, g', rd', wr', f', fun k hk hk' => o' k ?_ hk'⟩
  · have := v' (savedSlot + i, sreg i) (by simp only [L, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩)
    simp only [slotW, g', hb] at this
    exact this
  · rw [hslots]
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro i hi h; omega_using [hk, hi, h]

theorem restore_ok {s₀ s : State} {b : Addr} (hw : (⟨b, 8 * slots⟩ : Region) ∈ s.wr) (hb : s.gpr sb = b)
    (hs : Saved s₀ b s.mem) :
    ∃ s', runBlock isa restoreRegs s = some s' ∧ (∀ i < 10, s'.gpr (sreg i) = s₀.gpr (sreg i)) ∧
      (∀ r, (∀ i < 10, r ≠ sreg i) → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  let L : List (Reg × Nat) := (List.range 10).map fun i => (sreg i, savedSlot + i)
  have hL : restoreRegs = L.map fun x => ldS x.1 x.2 := by
    rw [restoreRegs, savedRegs_eq]
  have hregs : L.map (·.1) = (List.range 10).map sreg := by simp only [L, List.map_map]; rfl
  rw [slots_eq] at hw
  obtain ⟨s', e', m', rd', wr', o', v'⟩ := ldS_list_ok L s
    (fun x hx => by
      simp only [L, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx; exact sreg_ne_sb i hi)
    (by rw [hregs]; decide)
    (fun x hx => by
      simp only [L, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨by rw [savedSlot_eq]; omega, ⟨_, List.mem_append_right _ hw, ?_⟩⟩
      rw [hb]; exact VG.Offset.contains_base b (by rw [savedSlot_eq]; omega) (by rw [savedSlot_eq]; omega))
  refine ⟨s', by rw [hL]; exact e', fun i hi => ?_, fun r hr => o' r ?_, m', rd', wr'⟩
  · rw [v' (sreg i, savedSlot + i) (by simp only [L, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩), slotW, hb]
    exact hs i hi
  · rw [hregs]
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    exact fun i hi h => hr i hi h.symm

/-! ## The masks -/

/-- The masks' slots, below the table. -/
def maskCfg : Cfg := { base := sb, slots := keySlot, ext := sb, exts := 0 }

def maskPost (e : Env (Nat × Nat)) : Bool := layerMasks.all fun kv => e.slot kv.1 == some (kv.2.toNat, 0)

theorem setSlots_check :
    check (lanes 64 1) maskCfg (fun _ => none) (setSlots layerMasks) (linEnvG [] [] []) maskPost = true := by
  decide +kernel

theorem setSlots_ok {s : State} {b : Addr} (hw : (⟨b, 8 * slots⟩ : Region) ∈ s.wr) (hb : s.gpr sb = b) :
    ∃ s', runBlock isa (setSlots layerMasks) s = some s' ∧ MasksOk s' ∧
      (∀ r, r ≠ t0 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Frame [⟨b, 8 * keySlot⟩] s.mem s'.mem := by
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ setSlots_check
  have hok : Ok maskCfg s :=
    Ok.of_region hw hb.symm (by show 8 * keySlot ≤ 8 * slots; rw [keySlot_eq, slots_eq]; omega_using [])
      (by show 8 * keySlot < 2 ^ 64; rw [keySlot_eq]; decide) rfl
  have hrel : Rel (LaneRel 1 0) maskCfg (fun _ => none) (linEnvG [] [] []) s := by
    refine ⟨fun r a h => ?_, fun k a _ h => ?_, fun _ _ _ h => ?_, fun _ _ h => ?_⟩ <;>
      simp [linEnvG] at h
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  have hall : ∀ r, r ≠ t0 → ((setSlots layerMasks).all fun i => !clobbers i r) = true := by
    intro r hr
    have : ((setSlots layerMasks).all fun i => (dsts i).all (· == t0)) = true := by
      decide +kernel
    refine List.all_eq_true.mpr fun i hi => ?_
    simpa using clobbers_eq_false_of_all (List.all_eq_true.mp this i hi) (by simpa using hr)
  refine ⟨s', hs', fun kv hkv => ?_, fun r hr => p.other r (by simp [hall r hr]), p.rd, p.wr, ?_⟩
  · have h := List.all_eq_true.mp hpost kv hkv
    simp only [beq_iff_eq] at h
    have hr := p.rel.slot kv.1 _ (by simp only [maskCfg]; exact mask_lt hkv) h
    simp only [maskCfg] at hr
    apply BitVec.eq_of_getLsbD_eq
    intro q hq
    show (s'.mem.readW (wordAddr (s'.gpr sb) kv.1) 64).getLsbD q = _
    rw [hr.2 q hq, par_zero, Bool.xor_false]
    rfl
  · have := p.frame
    simpa [slotRegion, maskCfg, hb] using this

end VG.Proof.Camellia.AArch64

end

end

/-!
# The layers' masks in the scratch buffer, on AArch64
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64

open VG VG.AArch64 VG.AArch64.Straight VG.Impl.Camellia.AArch64
open VG.Impl.Aes.AArch64 (sb)

/-- The masks, in the memory at `b`. -/
def MasksAt (m : Mem) (b : Addr) : Prop := ∀ kv ∈ layerMasks, m.readW (wordAddr b kv.1) 64 = kv.2

theorem MasksOk.at {s : State} {b : Addr} (h : MasksOk s) (hb : s.gpr sb = b) : MasksAt s.mem b :=
  fun kv hkv => by rw [← hb]; exact h kv hkv

theorem MasksAt.ok {s : State} {b : Addr} (h : MasksAt s.mem b) (hb : s.gpr sb = b) : MasksOk s :=
  fun kv hkv => by show s.mem.readW (wordAddr (s.gpr sb) kv.1) 64 = kv.2; rw [hb]; exact h kv hkv

theorem inRd {s : State} {a : Addr} {n : Nat} (h : InRegions s.wr a n) : InRegions (s.rd ++ s.wr) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

end VG.Proof.Camellia.AArch64
