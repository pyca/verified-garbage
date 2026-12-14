module

public import VerifiedGarbage.Proof.Aes.RISCV64.Prologue
public import VerifiedGarbage.Proof.Aes.Blocks
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
import VerifiedGarbage.Proof.Framework.RISCV64.Loops
public import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.RISCV64.Bytes
public import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.RISCV64.Words64
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Proof.Aes.RISCV64.Common
import VerifiedGarbage.Proof.Framework.RISCV64.Align
public import VerifiedGarbage.Impl.Aes.RISCV64.Ctr32
public import VerifiedGarbage.Proof.Framework.RISCV64.Spill
import VerifiedGarbage.Proof.Aes.RISCV64.Ecb
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.ReadHalves

/-! ### `Aes.RISCV64.Group`, which only this module used -/

section

/-!
# One group of counter-mode blocks on RISC-V

As on x86-64 (`Proof/Aes/X86_64/Group.lean`): `ctrBlocks` builds the
counter blocks `c + b` (`b < 4`) from the slots of the counter block
(`ctrBlocks_wp`, then `ctr_inRel` for `InRel`), `encrypt4` encrypts them
(`Encrypt.lean`), and `xorFull` or `xorTail` XOR the keystream into the
data, a byte at a time (`Bytes.loadLE64_ok`, `Bytes.storeLE64_ok`). The last
four bytes of each counter block are stored big-endian, a byte at a time
(`ByteLoad.storeBE_ok`), into the high half of the slot that holds bytes
8–11, and the slot is loaded whole.
-/

@[expose] public section

namespace VG.Proof.Aes.RISCV64

open VG VG.RISCV64 VG.RISCV64.Straight VG.RISCV64.Align VG.RISCV64.Steps VG.Bitslice
  VG.Impl.Aes.RISCV64 VG.Proof.Aes

theorem q_ctr : ∀ c < 4, q c ≠ sb ∧ q (c + 4) ≠ sb ∧ q c ≠ t0 ∧ q (c + 4) ≠ t0 ∧ q c ≠ q (c + 4) ∧
    q c ≠ t1 ∧ q (c + 4) ≠ t1 ∧ q c ≠ t2 ∧ q (c + 4) ≠ t2 := by
  decide

/-! ## Words in memory -/

/-- Bit `8 i + t` of a 32-bit read is bit `t` of byte `i`. -/
theorem readW32_bit (m : Mem) (a : Addr) {i t : Nat} (hi : i < 4) (ht : t < 8) :
    (m.readW a 32).getLsbD (8 * i + t) = (m (a + BitVec.ofNat 64 i)).getLsbD t := by
  rw [Mem.readW_byte m a hi, BitVec.getLsbD_extractLsb']
  simp [ht]

/-- A 32-bit store into the high half of a 64-bit word. -/
theorem readW_writeW_hi (m : Mem) (a : Addr) (x : BitVec 32) :
    (m.writeW (a + BitVec.ofNat 64 4) x).readW a 64 = x ++ m.readW a 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨k, t, ht, rfl⟩ : ∃ k t, t < 8 ∧ i = 8 * k + t :=
    ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod i 8).symm⟩
  obtain hk : k < 8 := by omega_using [hi]
  rw [readW_bit _ _ hk ht, writeW_apply, off_toNat a (by omega_using [hi]) (by omega_using []), BitVec.getLsbD_append]
  by_cases h4 : k < 4
  · rw [ite_eq_right (show ¬ 4 ≤ k by omega_using [h4]), ite_eq_right (show ¬ 2 ^ 64 + k - 4 < 32 / 8 by omega_using []),
      ite_eq_left (show 8 * k + t < 32 by omega_using [ht, h4]), readW32_bit _ _ h4 ht]
  · rw [ite_eq_left (show 4 ≤ k by omega_using [h4]), ite_eq_left (show k - 4 < 32 / 8 by omega_using [hi]),
      ite_eq_right (show ¬ 8 * k + t < 32 by omega_using [h4]), BitVec.getLsbD_extractLsb',
      BitVec.setWidth_eq]
    simp only [ht, decide_true, Bool.true_and]
    congr 1; omega_using [h4]

/-! ## The counter blocks -/

/-- The words of the counter block: bytes 0–7, bytes 8–11, and the counter. -/
abbrev cloW (m : Mem) (b : Addr) : BitVec 64 := m.readW (b + BitVec.ofNat 64 (8 * 59)) 64
abbrev chiLo (m : Mem) (b : Addr) : BitVec 32 := m.readW (b + BitVec.ofNat 64 (8 * 60)) 32
abbrev numW (m : Mem) (b : Addr) : BitVec 64 := m.readW (b + BitVec.ofNat 64 (8 * 61)) 64

/-- The last four bytes of counter block `c + i`, as `storeBE` stores them. -/
def ctrW (C : BitVec 64) (i : Nat) : BitVec 32 := byteRev32 ((C + BitVec.ofNat 64 i).setWidth 32)

/-- The high word of counter block `c + i`. -/
def hiWord (lo : BitVec 32) (C : BitVec 64) (i : Nat) : BitVec 64 := ctrW C i ++ lo

/-- The address `storeBE` stores to. -/
abbrev ctrAddr (b : Addr) : Addr := b + BitVec.ofNat 64 (8 * 60 + 4)

theorem ctrAddr_eq (b : Addr) : ctrAddr b = b + BitVec.ofNat 64 (8 * 60) + BitVec.ofNat 64 4 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Four bytes stored big-endian are the byte-reversed word. -/
theorem writeBytes_be4 (m : Mem) (a : Addr) (v : BitVec 64) :
    WriteBytes.writeBytes m a (ByteLoad.beBytes 4 v) = m.writeW a (byteRev32 (v.setWidth 32)) := by
  funext x
  simp only [WriteBytes.writeBytes, ByteLoad.beBytes_length, Mem.writeW, Mem.write]
  by_cases h : (x - a).toNat < 4
  · rw [ite_eq_left h, ite_eq_left (show (x - a).toNat < 32 / 8 from h)]
    simp only [ByteLoad.beBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h, Option.map_some, Option.getD_some]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hj,
      decide_true, Bool.true_and]
    rw [byteRev32_getLsbD _ (by omega_using [h, hj]), BitVec.getLsbD_setWidth,
      show (8 * (x - a).toNat + j) / 8 = (x - a).toNat by omega_using [hj],
      show (8 * (x - a).toNat + j) % 8 = j by omega_using [hj]]
    rw [decide_eq_true (show 8 * (x - a).toNat + j < 8 * (32 / 8) by omega_using [h, hj]), Bool.true_and,
      show 4 - 1 - (x - a).toNat = 3 - (x - a).toNat from rfl,
      decide_eq_true (show 8 * (3 - (x - a).toNat) + j < 32 by omega_using [hj]), Bool.true_and]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (x - a).toNat < 32 / 8 from h)]

theorem ctrBlock_wp {s : State} {X b : Addr} {c : Nat} (hc : c < 4) (hs : Scr s X 2048)
    (hb : s.gpr sb = b) {P : State → Prop}
    (h : ∀ s', s'.gpr (q c) = cloW s.mem b →
      s'.gpr (q (c + 4)) = hiWord (chiLo s.mem b) (numW s.mem b) c →
      (∀ r, r ≠ q c → r ≠ q (c + 4) → r ≠ t0 → r ≠ t1 → s'.gpr r = s.gpr r) →
      s'.mem = s.mem.writeW (ctrAddr b) (ctrW (numW s.mem b) c) → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → P s') :
    WP isa (.block (ctrBlock c)) s P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := q_ctr c hc
  obtain hw' : (⟨X, 2048⟩ : Region) ∈ s.rd ++ s.wr := List.mem_append_right _ hs.wr
  obtain al : ∀ k, 8 * k < 2048 → (b + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := fun k hk => by
    rw [← hb]; exact wordAddr_al hs.al k hk
  obtain cn : ∀ d n, d + n + 7 ≤ 2048 → (⟨X, 2048⟩ : Region).Contains (b + BitVec.ofNat 64 d) n :=
    fun d n h => by rw [← hb]; exact hs.contains h (by decide)
  simp only [ctrBlock, ldS, cLo, cNum, cHi]
  rw [List.append_assoc, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
  refine wp_ld (by decide) (by rw [hb]) (al 59 (by decide)) ⟨_, hw', cn _ _ (by decide)⟩
    fun s₁ u₁ => ?_
  obtain hb₁ : s₁.gpr sb = b := by rw [u₁.other _ (Ne.symm h1), hb]
  refine wp_ld (by decide) (by rw [hb₁]) (al 61 (by decide))
    ⟨_, by rw [u₁.rd, u₁.wr]; exact hw', cn _ _ (by decide)⟩ fun s₂ u₂ => ?_
  refine wp_addi (imm := c) (by omega_using [hc]) fun s₃ u₃ => ?_
  obtain hb₃ : s₃.gpr sb = b := by rw [u₃.other _ (by decide), u₂.other _ (by decide), hb₁]
  obtain ht₃ : s₃.gpr t0 = numW s.mem b + BitVec.ofNat 64 c := by
    rw [u₃.gpr, u₂.gpr, u₁.mem]
  rw [WP.block_append_iff (M := isa)]
  obtain hin4 : ∀ j < 4, InRegions s₃.wr (s₃.gpr sb + BitVec.ofNat 64 (8 * 60 + 4 + j)) 1 :=
    fun j hj => ⟨_, (by rw [u₃.wr, u₂.wr, u₁.wr]; exact hs.wr), (by
      rw [hb₃]; exact cn _ _ (by omega_using [hj]))⟩
  refine WP.mono (ByteLoad.storeBE_ok (v := t0) (tmp := t1) (n := sb) (off := 8 * 60 + 4) (w := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) hin4) fun s₄ e₄ => ?_
  obtain hm₄ : s₄.mem = s.mem.writeW (ctrAddr b) (ctrW (numW s.mem b) c) := by
    rw [e₄, RegUpd.mem_write]
    show WriteBytes.writeBytes s₃.mem _ _ = _
    rw [writeBytes_be4, ht₃, hb₃, u₃.mem, u₂.mem, u₁.mem]; rfl
  obtain hb₄ : s₄.gpr sb = b := by
    rw [e₄, RegUpd.gpr_write_of_ne _ _ (by decide)]; exact hb₃
  obtain o₄ : ∀ r, r ≠ t1 → s₄.gpr r = s₃.gpr r := fun r hr => by
    rw [e₄, RegUpd.gpr_write_of_ne _ _ hr]
  obtain rd₄ : s₄.rd = s₃.rd := by rw [e₄]; rfl
  obtain wr₄ : s₄.wr = s₃.wr := by rw [e₄]; rfl
  obtain sp₄ : s₄.sp = s₃.sp := by rw [e₄]; rfl
  refine wp_ld (by decide) (by rw [hb₄]) (al 60 (by decide))
    ⟨_, by rw [rd₄, wr₄, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hw', cn _ _ (by decide)⟩
    fun s₅ u₅ => WP.block_nil ?_
  refine h s₅ ?_ ?_ (fun r r1 r2 r3 r4 => ?_) (by rw [u₅.mem, hm₄])
    (by rw [u₅.rd, rd₄, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₅.wr, wr₄, u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₅.sp, sp₄, u₃.sp, u₂.sp, u₁.sp])
  · rw [u₅.other _ h5, o₄ _ h6, u₃.other _ h3, u₂.other _ h3, u₁.gpr]
  · rw [u₅.gpr, hm₄, ctrAddr_eq, readW_writeW_hi]; rfl
  · rw [u₅.other _ r2, o₄ _ r4, u₃.other _ r3, u₂.other _ r3, u₁.other _ r1]

theorem numW_ctr (m : Mem) (b : Addr) (x : BitVec 32) :
    numW (m.writeW (ctrAddr b) x) b = numW m b :=
  Mem.readW_writeW_sep (Offset.sep b (d := 8 * 61) (n := 8) (e := 8 * 60 + 4) (k := 4) (by omega_using [])
    (by omega_using []) (by omega_using [])) (by decide)

theorem cloW_ctr (m : Mem) (b : Addr) (x : BitVec 32) :
    cloW (m.writeW (ctrAddr b) x) b = cloW m b :=
  Mem.readW_writeW_sep (Offset.sep b (d := 8 * 59) (n := 8) (e := 8 * 60 + 4) (k := 4) (by omega_using [])
    (by omega_using []) (by omega_using [])) (by decide)

theorem chiLo_ctr (m : Mem) (b : Addr) (x : BitVec 32) :
    chiLo (m.writeW (ctrAddr b) x) b = chiLo m b :=
  Mem.readW_writeW_sep (Offset.sep b (d := 8 * 60) (n := 4) (e := 8 * 60 + 4) (k := 4) (by omega_using [])
    (by omega_using []) (by omega_using [])) (by decide)

theorem q_distinct : ∀ c < 4, ∀ d < 4, c ≠ d →
    q c ≠ q d ∧ q c ≠ q (d + 4) ∧ q (c + 4) ≠ q d ∧ q (c + 4) ≠ q (d + 4) := by
  decide

theorem q_ne_t0' : ∀ c < 8, q c ≠ t0 ∧ q c ≠ t1 ∧ q c ≠ t2 := by decide

/-- The region the counter blocks write: the counter's bytes 12–15 and the
counter, in slots 60 and 61. -/
abbrev ctrRegion (b : Addr) : Region := ⟨ctrAddr b, 12⟩

theorem ctrRegion_contains4 (b : Addr) : (ctrRegion b).Contains (ctrAddr b) (32 / 8) :=
  Offset.contains b (by omega_using []) (by omega_using []) (by omega_using [])

theorem ctrRegion_contains8 (b : Addr) :
    (ctrRegion b).Contains (b + BitVec.ofNat 64 (8 * 61)) (64 / 8) :=
  Offset.contains b (by omega_using []) (by omega_using []) (by omega_using [])

/-- The four counter blocks. -/
theorem ctrBlocks_wp {s : State} {X b : Addr} (hs : Scr s X 2048) (hb : s.gpr sb = b) :
    WP isa (.block ctrBlocks) s fun s' =>
      (∀ c < 4, s'.gpr (q c) = cloW s.mem b ∧
        s'.gpr (q (c + 4)) = hiWord (chiLo s.mem b) (numW s.mem b) c) ∧
      (∀ r, r ∉ sboxWrites → s'.gpr r = s.gpr r) ∧
      Frame [ctrRegion b] s.mem s'.mem ∧ numW s'.mem b = numW s.mem b + 4 ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  unfold ctrBlocks
  repeat rw [WP.block_append_iff (M := isa)]
  obtain keep : ∀ {s s' : State} {c : Nat}, c < 4 →
      (∀ r, r ≠ q c → r ≠ q (c + 4) → r ≠ t0 → r ≠ t1 → s'.gpr r = s.gpr r) →
      ∀ r, (r ∉ sboxWrites ∨ r = sb) → s'.gpr r = s.gpr r := by
    intro s s' c hc h r hr
    have : r ≠ q c ∧ r ≠ q (c + 4) ∧ r ≠ t0 ∧ r ≠ t1 := by
      have := q_ctr c hc
      rcases hr with hr | rfl
      · refine ⟨fun h => hr ?_, fun h => hr ?_, fun h => hr (h ▸ by decide),
          fun h => hr (h ▸ by decide)⟩ <;> (subst h; unfold q; split <;> decide)
      · exact ⟨this.1.symm, this.2.1.symm, by decide, by decide⟩
    exact h r this.1 this.2.1 this.2.2.1 this.2.2.2
  refine ctrBlock_wp (c := 0) (by omega_arith) hs hb fun s₁ a₁ b₁ o₁ m₁ rd₁ wr₁ sp₁ => ?_
  obtain hb₁ : s₁.gpr sb = b := (keep (by omega_arith) o₁ sb (.inr rfl)).trans hb
  obtain hs₁ : Scr s₁ X 2048 := hs.congr wr₁ (by rw [hb₁, hb])
  refine ctrBlock_wp (c := 1) (by omega_arith) hs₁ hb₁ fun s₂ a₂ b₂ o₂ m₂ rd₂ wr₂ sp₂ => ?_
  obtain hb₂ : s₂.gpr sb = b := (keep (by omega_arith) o₂ sb (.inr rfl)).trans hb₁
  obtain hs₂ : Scr s₂ X 2048 := hs₁.congr wr₂ (by rw [hb₂, hb₁])
  refine ctrBlock_wp (c := 2) (by omega_arith) hs₂ hb₂ fun s₃ a₃ b₃ o₃ m₃ rd₃ wr₃ sp₃ => ?_
  obtain hb₃ : s₃.gpr sb = b := (keep (by omega_arith) o₃ sb (.inr rfl)).trans hb₂
  obtain hs₃ : Scr s₃ X 2048 := hs₂.congr wr₃ (by rw [hb₃, hb₂])
  refine ctrBlock_wp (c := 3) (by omega_arith) hs₃ hb₃ fun s₄ a₄ b₄ o₄ m₄ rd₄ wr₄ sp₄ => ?_
  obtain hb₄ : s₄.gpr sb = b := (keep (by omega_arith) o₄ sb (.inr rfl)).trans hb₃
  obtain hs₄ : Scr s₄ X 2048 := hs₃.congr wr₄ (by rw [hb₄, hb₃])
  -- The slots read by each block are those of `s`.
  obtain n₁ : numW s₁.mem b = numW s.mem b := by rw [m₁, numW_ctr]
  obtain n₂ : numW s₂.mem b = numW s.mem b := by rw [m₂, numW_ctr, n₁]
  obtain n₃ : numW s₃.mem b = numW s.mem b := by rw [m₃, numW_ctr, n₂]
  obtain n₄ : numW s₄.mem b = numW s.mem b := by rw [m₄, numW_ctr, n₃]
  obtain l₁ : cloW s₁.mem b = cloW s.mem b := by rw [m₁, cloW_ctr]
  obtain l₂ : cloW s₂.mem b = cloW s.mem b := by rw [m₂, cloW_ctr, l₁]
  obtain l₃ : cloW s₃.mem b = cloW s.mem b := by rw [m₃, cloW_ctr, l₂]
  obtain c₁ : chiLo s₁.mem b = chiLo s.mem b := by rw [m₁, chiLo_ctr]
  obtain c₂ : chiLo s₂.mem b = chiLo s.mem b := by rw [m₂, chiLo_ctr, c₁]
  obtain c₃ : chiLo s₃.mem b = chiLo s.mem b := by rw [m₃, chiLo_ctr, c₂]
  rw [l₁] at a₂; rw [c₁, n₁] at b₂
  rw [l₂] at a₃; rw [c₂, n₂] at b₃
  rw [l₃] at a₄; rw [c₃, n₃] at b₄
  obtain hfr₄ : Frame [ctrRegion b] s.mem s₄.mem := by
    rw [m₄, m₃, m₂, m₁]
    exact ((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (ctrRegion_contains4 b)).writeW
      (List.mem_singleton_self _) _ (ctrRegion_contains4 b)).writeW (List.mem_singleton_self _) _
      (ctrRegion_contains4 b)).writeW (List.mem_singleton_self _) _ (ctrRegion_contains4 b)
  simp only [ldS, stS, cNum]
  obtain al : (b + BitVec.ofNat 64 (8 * 61)).toNat % 8 = 0 := by
    rw [← hb]; exact wordAddr_al hs.al 61 (by decide)
  obtain cn : (⟨X, 2048⟩ : Region).Contains (b + BitVec.ofNat 64 (8 * 61)) 8 := by
    rw [← hb]; exact hs.contains (by decide) (by decide)
  refine wp_ld (by decide) (by rw [hb₄]) al ⟨_, List.mem_append_right _ hs₄.wr, cn⟩ fun s₅ u₅ => ?_
  refine wp_addi (imm := 4) (by decide) fun s₆ u₆ => ?_
  obtain hb₆ : s₆.gpr sb = b := by rw [u₆.other _ (by decide), u₅.other _ (by decide), hb₄]
  refine wp_sd (by decide) (by rw [hb₆]) al ⟨_, by rw [u₆.wr, u₅.wr]; exact hs₄.wr, cn⟩
    fun s₇ u₇ => WP.block_nil ?_
  obtain ht₆ : s₆.gpr t0 = numW s.mem b + 4 := by rw [u₆.gpr, u₅.gpr, ← n₄]; rfl
  obtain hm₇ : s₇.mem = s₄.mem.writeW (b + BitVec.ofNat 64 (8 * 61)) (numW s.mem b + 4) := by
    rw [u₇.mem, u₆.mem, u₅.mem, ht₆]
  obtain o₇ : ∀ r, r ≠ t0 → s₇.gpr r = s₄.gpr r := fun r hr => by
    rw [u₇.gpr, u₆.other _ hr, u₅.other _ hr]
  refine ⟨fun c hc => ?_, fun r hr => ?_, ?_, ?_, by rw [u₇.rd, u₆.rd, u₅.rd, rd₄, rd₃, rd₂, rd₁],
    by rw [u₇.wr, u₆.wr, u₅.wr, wr₄, wr₃, wr₂, wr₁], by rw [u₇.sp, u₆.sp, u₅.sp, sp₄, sp₃, sp₂, sp₁]⟩
  · rw [o₇ _ (q_ne_t0' c (by omega_arith)).1, o₇ _ (q_ne_t0' (c + 4) (by omega_arith)).1]
    obtain pres : ∀ {s s' : State} (c d : Nat), c < 4 → d < 4 → c ≠ d →
        (∀ r, r ≠ q d → r ≠ q (d + 4) → r ≠ t0 → r ≠ t1 → s'.gpr r = s.gpr r) →
        s'.gpr (q c) = s.gpr (q c) ∧ s'.gpr (q (c + 4)) = s.gpr (q (c + 4)) := by
      intro s s' c d hc hd hcd o
      have := q_distinct c hc d hd hcd
      exact ⟨o _ this.1 this.2.1 (q_ne_t0' c (by omega_arith)).1 (q_ne_t0' c (by omega_arith)).2.1,
        o _ this.2.2.1 this.2.2.2 (q_ne_t0' (c + 4) (by omega_arith)).1
          (q_ne_t0' (c + 4) (by omega_arith)).2.1⟩
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega_arith) with rfl | rfl | rfl | rfl
    · rw [(pres 0 3 (by omega_arith) (by omega_arith) (by omega_arith) o₄).1,
        (pres 0 2 (by omega_arith) (by omega_arith) (by omega_arith) o₃).1,
        (pres 0 1 (by omega_arith) (by omega_arith) (by omega_arith) o₂).1,
        (pres 0 3 (by omega_arith) (by omega_arith) (by omega_arith) o₄).2,
        (pres 0 2 (by omega_arith) (by omega_arith) (by omega_arith) o₃).2,
        (pres 0 1 (by omega_arith) (by omega_arith) (by omega_arith) o₂).2, a₁, b₁]
      exact ⟨rfl, rfl⟩
    · rw [(pres 1 3 (by omega_arith) (by omega_arith) (by omega_arith) o₄).1,
        (pres 1 2 (by omega_arith) (by omega_arith) (by omega_arith) o₃).1,
        (pres 1 3 (by omega_arith) (by omega_arith) (by omega_arith) o₄).2,
        (pres 1 2 (by omega_arith) (by omega_arith) (by omega_arith) o₃).2, a₂, b₂]
      exact ⟨rfl, rfl⟩
    · rw [(pres 2 3 (by omega_arith) (by omega_arith) (by omega_arith) o₄).1,
        (pres 2 3 (by omega_arith) (by omega_arith) (by omega_arith) o₄).2, a₃, b₃]
      exact ⟨rfl, rfl⟩
    · rw [a₄, b₄]
      exact ⟨rfl, rfl⟩
  · rw [o₇ r (fun h => hr (h ▸ by decide)), keep (by omega_arith) o₄ r (.inl hr),
      keep (by omega_arith) o₃ r (.inl hr), keep (by omega_arith) o₂ r (.inl hr),
      keep (by omega_arith) o₁ r (.inl hr)]
  · rw [hm₇]; exact hfr₄.writeW (List.mem_singleton_self _) _ (ctrRegion_contains8 b)
  · rw [hm₇, numW, Mem.readW_writeW_self64]

/-! ## The counter blocks as states -/

theorem setWidth_ofNat32 (k : Nat) : (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide)]

/-- The counter blocks `4g … 4g + 3` in the words, as `InRel` has them. -/
theorem ctr_inRel {Q : Nat → BitVec 64} {icb : Spec.Gcm.Block} {lo : BitVec 64} {hi : BitVec 32}
    {C : BitVec 64} {g : Nat}
    (hlo : ∀ i < 8, ∀ j < 8, lo.getLsbD (8 * i + j) = icb.getLsbD (8 * (15 - i) + j))
    (hhi : ∀ i < 4, ∀ j < 8, hi.getLsbD (8 * i + j) = icb.getLsbD (8 * (7 - i) + j))
    (hC : C.setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * g))
    (hQ : ∀ c < 4, Q c = lo ∧ Q (c + 4) = hiWord hi C c) :
    InRel Q (fun c => ctrState icb (4 * g + c)) := by
  intro c hc i hi16 j hj
  obtain ⟨h0, h1⟩ := hQ c hc
  simp only [ctrState, getD_eq _ hi16, Vector.getElem_ofFn]
  rw [ctrBlock_byte _ _ hi16]
  by_cases h8 : i < 8
  · rw [show i / 8 = 0 by omega_using [h8], Nat.mul_zero, Nat.add_zero, h0, show i % 8 = i by omega_using [h8],
      ite_eq_left (show i < 12 by omega_using [h8]), toBytes_getD _ hi16, BitVec.getLsbD_extractLsb',
      hlo i h8 j hj, decide_eq_true hj, Bool.true_and]
  · rw [show i / 8 = 1 by omega_using [hi16, h8], Nat.mul_one, h1, hiWord, BitVec.getLsbD_append]
    by_cases h12 : i < 12
    · rw [ite_eq_left (show 8 * (i % 8) + j < 32 by omega_using [hj, h8, h12]), hhi (i % 8) (by omega_using [h8, h12]) j hj,
        ite_eq_left h12, toBytes_getD _ hi16, BitVec.getLsbD_extractLsb', decide_eq_true hj,
        Bool.true_and, show 8 * (7 - i % 8) + j = 8 * (15 - i) + j by omega_using [hi16, h8]]
    · rw [ite_eq_right (show ¬ 8 * (i % 8) + j < 32 by omega_using [hi16, h12]), ite_eq_right h12, ctrW,
        byteRev32_getLsbD _ (by omega_using [hj]), lo32_add, hC,
        setWidth_ofNat32, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.getLsbD_extractLsb',
        decide_eq_true hj, Bool.true_and,
        show 8 * (3 - (8 * (i % 8) + j - 32) / 8) + (8 * (i % 8) + j - 32) % 8 = 8 * (15 - i) + j by
          omega_using [hi16, hj, h12]]

/-! ## XOR into the data -/

/-- The 8 bytes at `src` XORed with `v`, written to `a`. -/
def xorTo (m : Mem) (a src : Addr) (v : BitVec 64) : Mem := m.writeW a (m.readW src 64 ^^^ v)

theorem xorTo_apply (m : Mem) (a src x : Addr) (v : BitVec 64) :
    xorTo m a src v x = if (x - a).toNat < 8 then
      m (src + BitVec.ofNat 64 (x - a).toNat) ^^^ v.extractLsb' (8 * (x - a).toNat) 8 else m x := by
  unfold xorTo Mem.writeW Mem.write
  split
  · rename_i h
    rw [← Mem.extractLsb'_read m src (n := 8) h]
    ext t ht
    simp only [BitVec.getElem_extractLsb', BitVec.getElem_xor, Mem.readW]
    simp
  · rfl

theorem xorTo_miss {m : Mem} {a src x : Addr} {v : BitVec 64} (h : ¬ (x - a).toNat < 8) :
    xorTo m a src v x = m x := by
  rw [xorTo_apply, ite_eq_right h]

theorem xorTo_hit {m : Mem} {a src x : Addr} {v : BitVec 64} {t : Nat} (ht : (x - a).toNat = t)
    (h8 : t < 8) : xorTo m a src v x = m (src + BitVec.ofNat 64 t) ^^^ v.extractLsb' (8 * t) 8 := by
  rw [xorTo_apply, ite_eq_left (by rw [ht]; exact h8), ht]

theorem out_of_disj {r₁ r₂ : Region} (hd : r₁.Disjoint r₂) {x a : Addr} {n : Nat} (hx : r₁.Contains x 1)
    (ha : r₂.Contains a n) : ¬ (x - a).toNat < n := fun h => hd x hx (ha.byte h)

/-- The source and the destination of `n` blocks: the same (in place), or
apart. -/
def Alias (S D : Addr) (n : Nat) : Prop := S = D ∨ Region.Disjoint ⟨S, 16 * n⟩ ⟨D, 16 * n⟩

/-- Every range of bytes among the `len` bytes at `p` is in the regions `rs`
(in one of them). -/
def Acc (rs : List Region) (p : Addr) (len : Nat) : Prop :=
  ∀ i k, i + k ≤ len → InRegions rs (p + BitVec.ofNat 64 i) k

theorem Acc.of_mem {rs : List Region} {p : Addr} {len : Nat} (h : (⟨p, len⟩ : Region) ∈ rs)
    (hl : len < 2 ^ 64) : Acc rs p len :=
  fun _ _ hik => in_off h hik hl

/-- Byte `i` of the source is none of the `w` bytes of the destination from
offset `e`, if `i` is outside `[e, e + w)`. -/
theorem miss {S D : Addr} {n i e w : Nat} (hA : Alias S D n) (hn : 16 * n < 2 ^ 64) (hi : i < 16 * n)
    (he : e + w ≤ 16 * n) (hie : i < e ∨ e + w ≤ i) :
    ¬ (S + BitVec.ofNat 64 i - (D + BitVec.ofNat 64 e)).toNat < w := by
  rcases hA with rfl | hd
  · rw [off_toNat S (by omega_arith) (by omega_arith)]
    split <;> omega_arith
  · exact out_of_disj hd (Offset.contains_base S (by omega_arith) (by omega_arith))
      (Offset.contains_base D he (by omega_arith))

theorem hit (D : Addr) {i e : Nat} (hi : i < 2 ^ 64) (he : e ≤ i) :
    (D + BitVec.ofNat 64 i - (D + BitVec.ofNat 64 e)).toNat = i - e := by
  rw [off_toNat D hi (by omega_arith), ite_eq_left he]

/-- The data after `k` blocks: the first `16 k` of the `16 n` bytes at `D`
are the keystream `ks` XORed into those at `S` in `m₀`, and the bytes at `S`
from `16 k` on are still those of `m₀`. -/
def DataInv (m₀ m : Mem) (S D : Addr) (n k : Nat) (ks : Nat → Byte) : Prop :=
  ∀ i < 16 * n, (i < 16 * k → m (D + BitVec.ofNat 64 i) = m₀ (S + BitVec.ofNat 64 i) ^^^ ks i) ∧
    (16 * k ≤ i → m (S + BitVec.ofNat 64 i) = m₀ (S + BitVec.ofNat 64 i))

theorem dataInv_zero (m₀ : Mem) (S D : Addr) (n : Nat) (ks : Nat → Byte) : DataInv m₀ m₀ S D n 0 ks :=
  fun _ _ => ⟨fun h => absurd h (by omega_arith), fun _ => rfl⟩

/-- One block of keystream XORed in: the two doublewords of block `k` of
the source, XORed with `v₁` and `v₂`, written to block `k` of `D`. -/
theorem dataInv_step {m₀ m : Mem} {S D : Addr} {n k : Nat} {ks : Nat → Byte} {v₁ v₂ : BitVec 64}
    (hA : Alias S D n) (hn : 16 * n < 2 ^ 64) (hk : k < n) (h : DataInv m₀ m S D n k ks)
    (hks : ∀ t < 16, (if t < 8 then v₁.extractLsb' (8 * t) 8 else v₂.extractLsb' (8 * (t - 8)) 8) =
      ks (16 * k + t)) :
    DataInv m₀ (xorTo (xorTo m (D + BitVec.ofNat 64 (16 * k)) (S + BitVec.ofNat 64 (16 * k)) v₁)
        (D + BitVec.ofNat 64 (16 * k + 8)) (S + BitVec.ofNat 64 (16 * k + 8)) v₂) S D n (k + 1) ks ∧
      Frame [⟨D, 16 * n⟩] m
        (xorTo (xorTo m (D + BitVec.ofNat 64 (16 * k)) (S + BitVec.ofNat 64 (16 * k)) v₁)
          (D + BitVec.ofNat 64 (16 * k + 8)) (S + BitVec.ofNat 64 (16 * k + 8)) v₂) := by
  obtain hD : Alias D D n := .inl rfl
  refine ⟨fun i hi => ⟨fun h1 => ?_, fun h2 => ?_⟩, fun x hx => ?_⟩
  · by_cases hlo : i < 16 * k
    · rw [xorTo_miss (miss hD hn hi (e := 16 * k + 8) (w := 8) (by omega_arith) (.inl (by omega_arith))),
        xorTo_miss (miss hD hn hi (e := 16 * k) (w := 8) (by omega_arith) (.inl hlo))]
      exact (h i hi).1 hlo
    · have hsrc := (h i hi).2 (by omega_arith)
      obtain hk' := hks (i - 16 * k) (by omega_arith)
      by_cases h8 : i < 16 * k + 8
      · rw [ite_eq_left (show i - 16 * k < 8 by omega_arith), show 16 * k + (i - 16 * k) = i by omega_arith]
          at hk'
        rw [xorTo_miss (miss hD hn hi (e := 16 * k + 8) (w := 8) (by omega_arith) (.inl h8)),
          xorTo_hit (hit D (i := i) (e := 16 * k) (by omega_arith) (by omega_arith)) (by omega_arith),
          Offset.add_add, show 16 * k + (i - 16 * k) = i by omega_arith, hsrc, hk']
      · rw [ite_eq_right (show ¬ i - 16 * k < 8 by omega_arith), show 16 * k + (i - 16 * k) = i by omega_arith,
          show i - 16 * k - 8 = i - (16 * k + 8) by omega_arith] at hk'
        rw [xorTo_hit (hit D (i := i) (e := 16 * k + 8) (by omega_arith) (by omega_arith)) (by omega_arith),
          Offset.add_add, show 16 * k + 8 + (i - (16 * k + 8)) = i by omega_arith,
          xorTo_miss (miss hA hn hi (e := 16 * k) (w := 8) (by omega_arith) (.inr (by omega_arith))), hsrc, hk']
  · rw [xorTo_miss (miss hA hn hi (e := 16 * k + 8) (w := 8) (by omega_arith) (.inr (by omega_arith))),
      xorTo_miss (miss hA hn hi (e := 16 * k) (w := 8) (by omega_arith) (.inr (by omega_arith)))]
    exact (h i hi).2 (by omega_arith)
  · have hx' : ¬ (⟨D, 16 * n⟩ : Region).Contains x 1 := hx _ (List.mem_singleton_self _)
    rw [xorTo_miss fun h => hx' (Offset.sub_base D (d := 16 * k + 8) (n := 8)
        (show 16 * k + 8 + 8 ≤ 16 * n by omega_arith) x h),
      xorTo_miss fun h => hx' (Offset.sub_base D (d := 16 * k) (n := 8)
        (show 16 * k + 8 ≤ 16 * n by omega_arith) x h)]

theorem dataInv_mono {m₀ m : Mem} {S D : Addr} {n k k' : Nat} {ks : Nat → Byte}
    (h : DataInv m₀ m S D n k ks) (hk : n ≤ k) (hk' : n ≤ k') : DataInv m₀ m S D n k' ks :=
  fun i hi => ⟨fun _ => (h i hi).1 (by omega_arith), fun h2 => absurd h2 (by omega_arith)⟩

/-- The keystream, byte by byte: byte `i` is byte `i mod 16` of the
encrypted counter block `i / 16`. -/
def keyStream (R : Nat) (w : List Byte) (icb : Spec.Gcm.Block) (i : Nat) : Byte :=
  (Spec.Aes.cipher R w (ctrState icb (i / 16))).getD (i % 16) 0

theorem ks_of_inRel {Q : Nat → BitVec 64} {R g : Nat} {w : List Byte} {icb : Spec.Gcm.Block}
    (h : InRel Q (fun c => Spec.Aes.cipher R w (ctrState icb (4 * g + c)))) {c t : Nat} (hc : c < 4)
    (ht : t < 16) :
    (Q (c + 4 * (t / 8))).extractLsb' (8 * (t % 8)) 8 = keyStream R w icb (16 * (4 * g + c) + t) := by
  apply byte_ext
  intro j hj
  rw [BitVec.getLsbD_extractLsb', h c hc t ht j hj, keyStream,
    show (16 * (4 * g + c) + t) / 16 = 4 * g + c by omega_arith, show (16 * (4 * g + c) + t) % 16 = t by omega_arith]
  simp [hj]

theorem xorTo_eq (m : Mem) (a src : Addr) (v : BitVec 64) :
    (m.writeW a ((m.readW src 64 ^^^ v).setWidth 32)).writeW (a + BitVec.ofNat 64 4)
      (((m.readW src 64 ^^^ v) >>> 32).setWidth 32) = xorTo m a src v :=
  Words64.writeW64_split _ _ _

theorem srcReg_t (o : Bool) : srcReg o ≠ t0 ∧ srcReg o ≠ t1 ∧ srcReg o ≠ t2 := by
  cases o <;> decide

theorem xorBlock_wp {o wd : Bool} {s : State} {m₀ : Mem} {S D : Addr} {n g c : Nat} {ks : Nat → Byte}
    (hc : c < 4) (hk : 4 * g + c < n) (hn : 16 * n < 2 ^ 64) (hD : Acc s.wr D (16 * n))
    (hS : Acc (s.rd ++ s.wr) S (16 * n)) (hA : Alias S D n)
    (hal : wd = true → D.toNat % 8 = 0 ∧ S.toNat % 8 = 0)
    (hd : s.gpr .a3 = D + BitVec.ofNat 64 (64 * g)) (hs : s.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * g))
    (hinv : DataInv m₀ s.mem S D n (4 * g + c) ks)
    (hks : ∀ t < 16, (s.gpr (q (c + 4 * (t / 8)))).extractLsb' (8 * (t % 8)) 8 =
      ks (16 * (4 * g + c) + t))
    {P : State → Prop}
    (h : ∀ s', DataInv m₀ s'.mem S D n (4 * g + c + 1) ks → Frame [⟨D, 16 * n⟩] s.mem s'.mem →
      (∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → P s') :
    WP isa (.block (xorBlock o wd c)) s P := by
  obtain ⟨rs0, rs1, rs2⟩ := srcReg_t o
  obtain hB : ∀ (B : Addr) (r : Reg), s.gpr r = B + BitVec.ofNat 64 (64 * g) → ∀ e,
      s.gpr r + BitVec.ofNat 64 (16 * c + e) = B + BitVec.ofNat 64 (16 * (4 * g + c) + e) :=
    fun B r hr e => by rw [hr, Offset.add_add]; congr 2; omega_arith
  obtain D0 : s.gpr .a3 + BitVec.ofNat 64 (16 * c) = D + BitVec.ofNat 64 (16 * (4 * g + c)) := by
    simpa using hB D _ hd 0
  obtain D8 := hB D _ hd 8
  obtain S0 : s.gpr (srcReg o) + BitVec.ofNat 64 (16 * c) = S + BitVec.ofNat 64 (16 * (4 * g + c)) := by
    simpa using hB S _ hs 0
  obtain S8 := hB S _ hs 8
  obtain inS : ∀ e, e + 8 ≤ 16 →
      InRegions (s.rd ++ s.wr) (s.gpr (srcReg o) + BitVec.ofNat 64 (16 * c + e)) 8 :=
    fun e he => by rw [hB S _ hs]; exact hS _ _ (by omega_arith)
  obtain inW : ∀ e, e + 8 ≤ 16 → InRegions s.wr (s.gpr .a3 + BitVec.ofNat 64 (16 * c + e)) 8 :=
    fun e he => by rw [hB D _ hd]; exact hD _ _ (by omega_arith)
  obtain alS : ∀ e, e % 8 = 0 → wd = true →
      (s.gpr (srcReg o) + BitVec.ofNat 64 (16 * c + e)).toNat % 8 = 0 := fun e he hw => by
    rw [hB S _ hs]; exact VG.RISCV64.Align.al_add (hal hw).2 (k := 8) (by decide) (by omega_arith)
  obtain alD : ∀ e, e % 8 = 0 → wd = true → (s.gpr .a3 + BitVec.ofNat 64 (16 * c + e)).toNat % 8 = 0 :=
    fun e he hw => by
      rw [hB D _ hd]; exact VG.RISCV64.Align.al_add (hal hw).1 (k := 8) (by decide) (by omega_arith)
  obtain ⟨nq0, nq1, nq2⟩ := q_ne_t0' c (by omega_arith)
  obtain ⟨nr0, nr1, nr2⟩ := q_ne_t0' (c + 4) (by omega_arith)
  obtain e4 : ∀ e, s.gpr .a3 + BitVec.ofNat 64 (16 * c + e + 4) =
      s.gpr .a3 + BitVec.ofNat 64 (16 * c + e) + BitVec.ofNat 64 4 := fun e => (Offset.add_add _ _ _).symm
  unfold xorBlock
  repeat rw [List.append_assoc]
  rw [WP.block_append_iff (M := isa)]
  refine WP.mono (loadLE64W_ok (d := t0) (tmp := t1) (hi := t2) (n := srcReg o) (off := 16 * c)
    rs0.symm rs1.symm rs2.symm (by decide) (by decide) (by decide) (by omega_arith)
    (by simpa using inS 0 (by omega_using [])) (fun hw => by simpa using alS 0 (by omega_using []) hw))
    fun s₁ ⟨e₁, g₁, m₁, rd₁, wr₁, sp₁⟩ => ?_
  rw [List.singleton_append]
  refine wp_xor fun s₂ u₂ => ?_
  obtain a₂ : s₂.gpr .a3 = s.gpr .a3 := by rw [u₂.other _ (by decide), g₁ _ (by decide) (by decide) (by decide)]
  obtain r₂ : s₂.gpr (srcReg o) = s.gpr (srcReg o) := by rw [u₂.other _ rs0, g₁ _ rs0 rs1 rs2]
  rw [WP.block_append_iff (M := isa)]
  refine WP.mono (storeLE64W_ok (v := t0) (tmp := t1) (hi := t2) (n := .a3) (off := 16 * c)
    (by decide) (by decide) (by decide) (by decide) (by omega_arith)
    (by rw [a₂, u₂.wr, wr₁]; simpa using inW 0 (by omega_using []))
    (fun hw => by rw [a₂]; simpa using alD 0 (by omega_using []) hw))
    fun s₃ ⟨m₃, g₃, rd₃, wr₃, sp₃⟩ => ?_
  obtain a₃ : s₃.gpr .a3 = s.gpr .a3 := by rw [g₃ _ (by decide) (by decide), a₂]
  obtain r₃ : s₃.gpr (srcReg o) = s.gpr (srcReg o) := by rw [g₃ _ rs1 rs2, r₂]
  obtain v₂ : s₂.gpr t0 = s.mem.readW (S + BitVec.ofNat 64 (16 * (4 * g + c))) 64 ^^^ s.gpr (q c) := by
    rw [u₂.gpr, e₁, g₁ _ nq0 nq1 nq2, S0]
  obtain hm₃ : s₃.mem = xorTo s.mem (D + BitVec.ofNat 64 (16 * (4 * g + c)))
      (S + BitVec.ofNat 64 (16 * (4 * g + c))) (s.gpr (q c)) := by
    obtain e40 : s.gpr .a3 + BitVec.ofNat 64 (16 * c + 4) =
        s.gpr .a3 + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 4 := (Offset.add_add _ _ _).symm
    rw [m₃, a₂, u₂.mem, m₁, e40, v₂, D0, xorTo_eq]
  rw [WP.block_append_iff (M := isa)]
  refine WP.mono (loadLE64W_ok (d := t0) (tmp := t1) (hi := t2) (n := srcReg o) (off := 16 * c + 8)
    rs0.symm rs1.symm rs2.symm (by decide) (by decide) (by decide) (by omega_arith)
    (by rw [r₃, rd₃, wr₃, u₂.rd, u₂.wr, rd₁, wr₁]; exact inS 8 (by omega_using []))
    (fun hw => by rw [r₃]; exact alS 8 (by omega_using []) hw)) fun s₄ ⟨e₄, g₄, m₄, rd₄, wr₄, sp₄⟩ => ?_
  rw [List.singleton_append]
  refine wp_xor fun s₅ u₅ => ?_
  obtain a₅ : s₅.gpr .a3 = s.gpr .a3 := by
    rw [u₅.other _ (by decide), g₄ _ (by decide) (by decide) (by decide), a₃]
  refine WP.mono (storeLE64W_ok (v := t0) (tmp := t1) (hi := t2) (n := .a3) (off := 16 * c + 8)
    (by decide) (by decide) (by decide) (by decide) (by omega_arith)
    (by rw [a₅, u₅.wr, wr₄, wr₃, u₂.wr, wr₁]; exact inW 8 (by omega_using []))
    (fun hw => by rw [a₅]; exact alD 8 (by omega_using []) hw)) fun s₆ ⟨m₆, g₆, rd₆, wr₆, sp₆⟩ => ?_
  obtain qk : s₄.gpr (q (c + 4)) = s.gpr (q (c + 4)) := by
    rw [g₄ _ nr0 nr1 nr2, g₃ _ nr1 nr2, u₂.other _ nr0, g₁ _ nr0 nr1 nr2]
  obtain v₅ : s₅.gpr t0 = s₃.mem.readW (S + BitVec.ofNat 64 (16 * (4 * g + c) + 8)) 64 ^^^
      s.gpr (q (c + 4)) := by
    rw [u₅.gpr, e₄, r₃, S8, qk]
  obtain hm : s₆.mem = xorTo (xorTo s.mem (D + BitVec.ofNat 64 (16 * (4 * g + c)))
      (S + BitVec.ofNat 64 (16 * (4 * g + c))) (s.gpr (q c)))
      (D + BitVec.ofNat 64 (16 * (4 * g + c) + 8)) (S + BitVec.ofNat 64 (16 * (4 * g + c) + 8))
      (s.gpr (q (c + 4))) := by
    rw [m₆, a₅, u₅.mem, m₄, e4 8, v₅, D8, xorTo_eq, hm₃]
  obtain hst := dataInv_step (v₁ := s.gpr (q c)) (v₂ := s.gpr (q (c + 4))) hA hn hk hinv
    (fun t ht => by
      rw [← hks t ht]
      by_cases h8 : t < 8
      · rw [ite_eq_left h8, show t / 8 = 0 by omega_arith, show t % 8 = t by omega_arith, Nat.mul_zero,
          Nat.add_zero]
      · rw [ite_eq_right h8, show t / 8 = 1 by omega_arith, show t % 8 = t - 8 by omega_arith, Nat.mul_one])
  rw [← hm] at hst
  refine h s₆ hst.1 hst.2 (fun r hr0 hr1 hr2 => ?_) (by rw [rd₆, u₅.rd, rd₄, rd₃, u₂.rd, rd₁])
    (by rw [wr₆, u₅.wr, wr₄, wr₃, u₂.wr, wr₁]) (by rw [sp₆, u₅.sp, sp₄, sp₃, u₂.sp, sp₁])
  rw [g₆ r hr1 hr2, u₅.other _ hr0, g₄ r hr0 hr1 hr2, g₃ r hr1 hr2, u₂.other _ hr0, g₁ r hr0 hr1 hr2]

/-! ## The XOR phase of a group -/

/-- After `k` blocks of the group have been XORed in, from `s₃`. -/
structure XS (m₀ : Mem) (S D : Addr) (n g : Nat) (ks : Nat → Byte) (s₃ : State) (k : Nat) (s : State) :
    Prop where
  data : DataInv m₀ s.mem S D n (4 * g + k) ks
  frame : Frame [⟨D, 16 * n⟩] s₃.mem s.mem
  keep : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → s.gpr r = s₃.gpr r
  rd : s.rd = s₃.rd
  wr : s.wr = s₃.wr
  sp : s.sp = s₃.sp

/-- Before the XOR phase of group `g`: the keystream is in the words. -/
structure XPre (o wd : Bool) (m₀ : Mem) (S D : Addr) (n g : Nat) (ks : Nat → Byte) (s₃ : State) :
    Prop where
  hg : 4 * g < n
  hn : 16 * n < 2 ^ 64
  dat : Acc s₃.wr D (16 * n)
  src : Acc (s₃.rd ++ s₃.wr) S (16 * n)
  alias : Alias S D n
  a3 : s₃.gpr .a3 = D + BitVec.ofNat 64 (64 * g)
  sr : s₃.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * g)
  a4 : s₃.gpr .a4 = BitVec.ofNat 64 (n - 4 * g)
  data : DataInv m₀ s₃.mem S D n (4 * g) ks
  ks : ∀ c < 4, ∀ t < 16, (s₃.gpr (q (c + 4 * (t / 8)))).extractLsb' (8 * (t % 8)) 8 =
    ks (16 * (4 * g + c) + t)
  /-- The data's addresses multiples of 8, for accesses by doublewords. -/
  al : wd = true → D.toNat % 8 = 0 ∧ S.toNat % 8 = 0

/-- After the XOR phase: no blocks are left, or group `g + 1` is next. -/
def XDone (o : Bool) (m₀ : Mem) (S D : Addr) (n g : Nat) (ks : Nat → Byte) (s₃ s : State) : Prop :=
  Frame [⟨D, 16 * n⟩] s₃.mem s.mem ∧
    (∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a2 → s.gpr r = s₃.gpr r) ∧
    s.rd = s₃.rd ∧ s.wr = s₃.wr ∧ s.sp = s₃.sp ∧
    ((s.gpr .a4 = 0 ∧ n ≤ 4 * g + 4 ∧ DataInv m₀ s.mem S D n n ks) ∨
     (4 * g + 4 < n ∧ DataInv m₀ s.mem S D n (4 * (g + 1)) ks ∧
      s.gpr .a3 = D + BitVec.ofNat 64 (64 * (g + 1)) ∧ s.gpr .a4 = BitVec.ofNat 64 (n - 4 * (g + 1)) ∧
      s.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * (g + 1))))

/-- Out of place, `a2` on past four blocks. -/
theorem srcStep_wp {o : Bool} {s : State} {P : State → Prop}
    (h : ∀ s', s'.gpr (srcReg o) = (if o then s.gpr .a2 + BitVec.ofNat 64 64 else s.gpr .a3) →
      (∀ r, r ≠ .a2 → s'.gpr r = s.gpr r) → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → P s') :
    WP isa (.block (srcStep o)) s P := by
  cases o
  · exact WP.block_nil (h s rfl (fun _ _ => rfl) rfl rfl rfl rfl)
  · exact wp_addi (imm := 64) (by decide) fun s' u =>
      WP.block_nil (h s' u.gpr (fun r hr => u.other r hr) u.mem u.rd u.wr u.sp)

section Xor

variable {o wd : Bool} {m₀ : Mem} {S D : Addr} {n g : Nat} {ks : Nat → Byte} {s₃ : State}

theorem xs_step (hp : XPre o wd m₀ S D n g ks s₃) {k : Nat} (hk : k < 4) (hkn : 4 * g + k < n) {s : State}
    (hs : XS m₀ S D n g ks s₃ k s) {P : State → Prop} (h : ∀ s', XS m₀ S D n g ks s₃ (k + 1) s' → P s') :
    WP isa (.block (xorBlock o wd k)) s P := by
  obtain ⟨rs0, rs1, rs2⟩ := srcReg_t o
  refine xorBlock_wp hk hkn hp.hn (hs.wr ▸ hp.dat) (by rw [hs.rd, hs.wr]; exact hp.src) hp.alias hp.al
    (by rw [hs.keep _ (by decide) (by decide) (by decide)]; exact hp.a3)
    (by rw [hs.keep _ rs0 rs1 rs2]; exact hp.sr) hs.data
    (fun t ht => by
      have := q_ne_t0' (k + 4 * (t / 8)) (by omega_arith)
      rw [hs.keep _ this.1 this.2.1 this.2.2]; exact hp.ks k hk t ht)
    fun s' d f ok rd wr sp => h s' ⟨d, hs.frame.trans f,
      fun r h0 h1 h2 => (ok r h0 h1 h2).trans (hs.keep r h0 h1 h2), rd.trans hs.rd, wr.trans hs.wr,
      sp.trans hs.sp⟩

theorem xs_zero (hp : XPre o wd m₀ S D n g ks s₃) {s : State} (hg : ∀ r, r ≠ t0 → s.gpr r = s₃.gpr r)
    (hm : s.mem = s₃.mem) (hrd : s.rd = s₃.rd) (hwr : s.wr = s₃.wr) (hsp : s.sp = s₃.sp) :
    XS m₀ S D n g ks s₃ 0 s :=
  ⟨by rw [hm, Nat.add_zero]; exact hp.data, by rw [hm]; exact Frame.refl _ _,
    fun r h _ _ => hg r h, hrd, hwr, hsp⟩

theorem xs_t0 {k : Nat} {s s' : State} {v : BitVec 64} (hs : XS m₀ S D n g ks s₃ k s) (u : Upd s s' t0 v) :
    XS m₀ S D n g ks s₃ k s' :=
  ⟨u.mem ▸ hs.data, u.mem ▸ hs.frame, fun r h h1 h2 => (u.other r h).trans (hs.keep r h h1 h2),
    u.rd.trans hs.rd, u.wr.trans hs.wr, u.sp.trans hs.sp⟩

theorem xorFull_eq : xorFull o wd = xorBlock o wd 0 ++ xorBlock o wd 1 ++ xorBlock o wd 2 ++
    xorBlock o wd 3 ++ (.addi .a3 .a3 64 :: .addi .a4 .a4 (-4) :: srcStep o) := by
  simp only [xorFull, List.range_succ, List.range_zero, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append]

theorem xorPhase_wp (hp : XPre o wd m₀ S D n g ks s₃) :
    WP isa (.seq (.block [shrI t0 .a4 2]) (.ite (.nonzero t0) (.block (xorFull o wd)) (xorTail o wd)))
      s₃ (XDone o m₀ S D n g ks s₃) := by
  have hg := hp.hg
  have hn := hp.hn
  refine shr2_wp (k := n - 4 * g) (by omega_arith) hp.a4 fun s₄ u₄ ev₄ => ?_
  obtain x₀ := xs_zero hp (fun r h => u₄.other r h) u₄.mem u₄.rd u₄.wr u₄.sp
  refine WP.ite (decide (4 ≤ n - 4 * g)) ev₄ (fun hb => ?_) (fun hb => ?_)
  · -- Four blocks.
    obtain h4 : 4 ≤ n - 4 * g := by simpa using hb
    rw [xorFull_eq]
    repeat rw [WP.block_append_iff (M := isa)]
    refine xs_step hp (k := 0) (by omega_arith) (by omega_arith) x₀ fun s₅ x₅ => ?_
    refine xs_step hp (k := 1) (by omega_arith) (by omega_arith) x₅ fun s₆ x₆ => ?_
    refine xs_step hp (k := 2) (by omega_arith) (by omega_arith) x₆ fun s₇ x₇ => ?_
    refine xs_step hp (k := 3) (by omega_arith) (by omega_arith) x₇ fun s₈ x₈ => ?_
    refine wp_addi (imm := 64) (by decide) fun s₉ u₉ => wp_subi (imm := 4) (by decide)
      fun s₁₀ u₁₀ => srcStep_wp fun s₁₁ sr₁₁ o₁₁ m₁₁ rd₁₁ wr₁₁ sp₁₁ => ?_
    obtain ⟨rs0, rs1, rs2⟩ := srcReg_t o
    obtain e₁ : s₈.gpr .a3 = D + BitVec.ofNat 64 (64 * g) :=
      (x₈.keep _ (by decide) (by decide) (by decide)).trans hp.a3
    obtain e₂ : s₈.gpr .a4 = BitVec.ofNat 64 (n - 4 * g) :=
      (x₈.keep _ (by decide) (by decide) (by decide)).trans hp.a4
    obtain es : s₈.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * g) :=
      (x₈.keep _ rs0 rs1 rs2).trans hp.sr
    obtain r7' : s₁₁.gpr .a4 = BitVec.ofNat 64 (n - 4 * (g + 1)) := by
      rw [o₁₁ _ (by decide), u₁₀.gpr, u₉.other _ (by decide), e₂, ofNat_sub_ofNat' h4,
        show n - 4 * g - 4 = n - 4 * (g + 1) by omega_arith]
    obtain a3' : s₁₁.gpr .a3 = D + BitVec.ofNat 64 (64 * (g + 1)) := by
      rw [o₁₁ _ (by decide), u₁₀.other _ (by decide), u₉.gpr, e₁]; exact off_add64 D g
    obtain sr' : s₁₁.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * (g + 1)) := by
      rw [sr₁₁]
      cases o with
      | false =>
        rw [ite_eq_right (by decide), u₁₀.other _ (by decide), u₉.gpr]
        exact (congrArg (· + BitVec.ofNat 64 64) es).trans (off_add64 S g)
      | true =>
        rw [ite_eq_left rfl, u₁₀.other _ (by decide), u₉.other _ (by decide)]
        exact (congrArg (· + BitVec.ofNat 64 64) es).trans (off_add64 S g)
    refine ⟨by rw [m₁₁, u₁₀.mem, u₉.mem]; exact x₈.frame, fun r h1 h1' h1'' h2 h3 h4 => ?_,
      by rw [rd₁₁, u₁₀.rd, u₉.rd]; exact x₈.rd, by rw [wr₁₁, u₁₀.wr, u₉.wr]; exact x₈.wr,
      by rw [sp₁₁, u₁₀.sp, u₉.sp]; exact x₈.sp, ?_⟩
    · rw [o₁₁ _ h4, u₁₀.other _ h3, u₉.other _ h2]; exact x₈.keep r h1 h1' h1''
    obtain hd : DataInv m₀ s₁₁.mem S D n (4 * (g + 1)) ks := by
      rw [m₁₁, u₁₀.mem, u₉.mem]; simpa [Nat.mul_add] using x₈.data
    by_cases hl : n - 4 * g = 4
    · refine .inl ⟨by rw [r7', show n - 4 * (g + 1) = 0 by omega_arith]; rfl, by omega_arith,
        dataInv_mono hd (by omega_arith) (by omega_arith)⟩
    · exact .inr ⟨by omega_arith, hd, a3', r7', sr'⟩
  · -- The last one to three blocks.
    obtain h4 : n - 4 * g < 4 := by simpa using hb
    unfold xorTail
    refine WP.seq ?_
    rw [WP.block_append_iff (M := isa)]
    refine xs_step hp (k := 0) (by omega_arith) (by omega_arith) x₀ fun s₅ x₅ => ?_
    refine wp_subi (imm := 1) (by decide) fun s₆ u₆ => WP.block_nil ?_
    obtain x₆ := xs_t0 x₅ u₆
    obtain r7₅ : s₅.gpr .a4 = BitVec.ofNat 64 (n - 4 * g) :=
      (x₅.keep _ (by decide) (by decide) (by decide)).trans hp.a4
    obtain t₆ : s₆.gpr t0 = BitVec.ofNat 64 (n - 4 * g - 1) := by
      rw [u₆.gpr, r7₅, ofNat_sub_ofNat' (by omega_arith)]
    refine WP.seq (WP.mono (Q := XS m₀ S D n g ks s₃ (n - 4 * g)) ?_ fun s hs => ?_)
    · refine WP.ite (decide (n - 4 * g - 1 ≠ 0)) (Steps.eval_nonzero_ofNat s₆ t0 (by omega_arith) t₆)
        (fun hb => ?_) (fun hb => ?_)
      · have h2 : 2 ≤ n - 4 * g := by simp at hb; omega_arith
        refine WP.seq ?_
        rw [WP.block_append_iff (M := isa)]
        refine xs_step hp (k := 1) (by omega_arith) (by omega_arith) x₆ fun s₇ x₇ => ?_
        refine wp_subi (imm := 3) (by decide) fun s₈ u₈ => WP.block_nil ?_
        obtain x₈ := xs_t0 x₇ u₈
        obtain r7₇ : s₇.gpr .a4 = BitVec.ofNat 64 (n - 4 * g) :=
          (x₇.keep _ (by decide) (by decide) (by decide)).trans hp.a4
        obtain z₈ : isa.eval (.zero t0) s₈ = some (decide (n - 4 * g = 3)) := by
          rw [eval_zero, u₈.gpr, r7₇]
          congr 1
          have : n - 4 * g = 2 ∨ n - 4 * g = 3 := by omega_arith
          rcases this with h | h <;> rw [h] <;> decide
        refine WP.ite (decide (n - 4 * g = 3)) z₈ (fun hb => ?_) (fun hb => ?_)
        · have h3 : n - 4 * g = 2 + 1 := by simp at hb; omega_arith
          refine xs_step hp (k := 2) (by omega_arith) (by omega_arith) x₈ fun s₉ x₉ => ?_
          rw [h3]; exact x₉
        · have h3 : n - 4 * g = 2 := by simp at hb; omega_arith
          exact WP.block_nil (by rw [h3]; exact x₈)
      · have h1 : n - 4 * g = 1 := by simp at hb; omega_arith
        exact WP.block_nil (by rw [h1]; exact x₆)
    · refine wp_li (imm := 0) (by decide) fun s' u' => WP.block_nil ?_
      refine ⟨by rw [u'.mem]; exact hs.frame,
        fun r h1 h1' h1'' _ h3 _ => (u'.other r h3).trans (hs.keep r h1 h1' h1''),
        by rw [u'.rd]; exact hs.rd, by rw [u'.wr]; exact hs.wr, by rw [u'.sp]; exact hs.sp,
        .inl ⟨u'.gpr, by omega_arith, ?_⟩⟩
      have := hs.data
      rw [show 4 * g + (n - 4 * g) = n by omega_arith, ← u'.mem] at this
      exact this

end Xor

/-! ## A group -/

/-- The memory a group writes: slots 0–39, the counter and the data. -/
abbrev gRegions (b D : Addr) (n : Nat) : List Region :=
  [⟨b, 320⟩, ctrRegion b, ⟨D, 16 * n⟩]

/-- What the group loop runs with: `s₂` is the state after the setup, `X` the
scratch buffer (rounded to `b`), `S` the source and `D` the destination (`n`
blocks), `icb` the first counter block; and `crypt` enciphers four blocks
whatever the groups have written. -/
structure GSetupK (crypt : Prog isa) (s₂ : State) (X b S D : Addr) (n R : Nat)
    (w : List Byte) (icb : Spec.Gcm.Block) : Prop where
  scr : Scr s₂ X 2048
  base : s₂.gpr sb = b
  masks : MasksAt s₂.mem b allKs
  dat : Acc s₂.wr D (16 * n)
  src : Acc (s₂.rd ++ s₂.wr) S (16 * n)
  alias : Alias S D n
  hn : 16 * n < 2 ^ 64
  /-- Apart from the scratch buffer but its bytes 640 … 704 (`bufOff`),
  where a group not at a multiple of 8 is copied. -/
  sep : ∀ {x lx : Nat}, (x + lx ≤ 640 ∨ 704 ≤ x) → x + lx + 7 ≤ 2048 →
    Region.Disjoint ⟨D, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, lx⟩
  ssep : ∀ {x lx : Nat}, (x + lx ≤ 640 ∨ 704 ≤ x) → x + lx + 7 ≤ 2048 →
    Region.Disjoint ⟨S, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, lx⟩
  crypt_ok : ∀ s₁ : State, Scr s₁ X 2048 → s₁.gpr sb = b → MasksAt s₁.mem (s₁.gpr sb) allKs →
    s₁.gpr .a0 = s₂.gpr .a0 → s₁.gpr .ra = s₂.gpr .ra → s₁.rd = s₂.rd → s₁.wr = s₂.wr →
    Frame (gRegions b D n) s₂.mem s₁.mem → ∀ S, InRel (Q s₁) S →
    WP isa crypt s₁ fun s => Ctx s₁ s ∧ InRel (Q s) fun c => Spec.Aes.cipher R w (S c)
  lo : ∀ i < 8, ∀ j < 8, (cloW s₂.mem b).getLsbD (8 * i + j) = icb.getLsbD (8 * (15 - i) + j)
  hi : ∀ i < 4, ∀ j < 8, (chiLo s₂.mem b).getLsbD (8 * i + j) = icb.getLsbD (8 * (7 - i) + j)

/-- What the group loop runs with: `s₂` is the state after the round keys
are bitsliced, `X` the scratch buffer (rounded to `b`), `S` the source and
`D` the destination (`n` blocks), `icb` the first counter block. -/
structure GSetup (s₂ : State) (X b S D : Addr) (n R : Nat) (w : List Byte) (icb : Spec.Gcm.Block) :
    Prop where
  scr : Scr s₂ X 2048
  base : s₂.gpr sb = b
  masks : MasksAt s₂.mem b allKs
  dat : (⟨D, 16 * n⟩ : Region) ∈ s₂.wr
  src : (⟨S, 16 * n⟩ : Region) ∈ s₂.rd ++ s₂.wr
  alias : Alias S D n
  hn : 16 * n < 2 ^ 64
  sep : Region.Disjoint ⟨D, 16 * n⟩ ⟨X, 2048⟩
  ssep : Region.Disjoint ⟨S, 16 * n⟩ ⟨X, 2048⟩
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  keys : KeysAtF s₂.mem (b + BitVec.ofNat 64 (1920 - 64 * R)) R w
  lo : ∀ i < 8, ∀ j < 8, (cloW s₂.mem b).getLsbD (8 * i + j) = icb.getLsbD (8 * (15 - i) + j)
  hi : ∀ i < 4, ∀ j < 8, (chiLo s₂.mem b).getLsbD (8 * i + j) = icb.getLsbD (8 * (7 - i) + j)

/-- Before group `g`. -/
structure GInv (o : Bool) (m₀ : Mem) (s₂ : State) (b S D : Addr) (n R : Nat) (w : List Byte)
    (icb : Spec.Gcm.Block) (g : Nat) (s : State) : Prop where
  hg : 4 * g < n
  a3 : s.gpr .a3 = D + BitVec.ofNat 64 (64 * g)
  sr : s.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * g)
  a4 : s.gpr .a4 = BitVec.ofNat 64 (n - 4 * g)
  base : s.gpr sb = b
  a0 : s.gpr .a0 = b + BitVec.ofNat 64 (1920 - 64 * R)
  ra : s.gpr .ra = s₂.gpr .ra
  rd : s.rd = s₂.rd
  wr : s.wr = s₂.wr
  sp : s.sp = s₂.sp
  frame : Frame (gRegions b D n) s₂.mem s.mem
  num : (numW s.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * g)
  data : DataInv m₀ s.mem S D n (4 * g) (keyStream R w icb)

/-- Before group `g`, with the round keys wherever they are. -/
structure GInvK (o : Bool) (m₀ : Mem) (s₂ : State) (b S D : Addr) (n R : Nat)
    (w : List Byte) (icb : Spec.Gcm.Block) (g : Nat) (s : State) : Prop where
  hg : 4 * g < n
  a3 : s.gpr .a3 = D + BitVec.ofNat 64 (64 * g)
  sr : s.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * g)
  a4 : s.gpr .a4 = BitVec.ofNat 64 (n - 4 * g)
  base : s.gpr sb = b
  a0 : s.gpr .a0 = s₂.gpr .a0
  ra : s.gpr .ra = s₂.gpr .ra
  rd : s.rd = s₂.rd
  wr : s.wr = s₂.wr
  sp : s.sp = s₂.sp
  frame : Frame (gRegions b D n) s₂.mem s.mem
  num : (numW s.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * g)
  data : DataInv m₀ s.mem S D n (4 * g) (keyStream R w icb)

/-- After the last group. -/
structure GDone (m₀ : Mem) (s₂ : State) (b S D : Addr) (n R : Nat) (w : List Byte)
    (icb : Spec.Gcm.Block) (s : State) : Prop where
  base : s.gpr sb = b
  a0 : s.gpr .a0 = s₂.gpr .a0
  ra : s.gpr .ra = s₂.gpr .ra
  rd : s.rd = s₂.rd
  wr : s.wr = s₂.wr
  sp : s.sp = s₂.sp
  frame : Frame (gRegions b D n) s₂.mem s.mem
  num : (numW s.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * ((n + 3) / 4))
  data : DataInv m₀ s.mem S D n n (keyStream R w icb)

theorem dataInv_frame {m₀ m m' : Mem} {S D : Addr} {n k : Nat} {ks : Nat → Byte} {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨D, 16 * n⟩ r)
    (hs : ∀ r ∈ rs, Region.Disjoint ⟨S, 16 * n⟩ r) (hn : 16 * n < 2 ^ 64)
    (h : DataInv m₀ m S D n k ks) : DataInv m₀ m' S D n k ks := fun i hi =>
  ⟨fun h1 => (hf.bytes (R := ⟨D, 16 * n⟩) hd (by simp only; omega_arith) hi).trans ((h i hi).1 h1),
    fun h2 => (hf.bytes (R := ⟨S, 16 * n⟩) hs (by simp only; omega_arith) hi).trans ((h i hi).2 h2)⟩

section
variable {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte} {icb : Spec.Gcm.Block}

theorem GSetup.dat_disj (hs : GSetup s₂ X b S D n R w icb) {x lx : Nat} (h : x + lx + 7 ≤ 2048) :
    Region.Disjoint ⟨D, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, lx⟩ := by
  refine hs.sep.sub_right ?_
  rw [← hs.base]; exact hs.scr.sub h

theorem GSetup.src_disj (hs : GSetup s₂ X b S D n R w icb) {x lx : Nat} (h : x + lx + 7 ≤ 2048) :
    Region.Disjoint ⟨S, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, lx⟩ := by
  refine hs.ssep.sub_right ?_
  rw [← hs.base]; exact hs.scr.sub h

theorem GSetup.b320 (hs : GSetup s₂ X b S D n R w icb) : Region.Sub ⟨b, 320⟩ ⟨X, 2048⟩ := by
  rw [← hs.base, hs.scr.base]
  exact Offset.sub_base X (by have := Align.pad_lt X; omega_using [this])

theorem GSetup.d320 (hs : GSetup s₂ X b S D n R w icb) : Region.Disjoint ⟨D, 16 * n⟩ ⟨b, 320⟩ :=
  hs.sep.sub_right hs.b320

theorem GSetup.s320 (hs : GSetup s₂ X b S D n R w icb) : Region.Disjoint ⟨S, 16 * n⟩ ⟨b, 320⟩ :=
  hs.ssep.sub_right hs.b320

theorem GSetup.keys_disj (hs : GSetup s₂ X b S D n R w icb) :
    ∀ r ∈ gRegions b D n, Region.Disjoint ⟨b + 1024, 960⟩ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact keys_disjoint b
  · exact Offset.disjoint b (d := 1024) (e := 8 * 60 + 4) (by omega_using []) (by omega_using []) (by omega_using [])
  · exact (hs.dat_disj (x := 1024) (lx := 960) (by omega_using [])).symm

theorem GSetup.slot_disj (hs : GSetup s₂ X b S D n R w icb) {x lx : Nat} (h1 : 320 ≤ x)
    (h2 : x + lx ≤ 484 ∨ 496 ≤ x) (h3 : x + lx + 7 ≤ 2048) :
    ∀ r ∈ gRegions b D n, Region.Disjoint ⟨b + BitVec.ofNat 64 x, lx⟩ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Offset.disjoint_base b h1 (by omega_using [h3])
  · exact Offset.disjoint b (by omega_arith) (by omega_arith) (by omega_arith)
  · exact (hs.dat_disj h3).symm

theorem GSetup.masks_disj (hs : GSetup s₂ X b S D n R w icb) : ∀ r ∈ gRegions b D n,
      Region.Disjoint ⟨b + BitVec.ofNat 64 416, 48⟩ r ∧
      Region.Disjoint ⟨b + BitVec.ofNat 64 512, 96⟩ r := fun r hr =>
  ⟨hs.slot_disj (by omega_using []) (by omega_using []) (by omega_using []) r hr, hs.slot_disj (by omega_using []) (by omega_using []) (by omega_using []) r hr⟩

end

section
variable {crypt : Prog isa} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte} {icb : Spec.Gcm.Block}

theorem GSetupK.dat_disj (hs : GSetupK crypt s₂ X b S D n R w icb) {x lx : Nat}
    (h2 : x + lx ≤ 640 ∨ 704 ≤ x) (h : x + lx + 7 ≤ 2048) :
    Region.Disjoint ⟨D, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, lx⟩ := hs.sep h2 h

theorem GSetupK.src_disj (hs : GSetupK crypt s₂ X b S D n R w icb) {x lx : Nat}
    (h2 : x + lx ≤ 640 ∨ 704 ≤ x) (h : x + lx + 7 ≤ 2048) :
    Region.Disjoint ⟨S, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, lx⟩ := hs.ssep h2 h

theorem GSetupK.d320 (hs : GSetupK crypt s₂ X b S D n R w icb) : Region.Disjoint ⟨D, 16 * n⟩ ⟨b, 320⟩ := by
  have h := hs.sep (x := 0) (lx := 320) (by omega_using []) (by omega_using [])
  simpa using h

theorem GSetupK.s320 (hs : GSetupK crypt s₂ X b S D n R w icb) : Region.Disjoint ⟨S, 16 * n⟩ ⟨b, 320⟩ := by
  have h := hs.ssep (x := 0) (lx := 320) (by omega_using []) (by omega_using [])
  simpa using h

theorem GSetupK.slot_disj (hs : GSetupK crypt s₂ X b S D n R w icb) {x lx : Nat} (h1 : 320 ≤ x)
    (h2 : x + lx ≤ 484 ∨ 496 ≤ x) (h2' : x + lx ≤ 640 ∨ 704 ≤ x) (h3 : x + lx + 7 ≤ 2048) :
    ∀ r ∈ gRegions b D n, Region.Disjoint ⟨b + BitVec.ofNat 64 x, lx⟩ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Offset.disjoint_base b h1 (by omega_using [h3])
  · exact Offset.disjoint b (by omega_arith) (by omega_arith) (by omega_arith)
  · exact (hs.dat_disj h2' h3).symm

theorem GSetupK.masks_disj (hs : GSetupK crypt s₂ X b S D n R w icb) : ∀ r ∈ gRegions b D n,
      Region.Disjoint ⟨b + BitVec.ofNat 64 416, 48⟩ r ∧
      Region.Disjoint ⟨b + BitVec.ofNat 64 512, 96⟩ r := fun r hr =>
  ⟨hs.slot_disj (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using []) r hr,
    hs.slot_disj (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using []) r hr⟩

/-- `sep` from a destination apart from the whole scratch buffer. -/
theorem sep_of_scr {s : State} {X b P : Addr} {len : Nat} (hs : Scr s X 2048) (hb : s.gpr sb = b)
    (hd : Region.Disjoint ⟨P, len⟩ ⟨X, 2048⟩) {x lx : Nat} (_ : x + lx ≤ 640 ∨ 704 ≤ x)
    (h : x + lx + 7 ≤ 2048) : Region.Disjoint ⟨P, len⟩ ⟨b + BitVec.ofNat 64 x, lx⟩ :=
  hd.sub_right (by rw [← hb]; exact hs.sub h)

end

/-- Four more blocks of the counter, in its low word. -/
theorem num_succ32 (x : BitVec 32) (g : Nat) :
    x + BitVec.ofNat 32 (4 * g) + (4 : BitVec 64).setWidth 32 = x + BitVec.ofNat 32 (4 * (g + 1)) := by
  rw [BitVec.add_assoc, show (4 : BitVec 64).setWidth 32 = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
    show 4 * g + 4 = 4 * (g + 1) by omega_using []]

theorem num_succ (icb : Spec.Gcm.Block) (g : Nat) :
    (icb.extractLsb' 0 32).setWidth 64 + BitVec.ofNat 64 (4 * g) + 4 =
      (icb.extractLsb' 0 32).setWidth 64 + BitVec.ofNat 64 (4 * (g + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  rw [show 4 * (g + 1) = 4 * g + 4 by omega_using [], BitVec.ofNat_add]; rfl

theorem num_lo (icb : Spec.Gcm.Block) (g : Nat) :
    ((icb.extractLsb' 0 32).setWidth 64 + BitVec.ofNat 64 (4 * g)).setWidth 32 =
      icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * g) := by
  rw [lo32_add, lo32_ext, setWidth_ofNat32]

/-- The source register is none of those a group's code uses otherwise. -/
theorem srcReg_keep (o : Bool) : srcReg o ≠ t0 ∧ srcReg o ∉ sboxWrites ∧ srcReg o ≠ kp := by
  cases o <;> decide

theorem GInv.of_t0 {o : Bool} {m₀ : Mem} {s₂ : State} {b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} {g : Nat} {s s' : State} {v : BitVec 64}
    (h : GInv o m₀ s₂ b S D n R w icb g s) (u : Upd s s' t0 v) :
    GInv o m₀ s₂ b S D n R w icb g s' :=
  ⟨h.hg, by rw [u.other _ (by decide)]; exact h.a3, by rw [u.other _ (srcReg_keep o).1]; exact h.sr,
    by rw [u.other _ (by decide)]; exact h.a4,
    by rw [u.other _ (by decide)]; exact h.base, by rw [u.other _ (by decide)]; exact h.a0,
    by rw [u.other _ (by decide)]; exact h.ra, u.rd.trans h.rd, u.wr.trans h.wr, u.sp.trans h.sp,
    u.mem ▸ h.frame, by rw [u.mem]; exact h.num, u.mem ▸ h.data⟩

theorem GInvK.of_t0 {o : Bool} {m₀ : Mem} {s₂ : State} {b S D : Addr}
    {n R : Nat} {w : List Byte} {icb : Spec.Gcm.Block} {g : Nat} {s s' : State} {v : BitVec 64}
    (h : GInvK o m₀ s₂ b S D n R w icb g s) (u : Upd s s' t0 v) :
    GInvK o m₀ s₂ b S D n R w icb g s' :=
  ⟨h.hg, by rw [u.other _ (by decide)]; exact h.a3, by rw [u.other _ (srcReg_keep o).1]; exact h.sr,
    by rw [u.other _ (by decide)]; exact h.a4,
    by rw [u.other _ (by decide)]; exact h.base, by rw [u.other _ (by decide)]; exact h.a0,
    by rw [u.other _ (by decide)]; exact h.ra, u.rd.trans h.rd, u.wr.trans h.wr, u.sp.trans h.sp,
    u.mem ▸ h.frame, by rw [u.mem]; exact h.num, u.mem ▸ h.data⟩

/-- One group: from before group `g`, to after the last group (`a4 = 0`) or
before group `g + 1`. -/
theorem groupK_ok {o : Bool} {m₀ : Mem} {crypt : Prog isa} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} (hs : GSetupK crypt s₂ X b S D n R w icb) {wd : Bool}
    (hal : wd = true → D.toNat % 8 = 0 ∧ S.toNat % 8 = 0)
    {g : Nat} {s : State} (hi : GInvK o m₀ s₂ b S D n R w icb g s) :
    WP isa (group crypt o wd) s fun s' =>
      (isa.eval (.nonzero .a4) s' = some false ∧ GDone m₀ s₂ b S D n R w icb s') ∨
      (isa.eval (.nonzero .a4) s' = some true ∧ GInvK o m₀ s₂ b S D n R w icb (g + 1) s') := by
  have hn := hs.hn
  obtain hscr : Scr s X 2048 := hs.scr.congr hi.wr (by rw [hi.base, hs.base])
  obtain ⟨-, sk1, sk2⟩ := srcReg_keep o
  unfold group
  refine WP.seq (WP.mono (ctrBlocks_wp hscr hi.base) fun s₁ ⟨hq₁, o₁, f₁, num₁, rd₁, wr₁, sp₁⟩ => ?_)
  obtain hb₁ : s₁.gpr sb = b := (o₁ sb (by decide)).trans hi.base
  obtain hf₁ : Frame (gRegions b D n) s₂.mem s₁.mem :=
    hi.frame.trans (f₁.mono fun r hr => by simp at hr; simp [hr])
  obtain clo : cloW s.mem b = cloW s₂.mem b :=
    hi.frame.readW (Region.contains_self _ _)
      (hs.slot_disj (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)
  obtain chi : chiLo s.mem b = chiLo s₂.mem b :=
    hi.frame.readW (Region.contains_self _ _)
      (hs.slot_disj (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)
  obtain a0₁ : s₁.gpr .a0 = s₂.gpr .a0 := (o₁ .a0 (by decide)).trans hi.a0
  obtain hin : InRel (Q s₁) (fun c => ctrState icb (4 * g + c)) :=
    ctr_inRel (by rw [clo]; exact hs.lo) (by rw [chi]; exact hs.hi) hi.num hq₁
  refine WP.seq (WP.mono (hs.crypt_ok s₁ (hscr.congr wr₁ (by rw [hb₁, hi.base])) hb₁
    (by rw [hb₁]; exact masks_frame hf₁ hs.masks_disj hs.masks) a0₁ ((o₁ .ra (by decide)).trans hi.ra)
    (rd₁.trans hi.rd) (wr₁.trans hi.wr) hf₁ _ hin) fun s₃ ⟨hc₃, hin₃⟩ => ?_)
  have fr₃ := hc₃.frame
  rw [hb₁] at fr₃
  obtain hx : XPre o wd m₀ S D n g (keyStream R w icb) s₃ :=
    { hg := hi.hg, hn := hn, al := hal, alias := hs.alias
      dat := by rw [hc₃.wr, wr₁, hi.wr]; exact hs.dat
      src := by rw [hc₃.rd, hc₃.wr, rd₁, wr₁, hi.rd, hi.wr]; exact hs.src
      a3 := by rw [hc₃.keep .a3 (by decide) (by decide), o₁ .a3 (by decide), hi.a3]
      sr := by rw [hc₃.keep _ sk1 sk2, o₁ _ sk1, hi.sr]
      a4 := by rw [hc₃.keep .a4 (by decide) (by decide), o₁ .a4 (by decide), hi.a4]
      data := dataInv_frame fr₃ (by simpa using hs.d320) (by simpa using hs.s320) hn
        (dataInv_frame f₁ (by simpa using hs.dat_disj (by omega_arith) (by omega_arith))
          (by simpa using hs.src_disj (by omega_arith) (by omega_arith)) hn hi.data)
      ks := fun c hc t ht => ks_of_inRel hin₃ hc ht }
  refine WP.mono (xorPhase_wp hx) fun s' ⟨f', o', rd', wr', sp', hz⟩ => ?_
  obtain keep : ∀ r, r ∉ sboxWrites → r ≠ kp → r ≠ .a3 → r ≠ .a4 → r ≠ .a2 → s'.gpr r = s.gpr r :=
    fun r h1 h2 h4 h5 h6 => (o' r (fun h => h1 (h ▸ by decide)) (fun h => h1 (h ▸ by decide))
      (fun h => h1 (h ▸ by decide)) h4 h5 h6).trans ((hc₃.keep r h1 h2).trans (o₁ r h1))
  obtain base' : s'.gpr sb = b :=
    (keep sb (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi.base
  obtain ra' : s'.gpr .ra = s₂.gpr .ra :=
    (keep .ra (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi.ra
  obtain rd'' : s'.rd = s₂.rd := by rw [rd', hc₃.rd, rd₁, hi.rd]
  obtain wr'' : s'.wr = s₂.wr := by rw [wr', hc₃.wr, wr₁, hi.wr]
  obtain sp'' : s'.sp = s₂.sp := by rw [sp', hc₃.sp, sp₁, hi.sp]
  obtain frame' : Frame (gRegions b D n) s₂.mem s'.mem :=
    hf₁.trans ((fr₃.mono fun r hr => by simp at hr; simp [hr]).trans
      (f'.mono fun r hr => by simp at hr; simp [hr]))
  obtain num' : (numW s'.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * (g + 1)) := by
    have e₁ : numW s'.mem b = numW s₃.mem b :=
      f'.readW (Region.contains_self _ _)
        (by simpa using (hs.dat_disj (by omega_arith) (by omega_arith)).symm) (by decide)
    obtain e₂ : numW s₃.mem b = numW s₁.mem b :=
      fr₃.readW (Region.contains_self _ _)
        (by simpa using Offset.disjoint_base b (d := 8 * 61) (n := 8) (k := 320) (by omega_using []) (by omega_using []))
        (by decide)
    rw [e₁, e₂, num₁, lo32_add, hi.num, num_succ32]
  obtain a0' : s'.gpr .a0 = s₂.gpr .a0 := by
    rw [keep .a0 (by decide) (by decide) (by decide) (by decide) (by decide), hi.a0]
  rcases hz with ⟨z, hle, d⟩ | ⟨h4, d, r6', r7', sr'⟩
  · refine .inl ⟨by rw [eval_nonzero, z]; rfl, base', a0', ra', rd'', wr'', sp'', frame', ?_, d⟩
    have hg := hi.hg
    rw [num', show (n + 3) / 4 = g + 1 by omega_arith]
  · exact .inr ⟨by rw [Steps.eval_nonzero_ofNat s' .a4 (by omega_arith) r7']; simp; omega_arith,
      ⟨by omega_arith, r6', sr', r7', base', a0', ra', rd'', wr'', sp'', frame', num', d⟩⟩

/-- The loop over the groups. -/
theorem groupsK_ok {o : Bool} {m₀ : Mem} {crypt : Prog isa} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} (hs : GSetupK crypt s₂ X b S D n R w icb) {wd : Bool}
    (hal : wd = true → D.toNat % 8 = 0 ∧ S.toNat % 8 = 0)
    {s : State} (hi : GInvK o m₀ s₂ b S D n R w icb 0 s) :
    WP isa (.loop (group crypt o wd) (.nonzero .a4)) s (GDone m₀ s₂ b S D n R w icb) := by
  refine WP.loop (M := isa) (fun k s => ∃ g, k = n - 4 * g ∧ GInvK o m₀ s₂ b S D n R w icb g s)
    (fun k s ⟨g, hk, hg⟩ => WP.mono (groupK_ok hs hal hg) fun s' h => ?_) n s ⟨0, by omega_arith, hi⟩
  rcases h with ⟨z, d⟩ | ⟨z, d⟩
  · exact .inl ⟨z, d⟩
  · exact .inr ⟨z, n - 4 * (g + 1), by have := hg.hg; omega_arith, g + 1, rfl, d⟩

/-- `encrypt4`, with the round keys in the scratch buffer. -/
theorem GSetup.toK {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte} {icb : Spec.Gcm.Block}
    (hs : GSetup s₂ X b S D n R w icb) (a0 : s₂.gpr .a0 = b + BitVec.ofNat 64 (1920 - 64 * R)) :
    GSetupK encrypt4 s₂ X b S D n R w icb where
  scr := hs.scr
  base := hs.base
  masks := hs.masks
  dat := Acc.of_mem hs.dat hs.hn
  src := Acc.of_mem hs.src hs.hn
  alias := hs.alias
  hn := hs.hn
  sep _ h := hs.dat_disj h
  ssep _ h := hs.src_disj h
  crypt_ok s₁ scr hb mk ha _ _ _ hf _ hin := by
    have hR : R ≤ 14 := by rcases hs.rounds with h | h | h <;> omega_arith
    exact encrypt4_ok ⟨scr, mk, hs.rounds, by rw [ha, a0, hb],
      by rw [ha, a0]; exact keysAt_frame hR hf hs.keys_disj hs.keys⟩ hin
  lo := hs.lo
  hi := hs.hi

theorem groups_ok {o : Bool} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} (hs : GSetup s₂ X b S D n R w icb)
    (a0 : s₂.gpr .a0 = b + BitVec.ofNat 64 (1920 - 64 * R)) {wd : Bool}
    (hal : wd = true → D.toNat % 8 = 0 ∧ S.toNat % 8 = 0)
    {s : State} (hi : GInv o m₀ s₂ b S D n R w icb 0 s) :
    WP isa (.loop (group encrypt4 o wd) (.nonzero .a4)) s (GDone m₀ s₂ b S D n R w icb) :=
  groupsK_ok (hs.toK a0) hal ⟨hi.hg, hi.a3, hi.sr, hi.a4, hi.base, hi.a0.trans a0.symm,
    hi.ra, hi.rd, hi.wr, hi.sp, hi.frame, hi.num, hi.data⟩


/-! ## The loop of groups as a function

`ctrCall` and `ctrCallK` call the loop of groups (`groupsLoop`); it keeps
`ra`, so the call returns (`wp_callRaw`). On data at multiples of 8 it runs
once over all the groups; otherwise each group is copied to the buffer at
`bufOff` (`uIn`), the loop runs on it as one group from the counter block
`inc₃₂^(4g)(icb)` (`keyStream_shift`), and the result is copied out (`uOut`). -/

/-- A call of code that keeps `ra`. -/
theorem wp_callRaw {name : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun s' => s'.gpr .ra = s.callEntry.gpr .ra ∧ Q s') :
    WP isa (.call name c) s Q := by
  obtain ⟨t, s', e, hra, hq⟩ := h
  refine ⟨_, _, .call (call_callEntry s) e ?_, hq⟩
  simp only [isa, ret]
  exact ite_eq_left_of_eq_true _ _ (eq_true hra)

/-- Code keeps the stack pointer. -/
theorem wp_sp {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ s'.sp = s.sp := by
  obtain ⟨t, s', e, hq⟩ := h
  exact ⟨t, s', e, hq, Exec.sp e⟩

theorem repeat_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    Nat.repeat f a (Nat.repeat f b x) = Nat.repeat f (a + b) x := by
  induction a with
  | zero => simp [Nat.repeat]
  | succ a ih => rw [Nat.repeat, ih, show a + 1 + b = (a + b) + 1 by omega_using []]; rfl

/-- The keystream from counter block `4 g` on. -/
theorem keyStream_shift (R : Nat) (w : List Byte) (icb : Spec.Gcm.Block) (g i : Nat) :
    keyStream R w (Nat.repeat Spec.Gcm.inc32 (4 * g) icb) i = keyStream R w icb (64 * g + i) := by
  unfold keyStream ctrState
  rw [repeat_add, show (64 * g + i) / 16 = i / 16 + 4 * g by omega_using [],
    show (64 * g + i) % 16 = i % 16 by omega_using []]

/-- The counter's increments change only the low word. -/
theorem repeat_inc32_bit (x : Spec.Gcm.Block) (i : Nat) {t : Nat} (h1 : 32 ≤ t) (h2 : t < 128) :
    (Nat.repeat Spec.Gcm.inc32 i x).getLsbD t = x.getLsbD t := by
  have h := congrArg (fun v => v.getLsbD (t - 32)) (repeat_inc32_hi x i)
  simp only [BitVec.getLsbD_extractLsb'] at h
  rw [show 32 + (t - 32) = t by omega_using [h1]] at h
  simpa [show t - 32 < 96 by omega_using [h2]] using h

theorem sep_of_disj {a b : Addr} {n k : Nat} (h : Region.Disjoint ⟨a, n⟩ ⟨b, k⟩) : Mem.Sep a n b k :=
  fun x h1 h2 => h x (by simp only [Region.Contains]; omega_using [h1]) (by simp only [Region.Contains]; omega_using [h2])

/-- The memory the groups write: a group's, the slot of the return address of
the loop with bitsliced round keys, and the slots and the buffer of data not at
multiples of 8. -/
abbrev uRegions (b D : Addr) (n : Nat) : List Region :=
  [⟨b, 320⟩, ctrRegion b, ⟨D, 16 * n⟩, ⟨b + BitVec.ofNat 64 504, 8⟩, ⟨b + BitVec.ofNat 64 608, 96⟩]

/-- After the groups. -/
structure UDone (m₀ : Mem) (s₂ : State) (b S D : Addr) (n R : Nat) (w : List Byte)
    (icb : Spec.Gcm.Block) (s : State) : Prop where
  base : s.gpr sb = b
  rd : s.rd = s₂.rd
  wr : s.wr = s₂.wr
  sp : s.sp = s₂.sp
  frame : Frame (uRegions b D n) s₂.mem s.mem
  data : DataInv m₀ s.mem S D n n (keyStream R w icb)

theorem gRegions_sub (b D : Addr) (n : Nat) : ∀ r ∈ gRegions b D n, r ∈ uRegions b D n := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp

/-- The data and the source, apart from the scratch buffer (`X`, rounded to `b`). -/
structure DSetup (o : Bool) (s₂ : State) (X b S D : Addr) (n : Nat) : Prop where
  scr : Scr s₂ X 2048
  base : s₂.gpr sb = b
  dat : (⟨D, 16 * n⟩ : Region) ∈ s₂.wr
  src : (⟨S, 16 * n⟩ : Region) ∈ s₂.rd ++ s₂.wr
  alias : Alias S D n
  inPlace : o = false → S = D
  hn : 16 * n < 2 ^ 64
  sep : Region.Disjoint ⟨D, 16 * n⟩ ⟨X, 2048⟩
  ssep : Region.Disjoint ⟨S, 16 * n⟩ ⟨X, 2048⟩

/-- The buffer of a group. -/
abbrev bufA (b : Addr) : Addr := b + BitVec.ofNat 64 640

/-- Before the call on group `g` copied to the buffer, of `min 4 (n - 4 g)` blocks. -/
structure UPre (s₂ : State) (b D : Addr) (n : Nat) (icb : Spec.Gcm.Block) (A1 : BitVec 64) (g : Nat)
    (s : State) : Prop where
  hg : 4 * g < n
  a3 : s.gpr .a3 = bufA b
  a4 : s.gpr .a4 = BitVec.ofNat 64 (min 4 (n - 4 * g))
  base : s.gpr sb = b
  a0 : s.gpr .a0 = s₂.gpr .a0
  a1 : s.gpr .a1 = A1
  rd : s.rd = s₂.rd
  wr : s.wr = s₂.wr
  sp : s.sp = s₂.sp
  frame : Frame (uRegions b D n) s₂.mem s.mem
  num : (numW s.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * g)

/-- After it: the buffer's blocks XORed with the keystream of group `g`. -/
structure UPost (b : Addr) (n R : Nat) (w : List Byte) (icb : Spec.Gcm.Block) (g : Nat) (s s' : State) :
    Prop where
  bytes : ∀ i < 16 * min 4 (n - 4 * g), s'.mem (bufA b + BitVec.ofNat 64 i) =
    s.mem (bufA b + BitVec.ofNat 64 i) ^^^ keyStream R w icb (64 * g + i)
  frame : Frame [⟨b, 320⟩, ctrRegion b, ⟨b + BitVec.ofNat 64 504, 8⟩, ⟨bufA b, 64⟩] s.mem s'.mem
  num : (numW s'.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * (g + 1))
  base : s'.gpr sb = b
  a0 : s'.gpr .a0 = s.gpr .a0
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

/-- The type of a group's `crypt_ok` on the buffer. -/
abbrev BufCryptOk (crypt : Prog isa) (e : State) (X b : Addr) (m R : Nat) (w : List Byte) : Prop :=
  ∀ s₁ : State, Scr s₁ X 2048 → s₁.gpr sb = b → MasksAt s₁.mem (s₁.gpr sb) allKs →
    s₁.gpr .a0 = e.gpr .a0 → s₁.gpr .ra = e.gpr .ra → s₁.rd = e.rd → s₁.wr = e.wr →
    Frame (gRegions b (bufA b) m) e.mem s₁.mem → ∀ S, InRel (Q s₁) S →
    WP isa crypt s₁ fun s => Ctx s₁ s ∧ InRel (Q s) fun c => Spec.Aes.cipher R w (S c)

/-- The loop on `m ≤ 4` blocks in the buffer, as group `g`. -/
theorem bufGroup_ok {crypt : Prog isa} {e : State} {X b : Addr} {m R g : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} (hm : 0 < m) (hm4 : m ≤ 4) (scr : Scr e X 2048) (base : e.gpr sb = b)
    (masks : MasksAt e.mem b allKs) (cok : BufCryptOk crypt e X b m R w)
    (lo : ∀ i < 8, ∀ j < 8, (cloW e.mem b).getLsbD (8 * i + j) = icb.getLsbD (8 * (15 - i) + j))
    (hi : ∀ i < 4, ∀ j < 8, (chiLo e.mem b).getLsbD (8 * i + j) = icb.getLsbD (8 * (7 - i) + j))
    (num : (numW e.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * g))
    (a3 : e.gpr .a3 = bufA b) (a4 : e.gpr .a4 = BitVec.ofNat 64 m) :
    WP isa (groupsLoop crypt false) e fun s' => s'.gpr .ra = e.gpr .ra ∧ s'.gpr .a0 = e.gpr .a0 ∧
      s'.gpr sb = b ∧ s'.rd = e.rd ∧ s'.wr = e.wr ∧ s'.sp = e.sp ∧
      Frame (gRegions b (bufA b) m) e.mem s'.mem ∧
      (numW s'.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * (g + 1)) ∧
      ∀ i < 16 * m, s'.mem (bufA b + BitVec.ofNat 64 i) =
        e.mem (bufA b + BitVec.ofNat 64 i) ^^^ keyStream R w icb (64 * g + i) := by
  obtain inB : ∀ i k, i + k ≤ 16 * m → (⟨X, 2048⟩ : Region).Contains (bufA b + BitVec.ofNat 64 i) k :=
    fun i k h => by
      rw [Offset.add_add, ← base]; exact scr.contains (by omega_using [h, hm4]) (by decide)
  have hs : GSetupK crypt e X b (bufA b) (bufA b) m R w (Nat.repeat Spec.Gcm.inc32 (4 * g) icb) :=
    { scr := scr
      base := base
      masks := masks
      dat := fun i k h => ⟨_, scr.wr, inB i k h⟩
      src := fun i k h => ⟨_, List.mem_append_right _ scr.wr, inB i k h⟩
      alias := .inl rfl
      hn := by omega_using [hm4]
      sep := fun h2 h3 => Offset.disjoint b (by omega_using [h2, hm4]) (by omega_using [hm4]) (by omega_using [h3])
      ssep := fun h2 h3 => Offset.disjoint b (by omega_using [h2, hm4]) (by omega_using [hm4]) (by omega_using [h3])
      crypt_ok := cok
      lo := fun i hi' j hj => by
        rw [lo i hi' j hj, repeat_inc32_bit icb _ (by omega_using [hi', hj]) (by omega_using [hi', hj])]
      hi := fun i hi' j hj => by
        rw [hi i hi' j hj, repeat_inc32_bit icb _ (by omega_using [hi', hj]) (by omega_using [hi', hj])] }
  have hi0 : GInvK false e.mem e b (bufA b) (bufA b) m R w (Nat.repeat Spec.Gcm.inc32 (4 * g) icb) 0 e :=
    { hg := by omega_using [hm]
      a3 := by rw [a3]; simp
      sr := by show e.gpr .a3 = _; rw [a3]; simp
      a4 := by rw [a4]; simp
      base := base
      a0 := rfl
      ra := rfl
      rd := rfl
      wr := rfl
      sp := rfl
      frame := Frame.refl _ _
      num := by rw [num, repeat_inc32_lo]; simp
      data := dataInv_zero _ _ _ _ _ }
  obtain al : (bufA b).toNat % 8 = 0 :=
    VG.RISCV64.Align.al_add (by rw [← base]; exact scr.al) (k := 8) (by decide) (by decide)
  unfold groupsLoop
  refine WP.mono (groupsK_ok hs (wd := true) (fun _ => ⟨al, al⟩) hi0) fun s' gd => ?_
  refine ⟨gd.ra, gd.a0, gd.base, gd.rd, gd.wr, gd.sp, gd.frame, ?_, fun i hi' => ?_⟩
  · rw [gd.num, show (m + 3) / 4 = 1 by omega_using [hm, hm4], repeat_inc32_lo, BitVec.add_assoc,
      ← BitVec.ofNat_add, show 4 * g + 4 * 1 = 4 * (g + 1) by omega_using []]
  · rw [(gd.data i hi').1 (by omega_using [hi']), keyStream_shift]

/-- The keystream XORed into a group, with the bytes before it done. -/
theorem dataInv_group {m₀ m m' : Mem} {S D : Addr} {n g k : Nat} {ks : Nat → Byte}
    (hA : Alias S D n) (hn : 16 * n < 2 ^ 64) (hk : 4 * g + k ≤ n) (h : DataInv m₀ m S D n (4 * g) ks)
    (hout : ∀ i < 16 * k, m' (D + BitVec.ofNat 64 (64 * g) + BitVec.ofNat 64 i) =
      m₀ (S + BitVec.ofNat 64 (64 * g + i)) ^^^ ks (64 * g + i))
    (hf : Frame [⟨D + BitVec.ofNat 64 (64 * g), 16 * k⟩] m m') : DataInv m₀ m' S D n (4 * g + k) ks := by
  obtain hD : Alias D D n := .inl rfl
  obtain hfm : ∀ x : Addr, ¬ (x - (D + BitVec.ofNat 64 (64 * g))).toNat < 16 * k → m' x = m x :=
    fun x hx => hf x fun r hr hc => by
      simp only [List.mem_singleton] at hr; subst hr
      simp only [Region.Contains] at hc; exact hx (by omega_using [hc])
  intro i hi
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · by_cases hlo : i < 16 * (4 * g)
    · rw [hfm _ (miss hD hn hi (e := 64 * g) (w := 16 * k) (by omega_using [hk]) (.inl (by omega_using [hlo])))]
      exact (h i hi).1 hlo
    · obtain e : D + BitVec.ofNat 64 i = D + BitVec.ofNat 64 (64 * g) + BitVec.ofNat 64 (i - 64 * g) := by
        rw [Offset.add_add, show 64 * g + (i - 64 * g) = i by omega_using [hlo]]
      rw [e, hout _ (by omega_using [h1, hlo]), show 64 * g + (i - 64 * g) = i by omega_using [hlo]]
  · rw [hfm _ (miss hA hn hi (e := 64 * g) (w := 16 * k) (by omega_using [hk]) (.inr (by omega_using [h2])))]
    exact (h i hi).2 (by omega_using [h2])

/-- Before group `g` of data not at multiples of 8. -/
structure UInv (o : Bool) (m₀ : Mem) (s₂ : State) (b S D : Addr) (n R : Nat) (w : List Byte)
    (icb : Spec.Gcm.Block) (A1 : BitVec 64) (g : Nat) (s : State) : Prop where
  hg : 4 * g < n
  a3 : s.gpr .a3 = D + BitVec.ofNat 64 (64 * g)
  sr : s.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * g)
  a4 : s.gpr .a4 = BitVec.ofNat 64 (n - 4 * g)
  base : s.gpr sb = b
  a0 : s.gpr .a0 = s₂.gpr .a0
  rd : s.rd = s₂.rd
  wr : s.wr = s₂.wr
  sp : s.sp = s₂.sp
  frame : Frame (uRegions b D n) s₂.mem s.mem
  num : (numW s.mem b).setWidth 32 = icb.extractLsb' 0 32 + BitVec.ofNat 32 (4 * g)
  data : DataInv m₀ s.mem S D n (4 * g) (keyStream R w icb)
  a1s : s.mem.readW (b + BitVec.ofNat 64 624) 64 = A1

/-- The slots and the buffer are in the scratch buffer, apart from the data. -/
theorem DSetup.slot {o : Bool} {s₂ : State} {X b S D : Addr} {n : Nat} (hd : DSetup o s₂ X b S D n)
    {s : State} (hw : s.wr = s₂.wr) (hb : s.gpr sb = b) {x k : Nat} (h : x + k + 7 ≤ 2048) :
    InRegions s.wr (b + BitVec.ofNat 64 x) k :=
  ⟨_, by rw [hw]; exact hd.scr.wr, by rw [← hb]; exact (hd.scr.congr hw (by rw [hb, hd.base])).contains h (by decide)⟩

theorem DSetup.dDisj {o : Bool} {s₂ : State} {X b S D : Addr} {n : Nat} (hd : DSetup o s₂ X b S D n)
    {x k : Nat} (h : x + k + 7 ≤ 2048) : Region.Disjoint ⟨D, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, k⟩ :=
  hd.sep.sub_right (by rw [← hd.base]; exact hd.scr.sub h)

theorem DSetup.sDisj {o : Bool} {s₂ : State} {X b S D : Addr} {n : Nat} (hd : DSetup o s₂ X b S D n)
    {x k : Nat} (h : x + k + 7 ≤ 2048) : Region.Disjoint ⟨S, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, k⟩ :=
  hd.ssep.sub_right (by rw [← hd.base]; exact hd.scr.sub h)

theorem slot_sub (b : Addr) {x k : Nat} (h1 : 608 ≤ x) (h2 : x + k ≤ 704) :
    Region.Sub ⟨b + BitVec.ofNat 64 x, k⟩ ⟨b + BitVec.ofNat 64 608, 96⟩ :=
  Offset.sub b h1 (by omega_using [h2])

/-- `t1 = 16 m` for the `m = min 4 k` blocks of the group, and `a4 := m`
(`pre`) or the blocks left after it. -/
theorem uCount_wp {pre : Bool} {s : State} {k : Nat} (hk : k < 2 ^ 60) (h4 : s.gpr .a4 = BitVec.ofNat 64 k)
    {P : State → Prop}
    (h : ∀ s', s'.gpr t1 = BitVec.ofNat 64 (16 * min 4 k) →
      s'.gpr .a4 = BitVec.ofNat 64 (if pre then min 4 k else k - min 4 k) →
      (∀ r, r ≠ t0 → r ≠ t1 → r ≠ .a4 → s'.gpr r = s.gpr r) → s'.mem = s.mem → s'.rd = s.rd →
      s'.wr = s.wr → s'.sp = s.sp → P s') :
    WP isa (uCount pre) s P := by
  unfold uCount
  refine shr2_wp (by omega_using [hk]) h4 fun s₁ u₁ ev => ?_
  refine WP.ite (decide (4 ≤ k)) ev (fun hb => ?_) (fun hb => ?_)
  · have h4k : 4 ≤ k := by simpa using hb
    cases pre with
    | true =>
      refine wp_li (imm := 64) (by decide) fun s₂ u₂ => wp_li (imm := 4) (by decide) fun s₃ u₃ =>
        WP.block_nil (h s₃ ?_ ?_ ?_ (by rw [u₃.mem, u₂.mem, u₁.mem]) (by rw [u₃.rd, u₂.rd, u₁.rd])
          (by rw [u₃.wr, u₂.wr, u₁.wr]) (by rw [u₃.sp, u₂.sp, u₁.sp]))
      · rw [u₃.other _ (by decide), u₂.gpr, show min 4 k = 4 by omega_using [h4k]]
      · rw [u₃.gpr, ite_eq_left rfl, show min 4 k = 4 by omega_using [h4k]]
      · intro r h0 h1 ha; rw [u₃.other r ha, u₂.other r h1, u₁.other r h0]
    | false =>
      refine wp_li (imm := 64) (by decide) fun s₂ u₂ => wp_subi (imm := 4) (by decide) fun s₃ u₃ =>
        WP.block_nil (h s₃ ?_ ?_ ?_ (by rw [u₃.mem, u₂.mem, u₁.mem]) (by rw [u₃.rd, u₂.rd, u₁.rd])
          (by rw [u₃.wr, u₂.wr, u₁.wr]) (by rw [u₃.sp, u₂.sp, u₁.sp]))
      · rw [u₃.other _ (by decide), u₂.gpr, show min 4 k = 4 by omega_using [h4k]]
      · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h4, ofNat_sub_ofNat' h4k,
          show min 4 k = 4 by omega_using [h4k]]; rfl
      · intro r h0 h1 ha; rw [u₃.other r ha, u₂.other r h1, u₁.other r h0]
  · have h4k : k < 4 := by simpa using hb
    cases pre with
    | true =>
      refine wp_sll (sh := 4) (by decide) fun s₂ u₂ =>
        WP.block_nil (h s₂ ?_ ?_ ?_ (by rw [u₂.mem, u₁.mem]) (by rw [u₂.rd, u₁.rd])
          (by rw [u₂.wr, u₁.wr]) (by rw [u₂.sp, u₁.sp]))
      · rw [u₂.gpr, u₁.other _ (by decide), h4, ofNat_shl4 (by omega_using [h4k]),
          show min 4 k = k by omega_using [h4k]]
      · rw [u₂.other _ (by decide), u₁.other _ (by decide), h4, ite_eq_left rfl, show min 4 k = k by omega_using [h4k]]
      · intro r h0 h1 _; rw [u₂.other r h1, u₁.other r h0]
    | false =>
      refine wp_sll (sh := 4) (by decide) fun s₂ u₂ => wp_li (imm := 0) (by decide) fun s₃ u₃ =>
        WP.block_nil (h s₃ ?_ ?_ ?_ (by rw [u₃.mem, u₂.mem, u₁.mem]) (by rw [u₃.rd, u₂.rd, u₁.rd])
          (by rw [u₃.wr, u₂.wr, u₁.wr]) (by rw [u₃.sp, u₂.sp, u₁.sp]))
      · rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h4, ofNat_shl4 (by omega_using [h4k]),
          show min 4 k = k by omega_using [h4k]]
      · rw [u₃.gpr, ite_eq_right (by decide), show k - min 4 k = 0 by omega_using [h4k]]
      · intro r h0 h1 ha; rw [u₃.other r ha, u₂.other r h1, u₁.other r h0]

theorem srcReg_cases (o : Bool) : srcReg o = .a2 ∨ srcReg o = .a3 := by cases o <;> simp [srcReg]

/-- A slot of the scratch buffer, at a multiple of 8. -/
theorem slot_al {s : State} {X b : Addr} (hs : Scr s X 2048) (hb : s.gpr sb = b) {x : Nat} (hx : x % 8 = 0) :
    (b + BitVec.ofNat 64 x).toNat % 8 = 0 :=
  VG.RISCV64.Align.al_add (by rw [← hb]; exact hs.al) (k := 8) (by decide) hx

/-- The data's address, the blocks left and out of place the source's into
their slots. -/
theorem uSave_wp {o : Bool} {s : State} {X b : Addr} (hs : Scr s X 2048) (hb : s.gpr sb = b)
    {P : State → Prop}
    (h : ∀ s', s'.gpr = s.gpr → Frame [⟨b + BitVec.ofNat 64 608, 16⟩, ⟨b + BitVec.ofNat 64 632, 8⟩] s.mem s'.mem →
      s'.mem.readW (b + BitVec.ofNat 64 608) 64 = s.gpr .a3 →
      s'.mem.readW (b + BitVec.ofNat 64 616) 64 = s.gpr .a4 →
      (o = true → s'.mem.readW (b + BitVec.ofNat 64 632) 64 = s.gpr .a2) →
      s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → P s') :
    WP isa (.block ([stS uD .a3, stS uN .a4] ++ uSrcSave o)) s P := by
  obtain inS : ∀ {x}, x + 8 + 7 ≤ 2048 → InRegions s.wr (b + BitVec.ofNat 64 x) 8 := fun h =>
    ⟨_, hs.wr, by rw [← hb]; exact hs.contains h (by decide)⟩
  obtain sp1 : Mem.Sep (b + BitVec.ofNat 64 616) 8 (b + BitVec.ofNat 64 608) 8 :=
    Offset.sep b (by omega_using []) (by omega_using []) (by omega_using [])
  simp only [stS, uD, uN, List.cons_append, List.nil_append]
  refine wp_sd (by decide) (by rw [hb]) (slot_al hs hb (by decide)) (inS (by omega_using [])) fun s₁ u₁ => ?_
  refine wp_sd (by decide) (by rw [u₁.gpr, hb]) (slot_al hs hb (by decide))
    (by rw [u₁.wr]; exact inS (by omega_using [])) fun s₂ u₂ => ?_
  obtain f₂ : Frame [⟨b + BitVec.ofNat 64 608, 16⟩, ⟨b + BitVec.ofNat 64 632, 8⟩] s.mem s₂.mem := by
    rw [u₂.mem, u₁.mem]
    exact ((Frame.refl _ _).writeW (List.mem_cons_self ..) _ (Offset.contains b (by omega_using [])
      (by omega_using []) (by omega_using []))).writeW (List.mem_cons_self ..) _
      (Offset.contains b (by omega_using []) (by omega_using []) (by omega_using []))
  obtain v₁ : s₂.mem.readW (b + BitVec.ofNat 64 608) 64 = s.gpr .a3 := by
    rw [u₂.mem, u₁.mem, Mem.readW_writeW_sep (Offset.sep b (by omega_using []) (by omega_using []) (by omega_using []))
      (by decide), Mem.readW_writeW_self64]
  obtain v₂ : s₂.mem.readW (b + BitVec.ofNat 64 616) 64 = s.gpr .a4 := by
    rw [u₂.mem, Mem.readW_writeW_self64, u₁.gpr]
  cases o with
  | false =>
    exact WP.block_nil (h s₂ (by rw [u₂.gpr, u₁.gpr]) f₂ v₁ v₂ (fun h => absurd h (by decide))
      (u₂.rd.trans u₁.rd) (u₂.wr.trans u₁.wr) (u₂.sp.trans u₁.sp))
  | true =>
    simp only [uSrcSave, ite_true, stS, uS]
    refine wp_sd (by decide) (by rw [u₂.gpr, u₁.gpr, hb]) (slot_al hs hb (by decide))
      (by rw [u₂.wr, u₁.wr]; exact inS (by omega_using [])) fun s₃ u₃ => WP.block_nil ?_
    refine h s₃ (by rw [u₃.gpr, u₂.gpr, u₁.gpr]) ?_ ?_ ?_ (fun _ => ?_) (by rw [u₃.rd, u₂.rd, u₁.rd])
      (by rw [u₃.wr, u₂.wr, u₁.wr]) (by rw [u₃.sp, u₂.sp, u₁.sp])
    · rw [u₃.mem]
      exact f₂.writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (Region.contains_self _ _)
    · rw [u₃.mem, Mem.readW_writeW_sep (Offset.sep b (by omega_using []) (by omega_using []) (by omega_using []))
        (by decide), v₁]
    · rw [u₃.mem, Mem.readW_writeW_sep (Offset.sep b (by omega_using []) (by omega_using []) (by omega_using []))
        (by decide), v₂]
    · rw [u₃.mem, Mem.readW_writeW_self64, u₂.gpr, u₁.gpr]

/-- After the group is copied to the buffer, with the call's arguments. -/
structure UMid (o : Bool) (m₀ : Mem) (s₂ : State) (b S D : Addr) (n : Nat) (icb : Spec.Gcm.Block)
    (A1 : BitVec 64) (ks : Nat → Byte) (g : Nat) (s : State) : Prop where
  pre : UPre s₂ b D n icb A1 g s
  buf : ∀ i < 16 * min 4 (n - 4 * g), s.mem (bufA b + BitVec.ofNat 64 i) = m₀ (S + BitVec.ofNat 64 (64 * g + i))
  sD : s.mem.readW (b + BitVec.ofNat 64 608) 64 = D + BitVec.ofNat 64 (64 * g)
  sN : s.mem.readW (b + BitVec.ofNat 64 616) 64 = BitVec.ofNat 64 (n - 4 * g)
  sS : o = true → s.mem.readW (b + BitVec.ofNat 64 632) 64 = S + BitVec.ofNat 64 (64 * g)
  a1s : s.mem.readW (b + BitVec.ofNat 64 624) 64 = A1
  data : DataInv m₀ s.mem S D n (4 * g) ks

theorem srcReg_ne (o : Bool) : srcReg o ≠ .t3 ∧ srcReg o ≠ t2 ∧ srcReg o ≠ t1 ∧ srcReg o ≠ t0 ∧
    srcReg o ≠ .a4 ∧ srcReg o ≠ sb ∧ srcReg o ≠ .a0 := by
  cases o <;> decide

/-- The group copied to the buffer, and the call's arguments. -/
theorem uIn_ok {o : Bool} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} {A1 : BitVec 64} (hd : DSetup o s₂ X b S D n)
    {g : Nat} {s : State} (hi : UInv o m₀ s₂ b S D n R w icb A1 g s) :
    WP isa (uIn o) s (UMid o m₀ s₂ b S D n icb A1 (keyStream R w icb) g) := by
  have hg := hi.hg
  have hn := hd.hn
  obtain hscr : Scr s X 2048 := hd.scr.congr hi.wr (by rw [hi.base, hd.base])
  obtain ⟨n3, n2, n1, n0, n4, nb, na0⟩ := srcReg_ne o
  obtain dS : ∀ {x k}, x + k + 7 ≤ 2048 → Region.Disjoint ⟨S, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, k⟩ :=
    fun h => hd.sDisj h
  obtain dD : ∀ {x k}, x + k + 7 ≤ 2048 → Region.Disjoint ⟨D, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, k⟩ :=
    fun h => hd.dDisj h
  unfold uIn
  refine WP.seq (uSave_wp hscr hi.base fun s₁ g₁ f₁ vD vN vS rd₁ wr₁ sp₁ => ?_)
  refine WP.seq (uCount_wp (pre := true) (k := n - 4 * g) (by omega_using [hn]) (by rw [g₁]; exact hi.a4)
    fun s₂' t1₂ a4₂ o₂ m₂ rd₂ wr₂ sp₂ => ?_)
  simp only [↓reduceIte] at a4₂
  refine WP.seq (wp_addi (imm := 640) (by decide) fun s₃ u₃ => WP.block_nil ?_)
  obtain t2₃ : s₃.gpr t2 = bufA b := by rw [u₃.gpr, o₂ _ (by decide) (by decide) (by decide), g₁, hi.base]
  obtain sr₃ : s₃.gpr (srcReg o) = S + BitVec.ofNat 64 (64 * g) := by
    rw [u₃.other _ n2, o₂ _ n0 n1 n4, g₁]; exact hi.sr
  obtain hM : 0 < min 4 (n - 4 * g) := by omega_using [hg]
  obtain hM4 : min 4 (n - 4 * g) ≤ 4 := Nat.min_le_left _ _
  obtain hMn : 4 * g + min 4 (n - 4 * g) ≤ n := by omega_using [hg]
  refine WP.seq (WP.mono (wp_sp (copyLoop_adv (tmp := .t3) (src := srcReg o) (dst := t2) (cnt := t1)
    n3.symm (by decide) (by decide) n2 n1 (by decide) s₃ (N := 16 * min 4 (n - 4 * g)) (by omega_using [hM])
    (by omega_using [hM4]) (by rw [u₃.other _ (by decide)]; exact t1₂)
    (fun i hi' => by
      rw [sr₃, Offset.add_add, u₃.rd, u₃.wr, rd₂, wr₂, rd₁, wr₁, hi.rd, hi.wr]
      exact in_off hd.src (by omega_using [hi', hMn]) hn)
    (fun i hi' => by
      rw [t2₃, Offset.add_add, u₃.wr, wr₂, wr₁]
      exact hd.slot hi.wr hi.base (by omega_using [hi', hM4]))
    (by
      rw [t2₃, sr₃]
      exact sep_of_disj ((dS (x := 640) (k := 16 * min 4 (n - 4 * g)) (by omega_using [hM4])).symm.sub_right
        (Offset.sub_base S (by omega_using [hMn]))))))
    fun s₄ ⟨⟨cp₄, f₄, k₄, _⟩, sp₄⟩ => ?_)
  rw [t2₃] at cp₄ f₄
  obtain nk : ∀ r ∈ [Reg.a4, sb, .a0], r ∉ [Reg.t3, srcReg o, t2, t1] := by
    intro r hr; cases o <;> revert r <;> decide
  obtain b₄ : s₄.gpr sb = b := by
    rw [k₄.gpr (nk sb (by simp)), u₃.other _ (by decide), o₂ _ (by decide) (by decide) (by decide), g₁, hi.base]
  refine wp_addi (imm := 640) (by decide) fun s₅ u₅ => ?_
  obtain e624 : s₅.gpr sb + BitVec.ofNat 64 (8 * uA1) = b + BitVec.ofNat 64 624 := by
    rw [u₅.other _ (by decide), b₄]; rfl
  refine wp_ld (by decide) e624 (slot_al hscr hi.base (by decide))
    (by
      rw [u₅.rd, u₅.wr, k₄.2.1, k₄.2.2, u₃.rd, u₃.wr, rd₂, wr₂, rd₁, wr₁]
      obtain ⟨r, hr, hc⟩ := hd.slot hi.wr hi.base (x := 624) (k := 8) (by decide)
      exact ⟨r, List.mem_append_right _ hr, hc⟩)
    fun s₆ u₆ => WP.block_nil ?_
  -- Memory: the slots, then the buffer.
  obtain m₆ : s₆.mem = s₄.mem := by rw [u₆.mem, u₅.mem]
  obtain m₃ : s₃.mem = s₁.mem := by rw [u₃.mem, m₂]
  obtain fb : Frame [⟨bufA b, 16 * min 4 (n - 4 * g)⟩] s₁.mem s₄.mem := by rw [← m₃]; exact f₄
  obtain dSl : ∀ {x k}, x + k ≤ 608 → x + k + 7 ≤ 2048 →
      ∀ r ∈ [(⟨b + BitVec.ofNat 64 608, 16⟩ : Region), ⟨b + BitVec.ofNat 64 632, 8⟩],
        Region.Disjoint ⟨b + BitVec.ofNat 64 x, k⟩ r := by
    intro x k h1 h2 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint b (by omega_using [h1]) (by omega_using [h2]) (by omega_using [])
    · exact Offset.disjoint b (by omega_using [h1]) (by omega_using [h2]) (by omega_using [])
  obtain dBf : ∀ {x k}, x + k ≤ 640 → ∀ r ∈ [(⟨bufA b, 16 * min 4 (n - 4 * g)⟩ : Region)],
      Region.Disjoint ⟨b + BitVec.ofNat 64 x, k⟩ r := by
    intro x k h1 r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint b (by omega_using [h1]) (by omega_using [h1]) (by omega_using [hM4])
  obtain rdW : ∀ {x}, x + 8 ≤ 640 → (x + 8 ≤ 608 ∨ (624 ≤ x ∧ x + 8 ≤ 632)) →
      s₆.mem.readW (b + BitVec.ofNat 64 x) 64 = s.mem.readW (b + BitVec.ofNat 64 x) 64 := by
    intro x h1 h2
    rw [m₆, fb.readW (Region.contains_self _ _) (dBf h1) (by decide)]
    refine f₁.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint b (by omega_using [h2]) (by omega_using [h1]) (by omega_using [])
    · exact Offset.disjoint b (by omega_using [h2]) (by omega_using [h1]) (by omega_using [])
  obtain rdS : ∀ {x}, x + 8 ≤ 640 → s₆.mem.readW (b + BitVec.ofNat 64 x) 64 = s₁.mem.readW (b + BitVec.ofNat 64 x) 64 :=
    fun h1 => by rw [m₆, fb.readW (Region.contains_self _ _) (dBf h1) (by decide)]
  obtain fS₆ : Frame (uRegions b D n) s₂.mem s₆.mem := by
    rw [m₆]
    refine hi.frame.trans ((f₁.sub fun r hr => ?_).trans (fb.sub fun r hr => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, by simp, slot_sub b (by omega_using []) (by omega_using [])⟩
      · exact ⟨_, by simp, slot_sub b (by omega_using []) (by omega_using [])⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, by simp, slot_sub b (by omega_using []) (by omega_using [hM4])⟩
  obtain dDS : ∀ (P : Addr), Region.Disjoint ⟨P, 16 * n⟩ ⟨X, 2048⟩ →
      (∀ r ∈ [(⟨b + BitVec.ofNat 64 608, 16⟩ : Region), ⟨b + BitVec.ofNat 64 632, 8⟩], Region.Disjoint ⟨P, 16 * n⟩ r) ∧
      ∀ r ∈ [(⟨bufA b, 16 * min 4 (n - 4 * g)⟩ : Region)], Region.Disjoint ⟨P, 16 * n⟩ r := by
    intro P hP
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hP.sub_right (by rw [← hd.base]; exact hd.scr.sub (by omega_using []))
      · exact hP.sub_right (by rw [← hd.base]; exact hd.scr.sub (by omega_using []))
    · simp only [List.mem_singleton] at hr; subst hr
      exact hP.sub_right (by rw [← hd.base]; exact hd.scr.sub (by omega_using [hM4]))
  obtain dat₆ : DataInv m₀ s₆.mem S D n (4 * g) (keyStream R w icb) := by
    rw [m₆]
    exact dataInv_frame fb (dDS D hd.sep).2 (dDS S hd.ssep).2 hn
      (dataInv_frame f₁ (dDS D hd.sep).1 (dDS S hd.ssep).1 hn hi.data)
  refine ⟨⟨hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fS₆, ?_⟩, fun i hi' => ?_, ?_, ?_, fun ho => ?_, ?_, dat₆⟩
  · rw [u₆.other _ (by decide), u₅.gpr, b₄]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr (nk .a4 (by simp)), u₃.other _ (by decide), a4₂]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), b₄]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr (nk .a0 (by simp)), u₃.other _ (by decide),
      o₂ _ (by decide) (by decide) (by decide), g₁, hi.a0]
  · rw [u₆.gpr, u₅.mem, show s₄.mem.readW (b + BitVec.ofNat 64 624) 64 = s₆.mem.readW _ 64 by rw [m₆],
      rdW (by omega_using []) (.inr ⟨by omega_using [], by omega_using []⟩), hi.a1s]
  · rw [u₆.rd, u₅.rd, k₄.2.1, u₃.rd, rd₂, rd₁, hi.rd]
  · rw [u₆.wr, u₅.wr, k₄.2.2, u₃.wr, wr₂, wr₁, hi.wr]
  · rw [u₆.sp, u₅.sp, sp₄, u₃.sp, sp₂, sp₁, hi.sp]
  · have e : numW s₆.mem b = numW s.mem b :=
      rdW (x := 8 * 61) (by omega_using []) (.inl (by omega_using []))
    rw [e]; exact hi.num
  · rw [m₆, cp₄ i hi', sr₃, Offset.add_add, m₃,
      f₁.bytes (R := ⟨S, 16 * n⟩) (dDS S hd.ssep).1 (by simp only; omega_using [hn])
        (by simp only; omega_using [hi', hMn])]
    exact (hi.data _ (by omega_using [hi', hMn])).2 (by omega_using [])
  · rw [rdS (by omega_using []), vD, hi.a3]
  · rw [rdS (by omega_using []), vN, hi.a4]
  · rw [rdS (by omega_using []), vS ho]
    obtain e := hi.sr
    subst ho
    exact e
  · rw [rdW (by omega_using []) (.inr ⟨by omega_using [], by omega_using []⟩), hi.a1s]

/-- The data's address, the blocks left and out of place the source's back. -/
theorem uLoad_ok {o : Bool} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} {A1 : BitVec 64} (hd : DSetup o s₂ X b S D n) {g : Nat} {s₅ s : State}
    (hm : UMid o m₀ s₂ b S D n icb A1 (keyStream R w icb) g s₅) (hp : UPost b n R w icb g s₅ s) :
    WP isa (.block (uLoad o)) s fun s₈ =>
      s₈.gpr .a3 = D + BitVec.ofNat 64 (64 * g) ∧ s₈.gpr .a4 = BitVec.ofNat 64 (n - 4 * g) ∧
      (o = true → s₈.gpr .a2 = S + BitVec.ofNat 64 (64 * g)) ∧
      (∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a2 → s₈.gpr r = s.gpr r) ∧ s₈.mem = s.mem ∧ s₈.rd = s.rd ∧
      s₈.wr = s.wr ∧ s₈.sp = s.sp := by
  have hg := hm.pre.hg
  have hn := hd.hn
  obtain hM : 0 < min 4 (n - 4 * g) := by omega_using [hg]
  obtain hM4 : min 4 (n - 4 * g) ≤ 4 := Nat.min_le_left _ _
  obtain hMn : 4 * g + min 4 (n - 4 * g) ≤ n := by omega_using [hg]
  obtain hb : s.gpr sb = b := hp.base
  obtain hw : s.wr = s₂.wr := hp.wr.trans hm.pre.wr
  obtain hr : s.rd = s₂.rd := hp.rd.trans hm.pre.rd
  obtain hscr : Scr s X 2048 := hd.scr.congr hw (by rw [hb, hd.base])
  -- The slots, which the call does not write.
  obtain dC : ∀ {x}, 608 ≤ x → x + 8 ≤ 640 →
      ∀ r ∈ [(⟨b, 320⟩ : Region), ctrRegion b, ⟨b + BitVec.ofNat 64 504, 8⟩, ⟨bufA b, 64⟩],
        Region.Disjoint ⟨b + BitVec.ofNat 64 x, 8⟩ r := by
    intro x h1 h2 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Offset.disjoint_base b (by omega_using [h1]) (by omega_using [h2])
    · exact Offset.disjoint b (by omega_using [h1]) (by omega_using [h2]) (by omega_using [])
    · exact Offset.disjoint b (by omega_using [h1]) (by omega_using [h2]) (by omega_using [])
    · exact Offset.disjoint b (by omega_using [h2]) (by omega_using [h2]) (by omega_using [])
  obtain rdC : ∀ {x}, 608 ≤ x → x + 8 ≤ 640 →
      s.mem.readW (b + BitVec.ofNat 64 x) 64 = s₅.mem.readW (b + BitVec.ofNat 64 x) 64 :=
    fun h1 h2 => hp.frame.readW (Region.contains_self _ _) (dC h1 h2) (by decide)
  obtain inSl : ∀ {x}, x + 8 + 7 ≤ 2048 → InRegions (s.rd ++ s.wr) (b + BitVec.ofNat 64 x) 8 := fun h =>
    ⟨_, List.mem_append_right _ hscr.wr, by rw [← hb]; exact hscr.contains h (by decide)⟩
  simp only [uLoad, ldS, uD, uN, List.cons_append, List.nil_append]
  refine wp_ld (by decide) (by rw [hb]) (slot_al hscr hb (by decide)) (inSl (by omega_using [])) fun s₆ u₆ => ?_
  refine wp_ld (by decide) (by rw [u₆.other _ (by decide), hb]) (slot_al hscr hb (by decide))
    (by rw [u₆.rd, u₆.wr]; exact inSl (by omega_using [])) fun s₇ u₇ => ?_
  obtain a3₇ : s₇.gpr .a3 = D + BitVec.ofNat 64 (64 * g) := by
    rw [u₇.other _ (by decide), u₆.gpr, rdC (by omega_using []) (by omega_using []), hm.sD]
  obtain a4₇ : s₇.gpr .a4 = BitVec.ofNat 64 (n - 4 * g) := by
    rw [u₇.gpr, u₆.mem, rdC (by omega_using []) (by omega_using []), hm.sN]
  obtain l₇ : ∀ r, r ≠ .a3 → r ≠ .a4 → s₇.gpr r = s.gpr r := fun r h3 h4 => by
    rw [u₇.other r h4, u₆.other r h3]
  -- Out of place, the source's group.
  obtain ld : ∀ {P : State → Prop}, (∀ s₈ : State, (o = true → s₈.gpr .a2 = S + BitVec.ofNat 64 (64 * g)) →
      (∀ r, r ≠ .a2 → s₈.gpr r = s₇.gpr r) → s₈.mem = s₇.mem → s₈.rd = s₇.rd → s₈.wr = s₇.wr →
      s₈.sp = s₇.sp → P s₈) → WP isa (.block (uSrcLoad o)) s₇ P := by
    intro P k
    cases o with
    | false => exact WP.block_nil (k s₇ (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl rfl rfl rfl)
    | true =>
      simp only [uSrcLoad, ite_true, ldS, uS]
      refine wp_ld (by decide) (by rw [l₇ _ (by decide) (by decide), hb]) (slot_al hscr hb (by decide))
        (by rw [u₇.rd, u₇.wr, u₆.rd, u₆.wr]; exact inSl (by omega_using [])) fun s₈ u₈ => WP.block_nil ?_
      refine k s₈ (fun _ => ?_) u₈.other u₈.mem u₈.rd u₈.wr u₈.sp
      rw [u₈.gpr, u₇.mem, u₆.mem, rdC (by omega_using []) (by omega_using []), hm.sS rfl]
  refine ld fun s₈ a2₈ o₈ m₈ rd₈ wr₈ sp₈ => ?_
  obtain l₈ : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a2 → s₈.gpr r = s.gpr r := fun r h3 h4 h2 => by
    rw [o₈ r h2, l₇ r h3 h4]
  obtain mem₈ : s₈.mem = s.mem := by rw [m₈, u₇.mem, u₆.mem]
  exact ⟨by rw [o₈ _ (by decide)]; exact a3₇, by rw [o₈ _ (by decide)]; exact a4₇, a2₈, l₈, mem₈,
    by rw [rd₈, u₇.rd, u₆.rd], by rw [wr₈, u₇.wr, u₆.wr], by rw [sp₈, u₇.sp, u₆.sp]⟩

/-- The group copied out, and on to the next. -/
theorem uOutR_ok {o : Bool} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} {A1 : BitVec 64} (hd : DSetup o s₂ X b S D n) {g : Nat} {s₅ s s₈ : State}
    (hm : UMid o m₀ s₂ b S D n icb A1 (keyStream R w icb) g s₅) (hp : UPost b n R w icb g s₅ s)
    (a3₈ : s₈.gpr .a3 = D + BitVec.ofNat 64 (64 * g)) (a4₈ : s₈.gpr .a4 = BitVec.ofNat 64 (n - 4 * g))
    (a2₈ : o = true → s₈.gpr .a2 = S + BitVec.ofNat 64 (64 * g))
    (l₈ : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a2 → s₈.gpr r = s.gpr r) (mem₈ : s₈.mem = s.mem)
    (rd₈ : s₈.rd = s.rd) (wr₈ : s₈.wr = s.wr) (sp₈ : s₈.sp = s.sp) :
    WP isa (uOut o) s₈ fun s' =>
      (isa.eval (.nonzero .a4) s' = some false ∧ n ≤ 4 * g + 4 ∧ UDone m₀ s₂ b S D n R w icb s') ∨
      (isa.eval (.nonzero .a4) s' = some true ∧ UInv o m₀ s₂ b S D n R w icb A1 (g + 1) s') := by
  have hg := hm.pre.hg
  have hn := hd.hn
  obtain hM : 0 < min 4 (n - 4 * g) := by omega_using [hg]
  obtain hM4 : min 4 (n - 4 * g) ≤ 4 := Nat.min_le_left _ _
  obtain hMn : 4 * g + min 4 (n - 4 * g) ≤ n := by omega_using [hg]
  obtain hb : s.gpr sb = b := hp.base
  obtain hw : s.wr = s₂.wr := hp.wr.trans hm.pre.wr
  obtain hr : s.rd = s₂.rd := hp.rd.trans hm.pre.rd
  obtain dC : ∀ {x}, 608 ≤ x → x + 8 ≤ 640 →
      ∀ r ∈ [(⟨b, 320⟩ : Region), ctrRegion b, ⟨b + BitVec.ofNat 64 504, 8⟩, ⟨bufA b, 64⟩],
        Region.Disjoint ⟨b + BitVec.ofNat 64 x, 8⟩ r := by
    intro x h1 h2 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Offset.disjoint_base b (by omega_using [h1]) (by omega_using [h2])
    · exact Offset.disjoint b (by omega_using [h1]) (by omega_using [h2]) (by omega_using [])
    · exact Offset.disjoint b (by omega_using [h1]) (by omega_using [h2]) (by omega_using [])
    · exact Offset.disjoint b (by omega_using [h2]) (by omega_using [h2]) (by omega_using [])
  obtain rdC : ∀ {x}, 608 ≤ x → x + 8 ≤ 640 →
      s.mem.readW (b + BitVec.ofNat 64 x) 64 = s₅.mem.readW (b + BitVec.ofNat 64 x) 64 :=
    fun h1 h2 => hp.frame.readW (Region.contains_self _ _) (dC h1 h2) (by decide)
  obtain o₈ : ∀ r, r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → s₈.gpr r = s.gpr r := fun r h2 h3 h4 => l₈ r h3 h4 h2
  obtain a3₇ := a3₈
  obtain a4₇ := a4₈
  obtain u₇rd : s₈.rd = s.rd := rd₈
  unfold uOut
  refine WP.seq (uCount_wp (pre := false) (k := n - 4 * g) (by omega_using [hn])
    (by exact a4₈) fun s₉ t1₉ a4₉ o₉ m₉ rd₉ wr₉ sp₉ => ?_)
  simp only [Bool.false_eq_true, ↓reduceIte] at a4₉
  refine WP.seq (wp_addi (imm := 640) (by decide) fun s₁₀ u₁₀ => WP.block_nil ?_)
  obtain t2₁₀ : s₁₀.gpr t2 = bufA b := by
    rw [u₁₀.gpr, o₉ _ (by decide) (by decide) (by decide), l₈ _ (by decide) (by decide) (by decide), hb]
  obtain a3₁₀ : s₁₀.gpr .a3 = D + BitVec.ofNat 64 (64 * g) := by
    rw [u₁₀.other _ (by decide), o₉ _ (by decide) (by decide) (by decide), a3₈]
  obtain rw₁₀ : s₁₀.rd = s₂.rd ∧ s₁₀.wr = s₂.wr := ⟨by rw [u₁₀.rd, rd₉, rd₈, hr],
    by rw [u₁₀.wr, wr₉, wr₈, hw]⟩
  obtain dD : Region.Disjoint ⟨D, 16 * n⟩ ⟨bufA b, 16 * min 4 (n - 4 * g)⟩ := hd.dDisj (by omega_using [hM4])
  refine WP.seq (WP.mono (wp_sp (copyLoop_adv (tmp := .t3) (src := t2) (dst := .a3) (cnt := t1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s₁₀ (N := 16 * min 4 (n - 4 * g))
    (by omega_using [hM]) (by omega_using [hM4]) (by rw [u₁₀.other _ (by decide)]; exact t1₉)
    (fun i hi' => by
      rw [t2₁₀, rw₁₀.1, rw₁₀.2]
      obtain ⟨r, hr', hc⟩ := hd.slot (s := s₁₀) rw₁₀.2 (by rw [u₁₀.other _ (by decide), o₉ _ (by decide) (by decide)
        (by decide), l₈ _ (by decide) (by decide) (by decide), hb]) (x := 640 + i) (k := 1) (by omega_using [hi', hM4])
      rw [rw₁₀.2] at hr'
      exact ⟨r, List.mem_append_right _ hr', by rw [Offset.add_add]; exact hc⟩)
    (fun i hi' => by
      rw [a3₁₀, Offset.add_add, rw₁₀.2]
      exact in_off hd.dat (by omega_using [hi', hMn]) hn)
    (by
      rw [a3₁₀, t2₁₀]
      exact sep_of_disj (dD.sub_left (Offset.sub_base D (by omega_using [hMn]))))))
    fun s₁₁ ⟨⟨cp₁₁, f₁₁, k₁₁, a3₁₁⟩, sp₁₁⟩ => ?_)
  rw [a3₁₀] at cp₁₁ f₁₁ a3₁₁
  rw [t2₁₀] at cp₁₁
  -- On past the source's group, out of place.
  refine srcStep_wp fun s₁₂ sr₁₂ o₁₂ m₁₂ rd₁₂ wr₁₂ sp₁₂ => ?_
  obtain mem₁₀ : s₁₀.mem = s.mem := by rw [u₁₀.mem, m₉, mem₈]
  obtain fC : Frame (uRegions b D n) s₅.mem s.mem := hp.frame.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, slot_sub b (by omega_using []) (by omega_using [])⟩
  obtain dSD : ∀ P : Addr, Region.Disjoint ⟨P, 16 * n⟩ ⟨X, 2048⟩ →
      ∀ r ∈ [(⟨b, 320⟩ : Region), ctrRegion b, ⟨b + BitVec.ofNat 64 504, 8⟩, ⟨bufA b, 64⟩],
        Region.Disjoint ⟨P, 16 * n⟩ r := by
    intro P hP r hr
    obtain sb' : ∀ {x k}, x + k + 7 ≤ 2048 → Region.Sub ⟨b + BitVec.ofNat 64 x, k⟩ ⟨X, 2048⟩ :=
      fun h => by rw [← hd.base]; exact hd.scr.sub h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hP.sub_right (by rw [← hd.base, hd.scr.base]; exact scr_base _ (by omega_using []))
    · exact hP.sub_right (sb' (by omega_using []))
    · exact hP.sub_right (sb' (by omega_using []))
    · exact hP.sub_right (sb' (by omega_using []))
  obtain datC : DataInv m₀ s.mem S D n (4 * g) (keyStream R w icb) :=
    dataInv_frame hp.frame (dSD D hd.sep) (dSD S hd.ssep) hn hm.data
  obtain hout : ∀ i < 16 * min 4 (n - 4 * g), s₁₁.mem (D + BitVec.ofNat 64 (64 * g) + BitVec.ofNat 64 i) =
      m₀ (S + BitVec.ofNat 64 (64 * g + i)) ^^^ keyStream R w icb (64 * g + i) := fun i hi' => by
    rw [cp₁₁ i hi', mem₁₀, hp.bytes i hi', hm.buf i hi']
  obtain mem₁₀' : Frame [⟨D + BitVec.ofNat 64 (64 * g), 16 * min 4 (n - 4 * g)⟩] s.mem s₁₁.mem := by
    rw [← mem₁₀]; exact f₁₁
  obtain dat' : DataInv m₀ s₁₂.mem S D n (4 * g + min 4 (n - 4 * g)) (keyStream R w icb) := by
    rw [m₁₂]; exact dataInv_group hd.alias hn hMn datC hout mem₁₀'
  obtain fr' : Frame (uRegions b D n) s₂.mem s₁₂.mem := by
    rw [m₁₂]
    refine hm.pre.frame.trans (fC.trans (mem₁₀'.sub fun r hr => ?_))
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨D, 16 * n⟩, by simp, Offset.sub_base D (by omega_using [hMn])⟩
  obtain nk : ∀ r ∈ [sb, Reg.a0, .a4], r ∉ [Reg.t3, t2, .a3, t1] := by decide
  obtain g₁₂ : ∀ r, r ≠ .a2 → r ≠ .a3 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ .t3 → s₁₂.gpr r = s₁₀.gpr r :=
    fun r h2 h3 h0 h1 ht2 ht3 => by
      rw [o₁₂ r h2, k₁₁.gpr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ht3, ht2, h3, h1⟩)]
  obtain b₁₂ : s₁₂.gpr sb = b := by
    rw [g₁₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₁₀.other _ (by decide),
      o₉ _ (by decide) (by decide) (by decide), l₈ _ (by decide) (by decide) (by decide), hb]
  obtain a4₁₂ : s₁₂.gpr .a4 = BitVec.ofNat 64 (n - 4 * g - min 4 (n - 4 * g)) := by
    rw [g₁₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₁₀.other _ (by decide), a4₉]
  obtain rd' : s₁₂.rd = s₂.rd := by rw [rd₁₂, k₁₁.2.1, rw₁₀.1]
  obtain wr' : s₁₂.wr = s₂.wr := by rw [wr₁₂, k₁₁.2.2, rw₁₀.2]
  obtain sp' : s₁₂.sp = s₂.sp := by
    rw [sp₁₂, sp₁₁, u₁₀.sp, sp₉, sp₈, hp.sp, hm.pre.sp]
  by_cases hl : n - 4 * g ≤ 4
  · refine .inl ⟨by show isa.eval (.nonzero .a4) s₁₂ = some false; rw [eval_nonzero, a4₁₂, show n - 4 * g - min 4 (n - 4 * g) = 0 by omega_using [hl]]; rfl,
      by omega_using [hl], b₁₂, rd', wr', sp', fr', dataInv_mono dat' (by omega_using [hl]) (by omega_using [])⟩
  · have h4 : min 4 (n - 4 * g) = 4 := by omega_using [hl]
    refine .inr ⟨by
        show isa.eval (.nonzero .a4) s₁₂ = some true
        rw [Steps.eval_nonzero_ofNat _ _ (by omega_using [hn]) a4₁₂]; simp; omega_using [hl],
      { hg := by omega_using [hl]
        a3 := ?_
        sr := ?_
        a4 := by rw [a4₁₂, h4, show n - 4 * g - 4 = n - 4 * (g + 1) by omega_using []]
        base := b₁₂
        a0 := ?_
        rd := rd'
        wr := wr'
        sp := sp'
        frame := fr'
        num := ?_
        data := by rw [h4] at dat'; simpa [Nat.mul_add] using dat'
        a1s := ?_ }⟩
    · rw [o₁₂ _ (by decide), a3₁₁, h4]; exact off_add64 D g
    · rw [sr₁₂]
      cases o with
      | false =>
        rw [ite_eq_right (by decide), a3₁₁, h4, hd.inPlace rfl]; exact off_add64 D g
      | true =>
        rw [ite_eq_left rfl, k₁₁.gpr (by decide), u₁₀.other _ (by decide), o₉ _ (by decide) (by decide) (by decide),
          a2₈ rfl]
        exact off_add64 S g
    · rw [g₁₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₁₀.other _ (by decide),
        o₉ _ (by decide) (by decide) (by decide), l₈ _ (by decide) (by decide) (by decide), hp.a0, hm.pre.a0]
    · have e : numW s₁₂.mem b = numW s.mem b := by
        rw [m₁₂, ← mem₁₀]
        exact f₁₁.readW (r := ⟨b + BitVec.ofNat 64 (8 * 61), 8⟩) (w := 64) (Region.contains_self _ _) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact ((hd.dDisj (x := 8 * 61) (k := 8) (by omega_using [])).sub_left
            (Offset.sub_base D (d := 64 * g) (n := 16 * min 4 (n - 4 * g)) (by omega_using [hMn]))).symm) (by decide)
      rw [e]; exact hp.num
    · have e : s₁₂.mem.readW (b + BitVec.ofNat 64 624) 64 = s.mem.readW (b + BitVec.ofNat 64 624) 64 := by
        rw [m₁₂, ← mem₁₀]
        exact f₁₁.readW (r := ⟨b + BitVec.ofNat 64 624, 8⟩) (w := 64) (Region.contains_self _ _) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact ((hd.dDisj (x := 624) (k := 8) (by omega_using [])).sub_left
            (Offset.sub_base D (d := 64 * g) (n := 16 * min 4 (n - 4 * g)) (by omega_using [hMn]))).symm) (by decide)
      rw [e, rdC (by omega_using []) (by omega_using []), hm.a1s]

/-- The data's address and the blocks left back, the group copied out, and on
to the next. -/
theorem uOut_ok {o : Bool} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} {A1 : BitVec 64} (hd : DSetup o s₂ X b S D n) {g : Nat} {s₅ s : State}
    (hm : UMid o m₀ s₂ b S D n icb A1 (keyStream R w icb) g s₅) (hp : UPost b n R w icb g s₅ s) :
    WP isa (.seq (.block (uLoad o)) (uOut o)) s fun s' =>
      (isa.eval (.nonzero .a4) s' = some false ∧ n ≤ 4 * g + 4 ∧ UDone m₀ s₂ b S D n R w icb s') ∨
      (isa.eval (.nonzero .a4) s' = some true ∧ UInv o m₀ s₂ b S D n R w icb A1 (g + 1) s') :=
  WP.seq (WP.mono (uLoad_ok hd hm hp) fun _ ⟨a3, a4, a2, l, m, rd, wr, sp⟩ =>
    uOutR_ok hd hm hp a3 a4 a2 l m rd wr sp)

/-- One group of data not at multiples of 8. -/
theorem uBody_ok {o : Bool} {call : Prog isa} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat}
    {w : List Byte} {icb : Spec.Gcm.Block} {A1 : BitVec 64} (hd : DSetup o s₂ X b S D n)
    (hU : ∀ g s, UPre s₂ b D n icb A1 g s → WP isa call s (UPost b n R w icb g s))
    {g : Nat} {s : State} (hi : UInv o m₀ s₂ b S D n R w icb A1 g s) :
    WP isa (uBody call o) s fun s' =>
      (isa.eval (.nonzero .a4) s' = some false ∧ n ≤ 4 * g + 4 ∧ UDone m₀ s₂ b S D n R w icb s') ∨
      (isa.eval (.nonzero .a4) s' = some true ∧ UInv o m₀ s₂ b S D n R w icb A1 (g + 1) s') :=
  WP.seq (WP.mono (uIn_ok hd hi) fun s₅ hm =>
    WP.seq (WP.mono (hU g s₅ hm.pre) fun _ hp => uOut_ok hd hm hp))

/-- The first block of the groups of data not at multiples of 8: `a1` into its slot. -/
theorem uStart_ok {o : Bool} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat}
    {w : List Byte} {icb : Spec.Gcm.Block} (hd : DSetup o s₂ X b S D n)
    {s : State} (hi : GInvK o m₀ s₂ b S D n R w icb 0 s) :
    WP isa (.block [stS uA1 .a1]) s (UInv o m₀ s₂ b S D n R w icb (s.gpr .a1) 0) := by
  have hn := hd.hn
  obtain hscr : Scr s X 2048 := hd.scr.congr hi.wr (by rw [hi.base, hd.base])
  refine wp_sd (by decide) (by rw [hi.base]) (slot_al hscr hi.base (by decide))
    (hd.slot hi.wr hi.base (by decide)) fun s₁ u₁ => WP.block_nil ?_
  rw [show BitVec.ofNat 64 (8 * uA1) = BitVec.ofNat 64 624 from rfl] at u₁
  obtain dW : ∀ (P : Addr), Region.Disjoint ⟨P, 16 * n⟩ ⟨X, 2048⟩ →
      ∀ r ∈ [(⟨b + BitVec.ofNat 64 624, 8⟩ : Region)], Region.Disjoint ⟨P, 16 * n⟩ r := fun P hP r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hP.sub_right (by rw [← hd.base]; exact hd.scr.sub (by omega_using []))
  obtain f₁ : Frame [⟨b + BitVec.ofNat 64 624, 8⟩] s.mem s₁.mem := by
    rw [u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine { hg := by have := hi.hg; omega_using [this]
           a3 := by rw [u₁.gpr]; exact hi.a3
           sr := by rw [u₁.gpr]; exact hi.sr
           a4 := by rw [u₁.gpr]; exact hi.a4
           base := by rw [u₁.gpr]; exact hi.base
           a0 := by rw [u₁.gpr]; exact hi.a0
           rd := u₁.rd.trans hi.rd
           wr := u₁.wr.trans hi.wr
           sp := u₁.sp.trans hi.sp
           frame := (hi.frame.mono (gRegions_sub b D n)).trans (f₁.sub fun r hr => ?_)
           num := ?_
           data := dataInv_frame f₁ (dW D hd.sep) (dW S hd.ssep) hn hi.data
           a1s := by rw [u₁.mem, Mem.readW_writeW_self64] }
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, by simp, slot_sub b (by omega_using []) (by omega_using [])⟩
  · rw [show numW s₁.mem b = numW s.mem b from f₁.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint b (by omega_using []) (by omega_using []) (by omega_using [])) (by decide)]
    exact hi.num


/-- The groups of data not at multiples of 8, from the state after the
alignment test. -/
theorem uLoop_ok {o : Bool} {call : Prog isa} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat}
    {w : List Byte} {icb : Spec.Gcm.Block} (hd : DSetup o s₂ X b S D n)
    {s : State} (hU : ∀ g s', UPre s₂ b D n icb (s.gpr .a1) g s' → WP isa call s' (UPost b n R w icb g s'))
    (hi : GInvK o m₀ s₂ b S D n R w icb 0 s) :
    WP isa (uLoop call o) s (UDone m₀ s₂ b S D n R w icb) := by
  unfold uLoop
  refine WP.seq (WP.mono (uStart_ok hd hi) fun s₁ h₁ => ?_)
  refine WP.loop (M := isa) (fun k s' => ∃ g, k = n - 4 * g ∧ UInv o m₀ s₂ b S D n R w icb (s.gpr .a1) g s')
    (fun k s' ⟨g, hk, hg⟩ => WP.mono (uBody_ok hd hU hg) fun s'' h => ?_) n s₁ ⟨0, by simp, h₁⟩
  rcases h with ⟨z, -, d⟩ | ⟨z, d⟩
  · exact .inl ⟨z, d⟩
  · exact .inr ⟨z, n - 4 * (g + 1), by have := hg.hg; omega_using [hk, this], g + 1, rfl, d⟩

/-- `t0` zero iff the data's addresses are multiples of 8. -/
theorem alignTest_wp {o : Bool} {s : State} {S D : Addr} (hd : s.gpr .a3 = D)
    (hs : s.gpr (srcReg o) = S) (hin : o = false → S = D) {P : State → Prop}
    (h : ∀ s' v, Upd s s' t0 v →
      isa.eval (.zero t0) s' = some (decide (D.toNat % 8 = 0 ∧ S.toNat % 8 = 0)) → P s') :
    WP isa (.block (alignTest o)) s P := by
  cases o with
  | false =>
    simp only [alignTest, Bool.false_eq_true, ite_false]
    refine wp_andi (imm := 7) (by decide) fun s' u => WP.block_nil (h s' _ u ?_)
    rw [Steps.eval_zero, u.gpr, hd, and7, Steps.ofNat_beq_zero (by omega_using []), hin rfl]
    simp only [and_self]
  | true =>
    simp only [alignTest, ite_true]
    refine wp_or fun s₁ u₁ => wp_andi (imm := 7) (by decide) fun s₂ u₂ => WP.block_nil (h s₂ _
      ⟨u₂.gpr, fun r hr => (u₂.other r hr).trans (u₁.other r hr), u₂.mem.trans u₁.mem,
        u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr, u₂.sp.trans u₁.sp⟩ ?_)
    have hs' : s.gpr .a2 = S := hs
    rw [Steps.eval_zero, u₂.gpr, u₁.gpr, and7, Steps.ofNat_beq_zero (by omega_using []), hd, hs',
      BitVec.toNat_or, show (8 : Nat) = 2 ^ 3 from rfl, Nat.or_mod_two_pow]
    simp only [Nat.or_eq_zero_iff]

/-- The groups: one call on aligned data, else one call for each group. -/
theorem ctrGroups_ok {o : Bool} {callA callU : Prog isa} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat}
    {w : List Byte} {icb : Spec.Gcm.Block} (hd : DSetup o s₂ X b S D n)
    (hi : GInvK o m₀ s₂ b S D n R w icb 0 s₂)
    (hA : ∀ s v, Upd s₂ s t0 v → D.toNat % 8 = 0 ∧ S.toNat % 8 = 0 →
      WP isa callA s (UDone m₀ s₂ b S D n R w icb))
    (hU : ∀ g s, UPre s₂ b D n icb (s₂.gpr .a1) g s → WP isa callU s (UPost b n R w icb g s)) :
    WP isa (ctrGroups callA callU o) s₂ (UDone m₀ s₂ b S D n R w icb) := by
  unfold ctrGroups
  obtain hsr : s₂.gpr (srcReg o) = S := by have := hi.sr; simpa using this
  refine WP.seq (alignTest_wp (by have := hi.a3; simpa using this) hsr hd.inPlace fun s₇ v u₇ ev => ?_)
  refine WP.ite _ ev (fun h => hA s₇ v u₇ (by simpa using h))
    (fun _ => uLoop_ok hd (fun g s' hp => hU g s' (by rw [u₇.other _ (by decide)] at hp; exact hp)) ?_)
  exact ⟨hi.hg, by rw [u₇.other _ (by decide)]; exact hi.a3, by rw [u₇.other _ (srcReg_keep o).1]; exact hi.sr,
    by rw [u₇.other _ (by decide)]; exact hi.a4,
    by rw [u₇.other _ (by decide)]; exact hi.base, u₇.other _ (by decide),
    u₇.other _ (by decide), u₇.rd.trans hi.rd, u₇.wr.trans hi.wr, u₇.sp.trans hi.sp,
    u₇.mem ▸ hi.frame, by rw [u₇.mem]; exact hi.num, u₇.mem ▸ hi.data⟩

/-- A part of the scratch buffer that the groups do not write. -/
theorem uRegions_disj {b D : Addr} {n : Nat} {x k : Nat} (h1 : 320 ≤ x) (h2 : x + k ≤ 484 ∨ 496 ≤ x)
    (h3 : x + k ≤ 504 ∨ 512 ≤ x) (h4 : x + k ≤ 608 ∨ 704 ≤ x) (h5 : x + k + 7 ≤ 2048)
    (hD : Region.Disjoint ⟨D, 16 * n⟩ ⟨b + BitVec.ofNat 64 x, k⟩) :
    ∀ r ∈ uRegions b D n, Region.Disjoint ⟨b + BitVec.ofNat 64 x, k⟩ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Offset.disjoint_base b h1 (by omega_using [h5])
  · exact Offset.disjoint b (by omega_using [h2]) (by omega_using [h5]) (by omega_using [])
  · exact hD.symm
  · exact Offset.disjoint b (by omega_using [h3]) (by omega_using [h5]) (by omega_using [])
  · exact Offset.disjoint b (by omega_using [h4]) (by omega_using [h5]) (by omega_using [])

/-- The setup of the groups holds in a state with the same memory, regions
and scratch base. -/
theorem GSetup.congr {s₂ s : State} {X b S D : Addr} {n R : Nat} {w : List Byte} {icb : Spec.Gcm.Block}
    (hs : GSetup s₂ X b S D n R w icb) (hr : s.rd = s₂.rd) (hw : s.wr = s₂.wr) (hm : s.mem = s₂.mem)
    (hb : s.gpr sb = s₂.gpr sb) : GSetup s X b S D n R w icb :=
  { hs with
    scr := hs.scr.congr hw hb
    base := hb.trans hs.base
    masks := by rw [hm]; exact hs.masks
    dat := by rw [hw]; exact hs.dat
    src := by rw [hr, hw]; exact hs.src
    keys := by rw [hm]; exact hs.keys
    lo := by rw [hm]; exact hs.lo
    hi := by rw [hm]; exact hs.hi }

theorem GSetup.dsetup {o : Bool} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} (hs : GSetup s₂ X b S D n R w icb) (hin : o = false → S = D) :
    DSetup o s₂ X b S D n :=
  ⟨hs.scr, hs.base, hs.dat, hs.src, hs.alias, hin, hs.hn, hs.sep, hs.ssep⟩

/-- `vg_aes_ctr32_to_groups` or `vg_aes_ctr32_groups` on the aligned data. -/
theorem callA_ok {o : Bool} {m₀ : Mem} {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} (hs : GSetup s₂ X b S D n R w icb)
    (a0 : s₂.gpr .a0 = b + BitVec.ofNat 64 (1920 - 64 * R)) (hi : GInvK o m₀ s₂ b S D n R w icb 0 s₂)
    (s : State) (v : BitVec 64) (u : Upd s₂ s t0 v) (hal : D.toNat % 8 = 0 ∧ S.toNat % 8 = 0) :
    WP isa (ctrCall o) s (UDone m₀ s₂ b S D n R w icb) := by
  refine wp_callRaw ?_
  obtain g : ∀ r, r ∉ linkRegs → s.callEntry.gpr r = s₂.gpr r := fun r hr => by
    rw [State.callEntry_gpr s hr, u.other r (by rintro rfl; exact hr (by decide))]
  have he : GSetup s.callEntry X b S D n R w icb :=
    hs.congr (by rw [State.callEntry_rd, u.rd]) (by rw [State.callEntry_wr, u.wr])
      (by rw [State.callEntry_mem, u.mem]) (g sb (by decide))
  refine WP.mono (groups_ok he (by rw [g _ (by decide)]; exact a0) (fun _ => hal)
    ⟨hi.hg, by rw [g _ (by decide)]; exact hi.a3, by rw [g _ (by cases o <;> decide)]; exact hi.sr,
      by rw [g _ (by decide)]; exact hi.a4, by rw [g _ (by decide)]; exact hi.base,
      by rw [g _ (by decide)]; exact a0, rfl, rfl, rfl, rfl, Frame.refl _ _,
      by rw [State.callEntry_mem, u.mem]; exact hi.num,
      by rw [State.callEntry_mem, u.mem]; exact hi.data⟩) fun s' gd => ⟨gd.ra, ?_⟩
  refine ⟨gd.base, by rw [gd.rd, State.callEntry_rd, u.rd], by rw [gd.wr, State.callEntry_wr, u.wr],
    by rw [gd.sp, State.callEntry_sp, u.sp], ?_, gd.data⟩
  have f := gd.frame.mono (gRegions_sub b D n)
  rwa [State.callEntry_mem, u.mem] at f

/-- `vg_aes_ctr32_groups` on group `g`, copied to the buffer. -/
theorem callU_ok {s₂ : State} {X b S D : Addr} {n R : Nat} {w : List Byte} {icb : Spec.Gcm.Block}
    (hs : GSetup s₂ X b S D n R w icb) (a0 : s₂.gpr .a0 = b + BitVec.ofNat 64 (1920 - 64 * R))
    (A1 : BitVec 64) (g : Nat) (s : State) (hp : UPre s₂ b D n icb A1 g s) :
    WP isa (ctrCall false) s (UPost b n R w icb g s) := by
  have hR : R ≤ 14 := by rcases hs.rounds with h | h | h <;> omega_using [h]
  have hg := hp.hg
  obtain hM : 0 < min 4 (n - 4 * g) := by omega_using [hg]
  obtain hM4 : min 4 (n - 4 * g) ≤ 4 := Nat.min_le_left _ _
  obtain ge : ∀ r, r ∉ linkRegs → s.callEntry.gpr r = s.gpr r := fun r hr => State.callEntry_gpr s hr
  obtain eA0 : s.callEntry.gpr .a0 = b + BitVec.ofNat 64 (1920 - 64 * R) := by
    rw [ge _ (by decide), hp.a0, a0]
  obtain kd : ∀ r ∈ uRegions b D n, Region.Disjoint ⟨b + 1024, 960⟩ r :=
    uRegions_disj (x := 1024) (k := 960) (by omega_using []) (.inr (by omega_using [])) (.inr (by omega_using []))
      (.inr (by omega_using [])) (by omega_using []) (hs.dat_disj (by omega_using []))
  obtain ke : KeysAtF s.callEntry.mem (b + BitVec.ofNat 64 (1920 - 64 * R)) R w := by
    rw [State.callEntry_mem]; exact keysAt_frame hR hp.frame kd hs.keys
  obtain kb : ∀ r ∈ gRegions b (bufA b) (min 4 (n - 4 * g)), Region.Disjoint ⟨b + 1024, 960⟩ r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact keys_disjoint b
    · exact Offset.disjoint b (d := 1024) (by omega_using []) (by omega_using []) (by omega_using [])
    · exact Offset.disjoint b (d := 1024) (by omega_using [hM4]) (by omega_using []) (by omega_using [hM4])
  obtain rdK : ∀ {x k}, 320 ≤ x → x + k ≤ 484 → s.callEntry.mem.readW (b + BitVec.ofNat 64 x) (8 * k) =
      s₂.mem.readW (b + BitVec.ofNat 64 x) (8 * k) := fun h1 h2 => by
    rw [State.callEntry_mem]
    exact hp.frame.readW (Region.contains_self _ _ |> fun h => by simpa using h)
      (uRegions_disj h1 (.inl h2) (.inl (by omega_using [h2])) (.inl (by omega_using [h2])) (by omega_using [h2])
        (hs.dat_disj (by omega_using [h2]))) (by omega_using [h2])
  refine wp_callRaw (WP.mono (bufGroup_ok (crypt := encrypt4) (R := R) (w := w) (icb := icb) (g := g) hM hM4
    (hs.scr.congr (by rw [State.callEntry_wr, hp.wr]) (by rw [ge _ (by decide), hp.base, hs.base]))
    (by rw [ge _ (by decide)]; exact hp.base)
    (by rw [State.callEntry_mem]; exact masks_frame hp.frame (fun r hr =>
      ⟨uRegions_disj (x := 416) (k := 48) (by omega_using []) (.inl (by omega_using [])) (.inl (by omega_using []))
        (.inl (by omega_using [])) (by omega_using []) (hs.dat_disj (by omega_using [])) r hr,
       uRegions_disj (x := 512) (k := 96) (by omega_using []) (.inr (by omega_using [])) (.inr (by omega_using []))
        (.inl (by omega_using [])) (by omega_using []) (hs.dat_disj (by omega_using [])) r hr⟩) hs.masks)
    (fun s₁ scr hb mk ha _ _ _ hf _ hin => encrypt4_ok ⟨scr, mk, hs.rounds, by rw [ha, eA0, hb],
      by rw [ha, eA0]; exact keysAt_frame hR hf kb ke⟩ hin)
    (fun i hi' j hj => by
      rw [show cloW s.callEntry.mem b = cloW s₂.mem b from rdK (x := 8 * 59) (k := 8) (by omega_using [])
        (by omega_using [])]
      exact hs.lo i hi' j hj)
    (fun i hi' j hj => by
      rw [show chiLo s.callEntry.mem b = chiLo s₂.mem b from rdK (x := 8 * 60) (k := 4) (by omega_using [])
        (by omega_using [])]
      exact hs.hi i hi' j hj)
    (by rw [State.callEntry_mem]; exact hp.num) (by rw [ge _ (by decide)]; exact hp.a3)
    (by rw [ge _ (by decide)]; exact hp.a4)) fun s' ⟨ra, a0', base', rd, wr, sp, fr, num', bytes⟩ =>
      ⟨ra, fun i hi' => by rw [bytes i hi', State.callEntry_mem], ?_, num', base', by rw [a0', ge _ (by decide)],
        by rw [rd, State.callEntry_rd], by rw [wr, State.callEntry_wr], by rw [sp, State.callEntry_sp]⟩)
  rw [State.callEntry_mem] at fr
  refine fr.sub fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩
  · exact ⟨⟨bufA b, 64⟩, by simp, Region.sub_prefix (by omega_using [hM4])⟩

end VG.Proof.Aes.RISCV64

end

end


/-!
# AES counter mode on RISC-V: the whole function

As on PPC64LE (`Proof/Aes/PPC64LE/Ctr32.lean`): the prologue rounds the
scratch buffer up, saves the callee-saved registers and builds the masks
(`Prologue.lean`), copies the counter block to its slots and writes back the
final counter (`ctrSetup_wp`); the key loop (`Keys.lean`) and the group
loop (`Group.lean`) do the rest; the epilogue restores the registers.
-/

@[expose] public section

namespace VG.Proof.Aes

open Spec.Gcm

open VG.RISCV64 in
/-- RISC-V contract for `vg_aes_ctr32(schedule: *const [u8; 240], rounds: usize,
counter: *mut [u8; 16], data: *mut [u8; 16], n: usize, scratch: *mut [u64;
256])`: XORs the AES counter-mode keystream from the counter block at `counter`
into the `n` blocks at `data`, and advances the counter block by `n`.

The code may read `schedule` (240 bytes) and read and write `counter` (16
bytes), `data` (`16 n` bytes) and `scratch` (2048 bytes, whose contents on
exit are unspecified). These may not overlap each other, and `data` may not
wrap around the end of the address space. `rounds` is 10, 12 or 14. The
pointers, `rounds` and `n` are public; the key schedule, the counter block and
the data are secret. -/
def ctr32RISCV64 : Contract RISCV64.isa where
  pre s :=
    let sched : Region := ⟨s.gpr .a0, 240⟩
    let counter : Region := ⟨s.gpr .a2, 16⟩
    let data : Region := ⟨s.gpr .a3, 16 * (s.gpr .a4).toNat⟩
    let scratch : Region := ⟨s.gpr .a5, 2048⟩
    s.rd = [sched] ∧ s.wr = [counter, data, scratch] ∧
    sched.Disjoint counter ∧ sched.Disjoint data ∧ sched.Disjoint scratch ∧
    counter.Disjoint data ∧ counter.Disjoint scratch ∧ data.Disjoint scratch ∧
    (s.gpr .a3).toNat + 16 * (s.gpr .a4).toNat ≤ 2 ^ 64 ∧
    ((s.gpr .a1).toNat = 10 ∨ (s.gpr .a1).toNat = 12 ∨ (s.gpr .a1).toNat = 14)
  post s s' :=
    let ciph := aesWith (s.gpr .a1).toNat
      (Spec.Aes.bytesAt s.mem (s.gpr .a0) (16 * ((s.gpr .a1).toNat + 1)))
    blocksAt s'.mem (s.gpr .a3) (s.gpr .a4).toNat =
        ctr32 ciph (blockAt s.mem (s.gpr .a2)) (blocksAt s.mem (s.gpr .a3) (s.gpr .a4).toNat) ∧
      blockAt s'.mem (s.gpr .a2) = Nat.repeat inc32 (s.gpr .a4).toNat (blockAt s.mem (s.gpr .a2))
  pub s₁ s₂ :=
    s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
    s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.gpr .a4 = s₂.gpr .a4 ∧ s₁.gpr .a5 = s₂.gpr .a5 ∧
    s₁.sp = s₂.sp

open VG.RISCV64 in
/-- RISC-V contract for the internal `vg_aes_ctr32_to(schedule: *const [u8; 240],
rounds: usize, counter: *mut [u8; 16], dst: *mut [u8; 16], n: usize, scratch:
*mut [u64; 256], src: *const [u8; 16])`: `ctr32RISCV64` out of place, XORing
the keystream into the `n` blocks at `src` and writing the result to the `n`
blocks at `dst`.

The code may read `schedule` (240 bytes) and `src` (`16 n` bytes), and read
and write `counter`, `dst` and `scratch`. The source and destination are identical
or disjoint. Neither buffer wraps around the end of the address space.
The pointers, `rounds` and `n` are public; the key schedule, the
counter block and the data are secret. -/
def ctr32ToRISCV64 : Contract RISCV64.isa where
  pre s :=
    let sched : Region := ⟨s.gpr .a0, 240⟩
    let counter : Region := ⟨s.gpr .a2, 16⟩
    let data : Region := ⟨s.gpr .a3, 16 * (s.gpr .a4).toNat⟩
    let scratch : Region := ⟨s.gpr .a5, 2048⟩
    let src : Region := ⟨s.gpr .a6, 16 * (s.gpr .a4).toNat⟩
    s.rd = [sched, src] ∧ s.wr = [counter, data, scratch] ∧
    sched.Disjoint counter ∧ sched.Disjoint data ∧ sched.Disjoint scratch ∧
    counter.Disjoint data ∧ counter.Disjoint scratch ∧ data.Disjoint scratch ∧
    src.Disjoint counter ∧ (s.gpr .a6 = s.gpr .a3 ∨ src.Disjoint data) ∧ src.Disjoint scratch ∧
    (s.gpr .a3).toNat + 16 * (s.gpr .a4).toNat ≤ 2 ^ 64 ∧
    (s.gpr .a6).toNat + 16 * (s.gpr .a4).toNat ≤ 2 ^ 64 ∧
    ((s.gpr .a1).toNat = 10 ∨ (s.gpr .a1).toNat = 12 ∨ (s.gpr .a1).toNat = 14)
  post s s' :=
    let ciph := aesWith (s.gpr .a1).toNat
      (Spec.Aes.bytesAt s.mem (s.gpr .a0) (16 * ((s.gpr .a1).toNat + 1)))
    blocksAt s'.mem (s.gpr .a3) (s.gpr .a4).toNat =
        ctr32 ciph (blockAt s.mem (s.gpr .a2)) (blocksAt s.mem (s.gpr .a6) (s.gpr .a4).toNat) ∧
      blockAt s'.mem (s.gpr .a2) = Nat.repeat inc32 (s.gpr .a4).toNat (blockAt s.mem (s.gpr .a2))
  pub s₁ s₂ :=
    s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
    s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.gpr .a4 = s₂.gpr .a4 ∧ s₁.gpr .a5 = s₂.gpr .a5 ∧
    s₁.gpr .a6 = s₂.gpr .a6 ∧ s₁.sp = s₂.sp

end VG.Proof.Aes

namespace VG.Proof.Aes.RISCV64

open VG VG.RISCV64 VG.RISCV64.Straight VG.RISCV64.Align VG.RISCV64.Steps VG.Bitslice
  VG.Impl.Aes.RISCV64 VG.Proof.Aes

/-! ## The counter block -/

/-- The big-endian word of four bytes is the byte-reversed little-endian one. -/
theorem beWord_eq (m : Mem) (p : Addr) (off : Nat) :
    ByteLoad.beWord m p off = byteRev32 (m.readW (p + BitVec.ofNat 64 off) 32) := by
  unfold ByteLoad.beWord byteRev32
  obtain e : ∀ i < 4, m (p + BitVec.ofNat 64 (off + i)) =
      (m.readW (p + BitVec.ofNat 64 off) 32).extractLsb' (8 * i) 8 := fun i hi => by
    rw [← Mem.readW_byte _ _ hi, Offset.add_add]
  obtain e0 : m (p + BitVec.ofNat 64 off) = (m.readW (p + BitVec.ofNat 64 off) 32).extractLsb' 0 8 := by
    simpa using e 0 (by decide)
  rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide)]

/-- The memory after `ctrSetup`: the counter block's slots, and the final
counter written back. -/
def setupMem (m : Mem) (b ctr : Addr) (N : BitVec 64) : Mem :=
  let m₁ := m.writeW (b + BitVec.ofNat 64 (8 * 59)) (m.readW ctr 64)
  let m₂ := m₁.writeW (b + BitVec.ofNat 64 (8 * 60))
    ((m₁.readW (ctr + BitVec.ofNat 64 8) 32).setWidth 64)
  let c := (byteRev32 (m₂.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64
  let m₃ := m₂.writeW (b + BitVec.ofNat 64 (8 * 61)) c
  m₃.writeW (ctr + BitVec.ofNat 64 12) (byteRev32 ((c + N).setWidth 32))

theorem ctrSetup_wp {s : State} {X b ctr : Addr} (hs : Scr s X 2048) (hb : s.gpr sb = b)
    (hc : s.gpr .a2 = ctr) (hcw : (⟨ctr, 16⟩ : Region) ∈ s.wr) {P : State → Prop}
    (h : ∀ s', s'.mem = setupMem s.mem b ctr (s.gpr .a4) →
      (∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → P s') :
    WP isa (.block ctrSetup) s P := by
  obtain hcw' := List.mem_append_right s.rd hcw
  obtain l : ∀ d, d + 4 ≤ 16 → InRegions (s.rd ++ s.wr) (s.gpr .a2 + BitVec.ofNat 64 d) 4 :=
    fun d hd => by rw [hc]; exact in_off hcw' (by omega_using [hd]) (by omega_using [])
  obtain al : ∀ k, 8 * k < 2048 → (b + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := fun k hk => by
    rw [← hb]; exact wordAddr_al hs.al k hk
  obtain cn : ∀ k, 8 * k + 8 + 7 ≤ 2048 → InRegions s.wr (b + BitVec.ofNat 64 (8 * k)) 8 := fun k hk =>
    ⟨_, hs.wr, by rw [← hb]; exact hs.contains hk (by decide)⟩
  unfold ctrSetup stS cLo cHi cNum
  repeat rw [List.append_assoc]
  rw [WP.block_append_iff (M := isa)]
  refine WP.mono (Bytes.loadLE64_ok (d := t0) (tmp := t1) (hi := t2) (n := .a2) (off := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (l 0 (by omega_using [])) (l 4 (by omega_using []))) fun s₁ ⟨e₁, g₁, m₁, rd₁, wr₁, sp₁⟩ => ?_
  rw [List.singleton_append]
  refine wp_sd (by decide) (by rw [g₁ _ (by decide) (by decide) (by decide), hb]) (al 59 (by decide))
    (by rw [wr₁]; exact cn 59 (by decide)) fun s₂ u₂ => ?_
  obtain c₂ : s₂.gpr .a2 = ctr := by rw [u₂.gpr, g₁ _ (by decide) (by decide) (by decide), hc]
  rw [WP.block_append_iff (M := isa)]
  refine WP.mono (ByteLoad.loadLE32_ok (d := t0) (tmp := t1) (n := .a2) (off := 8)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [u₂.rd, u₂.wr, rd₁, wr₁, c₂, ← hc]; exact l 8 (by omega_using []))) fun s₃ e₃ => ?_
  subst e₃
  rw [List.singleton_append]
  refine wp_sd (by decide) (by
      rw [RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_of_ne _ _ (by decide), u₂.gpr,
        g₁ _ (by decide) (by decide) (by decide), hb]) (al 60 (by decide))
    (by simp only [RegUpd.wr_write]; rw [u₂.wr, wr₁]; exact cn 60 (by decide)) fun s₄ u₄ => ?_
  rw [WP.block_append_iff (M := isa)]
  obtain c₄ : s₄.gpr .a2 = ctr := by
    rw [u₄.gpr, RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_of_ne _ _ (by decide), c₂]
  refine WP.mono (ByteLoad.loadBE32_ok (d := t0) (tmp := t1) (n := .a2) (off := 12)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [u₄.rd, u₄.wr]; simp only [RegUpd.rd_write, RegUpd.wr_write]
        rw [u₂.rd, u₂.wr, rd₁, wr₁, c₄, ← hc]; exact l 12 (by omega_using []))) fun s₅ e₅ => ?_
  subst e₅
  rw [List.cons_append, List.cons_append, List.nil_append]
  refine wp_sd (by decide) (by
      rw [RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_of_ne _ _ (by decide), u₄.gpr,
        RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_of_ne _ _ (by decide), u₂.gpr,
        g₁ _ (by decide) (by decide) (by decide), hb]) (al 61 (by decide))
    (by simp only [RegUpd.wr_write]; rw [u₄.wr]; simp only [RegUpd.wr_write]; rw [u₂.wr, wr₁]
        exact cn 61 (by decide)) fun s₆ u₆ => ?_
  refine wp_add fun s₇ u₇ => ?_
  obtain c₇ : s₇.gpr .a2 = ctr := by
    rw [u₇.other _ (by decide), u₆.gpr, RegUpd.gpr_write_of_ne _ _ (by decide),
      RegUpd.gpr_write_of_ne _ _ (by decide), c₄]
  obtain hin : ∀ j < 4, InRegions s₇.wr (s₇.gpr .a2 + BitVec.ofNat 64 (12 + j)) 1 := fun j hj => by
    rw [c₇, u₇.wr, u₆.wr]; simp only [RegUpd.wr_write]; rw [u₄.wr]; simp only [RegUpd.wr_write]
    rw [u₂.wr, wr₁]
    exact in_off hcw (by omega_using [hj]) (by omega_using [])
  refine WP.mono (ByteLoad.storeBE_ok (v := t0) (tmp := t1) (n := .a2) (off := 12) (w := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) hin) fun s₈ e₈ => ?_
  -- What the registers and memory hold.
  obtain a4₄ : s₄.gpr .a4 = s.gpr .a4 := by
    rw [u₄.gpr, RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_of_ne _ _ (by decide),
      u₂.gpr, g₁ _ (by decide) (by decide) (by decide)]
  obtain t0₇ : s₇.gpr t0 = (byteRev32 (s₄.mem.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64 +
      s.gpr .a4 := by
    rw [u₇.gpr, u₆.gpr, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne _ _ (by decide),
      RegUpd.gpr_write_of_ne _ _ (by decide), a4₄, c₄, beWord_eq]
  obtain m₄ : s₄.mem = (s.mem.writeW (b + BitVec.ofNat 64 (8 * 59)) (s.mem.readW ctr 64)).writeW
      (b + BitVec.ofNat 64 (8 * 60)) (((s.mem.writeW (b + BitVec.ofNat 64 (8 * 59))
        (s.mem.readW ctr 64)).readW (ctr + BitVec.ofNat 64 8) 32).setWidth 64) := by
    rw [u₄.mem]
    simp only [RegUpd.mem_write, RegUpd.gpr_write_self]
    rw [c₂, u₂.mem, m₁, e₁, hc, BitVec.add_zero]
  obtain m₇ : s₇.mem = s₄.mem.writeW (b + BitVec.ofNat 64 (8 * 61))
      ((byteRev32 (s₄.mem.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64) := by
    rw [u₇.mem, u₆.mem]
    simp only [RegUpd.mem_write, RegUpd.gpr_write_self]
    rw [c₄, beWord_eq]
  obtain g₇ : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → s₇.gpr r = s.gpr r := fun r h0 h1 h2 => by
    rw [u₇.other _ h0, u₆.gpr, RegUpd.gpr_write_of_ne _ _ h0, RegUpd.gpr_write_of_ne _ _ h1, u₄.gpr,
      RegUpd.gpr_write_of_ne _ _ h0, RegUpd.gpr_write_of_ne _ _ h1, u₂.gpr, g₁ _ h0 h1 h2]
  obtain rd₇ : s₇.rd = s.rd := by
    rw [u₇.rd, u₆.rd]; simp only [RegUpd.rd_write]; rw [u₄.rd]; simp only [RegUpd.rd_write]
    rw [u₂.rd, rd₁]
  obtain wr₇ : s₇.wr = s.wr := by
    rw [u₇.wr, u₆.wr]; simp only [RegUpd.wr_write]; rw [u₄.wr]; simp only [RegUpd.wr_write]
    rw [u₂.wr, wr₁]
  obtain sp₇ : s₇.sp = s.sp := by
    rw [u₇.sp, u₆.sp]; simp only [RegUpd.sp_write]; rw [u₄.sp]; simp only [RegUpd.sp_write]
    rw [u₂.sp, sp₁]
  subst e₈
  refine h _ ?_ (fun r h0 h1 h2 => ?_) (by rw [RegUpd.rd_write]; exact rd₇)
    (by rw [RegUpd.wr_write]; exact wr₇) (by rw [RegUpd.sp_write]; exact sp₇)
  · rw [RegUpd.mem_write]
    show WriteBytes.writeBytes s₇.mem _ _ = _
    rw [writeBytes_be4, c₇, t0₇, m₇, m₄]
    rfl
  · rw [RegUpd.gpr_write_of_ne _ _ h1]; exact g₇ r h0 h1 h2

theorem c_off (base : Addr) {len off n : Nat} (h : off + n ≤ len) (ho : off < 2 ^ 64) :
    (⟨base, len⟩ : Region).Contains (base + BitVec.ofNat 64 off) n :=
  Offset.contains_base base h ho

section Setup

variable {m : Mem} {b ctr : Addr} {N : BitVec 64}

theorem setupMem_eq (hd : Region.Disjoint ⟨ctr, 16⟩ ⟨b, 2040⟩) :
    setupMem m b ctr N =
      (((m.writeW (b + BitVec.ofNat 64 (8 * 59)) (m.readW ctr 64)).writeW
        (b + BitVec.ofNat 64 (8 * 60)) ((m.readW (ctr + BitVec.ofNat 64 8) 32).setWidth 64)).writeW
        (b + BitVec.ofNat 64 (8 * 61)) ((byteRev32 (m.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64)).writeW
        (ctr + BitVec.ofNat 64 12)
          (byteRev32 (((byteRev32 (m.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64 + N).setWidth 32)) := by
  obtain s8 : Mem.Sep (ctr + BitVec.ofNat 64 8) (32 / 8) (b + BitVec.ofNat 64 (8 * 59)) (64 / 8) :=
    hd.sep (c_off ctr (by omega_arith) (by omega_arith)) (c_off b (by omega_arith) (by omega_arith))
  obtain s12a : Mem.Sep (ctr + BitVec.ofNat 64 12) (32 / 8) (b + BitVec.ofNat 64 (8 * 59)) (64 / 8) :=
    hd.sep (c_off ctr (by omega_arith) (by omega_arith)) (c_off b (by omega_arith) (by omega_arith))
  obtain s12b : Mem.Sep (ctr + BitVec.ofNat 64 12) (32 / 8) (b + BitVec.ofNat 64 (8 * 60)) (64 / 8) :=
    hd.sep (c_off ctr (by omega_arith) (by omega_arith)) (c_off b (by omega_arith) (by omega_arith))
  simp only [setupMem]
  rw [Mem.readW_writeW_sep s8 (by decide), Mem.readW_writeW_sep s12b (by decide),
    Mem.readW_writeW_sep s12a (by decide)]

theorem setup_frame (hd : Region.Disjoint ⟨ctr, 16⟩ ⟨b, 2040⟩) :
    Frame [⟨b + BitVec.ofNat 64 (8 * 59), 24⟩, ⟨ctr, 16⟩] m (setupMem m b ctr N) := by
  rw [setupMem_eq hd]
  obtain h₀ : (⟨b + BitVec.ofNat 64 (8 * 59), 24⟩ : Region) ∈
      [(⟨b + BitVec.ofNat 64 (8 * 59), 24⟩ : Region), ⟨ctr, 16⟩] := by simp
  obtain h₁ : (⟨ctr, 16⟩ : Region) ∈ [(⟨b + BitVec.ofNat 64 (8 * 59), 24⟩ : Region), ⟨ctr, 16⟩] := by
    simp
  exact ((((Frame.refl _ _).writeW h₀ _ (Offset.contains b (by omega_arith) (by omega_arith) (by omega_arith))).writeW h₀ _
    (Offset.contains b (by omega_arith) (by omega_arith) (by omega_arith))).writeW h₀ _
    (Offset.contains b (by omega_arith) (by omega_arith) (by omega_arith))).writeW h₁ _ (c_off ctr (by omega_arith) (by omega_arith))

theorem setup_slots (hd : Region.Disjoint ⟨ctr, 16⟩ ⟨b, 2040⟩) :
    cloW (setupMem m b ctr N) b = m.readW ctr 64 ∧
    chiLo (setupMem m b ctr N) b = m.readW (ctr + BitVec.ofNat 64 8) 32 ∧
    numW (setupMem m b ctr N) b = (byteRev32 (m.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64 := by
  rw [setupMem_eq hd]
  obtain t : ∀ {k w}, 8 * k + w / 8 ≤ 2040 → Mem.Sep (b + BitVec.ofNat 64 (8 * k)) (w / 8)
      (ctr + BitVec.ofNat 64 12) (32 / 8) := fun h =>
    hd.symm.sep (c_off b h (by omega_arith)) (c_off ctr (by omega_arith) (by omega_arith))
  refine ⟨?_, ?_, ?_⟩
  · rw [cloW, Mem.readW_writeW_sep (t (by omega_arith)) (by decide),
      Mem.readW_writeW_sep (Offset.sep b (by omega_arith) (by omega_arith) (by omega_arith)) (by decide),
      Mem.readW_writeW_sep (Offset.sep b (by omega_arith) (by omega_arith) (by omega_arith)) (by decide),
      Mem.readW_writeW_self64]
  · rw [chiLo, Mem.readW_writeW_sep (t (by omega_arith)) (by decide),
      Mem.readW_writeW_sep (Offset.sep b (d := 8 * 60) (n := 4) (e := 8 * 61) (k := 8) (by omega_arith)
        (by omega_arith) (by omega_arith)) (by decide),
      Mem.readW_lo32 (Mem.readW_writeW_self64 _ _ _)]
    simp
  · rw [numW, Mem.readW_writeW_sep (t (by omega_arith)) (by decide), Mem.readW_writeW_self64]

theorem setup_ctr (hd : Region.Disjoint ⟨ctr, 16⟩ ⟨b, 2040⟩) {k : Nat} (hk : k < 16) :
    setupMem m b ctr N (ctr + BitVec.ofNat 64 k) =
      if k < 12 then m (ctr + BitVec.ofNat 64 k)
      else (byteRev32 (((byteRev32 (m.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64 + N).setWidth 32)).extractLsb'
        (8 * (k - 12)) 8 := by
  rw [setupMem_eq hd, writeW_apply, off_toNat ctr (by omega_arith) (by omega_arith)]
  obtain hx : (⟨ctr, 16⟩ : Region).Contains (ctr + BitVec.ofNat 64 k) 1 := c_off ctr (by omega_arith) (by omega_arith)
  by_cases h : k < 12
  · rw [ite_eq_right (show ¬ 12 ≤ k by omega_arith), ite_eq_right (show ¬ 2 ^ 64 + k - 12 < 32 / 8 by omega_arith),
      ite_eq_left h, writeW_apply, ite_eq_right (out_of_disj hd hx (c_off b (by omega_arith) (by omega_arith))),
      writeW_apply, ite_eq_right (out_of_disj hd hx (c_off b (by omega_arith) (by omega_arith))),
      writeW_apply, ite_eq_right (out_of_disj hd hx (c_off b (by omega_arith) (by omega_arith)))]
  · rw [ite_eq_left (show 12 ≤ k by omega_arith), ite_eq_left (show k - 12 < 32 / 8 by omega_arith),
      ite_eq_right h, BitVec.setWidth_eq]

end Setup

/-! ## The counter block and the data, as blocks -/

theorem byteRev32_bit (v : BitVec 32) {k j : Nat} (hk : k < 4) (hj : j < 8) :
    (byteRev32 v).getLsbD (8 * k + j) = v.getLsbD (8 * (3 - k) + j) := by
  rw [byteRev32_getLsbD _ (by omega_arith),
    show (8 * k + j) / 8 = k by omega_arith, show (8 * k + j) % 8 = j by omega_arith]

/-- The counter, as the slot holds it. -/
theorem icb_lo (m : Mem) (ctr : Addr) :
    byteRev32 (m.readW (ctr + BitVec.ofNat 64 12) 32) = (Spec.Gcm.blockAt m ctr).extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  obtain e : t = 8 * (t / 8) + t % 8 := by omega_arith
  rw [e, byteRev32_bit _ (by omega_arith) (by omega_arith), BitVec.getLsbD_extractLsb', Nat.zero_add,
    decide_eq_true (by omega_arith : 8 * (t / 8) + t % 8 < 32), Bool.true_and,
    show 8 * (t / 8) + t % 8 = 8 * (15 - (15 - t / 8)) + t % 8 by omega_arith,
    blockAt_bit _ _ (by omega_arith) (by omega_arith)]
  obtain hb := Mem.readW_byte m (ctr + BitVec.ofNat 64 12) (i := 3 - t / 8) (by omega_arith)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 12 + (3 - t / 8) = 15 - t / 8 by omega_arith] at hb
  rw [hb, BitVec.getLsbD_extractLsb']
  simp [show t % 8 < 8 by omega_arith]

theorem ctr_after {m m' : Mem} {ctr : Addr} {n : Nat}
    (h : ∀ k < 16, m' (ctr + BitVec.ofNat 64 k) = if k < 12 then m (ctr + BitVec.ofNat 64 k)
      else (byteRev32 (((byteRev32 (m.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64 +
        BitVec.ofNat 64 n).setWidth 32)).extractLsb' (8 * (k - 12)) 8) :
    Spec.Gcm.blockAt m' ctr = Nat.repeat Spec.Gcm.inc32 n (Spec.Gcm.blockAt m ctr) := by
  refine block_ext fun k hk => ?_
  rw [toBytes_blockAt _ _ hk, h k hk, ctrBlock_byte _ _ hk]
  split
  · rw [toBytes_blockAt _ _ hk]
  · rw [lo32_add, lo32_ext, setWidth_ofNat32, icb_lo]
    refine byte_ext fun j hj => ?_
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', byteRev32_bit _ (by omega_arith) hj]
    simp only [hj, decide_true, Bool.true_and]
    congr 1; omega_arith

theorem ctr32_of_dataInv {m₀ m : Mem} {S D : Addr} {n R : Nat} {w : List Byte}
    {icb : Spec.Gcm.Block} (h : DataInv m₀ m S D n n (keyStream R w icb)) :
    Spec.Gcm.blocksAt m D n =
      Spec.Gcm.ctr32 (Spec.Gcm.aesWith R w) icb (Spec.Gcm.blocksAt m₀ S n) := by
  unfold Spec.Gcm.ctr32 Spec.Gcm.keystream Spec.Gcm.blocksAt
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, List.length_map,
    List.length_range]
  simp only [List.length_map, List.length_range] at h1
  refine block_ext fun k hk => ?_
  rw [toBytes_xor _ _ hk, toBytes_blockAt _ _ hk, toBytes_blockAt _ _ hk, BitVec.add_assoc,
    ← BitVec.ofNat_add, (h (16 * i + k) (by omega_arith)).1 (by omega_arith), BitVec.add_assoc,
    ← BitVec.ofNat_add]
  refine congrArg (_ ^^^ ·) ?_
  unfold Spec.Gcm.aesWith
  rw [toBytes_ofBytes (by simp) hk, keyStream, show (16 * i + k) / 16 = i by omega_arith,
    show (16 * i + k) % 16 = k by omega_arith, getD_eq _ hk, List.getD_eq_getElem?_getD,
    Vector.getElem?_toList, Vector.getElem?_eq_getElem hk, Option.getD_some]
  rfl


/-! ## The whole function -/

theorem not_ctr_writes : ∀ r ∈ [Reg.ra, .a3, .a4, .a5], r ∉ keyWrites := by decide

/-- What `ctr32With o` needs: `ctr32RISCV64.pre`'s, with the data read from
`S`, which is `a6` out of place and the data in place, apart from the
counter block and the scratch buffer, and equal to or apart from the data. -/
structure CPre (o : Bool) (s₀ : State) (S : Addr) : Prop where
  sch : (⟨s₀.gpr .a0, 240⟩ : Region) ∈ s₀.rd
  wC : (⟨s₀.gpr .a2, 16⟩ : Region) ∈ s₀.wr
  wD : (⟨s₀.gpr .a3, 16 * (s₀.gpr .a4).toNat⟩ : Region) ∈ s₀.wr
  wS : (⟨s₀.gpr .a5, 2048⟩ : Region) ∈ s₀.wr
  src : (⟨S, 16 * (s₀.gpr .a4).toNat⟩ : Region) ∈ s₀.rd ++ s₀.wr
  outOf : o = true → s₀.gpr .a6 = S
  inPlace : o = false → S = s₀.gpr .a3
  dSC : Region.Disjoint ⟨s₀.gpr .a0, 240⟩ ⟨s₀.gpr .a2, 16⟩
  dSS : Region.Disjoint ⟨s₀.gpr .a0, 240⟩ ⟨s₀.gpr .a5, 2048⟩
  dCD : Region.Disjoint ⟨s₀.gpr .a2, 16⟩ ⟨s₀.gpr .a3, 16 * (s₀.gpr .a4).toNat⟩
  dCS : Region.Disjoint ⟨s₀.gpr .a2, 16⟩ ⟨s₀.gpr .a5, 2048⟩
  dDS : Region.Disjoint ⟨s₀.gpr .a3, 16 * (s₀.gpr .a4).toNat⟩ ⟨s₀.gpr .a5, 2048⟩
  sC : Region.Disjoint ⟨S, 16 * (s₀.gpr .a4).toNat⟩ ⟨s₀.gpr .a2, 16⟩
  sS : Region.Disjoint ⟨S, 16 * (s₀.gpr .a4).toNat⟩ ⟨s₀.gpr .a5, 2048⟩
  alias : Alias S (s₀.gpr .a3) (s₀.gpr .a4).toNat
  rounds : (s₀.gpr .a1).toNat = 10 ∨ (s₀.gpr .a1).toNat = 12 ∨ (s₀.gpr .a1).toNat = 14

/-- The slot of our return address out of place. -/
abbrev raSlotAddr (b : Addr) : Addr := b + BitVec.ofNat 64 (8 * 62)

/-- Our return address into its slot, and out of place the source into `ra`. -/
theorem srcSave_wp {o : Bool} {s : State} {X b : Addr} (hs : Scr s X 2048) (hb : s.gpr sb = b)
    {P : State → Prop}
    (h : ∀ s', (∀ r, r ≠ .ra → s'.gpr r = s.gpr r) →
      s'.gpr .ra = (if o then s.gpr .a6 else s.gpr .ra) → Frame [⟨raSlotAddr b, 8⟩] s.mem s'.mem →
      s'.mem.readW (raSlotAddr b) 64 = s.gpr .ra →
      s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → P s') :
    WP isa (.block (srcSave o)) s P := by
  obtain st : ∀ {is : List Instr} (k : ∀ s₁ : State, (∀ r, s₁.gpr r = s.gpr r) →
      Frame [⟨raSlotAddr b, 8⟩] s.mem s₁.mem → s₁.mem.readW (raSlotAddr b) 64 = s.gpr .ra →
      s₁.rd = s.rd → s₁.wr = s.wr → s₁.sp = s.sp → WP isa (.block is) s₁ P),
      WP isa (.block (stS srcSlot .ra :: is)) s P := fun k => by
    simp only [srcSlot, stS]
    refine wp_sd (by decide) (by rw [hb]) (by rw [← hb]; exact wordAddr_al hs.al 62 (by decide))
      ⟨_, hs.wr, by rw [← hb]; exact hs.contains (by decide) (by decide)⟩ fun s₁ u₁ => ?_
    refine k s₁ (fun r => by rw [u₁.gpr]) ?_ (by rw [u₁.mem, Mem.readW_writeW_self64]) u₁.rd u₁.wr u₁.sp
    rw [u₁.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  cases o
  · exact st fun s₁ g₁ f₁ v₁ rd₁ wr₁ sp₁ => WP.block_nil (h s₁ (fun r _ => g₁ r) (g₁ _) f₁ v₁ rd₁ wr₁ sp₁)
  · exact st fun s₁ g₁ f₁ v₁ rd₁ wr₁ sp₁ => wp_mv fun s' u => WP.block_nil
      (h s' (fun r hr => by rw [u.other r hr, g₁]) (by rw [u.gpr, g₁]; rfl) (by rw [u.mem]; exact f₁)
        (by rw [u.mem]; exact v₁) (u.rd.trans rd₁) (u.wr.trans wr₁) (u.sp.trans sp₁))

/-- Out of place, the source into `a2`. -/
theorem srcLoad_wp {o : Bool} {s : State} {P : State → Prop}
    (h : ∀ s', (o = true → s'.gpr .a2 = s.gpr .ra) →
      (∀ r, r ≠ .a2 → s'.gpr r = s.gpr r) → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → P s') :
    WP isa (.block (srcLoad o)) s P := by
  cases o
  · exact WP.block_nil (h s (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl rfl rfl rfl)
  · simp only [srcLoad, movR, ite_true]
    exact wp_mv fun s' u => WP.block_nil (h s' (fun _ => u.gpr) u.other u.mem u.rd u.wr u.sp)

/-- Our return address back. -/
theorem srcRestore_wp {s : State} {X b : Addr} (hs : Scr s X 2048) (hb : s.gpr sb = b)
    {P : State → Prop}
    (h : ∀ s', (∀ r, r ≠ .ra → s'.gpr r = s.gpr r) →
      s'.gpr .ra = s.mem.readW (raSlotAddr b) 64 → s'.mem = s.mem → P s') :
    WP isa (.block srcRestore) s P := by
  simp only [srcRestore, srcSlot, ldS]
  exact wp_ld (by decide) (by rw [hb]) (by rw [← hb]; exact wordAddr_al hs.al 62 (by decide))
    ⟨_, List.mem_append_right _ hs.wr, by rw [← hb]; exact hs.contains (by decide) (by decide)⟩
    fun s' u => WP.block_nil (h s' u.other u.gpr u.mem)

/-- The rounded scratch buffer, the schedule's bytes and the counter block of `ctr32With`. -/
abbrev cbase (s₀ : State) : Addr := s₀.gpr .a5 + BitVec.ofNat 64 (pad (s₀.gpr .a5))
abbrev cw (s₀ : State) : List Byte := Spec.Aes.bytesAt s₀.mem (s₀.gpr .a0) (16 * ((s₀.gpr .a1).toNat + 1))
abbrev cicb (s₀ : State) : Spec.Gcm.Block := Spec.Gcm.blockAt s₀.mem (s₀.gpr .a2)

/-- `ctr32With`, up to the groups. -/
def ctrPre (o : Bool) : Prog isa :=
  .seq (.block (roundSb ++ srcSave o ++ saveRegs ++ maskInit ++ ctrSetup ++ keySetup))
    (.seq (.loop fkBody (.nonzero .a1)) (.block (keyDone ++ srcLoad o)))

/-- The groups and the epilogue. -/
def ctrRest (o : Bool) : Prog isa :=
  .seq (.ite (.zero .a4) (.block []) (ctrGroups (ctrCall o) (ctrCall false) o)) (.block (restoreRegs ++ srcRestore))

theorem wp_split3 {a b c r : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa (.seq a (.seq b c)) s fun s' => WP isa r s' Q) : WP isa (.seq a (.seq b (.seq c r))) s Q := by
  rw [WP.seq_iff] at h
  refine WP.seq (WP.mono h fun s₁ h₁ => ?_)
  rw [WP.seq_iff] at h₁
  exact WP.seq (WP.mono h₁ fun s₂ h₂ => WP.seq h₂)

/-- What the groups and the epilogue of `ctr32With` need, after the prologue
and the round keys. -/
structure CMid (o : Bool) (s₀ : State) (S : Addr) (s : State) : Prop where
  setup : GSetup s (s₀.gpr .a5) (cbase s₀) S (s₀.gpr .a3) (s₀.gpr .a4).toNat (s₀.gpr .a1).toNat (cw s₀) (cicb s₀)
  a0 : s.gpr .a0 = cbase s₀ + BitVec.ofNat 64 (1920 - 64 * (s₀.gpr .a1).toNat)
  a3 : s.gpr .a3 = s₀.gpr .a3
  a4 : s.gpr .a4 = s₀.gpr .a4
  sr : s.gpr (srcReg o) = S
  num : (numW s.mem (cbase s₀)).setWidth 32 = (cicb s₀).extractLsb' 0 32 + BitVec.ofNat 32 (4 * 0)
  data : DataInv s₀.mem s.mem S (s₀.gpr .a3) (s₀.gpr .a4).toNat 0 (keyStream (s₀.gpr .a1).toNat (cw s₀) (cicb s₀))
  saved : ∃ G : Reg → BitVec 64, Spill.Saved (cbase s₀) G savedOffs s.mem ∧ ∀ r ∈ RISCV64.preserved, G r = s₀.gpr r
  raSlot : s.mem.readW (raSlotAddr (cbase s₀)) 64 = s₀.gpr .ra
  ctrOut : Spec.Gcm.blockAt s.mem (s₀.gpr .a2) = Nat.repeat Spec.Gcm.inc32 (s₀.gpr .a4).toNat (cicb s₀)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp

theorem prefixWith {o : Bool} {s₀ : State} {S : Addr} (hp : CPre o s₀ S) :
    WP isa (ctrPre o) s₀ (CMid o s₀ S) := by
  have hwC := hp.wC
  have hwD := hp.wD
  have hwS := hp.wS
  have hrS := hp.sch
  have dSC := hp.dSC
  have dSS := hp.dSS
  have dCD := hp.dCD
  have dCS := hp.dCS
  have dDS := hp.dDS
  have hR := hp.rounds
  obtain n16 : 16 * (s₀.gpr .a4).toNat < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hc => dCD (s₀.gpr .a2) (by simp [Region.Contains]) ?_
    simp only [Region.Contains]
    have := (s₀.gpr .a2 - s₀.gpr .a3).isLt
    omega_arith
  obtain hR14 : (s₀.gpr .a1).toNat ≤ 14 := by omega_arith
  let X := s₀.gpr .a5
  let b := X + BitVec.ofNat 64 (pad X)
  let R := (s₀.gpr .a1).toNat
  let n := (s₀.gpr .a4).toNat
  let ctr := s₀.gpr .a2
  let D := s₀.gpr .a3
  obtain dCb : Region.Disjoint ⟨ctr, 16⟩ ⟨b, 2040⟩ := dCS.sub_right (scr_base X (by omega_using []))
  -- The prologue.
  unfold ctrPre
  refine WP.seq ?_
  repeat rw [WP.block_append_iff (M := isa)]
  refine roundSb_wp fun s₁z b₁z o₁z m₁z rd₁z wr₁z sp₁z => ?_
  obtain hscr₁z : Scr s₁z X 2048 := ⟨by rw [wr₁z]; exact hwS, b₁z⟩
  refine srcSave_wp hscr₁z b₁z fun s₁ ov rav fsv vsv rdv wrv spv => ?_
  obtain o₁ : ∀ r, r ≠ sb → r ≠ .ra → s₁.gpr r = s₀.gpr r := fun r h h' => (ov r h').trans (o₁z r h)
  obtain hb₁ : s₁.gpr sb = b := (ov sb (by decide)).trans b₁z
  obtain ra₁ : s₁.gpr .ra = if o then s₀.gpr .a6 else s₀.gpr .ra := by
    rw [rav, o₁z .a6 (by decide), o₁z .ra (by decide)]
  obtain rd₁ : s₁.rd = s₀.rd := rdv.trans rd₁z
  obtain wr₁ : s₁.wr = s₀.wr := wrv.trans wr₁z
  obtain sp₁ : s₁.sp = s₀.sp := spv.trans sp₁z
  obtain f0s : Frame [⟨b + BitVec.ofNat 64 (8 * 62), 8⟩] s₀.mem s₁.mem := fun x hx =>
    (fsv x hx).trans (congrFun m₁z x)
  obtain hscr₁ : Scr s₁ X 2048 := ⟨by rw [wr₁]; exact hwS, hb₁⟩
  obtain hvs : s₁.mem.readW (raSlotAddr b) 64 = s₀.gpr .ra := vsv.trans (o₁z _ (by decide))
  -- The slot of the source is apart from the scratch buffer's other parts and the counter.
  obtain dV : ∀ {x lx}, (x + lx ≤ 8 * 62 ∨ 8 * 62 + 8 ≤ x) → x + lx ≤ 2040 →
      Region.Disjoint ⟨b + BitVec.ofNat 64 (8 * 62), 8⟩ ⟨b + BitVec.ofNat 64 x, lx⟩ :=
    fun h1 h2 => Offset.disjoint b (by omega_arith) (by omega_arith) (by omega_arith)
  rw [saveRegs_eq]
  refine Spill.save_ok (rest := []) hscr₁.al savedOffs_ho (fun p hp => ⟨_, hscr₁.wr,
    hscr₁.contains (by have := savedOffs_range p hp; omega_using [this]) (by decide)⟩) (WP.block_nil ?_)
  generalize hS : ({ s₁ with mem := Spill.saveMem s₁.mem (s₁.gpr sb) s₁.gpr savedOffs } : State) = s₁'
  obtain g₁' : s₁'.gpr = s₁.gpr := by rw [← hS]
  obtain mm₁ : s₁'.mem = Spill.saveMem s₁.mem (s₁.gpr sb) s₁.gpr savedOffs := by rw [← hS]
  obtain rd₁' : s₁'.rd = s₁.rd := by rw [← hS]
  obtain wr₁' : s₁'.wr = s₁.wr := by rw [← hS]
  obtain sp₁' : s₁'.sp = s₁.sp := by rw [← hS]
  obtain sv₁ : Spill.Saved b s₁.gpr savedOffs s₁'.mem := by
    rw [mm₁, ← hb₁]; exact Spill.saveMem_saved savedOffs_fits _ _ _
  obtain f₁ : Frame [⟨b + BitVec.ofNat 64 320, 96⟩] s₁.mem s₁'.mem := by
    rw [mm₁, ← hb₁]; exact Spill.saveMem_frame savedOffs_range (by decide) _ _ _
  obtain hscr₁' : Scr s₁' X 2048 := ⟨by rw [wr₁']; exact hscr₁.wr, by rw [g₁']; exact hscr₁.base⟩
  refine WP.mono (maskInit_ok hscr₁') fun s₂ ⟨mk₂, fm₂, g₂, rd₂, wr₂, sp₂⟩ => ?_
  obtain b₁' : s₁'.gpr sb = b := by rw [g₁']; exact hb₁
  rw [b₁'] at mk₂ fm₂
  obtain hb₂ : s₂.gpr sb = b := by rw [g₂ _ (by decide) (by decide)]; exact b₁'
  obtain hscr₂ : Scr s₂ X 2048 := ⟨by rw [wr₂]; exact hscr₁'.wr, hb₂⟩
  obtain k₂ : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ sb → r ≠ .ra → s₂.gpr r = s₀.gpr r :=
    fun r h0 h1 h2 h3 => by rw [g₂ r h0 h1, g₁', o₁ r h2 h3]
  refine ctrSetup_wp (ctr := ctr) hscr₂ hb₂ (k₂ _ (by decide) (by decide) (by decide) (by decide))
    (by rw [wr₂, wr₁', wr₁]; exact hwC) fun s₃ m₃ o₃ rd₃ wr₃ sp₃ => ?_
  obtain k₃ : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ sb → r ≠ .ra → s₃.gpr r = s₀.gpr r :=
    fun r h0 h1 h2 h3 h4 => by rw [o₃ r h0 h1 h2, k₂ r h0 h1 h3 h4]
  refine keySetup_wp (s := s₃) (R := R) (by
      rw [k₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [R])
    hR14 fun s₄ a0₄ a2₄ a1₄ o₄ m₄ rd₄ wr₄ sp₄ => ?_
  obtain hb₄ : s₄.gpr sb = b := by
    rw [o₄ sb (by decide) (by decide) (by decide) (by decide), o₃ _ (by decide) (by decide) (by decide)]
    exact hb₂
  obtain hscr₄ : Scr s₄ X 2048 := ⟨by rw [wr₄, wr₃]; exact hscr₂.wr, hb₄⟩
  obtain fS : Frame [⟨b + BitVec.ofNat 64 (8 * 59), 24⟩, ⟨ctr, 16⟩] s₂.mem s₄.mem := by
    rw [m₄, m₃]; exact setup_frame dCb
  -- The memory so far changed only in the scratch buffer and the counter.
  obtain f₀₄ : Frame [⟨X, 2048⟩, ⟨ctr, 16⟩] s₀.mem s₄.mem := by
    obtain f01 : Frame [⟨X, 2048⟩, ⟨ctr, 16⟩] s₀.mem s₁'.mem := fun x hx =>
      ((f₁.sub fun r hr => ⟨⟨X, 2048⟩, by simp, by
        simp only [List.mem_singleton] at hr; subst hr; exact scr_part X (by omega_using [])⟩) x hx).trans
        ((f0s.sub fun r hr => ⟨⟨X, 2048⟩, by simp, by
          simp only [List.mem_singleton] at hr; subst hr; exact scr_part X (by omega_using [])⟩) x hx)
    refine (f01.trans (fm₂.sub fun r hr => ⟨⟨X, 2048⟩, by simp, ?_⟩)).trans (fS.sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact scr_part X (by omega_using [])
      · exact scr_part X (by omega_using [])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨X, 2048⟩, by simp, scr_part X (by omega_using [])⟩
      · exact ⟨⟨ctr, 16⟩, by simp, fun _ h => h⟩
  obtain dSc : ∀ r ∈ [(⟨b + BitVec.ofNat 64 416, 48⟩ : Region), ⟨b + BitVec.ofNat 64 512, 96⟩],
      True := fun _ _ => trivial
  obtain mk₄ : MasksAt s₄.mem b allKs := by
    refine masks_frame fS (fun r hr => ?_) mk₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Offset.disjoint b (by omega_using []) (by omega_using []) (by omega_using []),
        Offset.disjoint b (by omega_using []) (by omega_using []) (by omega_using [])⟩
    · exact ⟨(dCb.sub_right (Offset.sub_base b (by omega_using []))).symm,
        (dCb.sub_right (Offset.sub_base b (by omega_using []))).symm⟩
  let w := Spec.Aes.bytesAt s₀.mem (s₀.gpr .a0) (16 * (R + 1))
  obtain hk : KSetup s₄ X b (s₀.gpr .a0) R w :=
    { scr := hscr₄
      base := hb₄
      masks := mk₄
      sch := ⟨240, Nat.le_refl _, List.mem_append_left _ (by rw [rd₄, rd₃, rd₂, rd₁', rd₁]; exact hrS)⟩
      sep := dSS
      rounds := hR14
      w := fun i hi => by
        simp only [w, Spec.Aes.bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hi, Option.map_some, Option.getD_some]
        refine (f₀₄.bytes (R := ⟨s₀.gpr .a0, 240⟩) (fun r hr => ?_) (by simp) (by simp only; omega_arith)).symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact dSS
        · exact dSC }
  obtain hi₄ : FInv s₄ b (s₀.gpr .a0) R w R s₄ :=
    { hj := Nat.le_refl _
      a1 := a1₄
      a0 := by rw [a0₄, k₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      a2 := by rw [a2₄, o₃ _ (by decide) (by decide) (by decide), hb₂]; simp [keyAddr, lastKey]
      rd := rfl
      wr := rfl
      sp := rfl
      keep := fun _ _ => rfl
      frame := Frame.refl _ _
      done := fun i h1 h2 => absurd h2 (by omega_arith) }
  -- The key loop.
  refine WP.seq (WP.mono (fkLoop_ok hk hi₄) fun s₅ d₅ => ?_)
  unfold keyDone
  rw [List.singleton_append]
  obtain hb₅ : s₅.gpr sb = b := by rw [d₅.keep sb (by decide)]; exact hb₄
  refine wp_addi (imm := 64) (by decide) fun s₆' u₆ =>
    srcLoad_wp (o := o) (s := s₆') fun s₆ ld₆ ok₆ mem₆ rd₆ wr₆ sp₆ => ?_
  obtain g₆ : ∀ r ∈ [Reg.ra, .a3, .a4, .a5], s₆.gpr r = s₄.gpr r := fun r hr => by
    rw [ok₆ r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide),
      u₆.other r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide),
      d₅.keep r (not_ctr_writes r hr)]
  obtain k₄ : ∀ r ∈ [Reg.a3, .a4], s₄.gpr r = s₀.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      rw [o₄ _ (by decide) (by decide) (by decide) (by decide),
        k₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  obtain ra₄ : s₄.gpr .ra = s₁.gpr .ra := by
    rw [o₄ _ (by decide) (by decide) (by decide) (by decide), o₃ _ (by decide) (by decide) (by decide),
      g₂ _ (by decide) (by decide), g₁']
  obtain a4₆ : s₆.gpr .a4 = s₀.gpr .a4 := by rw [g₆ _ (by simp), k₄ _ (by simp)]
  obtain a3₆ : s₆.gpr .a3 = D := by rw [g₆ _ (by simp), k₄ _ (by simp)]
  obtain ra₆ : s₆.gpr .ra = s₁.gpr .ra := by rw [g₆ _ (by simp), ra₄]
  obtain hb₆ : s₆.gpr sb = b := by rw [show sb = .a5 from rfl, g₆ _ (by simp)]; exact hb₄
  obtain hK0 : s₆.gpr .a0 = b + BitVec.ofNat 64 (1920 - 64 * R) := by
    rw [ok₆ _ (by decide), u₆.gpr, d₅.a2]; exact BitVec.sub_add_cancel _ _
  obtain fK : Frame (kRegions b) s₄.mem s₆.mem := by rw [mem₆, u₆.mem]; exact d₅.frame
  obtain kd : ∀ {x lx}, 320 ≤ x → x + lx ≤ 1024 → ∀ r ∈ kRegions b,
      Region.Disjoint ⟨b + BitVec.ofNat 64 x, lx⟩ r := by
    intro x lx h1 h2 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint_base _ h1 (by omega_arith)
    · exact Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)
  obtain ⟨sl₁, sl₂, sl₃⟩ := setup_slots (m := s₂.mem) (N := s₂.gpr .a4) dCb
  rw [← m₃] at sl₁ sl₂ sl₃
  -- The counter's bytes in `s₂`, as on entry.
  obtain dc : ∀ {x lx}, x + lx ≤ 16 → ∀ r ∈ [(⟨b + BitVec.ofNat 64 320, 96⟩ : Region)],
      Region.Disjoint ⟨ctr + BitVec.ofNat 64 x, lx⟩ r := by
    intro x lx h r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact (dCb.sub_right (Offset.sub_base b (by omega_using []))).sub_left (Offset.sub_base _ h)
  obtain dcm : ∀ {x lx}, x + lx ≤ 16 → ∀ r ∈ [(⟨b + BitVec.ofNat 64 416, 48⟩ : Region),
      ⟨b + BitVec.ofNat 64 512, 96⟩], Region.Disjoint ⟨ctr + BitVec.ofNat 64 x, lx⟩ r := by
    intro x lx h r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (dCb.sub_right (Offset.sub_base b (by omega_using []))).sub_left (Offset.sub_base _ h)
    · exact (dCb.sub_right (Offset.sub_base b (by omega_using []))).sub_left (Offset.sub_base _ h)
  obtain dv : ∀ {x lx}, x + lx ≤ 16 → ∀ r ∈ [(⟨b + BitVec.ofNat 64 (8 * 62), 8⟩ : Region)],
      Region.Disjoint ⟨ctr + BitVec.ofNat 64 x, lx⟩ r := by
    intro x lx h r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact (dCb.sub_right (Offset.sub_base b (by omega_using []))).sub_left (Offset.sub_base _ h)
  obtain m02 : ∀ {x lx}, x + lx ≤ 16 → lx ≤ 8 →
      s₂.mem.readW (ctr + BitVec.ofNat 64 x) (8 * lx) = s₀.mem.readW (ctr + BitVec.ofNat 64 x) (8 * lx) := by
    intro x lx h hl
    rw [fm₂.readW (Region.contains_self _ _) (by simpa using dcm h) (by omega_using [h]),
      f₁.readW (Region.contains_self _ _) (by simpa using dc h) (by omega_using [h]),
      f0s.readW (Region.contains_self _ _) (by simpa using dv h) (by omega_using [h])]
  obtain clo₆ : cloW s₆.mem b = s₀.mem.readW ctr 64 := by
    obtain e : cloW s₆.mem b = cloW s₄.mem b :=
      fK.readW (r := ⟨b + BitVec.ofNat 64 (8 * 59), 8⟩) (Region.contains_self _ _)
        (kd (by omega_arith) (by omega_arith)) (by decide)
    rw [e, m₄, sl₁]
    simpa using m02 (x := 0) (lx := 8) (by omega_using []) (by omega_using [])
  obtain chi₆ : chiLo s₆.mem b = s₀.mem.readW (ctr + BitVec.ofNat 64 8) 32 := by
    obtain e : chiLo s₆.mem b = chiLo s₄.mem b :=
      fK.readW (r := ⟨b + BitVec.ofNat 64 (8 * 60), 4⟩) (Region.contains_self _ _)
        (kd (by omega_arith) (by omega_arith)) (by decide)
    rw [e, m₄, sl₂]
    exact m02 (x := 8) (lx := 4) (by omega_using []) (by omega_using [])
  obtain num₆ : numW s₆.mem b = (byteRev32 (s₀.mem.readW (ctr + BitVec.ofNat 64 12) 32)).setWidth 64 := by
    obtain e : numW s₆.mem b = numW s₄.mem b :=
      fK.readW (r := ⟨b + BitVec.ofNat 64 (8 * 61), 8⟩) (Region.contains_self _ _)
        (kd (by omega_arith) (by omega_arith)) (by decide)
    rw [e, m₄, sl₃, m02 (x := 12) (lx := 4) (by omega_using []) (by omega_using [])]
  let icb := Spec.Gcm.blockAt s₀.mem ctr
  obtain hs : GSetup s₆ X b S D n R w icb :=
    { scr := ⟨by rw [wr₆, u₆.wr, d₅.wr]; exact hscr₄.wr, hb₆⟩
      base := hb₆
      masks := by rw [mem₆, u₆.mem]; exact masks_kept d₅.frame hk.masks
      dat := by rw [wr₆, u₆.wr, d₅.wr, wr₄, wr₃, wr₂, wr₁', wr₁]; exact hwD
      src := by
        rw [rd₆, wr₆, u₆.rd, u₆.wr, d₅.rd, d₅.wr, rd₄, wr₄, rd₃, wr₃, rd₂, wr₂, rd₁', wr₁', rd₁, wr₁]
        exact hp.src
      alias := hp.alias
      hn := n16
      sep := dDS
      ssep := hp.sS
      rounds := hR
      keys := fun j hj => keyRelF_congr (d₅.keys j hj) fun k hk => by
        rw [mem₆, u₆.mem, keyAddr, BitVec.add_assoc, ← BitVec.ofNat_add, show 1920 - 64 * R + 64 * j =
          1920 - 64 * (R - j) by omega_arith]
      lo := fun i hi j hj => by
        rw [clo₆, readW_bit _ _ hi hj, ← BitVec.add_zero ctr,
          blockAt_bit _ _ (by omega_arith) hj]
        simp
      hi := fun i hi j hj => by
        rw [chi₆, readW32_bit _ _ hi hj, show 8 * (7 - i) + j = 8 * (15 - (8 + i)) + j by omega_arith,
          blockAt_bit _ _ (by omega_arith) hj, BitVec.ofNat_add, ← BitVec.add_assoc] }
  -- The data is as on entry.
  obtain dd : ∀ r ∈ [(⟨X, 2048⟩ : Region), ⟨ctr, 16⟩], Region.Disjoint ⟨D, 16 * n⟩ r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact dDS
    · exact dCD.symm
  obtain dK : ∀ r ∈ kRegions b, Region.Disjoint ⟨D, 16 * n⟩ r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact dDS.sub_right (scr_base X (by omega_using []))
    · exact dDS.sub_right (scr_part X (by omega_using []))
  obtain dds : ∀ r ∈ [(⟨X, 2048⟩ : Region), ⟨ctr, 16⟩], Region.Disjoint ⟨S, 16 * n⟩ r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.sS
    · exact hp.sC
  obtain dKs : ∀ r ∈ kRegions b, Region.Disjoint ⟨S, 16 * n⟩ r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.sS.sub_right (scr_base X (by omega_using []))
    · exact hp.sS.sub_right (scr_part X (by omega_using []))
  obtain data₆ : DataInv s₀.mem s₆.mem S D n 0 (keyStream R w icb) :=
    dataInv_frame fK dK dKs n16 (dataInv_frame f₀₄ dd dds n16 (dataInv_zero _ _ _ _ _))
  -- The source, in `a2` out of place.
  -- Our return address, in its slot out of place.
  obtain slot₆ : s₆.mem.readW (raSlotAddr b) 64 = s₁.mem.readW (raSlotAddr b) 64 := by
    obtain dslot : ∀ {x lx}, (x + lx ≤ 8 * 62 ∨ 8 * 62 + 8 ≤ x) → x + lx ≤ 2040 →
        ∀ r ∈ [(⟨b + BitVec.ofNat 64 x, lx⟩ : Region)],
        Region.Disjoint ⟨raSlotAddr b, 8⟩ r := fun h1 h2 r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact dV h1 h2
    rw [mem₆, u₆.mem, d₅.frame.readW (Region.contains_self _ _) (kd (by omega_using []) (by omega_using [])) (by decide),
      fS.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact dV (by omega_using []) (by omega_using [])
        · exact (dCb.sub_right (Offset.sub_base b (by omega_using []))).symm) (by decide),
      fm₂.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact dV (by omega_using []) (by omega_using [])
        · exact dV (by omega_using []) (by omega_using [])) (by decide),
      f₁.readW (Region.contains_self _ _) (dslot (by omega_using []) (by omega_using [])) (by decide)]
  -- The source, in `a2` out of place.
  obtain vS : o = true → s₆.gpr .a2 = S := fun ho => by
    rw [ld₆ ho, u₆.other _ (by decide), d₅.keep _ (by decide), ra₄, ra₁, ite_eq_left ho]
    exact hp.outOf ho
  obtain hsr : s₆.gpr (srcReg o) = S := by
    cases o with
    | false => exact a3₆.trans (hp.inPlace rfl).symm
    | true => exact vS rfl
  -- The saved registers, in their slots.
  obtain sv₆ : Spill.Saved b s₁.gpr savedOffs s₆.mem := by
    obtain dS : ∀ r ∈ [(⟨b + BitVec.ofNat 64 416, 48⟩ : Region), ⟨b + BitVec.ofNat 64 512, 96⟩],
        Region.Disjoint ⟨b + BitVec.ofNat 64 320, 96⟩ r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint b (by omega_using []) (by omega_using []) (by omega_using [])
      · exact Offset.disjoint b (by omega_using []) (by omega_using []) (by omega_using [])
    obtain dS2 : ∀ r ∈ [(⟨b + BitVec.ofNat 64 (8 * 59), 24⟩ : Region), ⟨ctr, 16⟩],
        Region.Disjoint ⟨b + BitVec.ofNat 64 320, 96⟩ r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint b (by omega_using []) (by omega_using []) (by omega_using [])
      · exact (dCb.sub_right (Offset.sub_base b (by omega_using []))).symm
    obtain dK' : ∀ r ∈ kRegions b, Region.Disjoint ⟨b + BitVec.ofNat 64 320, 96⟩ r :=
      kd (by omega_using []) (by omega_using [])
    exact ((sv₁.frame_in savedOffs_range fm₂ dS).frame_in savedOffs_range fS dS2).frame_in
      savedOffs_range fK dK'
  -- The counter block, written back.
  obtain ctr₆ : Spec.Gcm.blockAt s₆.mem ctr = Nat.repeat Spec.Gcm.inc32 n icb := by
    refine ctr_after fun k hk => ?_
    obtain hC : ∀ {m m' : Mem} {rs : List Region}, Frame rs m m' →
        (∀ r ∈ rs, Region.Disjoint ⟨ctr, 16⟩ r) →
        m' (ctr + BitVec.ofNat 64 k) = m (ctr + BitVec.ofNat 64 k) :=
      fun hf hd => hf.bytes hd (by simp) hk
    rw [hC fK (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact dCb.sub_right (Region.sub_prefix (by omega_using []))
        · exact dCb.sub_right (Offset.sub_base b (by omega_using []))),
      m₄, m₃, setup_ctr dCb hk, m02 (x := 12) (lx := 4) (by omega_using []) (by omega_using [])]
    obtain e7 : BitVec.ofNat 64 (s₀.gpr .a4).toNat = s₂.gpr .a4 := by
      rw [k₂ _ (by decide) (by decide) (by decide) (by decide)]; simp
    split
    · have dcS : ∀ r ∈ [(⟨b + BitVec.ofNat 64 320, 96⟩ : Region)], Region.Disjoint ⟨ctr, 16⟩ r :=
        fun r hr => by simpa using dc (x := 0) (lx := 16) (by omega_using []) r hr
      obtain dcM : ∀ r ∈ [(⟨b + BitVec.ofNat 64 416, 48⟩ : Region), ⟨b + BitVec.ofNat 64 512, 96⟩],
          Region.Disjoint ⟨ctr, 16⟩ r :=
        fun r hr => by simpa using dcm (x := 0) (lx := 16) (by omega_using []) r hr
      obtain dcV : ∀ r ∈ [(⟨b + BitVec.ofNat 64 (8 * 62), 8⟩ : Region)], Region.Disjoint ⟨ctr, 16⟩ r :=
        fun r hr => by simpa using dv (x := 0) (lx := 16) (by omega_using []) r hr
      rw [fm₂.bytes (R := ⟨ctr, 16⟩) dcM (by simp) hk, f₁.bytes (R := ⟨ctr, 16⟩) dcS (by simp) hk,
        f0s.bytes (R := ⟨ctr, 16⟩) dcV (by simp) hk]
    · rw [e7]
  exact { setup := hs
          a0 := hK0
          a3 := a3₆
          a4 := a4₆
          sr := hsr
          num := by rw [num₆, lo32_ext, icb_lo]; exact (BitVec.add_zero _).symm
          data := data₆
          saved := ⟨s₁.gpr, sv₆, fun r hr => o₁ r (by revert hr; revert r; decide) (by revert hr; revert r; decide)⟩
          raSlot := slot₆.trans hvs
          ctrOut := ctr₆
          rd := by rw [rd₆, u₆.rd, d₅.rd, rd₄, rd₃, rd₂, rd₁', rd₁]
          wr := by rw [wr₆, u₆.wr, d₅.wr, wr₄, wr₃, wr₂, wr₁', wr₁]
          sp := by rw [sp₆, u₆.sp, d₅.sp, sp₄, sp₃, sp₂, sp₁', sp₁] }

/-- The groups. -/
theorem itePart_ok {o : Bool} {s₀ : State} {S : Addr} (hp : CPre o s₀ S) {s₆ : State} (hm : CMid o s₀ S s₆) :
    WP isa (.ite (.zero .a4) (.block []) (ctrGroups (ctrCall o) (ctrCall false) o)) s₆
      (UDone s₀.mem s₆ (cbase s₀) S (s₀.gpr .a3) (s₀.gpr .a4).toNat (s₀.gpr .a1).toNat (cw s₀) (cicb s₀)) := by
  have hs := hm.setup
  let b := cbase s₀
  let n := (s₀.gpr .a4).toNat
  let D := s₀.gpr .a3
  obtain hb₆ : s₆.gpr sb = b := hs.base
  refine WP.ite (decide (n = 0)) (eval_zero_ofNat _ _ (by have := hs.hn; omega_using [this])
    (by rw [hm.a4]; simp [n])) (fun h0 => ?_) (fun h0 => ?_)
  · have hn0 : n = 0 := by simpa using h0
    exact WP.block_nil ⟨hb₆, rfl, rfl, rfl, Frame.refl _ _, fun i hi => absurd hi (by omega_using [hn0, hi])⟩
  · have hn0 : n ≠ 0 := by simpa using h0
    obtain hi₆ : GInvK o s₀.mem s₆ b S D n (s₀.gpr .a1).toNat (cw s₀) (cicb s₀) 0 s₆ :=
      ⟨by omega_using [hn0], by rw [hm.a3]; simp [D], by rw [hm.sr]; simp, by rw [hm.a4]; simp [n], hb₆, rfl, rfl,
        rfl, rfl, rfl, Frame.refl _ _, hm.num, hm.data⟩
    exact ctrGroups_ok (hs.dsetup hp.inPlace) hi₆ (callA_ok hs hm.a0 hi₆)
      (callU_ok hs hm.a0 _)

/-- The groups and the epilogue. -/
theorem restWith {o : Bool} {s₀ : State} {S : Addr} (hp : CPre o s₀ S) {s₆ : State} (hm : CMid o s₀ S s₆) :
    WP isa (ctrRest o) s₆ fun s' =>
      (∀ r ∈ RISCV64.preserved, s'.gpr r = s₀.gpr r) ∧ s'.gpr .ra = s₀.gpr .ra ∧
        Spec.Gcm.blocksAt s'.mem (s₀.gpr .a3) (s₀.gpr .a4).toNat =
          Spec.Gcm.ctr32 (Spec.Gcm.aesWith (s₀.gpr .a1).toNat (cw s₀))
            (Spec.Gcm.blockAt s₀.mem (s₀.gpr .a2)) (Spec.Gcm.blocksAt s₀.mem S (s₀.gpr .a4).toNat) ∧
        Spec.Gcm.blockAt s'.mem (s₀.gpr .a2) =
          Nat.repeat Spec.Gcm.inc32 (s₀.gpr .a4).toNat (Spec.Gcm.blockAt s₀.mem (s₀.gpr .a2)) := by
  have hs := hm.setup
  have dCS := hp.dCS
  have dCD := hp.dCD
  have dDS := hp.dDS
  let X := s₀.gpr .a5
  let b := cbase s₀
  let n := (s₀.gpr .a4).toNat
  let ctr := s₀.gpr .a2
  let D := s₀.gpr .a3
  obtain dCb : Region.Disjoint ⟨ctr, 16⟩ ⟨b, 2040⟩ := dCS.sub_right (scr_base X (by omega_using []))
  obtain hb₆ : s₆.gpr sb = b := hs.base
  unfold ctrRest
  refine WP.seq (WP.mono (itePart_ok hp hm) fun s₇ gd => ?_)
  -- The epilogue.
  obtain ⟨G, sv₆, hG⟩ := hm.saved
  obtain dU : ∀ {x lx}, 320 ≤ x → (x + lx ≤ 484 ∨ 496 ≤ x) → (x + lx ≤ 504 ∨ 512 ≤ x) →
      (x + lx ≤ 608 ∨ 704 ≤ x) → x + lx + 7 ≤ 2048 →
      ∀ r ∈ uRegions b D n, Region.Disjoint ⟨b + BitVec.ofNat 64 x, lx⟩ r :=
    fun h1 h2 h3 h4 h5 => uRegions_disj h1 h2 h3 h4 h5 (hs.dat_disj h5)
  obtain sv : Spill.Saved b G savedOffs s₇.mem :=
    sv₆.frame_in savedOffs_range gd.frame (dU (by omega_using []) (.inl (by omega_using []))
      (.inl (by omega_using [])) (.inl (by omega_using [])) (by omega_using []))
  obtain hscr₇ : Scr s₇ X 2048 := ⟨by rw [gd.wr]; exact hs.scr.wr, by rw [gd.base]⟩
  rw [WP.block_append_iff (M := isa), restoreRegs_eq]
  refine WP.mono (Spill.restore_wp (B := b) (by rw [← hb₆]; exact hs.scr.al) gd.base savedOffs_ho
    savedOffs_restorable (fun p hp => ⟨_, List.mem_append_right _ hscr₇.wr, by
      have h := hscr₇.contains (d := p.2) (n := 8) (by have := savedOffs_range p hp; omega_using [this]) (by decide)
      rwa [gd.base] at h⟩) sv)
    fun s₈ rs₈ => ?_
  obtain hb₈ : s₈.gpr sb = b := by rw [rs₈.other sb (by decide), gd.base]
  refine srcRestore_wp (X := X) ⟨by rw [rs₈.wr]; exact hscr₇.wr, by rw [hb₈]⟩ hb₈ fun s₉ ok₉ ra₉ mem₉ => ?_
  refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
  · have hr' : r ∈ savedOffs.map Prod.fst := by rw [savedOffs_regs]; exact hr
    obtain h2 : r ≠ .ra := by revert hr; revert r; decide
    rw [ok₉ r h2, rs₈.gpr_of (.inl hr'), hG r hr]
  · rw [ra₉, rs₈.mem, gd.frame.readW (Region.contains_self _ _)
      (dU (x := 8 * 62) (lx := 8) (by omega_using []) (.inr (by omega_using [])) (.inl (by omega_using []))
        (.inl (by omega_using [])) (by omega_using [])) (by decide), hm.raSlot]
  · show Spec.Gcm.blocksAt s₉.mem D n = _
    rw [mem₉, rs₈.mem]
    exact ctr32_of_dataInv gd.data
  · show Spec.Gcm.blockAt s₉.mem ctr = _
    rw [mem₉, rs₈.mem, ← hm.ctrOut]
    refine block_ext fun k hk => ?_
    rw [toBytes_blockAt _ _ hk, toBytes_blockAt _ _ hk]
    refine gd.frame.bytes (R := ⟨ctr, 16⟩) (fun r hr => ?_) (by simp) hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact dCb.sub_right (Region.sub_prefix (by omega_using []))
    · exact dCb.sub_right (Offset.sub_base b (by omega_using []))
    · exact dCD
    · exact dCb.sub_right (Offset.sub_base b (by omega_using []))
    · exact dCb.sub_right (Offset.sub_base b (by omega_using []))

theorem correctWith {o : Bool} {s₀ : State} {S : Addr} (hp : CPre o s₀ S) :
    WP isa (Impl.Aes.RISCV64.ctr32With o) s₀ fun s' =>
      (∀ r ∈ RISCV64.preserved, s'.gpr r = s₀.gpr r) ∧ s'.gpr .ra = s₀.gpr .ra ∧
        Spec.Gcm.blocksAt s'.mem (s₀.gpr .a3) (s₀.gpr .a4).toNat =
          Spec.Gcm.ctr32 (Spec.Gcm.aesWith (s₀.gpr .a1).toNat
            (Spec.Aes.bytesAt s₀.mem (s₀.gpr .a0) (16 * ((s₀.gpr .a1).toNat + 1))))
            (Spec.Gcm.blockAt s₀.mem (s₀.gpr .a2)) (Spec.Gcm.blocksAt s₀.mem S (s₀.gpr .a4).toNat) ∧
        Spec.Gcm.blockAt s'.mem (s₀.gpr .a2) =
          Nat.repeat Spec.Gcm.inc32 (s₀.gpr .a4).toNat (Spec.Gcm.blockAt s₀.mem (s₀.gpr .a2)) :=
  wp_split3 (WP.mono (prefixWith hp) fun _ hm => restWith hp hm)

theorem cpre_of {s₀ : State} (hp : Proof.Aes.ctr32RISCV64.pre s₀) : CPre false s₀ (s₀.gpr .a3) := by
  obtain ⟨hrd, hwr, dSC, -, dSS, dCD, dCS, dDS, -, hR⟩ := hp
  obtain hwD : (⟨s₀.gpr .a3, 16 * (s₀.gpr .a4).toNat⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  exact ⟨by rw [hrd]; simp, by rw [hwr]; simp, hwD, by rw [hwr]; simp, List.mem_append_right _ hwD,
    fun h => absurd h (by decide), fun _ => rfl, dSC, dSS, dCD, dCS, dDS, dCD.symm, dDS, .inl rfl, hR⟩

theorem cpreTo_of {s₀ : State} (hp : Proof.Aes.ctr32ToRISCV64.pre s₀) : CPre true s₀ (s₀.gpr .a6) := by
  obtain ⟨hrd, hwr, dSC, -, dSS, dCD, dCS, dDS, sC, sD, sS, -, -, hR⟩ := hp
  exact ⟨by rw [hrd]; simp, by rw [hwr]; simp, by rw [hwr]; simp, by rw [hwr]; simp,
    List.mem_append_left _ (by rw [hrd]; simp), fun _ => rfl, fun h => absurd h (by decide),
    dSC, dSS, dCD, dCS, dDS, sC, sS, sD, hR⟩

/-- In place. -/
theorem correct {s₀ : State} (hp : Proof.Aes.ctr32RISCV64.pre s₀) :
    WP isa Impl.Aes.RISCV64.ctr32 s₀ fun s' =>
      (∀ r ∈ RISCV64.preserved, s'.gpr r = s₀.gpr r) ∧ s'.gpr .ra = s₀.gpr .ra ∧
        Proof.Aes.ctr32RISCV64.post s₀ s' :=
  correctWith (cpre_of hp)

/-- Out of place. -/
theorem correctTo {s₀ : State} (hp : Proof.Aes.ctr32ToRISCV64.pre s₀) :
    WP isa Impl.Aes.RISCV64.ctr32To s₀ fun s' =>
      (∀ r ∈ RISCV64.preserved, s'.gpr r = s₀.gpr r) ∧ s'.gpr .ra = s₀.gpr .ra ∧
        Proof.Aes.ctr32ToRISCV64.post s₀ s' :=
  correctWith (cpreTo_of hp)

theorem ctr32To_correct (s : State) (hs : Proof.Aes.ctr32ToRISCV64.pre s) :
    ∃ t s', Exec isa Impl.Aes.RISCV64.ctr32To s t s' ∧ abiPreserved s s' ∧
      Proof.Aes.ctr32ToRISCV64.post s s' := by
  obtain ⟨t, s', he, h₁, hra, h₂⟩ := correctTo hs
  exact ⟨t, s', he, ⟨h₁, Exec.sp he, hra⟩, h₂⟩

theorem ctr32_correct (s : State) (hs : Proof.Aes.ctr32RISCV64.pre s) :
    ∃ t s', Exec isa Impl.Aes.RISCV64.ctr32 s t s' ∧ abiPreserved s s' ∧
      Proof.Aes.ctr32RISCV64.post s s' := by
  obtain ⟨t, s', he, h₁, hra, h₂⟩ := correct hs
  exact ⟨t, s', he, ⟨h₁, Exec.sp he, hra⟩, h₂⟩

end VG.Proof.Aes.RISCV64
