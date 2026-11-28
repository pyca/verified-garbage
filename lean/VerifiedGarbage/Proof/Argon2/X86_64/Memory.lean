module

import VerifiedGarbage.Proof.Argon2.X86_64.Mix
public import VerifiedGarbage.Impl.Argon2.X86_64.Compress
public import VerifiedGarbage.Proof.Argon2.Spec
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec

/-! # Argon2 compression working memory -/

@[expose] public section

namespace VG.Proof.Argon2.X86_64

open VG VG.X86_64 VG.Impl.Argon2.X86_64

abbrev off (p : Addr) (d : Nat) : Addr := p + BitVec.ofNat 64 d
abbrev word (m : Mem) (p : Addr) (i : Nat) : BitVec 64 := m.readW (off p (1024 + 8 * i)) 64

/-- The current base within a block, in words. -/
def cursor (p : Addr) (offset : Nat) : Addr := if offset = 0 then p else off p (8 * offset)

theorem cursor_eq (p : Addr) (offset : Nat) : cursor p offset = off p (8 * offset) := by
  by_cases zero : offset = 0 <;> simp [cursor, zero]

/-- Scratch permissions and the register used to address its current words. -/
structure Scratch (s : State) (p : Addr) (offset : Nat := 0) : Prop where
  cursorReg : s.gpr .rcx = cursor p offset
  wr : (⟨p, 4096⟩ : Region) ∈ s.wr

theorem Scratch.reg {s : State} {p : Addr} (h : Scratch s p) : s.gpr .rcx = p := h.cursorReg

theorem Scratch.write {s : State} {p : Addr} {offset : Nat} (h : Scratch s p offset) {d n : Nat}
    (hd : d + n ≤ 4096) : InRegions s.wr (off p d) n :=
  ⟨_, h.wr, Offset.contains_base p hd (by omega_using [hd])⟩

theorem Scratch.read {s : State} {p : Addr} {offset : Nat} (h : Scratch s p offset) {d n : Nat}
    (hd : d + n ≤ 4096) : InRegions (s.rd ++ s.wr) (off p d) n :=
  ⟨_, List.mem_append_right _ h.wr, Offset.contains_base p hd (by omega_using [hd])⟩

theorem ea_at (s : State) (r : Reg) (d : Nat) :
    s.ea (at_ r d) = off (s.gpr r) d := by
  simp only [State.ea, at_, BitVec.ofInt_natCast]

theorem cursor_word (p : Addr) {offset i : Nat} (hi : offset ≤ i) (plane : Nat) :
    off (cursor p offset) (plane + 8 * (i - offset)) = off p (plane + 8 * i) := by
  rw [cursor_eq]
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show 8 * offset + (plane + 8 * (i - offset)) = plane + 8 * i by omega_using [hi]]

/-- Load the four words of GB without changing memory or any other register. -/
theorem loadGB_ok (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) {a b c d : Nat}
    (ha : a < 128) (hb : b < 128) (hc : c < 128) (hd : d < 128) (lo : ∀ i ∈ [a, b, c, d], offset ≤ i) :
    WP isa (.block [
      .mov .r8 (.mem (atWord .rcx 1024 a offset)),
      .mov .r9 (.mem (atWord .rcx 1024 b offset)),
      .mov .r10 (.mem (atWord .rcx 1024 c offset)),
      .mov .r11 (.mem (atWord .rcx 1024 d offset))]) s fun t =>
      t.gpr .r8 = word s.mem p a ∧ t.gpr .r9 = word s.mem p b ∧
      t.gpr .r10 = word s.mem p c ∧ t.gpr .r11 = word s.mem p d ∧
      (∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have la := hs.read (d := 1024 + 8 * a) (n := 8) (by omega_using [ha])
  have lb := hs.read (d := 1024 + 8 * b) (n := 8) (by omega_using [hb])
  have lc := hs.read (d := 1024 + 8 * c) (n := 8) (by omega_using [hc])
  have ld := hs.read (d := 1024 + 8 * d) (n := 8) (by omega_using [hd])
  have ea (i : Nat) (hi : i ∈ [a, b, c, d]) := cursor_word p (lo i hi) 1024
  have eaA := ea a (by simp)
  have eaB := ea b (by simp)
  have eaC := ea c (by simp)
  have eaD := ea d (by simp)
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc,
    State.load64, atWord, ea_at, RegUpd.gpr_setReg, RegUpd.mem_setReg,
    RegUpd.rd_setReg, RegUpd.wr_setReg, hs.cursorReg, eaA, eaB, eaC, eaD, la, lb, lc, ld, reduceCtorEq,
    ite_true, ite_false, Option.map_some, Option.some.injEq,
    exists_eq_left']
  exact ⟨trivial, trivial, trivial, trivial,
    fun r h1 h2 h3 h4 => by simp only [h1, h2, h3, h4, ite_false], trivial, trivial, trivial⟩

/-- Store the GB result in order, leaving all registers and permissions intact. -/
theorem storeGB_ok (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) {a b c d : Nat}
    (ha : a < 128) (hb : b < 128) (hc : c < 128) (hd : d < 128) (lo : ∀ i ∈ [a, b, c, d], offset ≤ i) :
    WP isa (.block [
      .store (atWord .rcx 1024 a offset) .r8,
      .store (atWord .rcx 1024 b offset) .r9,
      .store (atWord .rcx 1024 c offset) .r10,
      .store (atWord .rcx 1024 d offset) .r11]) s fun t =>
      t.mem = (((s.mem.writeW (off p (1024 + 8 * a)) (s.gpr .r8)).writeW
        (off p (1024 + 8 * b)) (s.gpr .r9)).writeW
        (off p (1024 + 8 * c)) (s.gpr .r10)).writeW
        (off p (1024 + 8 * d)) (s.gpr .r11) ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have wa := hs.write (d := 1024 + 8 * a) (n := 8) (by omega_using [ha])
  have wb := hs.write (d := 1024 + 8 * b) (n := 8) (by omega_using [hb])
  have wc := hs.write (d := 1024 + 8 * c) (n := 8) (by omega_using [hc])
  have wd := hs.write (d := 1024 + 8 * d) (n := 8) (by omega_using [hd])
  have ea (i : Nat) (hi : i ∈ [a, b, c, d]) := cursor_word p (lo i hi) 1024
  have eaA := ea a (by simp)
  have eaB := ea b (by simp)
  have eaC := ea c (by simp)
  have eaD := ea d (by simp)
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.store64,
    atWord, ea_at, hs.cursorReg, eaA, eaB, eaC, eaD, wa, wb, wc, wd, ite_true, Option.some.injEq,
    exists_eq_left']
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Four stores implementing one GB in scratch. -/
def storeMix (m : Mem) (p : Addr) (a b c d : Nat)
    (v : Spec.Argon2.Word × Spec.Argon2.Word × Spec.Argon2.Word × Spec.Argon2.Word) : Mem :=
  (((m.writeW (off p (1024 + 8 * a)) v.1).writeW
    (off p (1024 + 8 * b)) v.2.1).writeW
    (off p (1024 + 8 * c)) v.2.2.1).writeW
    (off p (1024 + 8 * d)) v.2.2.2

/-- The complete load/mix/store operation, independently of surrounding words. -/
theorem gbAt_ok (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) {a b c d : Nat}
    (ha : a < 128) (hb : b < 128) (hc : c < 128) (hd : d < 128) (lo : ∀ i ∈ [a, b, c, d], offset ≤ i) :
    WP isa (gbAt a b c d offset) s fun t =>
      t.mem = storeMix s.mem p a b c d
        (Proof.Argon2.mix (word s.mem p a) (word s.mem p b)
          (word s.mem p c) (word s.mem p d)) ∧
      (∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 →
        r ≠ .rax → r ≠ .rdx → r ≠ .rsi → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  rw [gbAt]
  apply WP.seq
  refine (loadGB_ok s hs ha hb hc hd lo).mono ?_
  rintro s1 ⟨ha1, hb1, hc1, hd1, hk1, hm1, hr1, hw1⟩
  apply WP.seq
  refine (gb_ok s1).mono ?_
  rintro s2 ⟨ha2, hb2, hc2, hd2, hk2, hm2, hr2, hw2⟩
  have hs2 : Scratch s2 p offset := by
    refine ⟨?_, (hw2.trans hw1) ▸ hs.wr⟩
    rw [hk2 .rcx (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      hk1 .rcx (by decide) (by decide) (by decide) (by decide), hs.cursorReg]
  refine (storeGB_ok s2 hs2 ha hb hc hd lo).mono ?_
  rintro t ⟨hm3, hk3, hr3, hw3⟩
  refine ⟨?_, ?_, hr3.trans (hr2.trans hr1), hw3.trans (hw2.trans hw1)⟩
  · rw [hm3, ha2, hb2, hc2, hd2, ha1, hb1, hc1, hd1, hm2, hm1]
    rfl
  · intro r h8 h9 h10 h11 h0 hdx hsi
    rw [hk3, hk2 r h8 h9 h10 h11 h0 hdx hsi, hk1 r h8 h9 h10 h11]

end VG.Proof.Argon2.X86_64
