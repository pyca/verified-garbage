module

public import VerifiedGarbage.Spec.Argon2.Contract
public import VerifiedGarbage.Proof.Argon2.Contract
public import VerifiedGarbage.Proof.Argon2.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-! Merged from `Proof.Argon2.X86_64.Copy`. -/

@[expose] public section

section
/-! # Initial XOR and final XOR, one word at a time -/

namespace VG.Proof.Argon2.X86_64

open VG VG.X86_64 VG.Impl.Argon2.X86_64

theorem initWord_ok (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) (i : Fin 128) (lo : offset ≤ i.val)
    (hx : InRegions (s.rd ++ s.wr) (off (s.gpr .rdi) (8 * (i.val - offset))) 8)
    (hy : InRegions (s.rd ++ s.wr) (off (s.gpr .rsi) (8 * (i.val - offset))) 8) :
    let v := s.mem.readW (off (s.gpr .rdi) (8 * (i.val - offset))) 64 ^^^
      s.mem.readW (off (s.gpr .rsi) (8 * (i.val - offset))) 64
    WP isa (.block (initWord i.val offset)) s fun t =>
      t.mem = (s.mem.writeW (off p (8 * i.val)) v).writeW (off p (1024 + 8 * i.val)) v ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  dsimp only
  have w1 := hs.write (d := 8 * i.val) (n := 8) (by omega_using [])
  have w2 := hs.write (d := 1024 + 8 * i.val) (n := 8) (by omega_using [])
  have addr0 : off (cursor p offset) (8 * (i.val - offset)) = off p (8 * i.val) := by
    simpa only [Nat.zero_add] using cursor_word p lo 0
  apply WP.of_runBlock
  simp only [initWord, runBlock_cons, runStep_some, runBlock_nil, reduceExec, readSrc,
    State.load64, State.store64, execAlu, atWord, ea_at,
    RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
    hs.cursorReg, addr0, cursor_word p lo 1024, Nat.zero_add, hx, hy, w1, w2, reduceCtorEq, ite_true, ite_false,
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun r hr => by simp only [hr, ite_false], trivial, trivial⟩

theorem finishWord_ok (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) (i : Fin 128) (lo : offset ≤ i.val)
    (hout : InRegions s.wr (off (s.gpr .rdi) (8 * (i.val - offset))) 8) :
    WP isa (.block (finishWord i.val offset)) s fun t =>
      t.mem = s.mem.writeW (off (s.gpr .rdi) (8 * (i.val - offset)))
        (word s.mem p i.val ^^^ s.mem.readW (off p (8 * i.val)) 64) ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have r1 := hs.read (d := 8 * i.val) (n := 8) (by omega_using [])
  have r2 := hs.read (d := 1024 + 8 * i.val) (n := 8) (by omega_using [])
  have addr0 : off (cursor p offset) (8 * (i.val - offset)) = off p (8 * i.val) := by
    simpa only [Nat.zero_add] using cursor_word p lo 0
  apply WP.of_runBlock
  simp only [finishWord, runBlock_cons, runStep_some, runBlock_nil, reduceExec, readSrc,
    State.load64, State.store64, execAlu, atWord, ea_at,
    RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
    hs.cursorReg, addr0, cursor_word p lo 1024, Nat.zero_add, hout, r1, r2, reduceCtorEq, ite_true, ite_false,
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun r hr => by simp only [hr, ite_false], trivial, trivial⟩

end VG.Proof.Argon2.X86_64
end

/-! # Copy X XOR Y into both scratch blocks -/

namespace VG.Proof.Argon2.X86_64

open VG VG.X86_64 VG.Spec.Argon2

theorem blockAt_get (m : Mem) (p : Addr) (i : Fin 128) :
    (blockAt m p)[i] = m.readW (off p (8 * i.val)) 64 := by
  simp only [blockAt, Fin.getElem_fin, Vector.getElem_ofFn, Mem.readW, BitVec.setWidth_eq]

/-- Copying loops change only rax, memory, and flags. -/
def CopyKeeps (s t : State) : Prop :=
  (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr

theorem CopyKeeps.refl (s : State) : CopyKeeps s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem CopyKeeps.trans {s t u : State} (h : CopyKeeps s t) (h' : CopyKeeps t u) : CopyKeeps s u :=
  ⟨fun r hr => (h'.1 r hr).trans (h.1 r hr), h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem Scratch.of_copy {s t : State} {p : Addr} {offset : Nat} (hs : Scratch s p offset)
    (h : CopyKeeps s t) : Scratch t p offset := ⟨(h.1 .rcx (by decide)).trans hs.cursorReg, h.2.2 ▸ hs.wr⟩

structure Inputs (s : State) (x y p : Addr) (offset : Nat := 0) : Prop where
  xCursor : s.gpr .rdi = cursor x offset
  yCursor : s.gpr .rsi = cursor y offset
  xread : (⟨x, 1024⟩ : Region) ∈ s.rd ++ s.wr
  yread : (⟨y, 1024⟩ : Region) ∈ s.rd ++ s.wr
  xsep : (⟨x, 1024⟩ : Region).Disjoint ⟨p, 4096⟩
  ysep : (⟨y, 1024⟩ : Region).Disjoint ⟨p, 4096⟩

theorem Inputs.xreg {s : State} {x y p : Addr} (h : Inputs s x y p) : s.gpr .rdi = x := h.xCursor
theorem Inputs.yreg {s : State} {x y p : Addr} (h : Inputs s x y p) : s.gpr .rsi = y := h.yCursor

theorem Inputs.of_copy {s t : State} {x y p : Addr} {offset : Nat} (h : Inputs s x y p offset)
    (hk : CopyKeeps s t) : Inputs t x y p offset := ⟨(hk.1 .rdi (by decide)).trans h.xCursor,
      (hk.1 .rsi (by decide)).trans h.yCursor, by simpa only [hk.2.1, hk.2.2] using h.xread,
      by simpa only [hk.2.1, hk.2.2] using h.yread, h.xsep, h.ysep⟩

theorem input_read {s : State} {x : Addr} (h : (⟨x, 1024⟩ : Region) ∈ s.rd ++ s.wr)
    (i : Fin 128) : InRegions (s.rd ++ s.wr) (off x (8 * i.val)) 8 :=
  ⟨_, h, Offset.contains_base x (by omega_using []) (by omega_using [])⟩

theorem input_unchanged {m m' : Mem} {x p : Addr} (hf : Frame [⟨p, 4096⟩] m m')
    (hd : (⟨x, 1024⟩ : Region).Disjoint ⟨p, 4096⟩) (i : Fin 128) :
    m'.readW (off x (8 * i.val)) 64 = m.readW (off x (8 * i.val)) 64 :=
  hf.readW (r := ⟨x, 1024⟩) (Offset.contains_base x (by omega_using []) (by omega_using []))
    (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hd) (by decide)

/-- A prefix of the two scratch copies is initialized. -/
def Initialized (m : Mem) (p : Addr) (r : Block) (n : Nat) : Prop :=
  ∀ i : Fin 128, i.val < n →
    m.readW (off p (8 * i.val)) 64 = r[i] ∧ word m p i.val = r[i]

theorem init_store_frame (m : Mem) (p : Addr) (i : Fin 128) (v : Word) :
    Frame [⟨p, 4096⟩] m
      ((m.writeW (off p (8 * i.val)) v).writeW (off p (1024 + 8 * i.val)) v) :=
  ((Frame.refl [⟨p, 4096⟩] m).writeW (r := ⟨p, 4096⟩) (by simp) v (Offset.contains_base p (by omega_using []) (by omega_using []))).writeW (r := ⟨p, 4096⟩)
    (by simp) v (Offset.contains_base p (by omega_using []) (by omega_using []))

theorem initialized_step {m : Mem} {p : Addr} {r : Block} {n : Nat}
    (hn : n < 128) (h : Initialized m p r n) :
    Initialized ((m.writeW (off p (8 * n)) r[n]).writeW
      (off p (1024 + 8 * n)) r[n]) p r (n + 1) := by
  intro i hi
  have lower (v : Word) :
      ((m.writeW (off p (8 * n)) r[n]).writeW (off p (1024 + 8 * n)) v).readW
        (off p (8 * i.val)) 64 = (m.writeW (off p (8 * n)) r[n]).readW
        (off p (8 * i.val)) 64 :=
    Mem.readW_writeW_sep (Offset.sep p (by omega_using []) (by omega_using []) (by omega_using [hn])) (by decide)
  by_cases he : i.val = n
  · subst n
    simp only [word, lower, Mem.readW_writeW_self64]
    exact ⟨rfl, rfl⟩
  · have hi' : i.val < n := by omega_using [hi, he]
    have sep1 : Mem.Sep (off p (8 * i.val)) 8 (off p (8 * n)) 8 :=
      Offset.sep p (by omega_using [he]) (by omega_using []) (by omega_using [hn])
    have sep2 : Mem.Sep (off p (1024 + 8 * i.val)) 8 (off p (1024 + 8 * n)) 8 :=
      Offset.sep p (by omega_using [he]) (by omega_using []) (by omega_using [hn])
    have sep3 : Mem.Sep (off p (1024 + 8 * i.val)) 8 (off p (8 * n)) 8 :=
      Offset.sep p (by omega_using [hn]) (by omega_using []) (by omega_using [hn])
    simp only [word, lower, Mem.readW_writeW_sep (w := 64) (w' := 64) sep1 (by decide),
      Mem.readW_writeW_sep (w := 64) (w' := 64) sep2 (by decide), Mem.readW_writeW_sep (w := 64) (w' := 64) sep3 (by decide)]
    exact h i hi'

theorem xorBlock_get (a b : Block) (i : Fin 128) :
    (xorBlock a b)[i] = a[i] ^^^ b[i] := by
  simp only [xorBlock, Fin.getElem_fin, Vector.getElem_zipWith]

/-- Initialize a run of words from the current cursors. -/
theorem init_range (n : Nat) {offset : Nat} (hn : offset + n ≤ 128) (s : State) {x y p : Addr}
    (hs : Scratch s p offset) (hin : Inputs s x y p offset) {m : Mem}
    (hi : Initialized s.mem p (xorBlock (blockAt m x) (blockAt m y)) offset)
    (frame : Frame [⟨p, 4096⟩] m s.mem) :
    WP isa (.block ((List.range' offset n).flatMap (fun i => Impl.Argon2.X86_64.initWord i offset))) s fun t =>
      Initialized t.mem p (xorBlock (blockAt m x) (blockAt m y)) (offset + n) ∧
      Frame [⟨p, 4096⟩] m t.mem ∧ CopyKeeps s t := by
  induction n with
  | zero => exact WP.block_nil ⟨hi, frame, CopyKeeps.refl s⟩
  | succ n ih =>
    simp only [← List.range'_append_1, List.flatMap_append]
    apply WP.block_append
    refine (ih (by omega_using [hn])).mono ?_
    rintro t ⟨ht, hf, hk⟩
    let j : Fin 128 := ⟨offset + n, by omega_using [hn]⟩
    have lo : offset ≤ j.val := Nat.le_add_right _ _
    have htIn := hin.of_copy hk
    have xaddr : off (t.gpr .rdi) (8 * (j.val - offset)) = off x (8 * j.val) := by
      rw [htIn.xCursor]; simpa only [Nat.zero_add] using cursor_word x lo 0
    have yaddr : off (t.gpr .rsi) (8 * (j.val - offset)) = off y (8 * j.val) := by
      rw [htIn.yCursor]; simpa only [Nat.zero_add] using cursor_word y lo 0
    refine (initWord_ok t (hs.of_copy hk) j lo (xaddr ▸ input_read htIn.xread j)
      (yaddr ▸ input_read htIn.yread j)).mono ?_
    rintro u ⟨hm, hreg, hr, hw⟩
    have hv : t.mem.readW (off x (8 * j.val)) 64 ^^^ t.mem.readW (off y (8 * j.val)) 64 =
        (xorBlock (blockAt m x) (blockAt m y))[j] := by
      rw [xorBlock_get, blockAt_get, blockAt_get, input_unchanged hf hin.xsep j, input_unchanged hf hin.ysep j]
    refine ⟨?_, ?_, hk.trans ⟨hreg, hr, hw⟩⟩
    · rw [hm, xaddr, yaddr, hv]
      exact initialized_step j.isLt ht
    · rw [hm, xaddr, yaddr]
      exact hf.trans (init_store_frame t.mem p j _)

/-- The initialized copies both contain X XOR Y. -/
theorem initialized_blocks {m : Mem} {p : Addr} {r : Block} (h : Initialized m p r 128) :
    blockAt m p = r ∧ working m p = r := by
  constructor
  · apply Vector.ext
    intro i hi
    have he := (h ⟨i, hi⟩ hi).1
    rw [← blockAt_get m p ⟨i, hi⟩] at he
    exact he
  · apply Vector.ext
    intro i hi
    have he := (h ⟨i, hi⟩ hi).2
    rw [← working_get m p ⟨i, hi⟩] at he
    exact he

end VG.Proof.Argon2.X86_64
