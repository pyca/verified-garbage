module

public import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.Record
import VerifiedGarbage.Proof.Ffdh.VettedTableFacts
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Bignum.X86_64.Loop

/-! The finite scan returns the same recognition result as the shared pure table. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation
open VG.Impl.Ffdh.VettedGroups
open VG.Proof.RsaPkcs1Sig.X86_64 (setWidth_ofNat32)

theorem return_ok (s : State) (n : Nat) (fit : n < 2 ^ 32) :
    WP isa (.block [.mov32 .rax (.imm (BitVec.ofNat 32 n))]) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 n ∧ t.mem = s.mem ∧ Keep clobbers s t := by
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
    t.gpr .rax = BitVec.ofNat 64 n ∧ t.mem = s.mem) ?_ rfl) ?_
  · have wide : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    xrun [wide]
  · rintro t ⟨⟨value, mem⟩, rest⟩
    exact ⟨value, mem, rest.mono (by decide)⟩

theorem found_ok {s : State} {ptr : Addr} {g : Group} (cursor : s.gpr .rsi = ptr)
    (data : RecordAt ptr g s) (zero : s.zf = some true) :
    WP isa (.block found) s fun t =>
      t.zf = some true ∧ t.gpr .rax = BitVec.ofNat 64 g.bits ∧ t.mem = s.mem ∧ Keep clobbers s t := by
  have wide := setWidth_ofNat32 data.bitsFit
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
    t.zf = some true ∧ t.gpr .rax = BitVec.ofNat 64 g.bits ∧ t.mem = s.mem) ?_ rfl) ?_
  · xrun [found, ea_at, cursor, data.readBits, data.bitsWord, wide, zero]
  · rintro t ⟨⟨zero, value, mem⟩, rest⟩
    exact ⟨zero, value, mem, rest.mono (by decide)⟩

/-- `rsi` is at `gs`, the rest of the table, which has this many bytes to go. -/
structure Cursor (table : Addr) (gs : List Group) (s : State) : Prop where
  at_ : ∃ offset, s.gpr .rsi = table + BitVec.ofNat 64 offset ∧
    offset + (gs.flatMap Group.bytes).length = 17744 ∧ TableAt (table + BitVec.ofNat 64 offset) gs s

theorem Cursor.after {table : Addr} {gs : List Group} {s t : State} (h : Cursor table gs s)
    (cursor : t.gpr .rsi = s.gpr .rsi) (mem : t.mem = s.mem) (rest : Keep clobbers s t) :
    Cursor table gs t := by
  obtain ⟨offset, ptr, size, data⟩ := h
  exact ⟨offset, cursor.trans ptr, size, data.after mem rest⟩

theorem next_ok {s : State} {table : Addr} {g : Group} {gs : List Group}
    (h : Cursor table (g :: gs) s) (sym : s.syms tableSym = table) :
    WP isa (.block next) s fun t =>
      t.zf = some gs.isEmpty ∧ t.gpr .rax = 0 ∧ Cursor table gs t ∧ t.mem = s.mem ∧
      Keep clobbers s t := by
  obtain ⟨offset, ptr, size, data⟩ := h
  have total : ((g :: gs).flatMap Group.bytes).length =
      8 + 3 * g.len + (gs.flatMap Group.bytes).length := by
    rw [List.flatMap_cons, List.length_append, VG.Proof.Ffdh.VettedTableFacts.groupBytes_length]
  rw [total] at size
  have wide := setWidth_ofNat32 (v := g.len) (by have := data.1.lenFit; omega_using [this])
  have move : table + BitVec.ofNat 64 offset +
      (BitVec.ofNat 64 g.len + BitVec.ofNat 64 g.len + BitVec.ofNat 64 g.len) + BitVec.ofNat 64 8 =
      table + BitVec.ofNat 64 (offset + 8 + 3 * g.len) := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact congrArg (fun n => table + BitVec.ofNat 64 n) (by omega_using [])
  have test : (table + BitVec.ofNat 64 17744 - (table + BitVec.ofNat 64 (offset + 8 + 3 * g.len)) == 0) =
      gs.isEmpty := by
    rw [VG.Offset.add_sub_add_left, VG.Proof.Bignum.X86_64.ofNat_sub_beq (by decide) (by omega_using [size])]
    cases gs with
    | nil =>
      simp only [List.flatMap_nil, List.length_nil] at size
      simp only [List.isEmpty_nil, decide_eq_true_eq]
      omega_using [size]
    | cons g' gs =>
      rw [List.flatMap_cons, List.length_append, VG.Proof.Ffdh.VettedTableFacts.groupBytes_length] at size
      simp only [List.isEmpty_cons, decide_eq_false_iff_not]
      omega_using [size]
  have run : WP isa (.block next) s fun t =>
      (t.zf = some gs.isEmpty ∧ t.gpr .rax = 0 ∧
        t.gpr .rsi = table + BitVec.ofNat 64 (offset + 8 + 3 * g.len) ∧ t.mem = s.mem) ∧
      Keep [.rax, .rcx, .rsi] s t := by
    refine WP.keep [.rax, .rcx, .rsi] ?_ rfl
    xrun [next, ea_at, BitVec.add_zero, ptr, data.1.readLen, data.1.lenWord, wide, sym,
      sx_ofNat (show 17744 < 2 ^ 31 by decide)]
    change ((s.syms tableSym + 17744#64 - _ == 0) = _) ∧ _
    rw [sym]
    exact ⟨(congrArg (fun x => table + BitVec.ofNat 64 17744 - x == 0) move).trans test, move⟩
  refine WP.mono run ?_
  rintro t ⟨⟨zero, value, cursor, mem⟩, rest⟩
  have rest' : Keep clobbers s t := rest.mono (by decide)
  have tail := (data.after mem rest').2
  have place : (table + BitVec.ofNat 64 offset) + BitVec.ofNat 64 (8 + 3 * g.len) =
      table + BitVec.ofNat 64 (offset + 8 + 3 * g.len) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact congrArg (fun n => table + BitVec.ofNat 64 n) (by omega_using [])
  rw [place] at tail
  exact ⟨zero, value, ⟨_, cursor, by omega_using [size], tail⟩, mem, rest'⟩

/-- One record: either it is the domain's group and the loop ends, or the rest
of the table is to be scanned. -/
theorem step_ok {s : State} {base src table : Addr} {k : Nat} {dom : List Byte} {g : Group}
    {gs : List Group} (h : Context base src k dom s) (sym : s.syms tableSym = table)
    (cursor : Cursor table (g :: gs) s) :
    WP isa step s fun t =>
      t.zf = some (decide (g.len = k ∧ dom = g.domain.take dom.length) || gs.isEmpty) ∧
      (t.zf = some true → t.gpr .rax = BitVec.ofNat 64 (recognizeList (g :: gs) k dom)) ∧
      (t.zf = some false → recognizeList (g :: gs) k dom = recognizeList gs k dom ∧ Cursor table gs t) ∧
      t.mem = s.mem ∧ Keep clobbers s t := by
  obtain ⟨offset, ptr, _, data⟩ := id cursor
  rw [step, WP.seq_iff]
  refine WP.mono_syms (record_ok h g ptr data.1) ?_
  rintro u ⟨zero, cursorU, memU, restU⟩ symU
  refine WP.ite (decide (g.len = k ∧ dom = g.domain.take dom.length))
    (by simpa only [eval] using zero) ?_ ?_
  · intro hit
    refine WP.mono (found_ok cursorU (data.1.after memU restU) (by rw [zero, hit])) ?_
    rintro t ⟨zeroT, value, memT, restT⟩
    refine ⟨by rw [zeroT, hit, Bool.true_or], fun _ => ?_, fun no => ?_, memT.trans memU,
      keep_trans restU restT⟩
    · simpa only [recognizeList, ite_eq_left (of_decide_eq_true hit)] using value
    · rw [zeroT] at no
      cases no
  · intro miss
    have skip : recognizeList (g :: gs) k dom = recognizeList gs k dom := by
      simp only [recognizeList, ite_eq_right (of_decide_eq_false miss)]
    refine WP.mono (next_ok (cursor.after (cursorU.trans ptr.symm) memU restU)
      ((congrFun symU tableSym).trans sym)) ?_
    rintro t ⟨zeroT, value, cursorT, memT, restT⟩
    refine ⟨by rw [zeroT, miss, Bool.false_or], fun yes => ?_, fun _ => ⟨skip, cursorT⟩,
      memT.trans memU, keep_trans restU restT⟩
    rw [zeroT] at yes
    rw [skip, List.isEmpty_iff.mp (Option.some.inj yes), value]
    rfl

theorem start_ok (s : State) : WP isa (.block [.leaSym .rsi tableSym]) s fun t =>
    t.gpr .rsi = s.syms tableSym ∧ t.mem = s.mem ∧ Keep clobbers s t := by
  refine WP.mono (WP.keep [.rsi] (Q := fun t => t.gpr .rsi = s.syms tableSym ∧ t.mem = s.mem)
    (by xrun) rfl) ?_
  rintro t ⟨⟨ptr, mem⟩, rest⟩
  exact ⟨ptr, mem, rest.mono (by decide)⟩

theorem cursor_start {s t : State} (cursor : t.gpr .rsi = s.syms tableSym)
    (data : TableAt (s.syms tableSym) groups s) (mem : t.mem = s.mem) (rest : Keep clobbers s t) :
    Cursor (s.syms tableSym) groups t :=
  ⟨0, cursor.trans (BitVec.add_zero _).symm, by
    simpa only [Nat.zero_add, tableBytes] using VG.Proof.Ffdh.VettedTableFacts.tableBytes_length,
    by rw [show s.syms tableSym + BitVec.ofNat 64 0 = s.syms tableSym from BitVec.add_zero _]
       exact data.after mem rest⟩

theorem scan_ok {base src : Addr} {k : Nat} {dom : List Byte} (s : State)
    (h : Context base src k dom s) (data : TableAt (s.syms tableSym) groups s) :
    WP isa scan s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (recognizeList groups k dom) ∧
      t.mem = s.mem ∧ Keep clobbers s t := by
  rw [scan, WP.seq_iff]
  refine WP.mono_syms (start_ok s) ?_
  rintro u ⟨cursorU, memU, restU⟩ symU
  refine WP.loop (M := isa) (fun n (v : State) => ∃ g gs, gs.length = n ∧ Cursor (s.syms tableSym) (g :: gs) v ∧
      recognizeList (g :: gs) k dom = recognizeList groups k dom ∧
      v.syms tableSym = s.syms tableSym ∧ v.mem = s.mem ∧ Keep clobbers s v) ?_ 9 u
    ⟨_, _, rfl, cursor_start cursorU data memU restU, rfl, congrFun symU tableSym, memU, restU⟩
  rintro n v ⟨g, gs, size, cursor, same, sym, mem, rest⟩
  refine WP.mono_syms (step_ok (h.after mem rest) sym cursor) ?_
  rintro t ⟨zero, hit, miss, memT, restT⟩ symT
  cases done : (decide (g.len = k ∧ dom = g.domain.take dom.length) || gs.isEmpty) with
  | true =>
    rw [done] at zero
    exact .inl ⟨by simp only [eval, zero, Option.map_some, Bool.not_true],
      by rw [hit zero, same], memT.trans mem, keep_trans rest restT⟩
  | false =>
    rw [done] at zero
    obtain ⟨skip, cursorT⟩ := miss zero
    refine .inr ⟨by simp only [eval, zero, Option.map_some, Bool.not_false], ?_⟩
    cases gs with
    | nil => simp only [List.isEmpty_nil, Bool.or_true, Bool.true_eq_false] at done
    | cons g' gs =>
      exact ⟨gs.length, by rw [← size]; exact Nat.lt_succ_self _, g', gs, rfl, cursorT,
        skip.symm.trans same, (congrFun symT tableSym).trans sym, memT.trans mem, keep_trans rest restT⟩

end VG.Proof.Ffdh.X86_64.VettedValidation
