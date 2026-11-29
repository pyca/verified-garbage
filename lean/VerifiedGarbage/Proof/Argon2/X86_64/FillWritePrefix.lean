module

public import VerifiedGarbage.Proof.Argon2.X86_64.Finish
public import VerifiedGarbage.Impl.Argon2.X86_64.FillWrite
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Argon2.Contract

@[expose] public section

/-! Copy, XOR or clear a block, sixteen bytes at a time. -/

namespace VG.Proof.Argon2.X86_64.FillWrite

open VG VG.X86_64 VG.Spec.Argon2 VG.Impl.Argon2.X86_64.FillWrite

def value (xorOld : Bool) (m : Mem) (src dest : Addr) (i : Nat) : Addr :=
  let next := m.readW (off src (8 * i)) 64
  if xorOld then next ^^^ m.readW (off dest (8 * i)) 64 else next

def result (xorOld : Bool) (m : Mem) (src dest : Addr) : Block :=
  if xorOld then xorBlock (blockAt m src) (blockAt m dest) else blockAt m src

theorem result_get (xorOld : Bool) (m : Mem) (src dest : Addr) (i : Fin 128) :
    (result xorOld m src dest)[i] = value xorOld m src dest i.val := by
  cases xorOld <;> simp only [result, value, Bool.false_eq_true, ite_false, ite_true,
    xorBlock_get, blockAt_get]

theorem frame_extend {m m' : Mem} {dest : Addr} {n k : Nat}
    (hf : Frame [⟨dest, n⟩] m m') (h : n ≤ k) : Frame [⟨dest, k⟩] m m' := by
  apply hf.sub
  intro r hr
  simp only [List.mem_singleton] at hr
  subst r
  exact ⟨_, by simp, Region.sub_prefix h⟩

theorem ea_at16 (s : State) (r : Reg) {i k : Nat} (h : s.gpr .rax = BitVec.ofNat 64 (64 * i)) :
    s.ea (at16 r k) = off (s.gpr r) (16 * (4 * i + k)) := by
  simp only [State.ea, at16, h]
  rw [show ((16 : Int) * (k : Int)) = ((16 * k : Nat) : Int) from rfl, BitVec.ofInt_natCast,
    BitVec.mul_one, off, Offset.add_add, show 64 * i + 16 * k = 16 * (4 * i + k) by omega_using []]

theorem ea_setXmm (s : State) (r : XReg) (v : BitVec 128) (m : MemOp) :
    (s.setXmm r v).ea m = s.ea m := rfl

/-- The words of sixteen bytes written over a block. -/
theorem written16 {m : Mem} {out : Addr} {r : Block} {n : Nat} (hn : n < 64)
    (h : Written m out r (2 * n)) {v : BitVec 128}
    (hv : ∀ q < 2, ∀ hi : 2 * n + q < 128, qword v q = r[2 * n + q]'hi) :
    Written (m.writeW (off out (16 * n)) v) out r (2 * (n + 1)) := by
  intro i hi
  by_cases he : i.val < 2 * n
  · refine (readW_writeW_off m out v (d := 8 * i.val) (e := 16 * n) (n := 8) (by omega_using [he, hn])
      (by omega_using [hn]) (.inl (by omega_using [he]))).trans (h i he)
  · have e : i.val = 2 * n + (i.val - 2 * n) := by omega_using [he]
    have q := hv (i.val - 2 * n) (by omega_using [hi]) (by omega_using [e, hn, hi])
    simp only [← e] at q
    rw [show off out (8 * i.val) = off (off out (16 * n)) (8 * (i.val - 2 * n)) by
      rw [off, off, off, Offset.add_add, show 16 * n + 8 * (i.val - 2 * n) = 8 * i.val by
        omega_using [he]]]
    refine (readW_writeW_inside m (off out (16 * n)) v (k := 8 * (i.val - 2 * n)) (n := 8)
      (by omega_using [hi]) (by decide)).trans ?_
    rw [qword, show 64 * (i.val - 2 * n) = 8 * (8 * (i.val - 2 * n)) by omega_using []] at q
    exact q

/-- What holds once `n` chunks of 16 bytes are written. -/
structure Upto (s : State) (r : Block) (P : State → Prop) (n : Nat) (t : State) : Prop where
  written : Written t.mem (s.gpr .rdi) r (2 * n)
  frame : Frame [⟨s.gpr .rdi, 16 * n⟩] s.mem t.mem
  keeps : CopyKeeps s t
  mx : t.mxcsr = s.mxcsr
  side : P t

/-- `chunk k` writes the chunk `n = 4 i + k` of `r`. -/
def Writes (s : State) (r : Block) (P : State → Prop) (chunk : Nat → List Instr) : Prop :=
  ∀ (i k : Nat) (t : State), i < 16 → k < 4 → t.gpr .rax = BitVec.ofNat 64 (64 * i) →
    Upto s r P (4 * i + k) t →
    WP isa (.block (chunk k)) t fun u => ∃ v : BitVec 128,
      (∀ q < 2, ∀ hi : 2 * (4 * i + k) + q < 128, qword v q = r[2 * (4 * i + k) + q]'hi) ∧
      u.mem = t.mem.writeW (off (s.gpr .rdi) (16 * (4 * i + k))) v ∧
      u.gpr = t.gpr ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.mxcsr = t.mxcsr ∧ P u

theorem Upto.step {s t u : State} {r : Block} {P : State → Prop} {n : Nat} (hn : n < 64)
    (h : Upto s r P n t) {v : BitVec 128}
    (hv : ∀ q < 2, ∀ hi : 2 * n + q < 128, qword v q = r[2 * n + q]'hi)
    (mem : u.mem = t.mem.writeW (off (s.gpr .rdi) (16 * n)) v) (gpr : u.gpr = t.gpr)
    (rd : u.rd = t.rd) (wr : u.wr = t.wr) (mx : u.mxcsr = t.mxcsr) (side : P u) :
    Upto s r P (n + 1) u := by
  refine ⟨?_, ?_, h.keeps.trans ⟨fun x _ => congrFun gpr x, rd, wr⟩, mx.trans h.mx, side⟩
  · rw [mem]; exact written16 hn h.written hv
  · rw [mem]
    exact (frame_extend h.frame (by omega_using [])).writeW
      (r := ⟨s.gpr .rdi, 16 * (n + 1)⟩) (by simp) _
      (Offset.contains_base _ (by omega_using []) (by omega_using [hn]))

theorem chunks_ok {s : State} {r : Block} {P : State → Prop} {chunk : Nat → List Instr}
    (hc : Writes s r P chunk) {i : Nat} (hi : i < 16) (n : Nat) (hn : n ≤ 4) (t : State)
    (rax : t.gpr .rax = BitVec.ofNat 64 (64 * i)) (h : Upto s r P (4 * i) t) :
    WP isa (.block ((List.range n).flatMap chunk)) t fun u =>
      Upto s r P (4 * i + n) u ∧ u.gpr .rax = BitVec.ofNat 64 (64 * i) := by
  induction n with
  | zero => exact WP.block_nil ⟨h, rax⟩
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    apply WP.block_append
    refine (ih (by omega_using [hn])).mono ?_
    rintro a ⟨ha, raxa⟩
    refine (hc i n a hi (by omega_using [hn]) raxa ha).mono ?_
    rintro u ⟨v, hv, mem, gpr, rd, wr, mx, side⟩
    exact ⟨ha.step (show 4 * i + n < 64 by omega_using [hn, hi]) hv mem gpr rd wr mx side, (congrFun gpr _).trans raxa⟩

theorem next_ok (s : State) : WP isa (.block [.alu .add .rax (.imm 64), .alu .cmp .rax (.imm 1024)]) s
    fun t => t.gpr .rax = s.gpr .rax + 64 ∧ t.zf = some (s.gpr .rax + 64 - 1024 == 0) ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.mxcsr = s.mxcsr ∧ t.xmm = s.xmm := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc,
    execAlu, RegUpd.zf_arithFlags, RegUpd.gpr_arithFlags, RegUpd.gpr_setReg, ite_true,
    show BitVec.signExtend 64 (64 : BitVec 32) = (64 : Addr) from rfl,
    show BitVec.signExtend 64 (1024 : BitVec 32) = (1024 : Addr) from rfl,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro r hr
  simp only [hr, ite_false]

theorem zero_ok (s : State) : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t =>
    t.gpr .rax = 0 ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧
    t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.mxcsr = s.mxcsr ∧ t.xmm = s.xmm := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32,
    execAlu32, Option.bind_some, BitVec.xor_self, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro r hr
  exact ite_eq_right hr

/-- The whole block, sixteen iterations of four chunks. -/
theorem over_ok {s : State} {r : Block} {P : State → Prop} {chunk : Nat → List Instr}
    (hc : Writes s r P chunk) (hp : ∀ t : State, t.xmm = s.xmm → P t)
    (hx : ∀ t u : State, u.xmm = t.xmm → P t → P u) :
    WP isa (over chunk) s fun t => Written t.mem (s.gpr .rdi) r 128 ∧
      Frame [⟨s.gpr .rdi, 1024⟩] s.mem t.mem ∧ CopyKeeps s t ∧ t.mxcsr = s.mxcsr := by
  unfold over
  refine WP.seq ((zero_ok s).mono ?_)
  rintro a ⟨rax, regs, mem, rd, wr, mx, xmm⟩
  refine WP.loop (M := isa) (fun left t => ∃ i < 16, left = 16 - i ∧
    Upto s r P (4 * i) t ∧ t.gpr .rax = BitVec.ofNat 64 (64 * i)) ?_ 16 a
    ⟨0, by decide, rfl, ⟨fun j hj => by omega_using [hj], mem ▸ Frame.refl _ _, ⟨regs, rd, wr⟩, mx,
      hp a xmm⟩, rax⟩
  rintro left t ⟨i, hi, leftEq, inv, counter⟩
  apply WP.block_append
  refine (chunks_ok hc hi 4 (Nat.le_refl 4) t counter inv).mono ?_
  rintro u ⟨hu, raxu⟩
  refine (next_ok u).mono ?_
  rintro v ⟨raxv, zf, regsv, memv, rdv, wrv, mxv, xmmv⟩
  have hv : Upto s r P (4 * (i + 1)) v :=
    ⟨memv ▸ hu.written, memv ▸ hu.frame, hu.keeps.trans ⟨regsv, rdv, wrv⟩, mxv.trans hu.mx,
      hx u v xmmv hu.side⟩
  have value : u.gpr .rax + 64 = BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [raxu, show (64 : Addr) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  have ev : isa.eval .ne v = some (decide (i + 1 ≠ 16)) := by
    change v.zf.map (!·) = _
    rw [zf, value]
    have fin : ∀ j < 16, (!(BitVec.ofNat 64 (64 * (j + 1)) - 1024 == (0 : Addr))) =
        decide (j + 1 ≠ 16) := by decide
    exact congrArg some (fin i hi)
  by_cases done : i + 1 = 16
  · refine .inl ⟨by rw [ev, decide_eq_false (by simpa using done)], ?_⟩
    rw [done] at hv
    exact ⟨hv.written, hv.frame, hv.keeps, hv.mx⟩
  · exact .inr ⟨by rw [ev, decide_eq_true done], 16 - (i + 1),
      by omega_using [leftEq, hi], i + 1, by omega_using [hi, done], rfl, hv, raxv.trans value⟩

theorem qword_pxor (x y : BitVec 128) (i : Nat) :
    qword (XBinOp.eval .pxor x y) i = qword x i ^^^ qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [XBinOp.eval, qword, hj]

theorem qword_readW (m : Mem) (p : Addr) (n : Nat) {q : Nat} (hq : q < 2) :
    qword (m.readW (off p (16 * n)) 128) q = m.readW (off p (8 * (2 * n + q))) 64 := by
  rw [qword, show 64 * q = 8 * (8 * q) by omega_using []]
  refine (readW_extract m _ (k := 8 * q) (n := 8) (by omega_using [hq])).trans ?_
  rw [off, off, Offset.add_add, show 16 * n + 8 * q = 8 * (2 * n + q) by omega_using []]

/-- What a chunk stores. -/
def stored (xorOld : Bool) (m : Mem) (src dest : Addr) (n : Nat) : BitVec 128 :=
  let next := m.readW (off src (16 * n)) 128
  if xorOld then XBinOp.eval .pxor next (m.readW (off dest (16 * n)) 128) else next

theorem chunk_ok (xorOld : Bool) (t : State) {i k : Nat} (hk : k < 4)
    (rax : t.gpr .rax = BitVec.ofNat 64 (64 * i))
    (hr : InRegions (t.rd ++ t.wr) (off (t.gpr .rsi) (16 * (4 * i + k))) 16)
    (hw : InRegions t.wr (off (t.gpr .rdi) (16 * (4 * i + k))) 16)
    (ho : InRegions (t.rd ++ t.wr) (off (t.gpr .rdi) (16 * (4 * i + k))) 16) :
    WP isa (.block (chunk xorOld k)) t fun u =>
      u.mem = t.mem.writeW (off (t.gpr .rdi) (16 * (4 * i + k)))
        (stored xorOld t.mem (t.gpr .rsi) (t.gpr .rdi) (4 * i + k)) ∧
      u.gpr = t.gpr ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.mxcsr = t.mxcsr := by
  have ne : data k ≠ old k := by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega_using [hk]
    all_goals decide
  cases xorOld <;> apply WP.of_runBlock <;>
    simp only [chunk, stored, Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, State.load128, State.store128, XOp.exec,
      ea_setXmm, ea_at16 t _ rax, hr, hw, ho,
      RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm,
      RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne _ _ ne,
      Option.map_some, Option.some.injEq, exists_eq_left'] <;>
    exact ⟨trivial, trivial, trivial, trivial, rfl⟩

theorem chunk_writes (xorOld : Bool) (s : State)
    (hs : (⟨s.gpr .rsi, 1024⟩ : Region) ∈ s.rd ++ s.wr)
    (hw : (⟨s.gpr .rdi, 1024⟩ : Region) ∈ s.wr)
    (hd : (⟨s.gpr .rsi, 1024⟩ : Region).Disjoint ⟨s.gpr .rdi, 1024⟩) :
    Writes s (result xorOld s.mem (s.gpr .rsi) (s.gpr .rdi)) (fun _ => True) (chunk xorOld) := by
  intro i k t hi hk rax h
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * i + k := ⟨_, rfl⟩
  have lt : n < 64 := by omega_using [hn, hi, hk]
  rw [← hn] at h
  have src : t.gpr .rsi = s.gpr .rsi := h.keeps.1 .rsi (by decide)
  have dest : t.gpr .rdi = s.gpr .rdi := h.keeps.1 .rdi (by decide)
  have write : InRegions t.wr (off (t.gpr .rdi) (16 * n)) 16 := by
    rw [dest, h.keeps.2.2]
    exact ⟨_, hw, Offset.contains_base _ (by omega_using [lt]) (by omega_using [lt])⟩
  have read : InRegions (t.rd ++ t.wr) (off (t.gpr .rsi) (16 * n)) 16 := by
    rw [src, h.keeps.2.1, h.keeps.2.2]
    exact ⟨_, hs, Offset.contains_base _ (by omega_using [lt]) (by omega_using [lt])⟩
  have oldRead : InRegions (t.rd ++ t.wr) (off (t.gpr .rdi) (16 * n)) 16 := by
    obtain ⟨r, hr, hc⟩ := write
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  rw [hn] at read write oldRead
  refine (chunk_ok xorOld t hk rax read write oldRead).mono ?_
  rintro u ⟨mem, gpr, rd, wr, mx⟩
  refine ⟨_, ?_, by rw [mem, dest], gpr, rd, wr, mx, trivial⟩
  intro q hq bound
  simp only [← hn] at bound ⊢
  have srcWord : t.mem.readW (off (s.gpr .rsi) (8 * (2 * n + q))) 64 =
      s.mem.readW (off (s.gpr .rsi) (8 * (2 * n + q))) 64 :=
    (frame_extend h.frame (show 16 * n ≤ 1024 by omega_using [lt])).readW (r := ⟨s.gpr .rsi, 1024⟩)
      (Offset.contains_base _ (by omega_using [bound]) (by omega_using [bound]))
      (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hd) (by decide)
  have oldWord : t.mem.readW (off (s.gpr .rdi) (8 * (2 * n + q))) 64 =
      s.mem.readW (off (s.gpr .rdi) (8 * (2 * n + q))) 64 :=
    h.frame.readW (r := ⟨off (s.gpr .rdi) (8 * (2 * n + q)), 8⟩) (Region.contains_self _ _)
      (by
        intro r hr
        simp only [List.mem_singleton] at hr
        subst r
        exact Offset.disjoint_base _ (by omega_using []) (by omega_using [bound])) (by decide)
  rw [src]
  have get := result_get xorOld s.mem (s.gpr .rsi) (s.gpr .rdi) ⟨2 * n + q, bound⟩
  simp only [Fin.getElem_fin] at get
  rw [get]
  cases xorOld <;> simp only [stored, value, Bool.false_eq_true, ite_false, ite_true, qword_pxor,
    qword_readW _ _ _ hq, srcWord, oldWord]

theorem block_ok (xorOld : Bool) (s : State)
    (hs : (⟨s.gpr .rsi, 1024⟩ : Region) ∈ s.rd ++ s.wr)
    (hw : (⟨s.gpr .rdi, 1024⟩ : Region) ∈ s.wr)
    (hd : (⟨s.gpr .rsi, 1024⟩ : Region).Disjoint ⟨s.gpr .rdi, 1024⟩) :
    WP isa (over (chunk xorOld)) s fun t =>
      Written t.mem (s.gpr .rdi) (result xorOld s.mem (s.gpr .rsi) (s.gpr .rdi)) 128 ∧
      Frame [⟨s.gpr .rdi, 1024⟩] s.mem t.mem ∧ CopyKeeps s t ∧ t.mxcsr = s.mxcsr :=
  over_ok (chunk_writes xorOld s hs hw hd) (fun _ _ => trivial) (fun _ _ _ _ => trivial)

end VG.Proof.Argon2.X86_64.FillWrite
