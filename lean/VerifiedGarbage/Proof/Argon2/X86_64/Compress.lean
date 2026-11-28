module

import VerifiedGarbage.Proof.Argon2.X86_64.Finish
public import VerifiedGarbage.Proof.Argon2.X86_64.Taint
public import VerifiedGarbage.Proof.Argon2.X86_64.Initialize
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Argon2.Permutation
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Argon2.Contract

/-! Merged from `Proof.Argon2.X86_64.Round`. -/

@[expose] public section

section
/-! # The row and column permutations in scratch -/

namespace VG.Proof.Argon2.X86_64

open VG VG.X86_64 VG.Spec.Argon2
open VG.Proof.Argon2

/-- Registers and permissions preserved throughout a scratch permutation. -/
def Keeps (s t : State) : Prop :=
  (∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 →
    r ≠ .rax → r ≠ .rdx → r ≠ .rsi → t.gpr r = s.gpr r) ∧
  t.rd = s.rd ∧ t.wr = s.wr

theorem Keeps.refl (s : State) : Keeps s s := ⟨fun _ _ _ _ _ _ _ _ => rfl, rfl, rfl⟩

theorem Keeps.trans {s t u : State} (h : Keeps s t) (h' : Keeps t u) : Keeps s u :=
  ⟨fun r h8 h9 h10 h11 h0 hdx hsi =>
    (h'.1 r h8 h9 h10 h11 h0 hdx hsi).trans (h.1 r h8 h9 h10 h11 h0 hdx hsi),
    h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem Scratch.of_keeps {s t : State} {p : Addr} {offset : Nat} (hs : Scratch s p offset)
    (hk : Keeps s t) : Scratch t p offset :=
  ⟨(hk.1 .rcx (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hs.cursorReg, hk.2.2 ▸ hs.wr⟩

/-- The selected sixteen words and the unchanged words outside them. -/
def Holds (index : Fin 16 → Fin 128) (b : Block) (v : Vector Word 16)
    (m : Mem) (p : Addr) : Prop :=
  gather index (working m p) = v ∧
  ∀ k : Fin 128, (∀ j, index j ≠ k) → (working m p)[k] = b[k]

theorem holds_self (index : Fin 16 → Fin 128) (m : Mem) (p : Addr) :
    Holds index (working m p) (gather index (working m p)) m p :=
  ⟨rfl, fun _ _ => rfl⟩

/-- One GB advances the selected row or column and preserves its complement. -/
theorem step_ok (index : Fin 16 → Fin 128) (hi : Function.Injective index)
    (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) (lo : ∀ j, offset ≤ (index j).val) (base : Block) (v : Vector Word 16)
    (hv : Holds index base v s.mem p) (a b c d : Fin 16)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
    (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val) :
    WP isa (Impl.Argon2.X86_64.gbAt (index a).val (index b).val (index c).val (index d).val offset)
      s fun t => Holds index base (GB v a b c d) t.mem p ∧
        Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ Keeps s t := by
  refine (gbAt_words s hs (index a) (index b) (index c) (index d) (by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact lo _)).mono ?_
  rintro t ⟨hw, hf, hk⟩
  refine ⟨⟨?_, ?_⟩, hf, hk⟩
  · rw [hw, gather_mixWords index hi, hv.1, GB_eq_mixWords v hab hac had hbc hbd hcd]
  · intro k hn
    rw [hw]
    have ne (j : Fin 16) : (index j).val ≠ k.val := fun h => hn j (Fin.ext h)
    simp only [mixWords, Fin.getElem_fin, Vector.getElem_set, ne, ite_false]
    exact hv.2 k hn

/-- P on any injectively selected row or column, with a cumulative memory frame. -/
theorem permuteAt_holds (index : Fin 16 → Fin 128) (hi : Function.Injective index)
    (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) (lo : ∀ j, offset ≤ (index j).val) (base : Block) (v : Vector Word 16)
    (hv : Holds index base v s.mem p) :
    WP isa (Impl.Argon2.X86_64.permuteAt index offset) s fun t =>
      Holds index base (permute v) t.mem p ∧
      Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ Keeps s t := by
  have advance (t : State) (v' : Vector Word 16)
      (h : Holds index base v' t.mem p ∧ Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ Keeps s t)
      (a b c d : Fin 16)
      (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
      (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val) :
      WP isa (Impl.Argon2.X86_64.gbAt (index a).val (index b).val (index c).val (index d).val offset)
        t fun u => Holds index base (GB v' a b c d) u.mem p ∧
          Frame [⟨off p 1024, 1024⟩] s.mem u.mem ∧ Keeps s u := by
    refine (step_ok index hi t (hs.of_keeps h.2.2) lo base v' h.1 a b c d
      hab hac had hbc hbd hcd).mono ?_
    rintro u ⟨hu, hf, hk⟩
    exact ⟨hu, h.2.1.trans hf, h.2.2.trans hk⟩
  unfold Impl.Argon2.X86_64.permuteAt
  apply WP.seq
  refine (advance s _ ⟨hv, Frame.refl _ _, Keeps.refl s⟩ 0 4 8 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s1 h1
  apply WP.seq
  refine (advance s1 _ h1 1 5 9 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s2 h2
  apply WP.seq
  refine (advance s2 _ h2 2 6 10 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s3 h3
  apply WP.seq
  refine (advance s3 _ h3 3 7 11 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s4 h4
  apply WP.seq
  refine (advance s4 _ h4 0 5 10 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s5 h5
  apply WP.seq
  refine (advance s5 _ h5 1 6 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s6 h6
  apply WP.seq
  refine (advance s6 _ h6 2 7 8 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s7 h7
  exact advance s7 _ h7 3 4 9 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The row/column code meets the specification's gather, P, scatter definition. -/
theorem permuteAt_ok (index : Fin 16 → Fin 128) (hi : Function.Injective index)
    (s : State) {p : Addr} {offset : Nat} (hs : Scratch s p offset) (lo : ∀ j, offset ≤ (index j).val) :
    WP isa (Impl.Argon2.X86_64.permuteAt index offset) s fun t =>
      working t.mem p = Spec.Argon2.permuteAt index (working s.mem p) ∧
      Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ Keeps s t := by
  refine (permuteAt_holds index hi s hs lo (working s.mem p)
    (gather index (working s.mem p)) (holds_self index s.mem p)).mono ?_
  rintro t ⟨ht, hf, hk⟩
  exact ⟨eq_scatter index hi _ _ _ ht.1 ht.2, hf, hk⟩

open VG.X86_64.Steps (Upd wp_addi wp_mov wp_movm wp_store)

private theorem immNat (n : Nat) (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have msb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega_using [h]
  simp [msb, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega_using [h]),
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega_using [h])]

private theorem wp_movi {s : State} {d : Reg} {v : BitVec 32} {is : List Instr} {Q : State → Prop}
    (k : ∀ t, Upd s t d (v.signExtend 64) → WP isa (.block is) t Q) :
    WP isa (.block (.mov d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ (Upd.setReg _ _ _))

private theorem wp_subi {s : State} {d : Reg} {v : BitVec 32} {is : List Instr} {Q : State → Prop}
    (k : ∀ t, Upd s t d (s.gpr d - v.signExtend 64) →
      t.zf = some (s.gpr d - v.signExtend 64 == 0) → WP isa (.block is) t Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) rfl)

private theorem cursor_next (p : Addr) (i stride : Nat) :
    cursor p i + BitVec.ofNat 64 (8 * stride) = cursor p (i + stride) := by
  simp only [cursor_eq, off, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem counted_ok {d : Reg} {n : Nat} (pos : 0 < n) (small : n < 2 ^ 31) {body : Prog isa}
    {Inv : Nat → State → Prop} {s : State}
    (init : ∀ t, Upd s t d (BitVec.ofNat 64 n) → Inv 0 t)
    (step : ∀ i < n, ∀ t, Inv i t →
      WP isa body t fun u => Inv (i + 1) u ∧ u.gpr d = t.gpr d)
    (update : ∀ {i t u v}, Upd t u d v → Inv i t → Inv i u) :
    WP isa (VG.Impl.Argon2.X86_64.counted d n body) s (Inv n) := by
  unfold VG.Impl.Argon2.X86_64.counted
  refine WP.seq (wp_movi fun t a => WP.block_nil ?_)
  rw [immNat n small] at a
  refine WP.loop (M := isa) (fun left t => ∃ i < n, left = n - i ∧
    Inv i t ∧ t.gpr d = BitVec.ofNat 64 left) ?_ n t
    ⟨0, pos, rfl, init t a, a.gpr⟩
  rintro left t ⟨i, hi, leftEq, inv, counter⟩
  refine WP.seq (WP.mono (step i hi t inv) fun u ⟨next, keep⟩ => ?_)
  refine wp_subi fun v sub z => WP.block_nil ?_
  have value : u.gpr d - (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (n - (i + 1)) := by
    rw [keep, counter, leftEq, show (1 : BitVec 32).signExtend 64 = 1 from rfl,
      show n - i = n - (i + 1) + 1 by omega_using [hi], BitVec.ofNat_add]
    bv_omega
  have ev : isa.eval .ne v = some (decide (i + 1 ≠ n)) := by
    change v.zf.map (!·) = _
    rw [z, value]
    by_cases done : i + 1 = n
    · simp [done]
    · have nz : BitVec.ofNat 64 (n - (i + 1)) ≠ 0 := by
        intro eq
        have e : (BitVec.ofNat 64 (n - (i + 1))).toNat = 0 := by rw [eq]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n - (i + 1) < 2 ^ 64 by omega_using [small])] at e
        omega_using [e, hi, done]
      rw [beq_eq_false_iff_ne.mpr nz, decide_eq_true done]
      rfl
  by_cases done : i + 1 = n
  · refine .inl ⟨?_, done ▸ update sub next⟩
    change isa.eval .ne v = some false
    rw [ev, decide_eq_false (by simpa using done)]
  · exact .inr ⟨by rw [ev, decide_eq_true done], n - (i + 1),
      by omega_using [leftEq, hi], i + 1, by omega_using [hi, done], rfl, update sub next, sub.gpr.trans value⟩

private structure LoopKeeps (ws : List Reg) (s t : State) : Prop where
  reg : ∀ r, r ∉ ws → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr

private theorem LoopKeeps.upd {ws : List Reg} {s t : State} {d : Reg} {v : BitVec 64}
    (u : Upd s t d v) (hd : d ∈ ws) : LoopKeeps ws s t :=
  ⟨fun r hr => u.other r (fun h => hr (h ▸ hd)), u.rd, u.wr⟩

private theorem LoopKeeps.trans {ws : List Reg} {s t u : State} (h : LoopKeeps ws s t)
    (k : LoopKeeps ws t u) : LoopKeeps ws s u :=
  ⟨fun r hr => (k.reg r hr).trans (h.reg r hr), k.rd.trans h.rd, k.wr.trans h.wr⟩


private abbrev roundWrites : List Reg := [.r12, .rcx, .r8, .r9, .r10, .r11, .rax, .rdx, .rsi]

private theorem Keeps.in_loop {s t : State} (h : Keeps s t) : LoopKeeps roundWrites s t := by
  refine ⟨fun r hr => ?_, h.2.1, h.2.2⟩
  simp only [roundWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨_, _, h8, h9, h10, h11, hax, hdx, hsi⟩ := hr
  exact h.1 r h8 h9 h10 h11 hax hdx hsi

private theorem permuteLoop_ok (index : Fin 8 → Fin 16 → Fin 128) {stride : Nat} (sz : stride ≤ 16)
    (inj : ∀ i, Function.Injective (index i))
    (offsets : ∀ i j, (index i j).val = (index 0 j).val + stride * i.val)
    {s : State} {p : Addr} (hs : Scratch s p) :
    WP isa (Impl.Argon2.X86_64.permuteLoop (index 0) (8 * stride)) s fun t =>
      working t.mem p = (List.finRange 8).foldl (fun b i => permuteAt (index i) b) (working s.mem p) ∧
      Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ LoopKeeps roundWrites s t ∧ Scratch t p := by
  let step := fun b i => permuteAt (index i) b
  let result := (List.finRange 8).foldl step (working s.mem p)
  let Inv := fun i t => Scratch t p (stride * i) ∧ Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧
    LoopKeeps roundWrites s t ∧ ((List.finRange 8).drop i).foldl step (working t.mem p) = result
  unfold Impl.Argon2.X86_64.permuteLoop
  refine WP.seq (WP.mono (counted_ok (Inv := Inv) (by decide) (by decide) ?_ ?_ ?_) fun t ht => ?_)
  · intro t a
    refine ⟨?_, a.mem ▸ Frame.refl _ _, .upd a (by decide), by rw [a.mem, List.drop_zero]⟩
    simpa only [Nat.mul_zero] using (show Scratch t p from ⟨(a.other _ (by decide)).trans hs.cursorReg, a.wr ▸ hs.wr⟩)
  · rintro i hi t ⟨scr, fr, keep, val⟩
    let j : Fin 8 := ⟨i, hi⟩
    have moved (k : Fin 16) : (index j k).val = (index 0 k).val + stride * i := offsets j k
    have eq : Impl.Argon2.X86_64.permuteAt (index j) (stride * i) = Impl.Argon2.X86_64.permuteAt (index 0) := by
      simp only [Impl.Argon2.X86_64.permuteAt, Impl.Argon2.X86_64.gbAt, Impl.Argon2.X86_64.atWord,
        moved, Nat.add_sub_cancel, Nat.sub_zero]
    refine WP.seq (WP.mono ?_ fun u (run : working u.mem p = step (working t.mem p) j ∧
      Frame [⟨off p 1024, 1024⟩] t.mem u.mem ∧ Keeps t u) => ?_)
    · rw [← eq]
      exact permuteAt_ok (index j) (inj j) t scr (fun k => offsets j k ▸ Nat.le_add_left _ _)
    obtain ⟨out, uf, ug⟩ := run
    refine wp_addi fun v a => WP.block_nil ⟨⟨⟨?_, (a.wr.trans ug.2.2) ▸ scr.wr⟩, a.mem ▸ fr.trans uf,
      keep.trans (ug.in_loop.trans (.upd a (by decide))), ?_⟩, ?_⟩
    · rw [a.gpr, immNat _ (by omega_using [sz]), (scr.of_keeps ug).cursorReg,
        cursor_next, Nat.mul_succ]
    · have hlen : i < (List.finRange 8).length := by simpa using hi
      have hj : (List.finRange 8)[i] = j := by apply Fin.ext; simp [j]
      rw [List.drop_eq_getElem_cons hlen, List.foldl_cons, hj] at val
      rw [a.mem, out]
      exact val
    · rw [a.other _ (by decide), ug.1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rintro i t u v a ⟨scr, fr, keep, val⟩
    exact ⟨⟨(a.other _ (by decide)).trans scr.cursorReg, a.wr ▸ scr.wr⟩,
      a.mem ▸ fr, keep.trans (.upd a (by decide)), a.mem ▸ val⟩
  · obtain ⟨scr, fr, keep, val⟩ := ht
    refine wp_subi fun u a _ => WP.block_nil ⟨?_, a.mem ▸ fr, keep.trans (.upd a (by decide)), ?_, a.wr ▸ scr.wr⟩
    · have hd : (List.finRange 8).drop 8 = [] := by decide
      rw [hd, List.foldl_nil] at val
      rw [a.mem]; exact val
    · rw [a.gpr, scr.cursorReg, cursor_eq, immNat _ (by omega_using [sz])]
      simp only [cursor, Nat.mul_comm stride 8, off, ↓reduceIte]
      bv_omega


private abbrev copyWrites : List Reg := [.r9, .rcx, .rdi, .rsi, .rax]

private theorem CopyKeeps.in_loop {s t : State} (h : CopyKeeps s t) : LoopKeeps copyWrites s t :=
  ⟨fun r hr => h.1 r (fun e => hr (e ▸ by decide)), h.2.1, h.2.2⟩

private theorem copy_chunk (f : Nat → Nat → List Instr) (offset : Nat) :
    ((List.range' offset 8).flatMap (fun i => f i offset)) =
      (List.range 8).flatMap (fun i => f (offset + i) offset) := by
  rw [List.range'_eq_map_range, List.flatMap_map]

private theorem initLoop_ok {s : State} {x y p : Addr} (hs : Scratch s p) (hin : Inputs s x y p) :
    WP isa Impl.Argon2.X86_64.initLoop s fun t =>
      Initialized t.mem p (xorBlock (blockAt s.mem x) (blockAt s.mem y)) 128 ∧
      Frame [⟨p, 4096⟩] s.mem t.mem ∧ LoopKeeps copyWrites s t ∧ Scratch t p := by
  let r := xorBlock (blockAt s.mem x) (blockAt s.mem y)
  let Inv := fun i t => Scratch t p (8 * i) ∧ Inputs t x y p (8 * i) ∧
    Initialized t.mem p r (8 * i) ∧ Frame [⟨p, 4096⟩] s.mem t.mem ∧ LoopKeeps copyWrites s t
  unfold Impl.Argon2.X86_64.initLoop
  refine WP.seq (WP.mono (counted_ok (Inv := Inv) (by decide) (by decide) ?_ ?_ ?_) fun t ht => ?_)
  · intro t a
    exact ⟨⟨(a.other _ (by decide)).trans hs.cursorReg, a.wr ▸ hs.wr⟩,
      ⟨(a.other _ (by decide)).trans hin.xCursor, (a.other _ (by decide)).trans hin.yCursor,
        by rw [a.rd, a.wr]; exact hin.xread, by rw [a.rd, a.wr]; exact hin.yread, hin.xsep, hin.ysep⟩,
      fun j hj => by omega_using [hj], a.mem ▸ Frame.refl _ _, .upd a (by decide)⟩
  · rintro i hi t ⟨scr, input, initialized, frame, keep⟩
    apply WP.block_append
    refine WP.mono ?_ fun u (h : Initialized u.mem p r (8 * i + 8) ∧
        Frame [⟨p, 4096⟩] s.mem u.mem ∧ CopyKeeps t u) => ?_
    · have proof := init_range 8 (by omega_using [hi]) t scr input initialized frame
      rw [copy_chunk] at proof
      simpa only [Impl.Argon2.X86_64.initWord, Impl.Argon2.X86_64.atWord, Nat.add_sub_cancel_left, Nat.sub_zero]
        using proof
    obtain ⟨wrote, fr, copied⟩ := h
    refine wp_addi fun d uD => wp_addi fun e uS => wp_addi fun v uP => WP.block_nil ?_
    have hm : v.mem = u.mem := uP.mem.trans (uS.mem.trans uD.mem)
    have hmem : v.wr = u.wr := uP.wr.trans (uS.wr.trans uD.wr)
    refine ⟨⟨⟨?_, hmem ▸ copied.2.2 ▸ scr.wr⟩, ?_, ?_, hm ▸ fr,
      keep.trans (copied.in_loop.trans ((LoopKeeps.upd uD (by decide)).trans
        ((LoopKeeps.upd uS (by decide)).trans (LoopKeeps.upd uP (by decide)))))⟩, ?_⟩
    · rw [uP.gpr, uS.other _ (by decide), uD.other _ (by decide), (scr.of_copy copied).cursorReg]
      exact (cursor_next p (8 * i) 8).trans (by rw [Nat.mul_succ])
    · have inU := input.of_copy copied
      refine ⟨?_, ?_, ?_, ?_, input.xsep, input.ysep⟩
      · rw [uP.other _ (by decide), uS.other _ (by decide), uD.gpr, inU.xCursor]
        exact (cursor_next x (8 * i) 8).trans (by rw [Nat.mul_succ])
      · rw [uP.other _ (by decide), uS.gpr, uD.other _ (by decide), inU.yCursor]
        exact (cursor_next y (8 * i) 8).trans (by rw [Nat.mul_succ])
      · rw [uP.rd, uS.rd, uD.rd, hmem]; exact inU.xread
      · rw [uP.rd, uS.rd, uD.rd, hmem]; exact inU.yread
    · rw [hm, Nat.mul_succ]; exact wrote
    · rw [uP.other _ (by decide), uS.other _ (by decide), uD.other _ (by decide), copied.1 _ (by decide)]
  · rintro i t u v a ⟨scr, input, wrote, fr, keep⟩
    exact ⟨⟨(a.other _ (by decide)).trans scr.cursorReg, a.wr ▸ scr.wr⟩,
      ⟨(a.other _ (by decide)).trans input.xCursor, (a.other _ (by decide)).trans input.yCursor,
        by rw [a.rd, a.wr]; exact input.xread, by rw [a.rd, a.wr]; exact input.yread, input.xsep, input.ysep⟩,
      a.mem ▸ wrote, a.mem ▸ fr, keep.trans (.upd a (by decide))⟩
  · obtain ⟨scr, _, wrote, frame, keep⟩ := ht
    refine wp_subi fun u a _ => WP.block_nil
      ⟨a.mem ▸ wrote, a.mem ▸ frame, keep.trans (.upd a (by decide)), ?_, a.wr ▸ scr.wr⟩
    rw [a.gpr, scr.cursorReg, cursor_eq]
    change p + 1024 - 1024 = p
    bv_omega

private theorem finishLoop_ok {s : State} {p out : Addr} (hs : Scratch s p) (ho : s.gpr .rdi = out)
    (hw : (⟨out, 1024⟩ : Region) ∈ s.wr) (sep : (⟨p, 4096⟩ : Region).Disjoint ⟨out, 1024⟩) :
    WP isa Impl.Argon2.X86_64.finishLoop s fun t =>
      Written t.mem out (xorBlock (working s.mem p) (blockAt s.mem p)) 128 ∧
      Frame [⟨out, 1024⟩] s.mem t.mem ∧ LoopKeeps copyWrites s t := by
  let r := xorBlock (working s.mem p) (blockAt s.mem p)
  let Inv := fun i t => Scratch t p (8 * i) ∧ t.gpr .rdi = cursor out (8 * i) ∧
    Written t.mem out r (8 * i) ∧ Frame [⟨out, 1024⟩] s.mem t.mem ∧ LoopKeeps copyWrites s t
  unfold Impl.Argon2.X86_64.finishLoop
  refine WP.mono (counted_ok (Inv := Inv) (by decide) (by decide) ?_ ?_ ?_) fun t h => h.2.2
  · intro t a
    exact ⟨⟨(a.other _ (by decide)).trans hs.cursorReg, a.wr ▸ hs.wr⟩,
      (a.other _ (by decide)).trans ho, fun i hi => by omega_using [hi], a.mem ▸ Frame.refl _ _, .upd a (by decide)⟩
  · rintro i hi t ⟨scr, outReg, init, fr, keep⟩
    apply WP.block_append
    refine WP.mono ?_ fun u (h : Written u.mem out r (8 * i + 8) ∧
      Frame [⟨out, 1024⟩] s.mem u.mem ∧ CopyKeeps t u) => ?_
    · have proof := finish_range 8 (by omega_using [hi]) t scr outReg (keep.wr ▸ hw) sep init fr
      rw [copy_chunk] at proof
      simpa only [Impl.Argon2.X86_64.finishWord, Impl.Argon2.X86_64.atWord, Nat.add_sub_cancel_left, Nat.sub_zero]
        using proof
    obtain ⟨wrote, fr, copied⟩ := h
    refine wp_addi fun d uD => wp_addi fun v uP => WP.block_nil ?_
    have hm := uP.mem.trans uD.mem
    refine ⟨⟨⟨?_, (uP.wr.trans uD.wr) ▸ copied.2.2 ▸ scr.wr⟩, ?_, ?_, hm ▸ fr,
      keep.trans (copied.in_loop.trans ((LoopKeeps.upd uD (by decide)).trans (LoopKeeps.upd uP (by decide))))⟩, ?_⟩
    · rw [uP.gpr, uD.other _ (by decide), (scr.of_copy copied).cursorReg]
      exact (cursor_next p (8 * i) 8).trans (by rw [Nat.mul_succ])
    · rw [uP.other _ (by decide), uD.gpr, copied.1 _ (by decide), outReg]
      exact (cursor_next out (8 * i) 8).trans (by rw [Nat.mul_succ])
    · rw [hm, Nat.mul_succ]; exact wrote
    · rw [uP.other _ (by decide), uD.other _ (by decide), copied.1 _ (by decide)]
  · rintro i t u v a ⟨scr, outReg, wrote, fr, keep⟩
    exact ⟨⟨(a.other _ (by decide)).trans scr.cursorReg, a.wr ▸ scr.wr⟩, (a.other _ (by decide)).trans outReg,
      a.mem ▸ wrote, a.mem ▸ fr, keep.trans (.upd a (by decide))⟩


end VG.Proof.Argon2.X86_64
end

/-! # Verified Argon2 block compression on x86-64 -/

namespace VG.Proof.Argon2.X86_64

open VG VG.X86_64 VG.Spec.Argon2
open VG.X86_64.Steps (wp_mov wp_movm wp_store)

theorem original_preserved {m m' : Mem} {p : Addr}
    (hf : Frame [⟨off p 1024, 1024⟩] m m') : blockAt m' p = blockAt m p := by
  apply Vector.ext
  intro i hi
  have he : m'.readW (off p (8 * i)) 64 = m.readW (off p (8 * i)) 64 :=
    hf.readW (r := ⟨p, 1024⟩) (Offset.contains_base p (by omega_using [hi]) (by omega_using [hi]))
      (by
        intro r hr
        simp only [List.mem_singleton] at hr
        subst r
        exact Offset.base_disjoint p (by decide) (by decide)) (by decide)
  rw [← blockAt_get m' p ⟨i, hi⟩, ← blockAt_get m p ⟨i, hi⟩] at he
  exact he

theorem round_frame {m m' : Mem} {p out : Addr}
    (hf : Frame [⟨off p 1024, 1024⟩] m m') : Frame [⟨out, 1024⟩, ⟨p, 4096⟩] m m' := by
  apply hf.sub
  intro r hr
  simp only [List.mem_singleton] at hr
  subst r
  exact ⟨⟨p, 4096⟩, by simp, Offset.sub_base p (by decide)⟩

private theorem initialized_save {m : Mem} {p : Addr} {r : Block} (v : Word)
    (h : Initialized m p r 128) : Initialized (m.writeW (off p 2048) v) p r 128 := by
  intro i hi
  have sp0 := Offset.sep p (d := 8 * i.val) (n := 8) (e := 2048) (k := 8)
    (.inl (by omega_using [hi])) (by omega_using [hi]) (by decide)
  have sp1 := Offset.sep p (d := 1024 + 8 * i.val) (n := 8) (e := 2048) (k := 8)
    (.inl (by omega_using [hi])) (by omega_using [hi]) (by decide)
  simp only [word, Mem.readW_writeW_sep (w := 64) (w' := 64) sp0 (by decide), Mem.readW_writeW_sep (w := 64) (w' := 64) sp1 (by decide)]
  exact h i hi

theorem compress_wp (s : State) (hs : compressLocal.pre s) :
    WP isa Impl.Argon2.X86_64.compress s fun t =>
      compressLocal.post s t ∧ (∀ r ∈ calleeSaved, t.gpr r = s.gpr r) ∧ Frame s.wr s.mem t.mem := by
  obtain ⟨hrd, hwr, hout, hx, hy, _, _⟩ := hs
  let p := s.gpr .rcx
  let out := s.gpr .rdx
  have scr : Scratch s p := ⟨rfl, by simp [p, hwr]⟩
  have inputs : Inputs s (s.gpr .rdi) (s.gpr .rsi) p :=
    ⟨rfl, rfl, by simp [hrd], by simp [hrd], hx, hy⟩
  unfold Impl.Argon2.X86_64.compress
  refine WP.seq (WP.mono (initLoop_ok scr inputs) fun s1 ⟨hinit, hf1, hk1, scr1⟩ => ?_)
  refine WP.seq (wp_mov fun m mov => ?_)
  have scrM : Scratch m p := ⟨(mov.other _ (by decide)).trans scr1.reg, mov.wr ▸ scr1.wr⟩
  refine wp_store (a := off p 2048) (by rw [ea_at, scrM.reg]) (scrM.write (d := 2048) (by decide)) fun s2 store => WP.block_nil ?_
  have scr2 : Scratch s2 p := ⟨by rw [store.gpr]; exact scrM.cursorReg, store.wr ▸ scrM.wr⟩
  have saved2 : s2.mem.readW (off p 2048) 64 = s.gpr .r12 := by
    rw [store.mem, Mem.readW_writeW_self64, mov.other _ (by decide), hk1.reg _ (by decide)]
  have hout2 : s2.gpr .rdi = out := by rw [store.gpr, mov.gpr, hk1.reg _ (by decide)]
  have init2 : Initialized s2.mem p (xorBlock (blockAt s.mem (s.gpr .rdi)) (blockAt s.mem (s.gpr .rsi))) 128 := by
    rw [store.mem, mov.mem]
    exact initialized_save _ hinit
  obtain ⟨horig, hwork⟩ := initialized_blocks init2
  refine WP.seq (WP.mono (permuteLoop_ok rowIndex (stride := 16) (by decide) Proof.Argon2.rowIndex_injective
    (by intro i j; simp [rowIndex]; omega_using []) scr2) fun s3 ⟨hrow, hf3, hk3, scr3⟩ => ?_)
  refine WP.seq (WP.mono (permuteLoop_ok colIndex (stride := 2) (by decide) Proof.Argon2.colIndex_injective
    (by intro i j; simp [colIndex]; omega_using []) scr3) fun s4 ⟨hcol, hf4, hk4, scr4⟩ => ?_)
  have saved4 : s4.mem.readW (off p 2048) 64 = s.gpr .r12 := by
    rw [(hf3.trans hf4).readW (r := ⟨off p 2048, 8⟩) (Region.contains_self _ _) (by
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint p (.inr (by decide)) (by decide) (by decide)) (by decide), saved2]
  refine WP.seq (wp_movm (a := off p 2048) (by rw [ea_at, scr4.reg]) (scr4.read (d := 2048) (by decide)) fun s5 restore => WP.block_nil ?_)
  have scr5 : Scratch s5 p := ⟨(restore.other _ (by decide)).trans scr4.reg, restore.wr ▸ scr4.wr⟩
  have hout5 : s5.gpr .rdi = out := by
    rw [restore.other _ (by decide), hk4.reg _ (by decide), hk3.reg _ (by decide), hout2]
  have hwr5 : s5.wr = s.wr := by
    rw [restore.wr, hk4.wr, hk3.wr, store.wr, mov.wr, hk1.wr]
  refine WP.mono (finishLoop_ok scr5 hout5 (by rw [hwr5, hwr]; simp [out]) hout.symm)
    fun t ⟨hfinish, hf5, hk5⟩ => ?_
  refine ⟨?_, ?_, ?_⟩
  · have ho4 := original_preserved (hf3.trans hf4)
    rw [horig] at ho4
    have he := written_block hfinish
    rw [restore.mem, hcol, hrow, hwork, ho4] at he
    exact he
  · intro r hr
    have copy : r ∉ copyWrites := (by decide : ∀ r ∈ calleeSaved, r ∉ copyWrites) r hr
    rw [hk5.reg r copy]
    by_cases eq : r = .r12
    · subst r; rw [restore.gpr, saved4]
    · have keep : r ∉ roundWrites := (by decide : ∀ r ∈ calleeSaved, r ≠ .r12 → r ∉ roundWrites) r hr eq
      have nr : r ≠ .rdi := fun e => copy (e ▸ by decide)
      rw [restore.other r eq, hk4.reg r keep, hk3.reg r keep, store.gpr, mov.other r nr, hk1.reg r copy]
  · have f2 : Frame [⟨p, 4096⟩] s1.mem s2.mem := by
      rw [store.mem, mov.mem]
      exact (Frame.refl _ _).writeW (r := ⟨p, 4096⟩) (by simp) _ (Offset.contains_base p (by decide) (by decide))
    rw [hwr]
    exact (((hf1.trans f2).mono (by simp [p]) |>.trans (round_frame hf3)).trans (round_frame hf4)).trans
      (restore.mem ▸ hf5.mono (by simp [out]))

/-- Correctness, termination, memory safety, and the System V ABI. -/
theorem compress_correct (s : State) (hs : compressLocal.pre s) :
    ∃ tr t, Exec isa Impl.Argon2.X86_64.compress s tr t ∧ abiPreserved s t ∧
      compressLocal.post s t := by
  obtain ⟨tr, t, he, hp, hk, hf⟩ := compress_wp s hs
  refine ⟨tr, t, he, abiPreserved_of_exec (by lit_decide) he ⟨hk, ?_⟩, hp⟩
  apply hf.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) _ (by decide)
  intro r hr
  rw [hs.2.1] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hs.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2

end VG.Proof.Argon2.X86_64
