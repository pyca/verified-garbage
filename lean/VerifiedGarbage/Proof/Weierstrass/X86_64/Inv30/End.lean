module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Piece
public import VerifiedGarbage.Proof.X25519.X86_64.Step
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Words
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# The P-384 AVX2 inversion on x86-64: the limbs into words, run

`d`'s limbs at the frame, added into seven words in `r8 … r14`
(`Impl.Weierstrass.X86_64.Inv30.limbToWord`): each block adds `wpiece` of
its limb's word into its word (`ltw_ok`), and all of them leave the words
`wordUpTo` (`ltws_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm Rot stepCode newton sext cntDec W8 w)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans)

theorem load64_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 8 ≤ FRAME) :
    s.load64 (s.ea (fr o)) = some (sl s.mem (s.gpr .rdi) o 64) := by
  have hr := fr_rw h hk
  rw [ea_fr] at hr ⊢
  simp only [State.load64, hr, ite_true, sl]

/-- Closes `Keeps [rax, r] s s'` after a run that writes registers and flags only. -/
macro "keeps2" : tactic => `(tactic| (
  refine ⟨fun q hq => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags],
    by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags],
    by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hq.1, hq.2, ↓reduceIte]))

/-- A limb shifted, added into `r`. -/
theorem ltw1_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax)
    (op : ShiftOp) (hop : op = .shl ∨ op = .shr) {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63) :
    WP isa (.block [.mov .rax (.mem (fr o)), .shift op .rax n, .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + (if op = .shl then sl s.mem (s.gpr .rdi) o 64 <<< n else sl s.mem (s.gpr .rdi) o 64 >>> n) ∧
      Keeps [.rax, r] s s' := by
  rcases hop with rfl | rfl
  · irun [load64_fr hF ho, hn, hr]
    keeps2
  · irun [load64_fr hF ho, hn, hr]
    keeps2

/-- A limb added into `r`. -/
theorem ltw0_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax) :
    WP isa (.block [.mov .rax (.mem (fr o)), .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + sl s.mem (s.gpr .rdi) o 64 ∧ Keeps [.rax, r] s s' := by
  irun [load64_fr hF ho, hr]
  keeps2

/-- The top limb sign-extended from its low 32 bits, shifted, added into `r`. -/
theorem ltwT_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax)
    (op : ShiftOp) (hop : op = .shl ∨ op = .sar) {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63) :
    WP isa (.block [.mov .rax (.mem (fr o)), .shift .shl .rax 32, .shift .sar .rax 32, .shift op .rax n,
      .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + (if op = .shl then (sl s.mem (s.gpr .rdi) o 64 <<< 32).sshiftRight 32 <<< n
        else ((sl s.mem (s.gpr .rdi) o 64 <<< 32).sshiftRight 32).sshiftRight n) ∧
      Keeps [.rax, r] s s' := by
  have h32 : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  rcases hop with rfl | rfl
  · irun [load64_fr hF ho, hn, h32, hr]
    keeps2
  · irun [load64_fr hF ho, hn, h32, hr]
    keeps2

theorem FrameOk.of_rdi {s t : State} (h : FrameOk s) (hg : t.gpr .rdi = s.gpr .rdi) (hw : t.wr = s.wr) :
    FrameOk t := by
  unfold FrameOk; rw [hw, hg]; exact h

theorem w_ne_rax : ∀ i, i < 7 → w i ≠ .rax := by decide

set_option linter.unusedSimpArgs false in
/-- One block of the limbs into words: `wpiece` of limb `j` (its lane-2 word at the frame) added into word `i`. -/
theorem ltw_ok {s : State} (hF : FrameOk s) {j i : Nat} (hj : j < 13) (hi : i < 7) :
    WP isa (.block (limbToWord j i)) s fun s' =>
      s'.gpr (w i) = s.gpr (w i) + wpiece (sl s.mem (s.gpr .rdi) (XV + 32 * j + 8 * 2) 64) j i ∧
      Keeps [.rax, w i] s s' := by
  have hr := w_ne_rax i hi
  have ho : XV + 32 * j + 8 * 2 + 8 ≤ FRAME := by simp only [XV, FRAME]; omega
  unfold limbToWord wpiece xl
  dsimp only
  split_ifs <;> (try simp only [sext, List.cons_append, List.singleton_append, List.nil_append, List.append_nil])
  all_goals first
    | exact WP.block_nil ⟨(BitVec.add_zero _).symm, fun _ _ => rfl, rfl, rfl, rfl⟩
    | (exfalso; omega)
    | exact ltwT_ok hF ho hr .shl (.inl rfl) (by omega)
    | exact (ltwT_ok hF ho hr .sar (.inr rfl) (by omega)).mono fun s' h => ⟨by rw [h.1]; rfl, h.2⟩
    | exact ltw1_ok hF ho hr .shl (.inl rfl) (by omega)
    | exact (ltw1_ok hF ho hr .shr (.inr rfl) (by omega)).mono fun s' h => ⟨by rw [h.1]; rfl, h.2⟩
    | exact ltw0_ok (o := XV + 32 * j + 8 * 2) hF ho hr

/-- The registers the limbs into words write. -/
def ltwRegs : List Reg := [.rax, .r8, .r9, .r10, .r11, .r12, .r13, .r14]

theorem w_mem : ∀ i, i < 7 → w i ∈ ltwRegs := by decide
theorem w_inj : ∀ i, i < 7 → ∀ i', i' < 7 → w i' = w i → i' = i := by decide

/-- Limb `j`'s blocks for words `0 … k - 1`. -/
theorem ltwRow_ok {s : State} (hF : FrameOk s) {j : Nat} (hj : j < 13) (a : Nat → BitVec 64)
    (ha : ∀ j', sl s.mem (s.gpr .rdi) (XV + 32 * j' + 8 * 2) 64 = a j') :
    ∀ k, k ≤ 7 → WP isa (.block ((List.range k).flatMap (limbToWord j))) s fun s' =>
      (∀ i, i < 7 → s'.gpr (w i) = if i < k then s.gpr (w i) + wpiece (a j) j i else s.gpr (w i)) ∧
      Keeps ltwRegs s s'
  | 0, _ => WP.block_nil ⟨fun _ _ => by rw [ite_eq_right (Nat.not_lt_zero _)], fun _ _ => rfl, rfl, rfl, rfl⟩
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply WP.block_append
    refine (ltwRow_ok hF hj a ha k (by omega)).mono fun s1 ⟨h1, k1⟩ => ?_
    have hF1 : FrameOk s1 := hF.of_rdi (k1.1 .rdi (by decide)) k1.2.2.2
    refine (ltw_ok hF1 hj (i := k) (by omega)).mono fun s2 ⟨h2, k2⟩ => ⟨fun i hi => ?_, ?_⟩
    · rw [show s1.mem = s.mem from k1.2.1, show s1.gpr .rdi = s.gpr .rdi from k1.1 .rdi (by decide), ha] at h2
      by_cases e : i = k
      · subst e; rw [h2, h1 i hi, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      · have hne : w i ∉ [Reg.rax, w k] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨w_ne_rax i hi, fun h' => e (w_inj k (by omega) i hi h')⟩
        rw [k2.1 _ hne, h1 i hi]
        by_cases h3 : i < k
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]
    · exact k1.trans (k2.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · decide
        · exact w_mem k (by omega))

/-- Limbs `0 … n - 1` into the words. -/
theorem ltws_ok {s : State} (hF : FrameOk s) (a : Nat → BitVec 64)
    (ha : ∀ j', sl s.mem (s.gpr .rdi) (XV + 32 * j' + 8 * 2) 64 = a j') :
    ∀ n, n ≤ 13 → WP isa (.block ((List.range n).flatMap fun j => (List.range 7).flatMap (limbToWord j))) s
      fun s' => (∀ i, i < 7 → s'.gpr (w i) = s.gpr (w i) + wordUpTo a i n) ∧ Keeps ltwRegs s s'
  | 0, _ => WP.block_nil ⟨fun _ _ => (BitVec.add_zero _).symm, fun _ _ => rfl, rfl, rfl, rfl⟩
  | n + 1, hn => by
    rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    apply WP.block_append
    refine (ltws_ok hF a ha n (by omega)).mono fun s1 ⟨h1, k1⟩ => ?_
    have hF1 : FrameOk s1 := hF.of_rdi (k1.1 .rdi (by decide)) k1.2.2.2
    have ha1 : ∀ j', sl s1.mem (s1.gpr .rdi) (XV + 32 * j' + 8 * 2) 64 = a j' := fun j' => by
      rw [k1.2.1, k1.1 .rdi (by decide)]; exact ha j'
    refine (ltwRow_ok hF1 (j := n) (by omega) a ha1 7 (le_refl _)).mono fun s2 ⟨h2, k2⟩ =>
      ⟨fun i hi => ?_, k1.trans k2⟩
    rw [h2 i hi, ite_eq_left hi, h1 i hi, wordUpTo, BitVec.add_assoc]

/-! ## `f_h`, `g_h` -/

theorem store64_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 8 ≤ FRAME) (v : BitVec 64) :
    s.store64 (s.ea (fr o)) v = some (setMem s (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) v)) := by
  have hw := fr_wr h hk
  rw [ea_fr] at hw ⊢
  simp only [State.store64, hw, ite_true]; rfl

/-- What a scalar side item leaves: registers but `rs`, the vector registers and the regions. -/
def SFr (rs : List Reg) (s s' : State) : Prop :=
  (∀ r, r ∉ rs → s'.gpr r = s.gpr r) ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi ∧ s'.rd = s.rd ∧ s'.wr = s.wr

section
variable (t : State) (m : Mem)
theorem xmm_setMem : (setMem t m).xmm = t.xmm := rfl
theorem ymmHi_setMem : (setMem t m).ymmHi = t.ymmHi := rfl
theorem rd_setMem : (setMem t m).rd = t.rd := rfl
theorem wr_setMem : (setMem t m).wr = t.wr := rfl
end

/-- Closes `SFr rs s s'` after a run that writes registers and flags only. -/
macro "sfr" : tactic => `(tactic| (
  refine ⟨fun q hq => ?_, by simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags, RegUpd.xmm_arithFlags, xmm_setMem],
    by simp only [RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, RegUpd.ymmHi_arithFlags, ymmHi_setMem],
    by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags, rd_setMem],
    by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags, wr_setMem]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, gpr_setMem, hq, ↓reduceIte]))

/-- A frame address through a write of a register but `rdi`, or of the flags. -/
theorem ea_fr_setReg (t : State) {r : Reg} (hr : r ≠ .rdi) (v : BitVec 64) (o : Nat) :
    (t.setReg r v).ea (fr o) = t.ea (fr o) := by
  simp only [ea_fr, RegUpd.gpr_setReg_of_ne (s := t) v (Ne.symm hr)]

theorem ea_setFlags (t : State) (a b c d : Option Bool) (m : MemOp) : (t.setFlags a b c d).ea m = t.ea m := rfl
theorem ea_arithFlags (t : State) {w : Nat} (x : BitVec w) (c o : Bool) (m : MemOp) :
    (arithFlags t x c o).ea m = t.ea m := rfl
theorem load64_setReg (t : State) (r : Reg) (v : BitVec 64) (a : Addr) : (t.setReg r v).load64 a = t.load64 a := rfl
theorem load64_setFlags (t : State) (a' b c d : Option Bool) (a : Addr) :
    (t.setFlags a' b c d).load64 a = t.load64 a := rfl
theorem load64_arithFlags (t : State) {w : Nat} (x : BitVec w) (c o : Bool) (a : Addr) :
    (arithFlags t x c o).load64 a = t.load64 a := rfl

/-- Limb `j` of lane `l` at the frame. -/
def lf (s : State) (j l : Nat) : BitVec 64 := sl s.mem (s.gpr .rdi) (XV + 32 * j + 8 * l) 64

/-- The first item of `f_h` (or `g_h`): the low word of limbs 0 to 2 in `r14`, limb 2 in `r12`. -/
theorem fh1_ok {s : State} (hF : FrameOk s) {l : Nat} (hl : l < 4) :
    WP isa (.block [.mov .r14 (.mem (xl 1 l)), .shift .shl .r14 30, .alu .or .r14 (.mem (xl 0 l)),
      .mov .r12 (.mem (xl 2 l)), .mov .r15 (.reg .r12), .shift .shl .r15 60, .alu .or .r14 (.reg .r15)]) s
      fun s' => s'.gpr .r14 = (lf s 1 l <<< 30 ||| lf s 0 l) ||| lf s 2 l <<< 60 ∧ s'.gpr .r12 = lf s 2 l ∧
        s'.mem = s.mem ∧ SFr [.r14, .r12, .r15] s s' := by
  have h30 : 1 ≤ 30 ∧ 30 ≤ 63 := by decide
  have h60 : 1 ≤ 60 ∧ 60 ≤ 63 := by decide
  unfold xl
  irun [load64_fr hF (o := XV + 32 * 1 + 8 * l) (by simp only [XV, FRAME]; omega),
    load64_fr hF (o := XV + 32 * 0 + 8 * l) (by simp only [XV, FRAME]; omega),
    load64_fr hF (o := XV + 32 * 2 + 8 * l) (by simp only [XV, FRAME]; omega), h30, h60, lf,
    RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags, ea_fr_setReg, ea_setFlags, ea_arithFlags,
    load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true]
  sfr


theorem store64_eq (t : State) (a : Addr) (v : BitVec 64) :
    t.store64 a v = if InRegions t.wr a 8 then some (setMem t (t.mem.writeW a v)) else none := rfl

/-- The second item of `f_h` (or `g_h`): bits 26 to 89 to slot `d`. -/
theorem fh2_ok {s : State} (hF : FrameOk s) {l d : Nat} (hl : l < 4) (hd : d + 8 ≤ FRAME) :
    WP isa (.block [.shift .shr .r12 4, .mov .r15 (.mem (xl 3 l)), .shift .shl .r15 26, .alu .or .r12 (.reg .r15),
      .shld .r12 .r14 38, .store (fr d) .r12]) s
      fun s' => s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 d)
          ((s.gpr .r12 >>> 4 ||| lf s 3 l <<< 26) <<< 38 ||| s.gpr .r14 >>> (64 - 38)) ∧
        SFr [.r12, .r15] s s' := by
  have h4 : 1 ≤ 4 ∧ 4 ≤ 63 := by decide
  have h26 : 1 ≤ 26 ∧ 26 ≤ 63 := by decide
  have h38 : 1 ≤ 38 ∧ 38 ≤ 63 := by decide
  have hw := fr_wr hF hd
  have ed := ea_fr s d
  unfold xl
  irun [load64_fr hF (o := XV + 32 * 3 + 8 * l) (by simp only [XV, FRAME]; omega), h4, h26, h38, lf, execShld,
    store64_eq, hw, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags, ea_fr_setReg,
    ea_setFlags, ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, RegUpd.wr_setReg,
    RegUpd.wr_setFlags, RegUpd.wr_arithFlags, mem_setMem, ne_eq, not_false_eq_true]
  refine ⟨by rw [ed], ?_⟩
  simp only [SFr, gpr_setMem, xmm_setMem, ymmHi_setMem, rd_setMem, wr_setMem]
  sfr

/-- The two items of `f_h` and of `g_h` are the first four of `side1b`. -/
def fhItem1 (l : Nat) : List Instr :=
  [.mov .r14 (.mem (xl 1 l)), .shift .shl .r14 30, .alu .or .r14 (.mem (xl 0 l)),
    .mov .r12 (.mem (xl 2 l)), .mov .r15 (.reg .r12), .shift .shl .r15 60, .alu .or .r14 (.reg .r15)]

def fhItem2 (l d : Nat) : List Instr :=
  [.shift .shr .r12 4, .mov .r15 (.mem (xl 3 l)), .shift .shl .r15 26, .alu .or .r12 (.reg .r15),
    .shld .r12 .r14 38, .store (fr d) .r12]

theorem side1b_take : side1b.take 4 = [fhItem1 0, fhItem2 0 FH, fhItem1 1, fhItem2 1 GH] := by decide

/-- After both items, with `r14` and `r12` kept between them, slot `d` holds `fhW` of the four limbs. -/
theorem fh_store {s : State} (hF : FrameOk s) {l d : Nat} (hl : l < 4) (hd : d + 8 ≤ FRAME)
    (h14 : s.gpr .r14 = (lf s 1 l <<< 30 ||| lf s 0 l) ||| lf s 2 l <<< 60) (hax : s.gpr .r12 = lf s 2 l) :
    WP isa (.block (fhItem2 l d)) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 d) (fhW (lf s 0 l) (lf s 1 l) (lf s 2 l) (lf s 3 l)) ∧
        SFr [.r12, .r15] s s' :=
  (fh2_ok hF hl hd).mono fun s' ⟨hm, hk⟩ => ⟨by rw [hm, h14, hax]; rfl, hk⟩

/-! ## The boundary's scalar part -/

/-- The rotation at the boundary. -/
def rotB : Rot := ⟨.rbx, .r8, [.rcx, .rdx, .rsi, .rax, .r11]⟩

/-- The first block of the boundary: `v₂`, `r₂` by rounding shifts, `A`, `B` kept in `r15`, `rax`, the
counter to `r11`. -/
theorem bnd1_ok (s : State) :
    WP isa (.block [.movImm64 .r12 0x200000000, .lea .r13 { base := .r9, index := some .r12 },
      .shift .sar .r13 34, .lea .r14 { base := .rbx, index := some .r12, scale := 2 }, .shift .sar .r14 35,
      .mov .r15 (.reg .r9), .mov .rax (.reg .rbx), .mov .r11 (.reg .r8)]) s fun s' =>
      s'.gpr .r13 = (s.gpr .r9 + 0x200000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 34 ∧
      s'.gpr .r14 = (s.gpr .rbx + 0x200000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 35 ∧
      s'.gpr .r15 = s.gpr .r9 ∧ s'.gpr .rax = s.gpr .rbx ∧ s'.gpr .r11 = s.gpr .r8 ∧ s'.mem = s.mem ∧
      SFr [.r12, .r13, .r14, .r15, .rax, .r11] s s' := by
  have h34 : 1 ≤ 34 ∧ 34 ≤ 63 := by decide
  have h35 : 1 ≤ 35 ∧ 35 ≤ 63 := by decide
  irun [h34, h35, State.ea, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

theorem imul_lo (a b : BitVec 64) : BitVec.ofInt 64 (a.toInt * b.toInt) = a * b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem sxm64 : BitVec.signExtend 64 (-64 : BitVec 32) = BitVec.ofInt 64 (-64) := by decide
theorem sxm128 : BitVec.signExtend 64 (-128 : BitVec 32) = BitVec.ofInt 64 (-128) := by decide

/-- The frame's slot `o` as a word. -/
abbrev fs (s : State) (o : Nat) : BitVec 64 := sl s.mem (s.gpr .rdi) o 64

/-- The next pass's `A`: `(A & -64) L + J₆₄ v₂`, its low 32 bits. -/
theorem bnd2_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .rcx (.mem (fr LL)), .alu .and .r9 (.imm (-64)), .imul .r9 .rcx,
      .mov .rdx (.mem (fr J64)), .imul .rdx .r13, .alu .add .r9 (.reg .rdx), .mov32 .r9 (.reg .r9)]) s fun s' =>
      s'.gpr .r9 = (((s.gpr .r9 &&& BitVec.ofInt 64 (-64)) * fs s LL + fs s J64 * s.gpr .r13).setWidth 32).setWidth 64 ∧
      s'.gpr .rcx = fs s LL ∧ s'.mem = s.mem ∧ SFr [.r9, .rcx, .rdx] s s' := by
  irun [load64_fr hF (o := LL) (by decide), load64_fr hF (o := J64) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- The next pass's `B`, before its mask: `(B & -128) L + J₁₂₈ r₂`. -/
theorem bnd3a_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .rbx (.reg .rax), .alu .and .rbx (.imm (-128)), .imul .rbx .rcx,
      .mov .rdx (.mem (fr J128)), .imul .rdx .r14, .alu .add .rbx (.reg .rdx)]) s fun s' =>
      s'.gpr .rbx = (s.gpr .rax &&& BitVec.ofInt 64 (-128)) * s.gpr .rcx + fs s J128 * s.gpr .r14 ∧
        s'.mem = s.mem ∧ SFr [.rbx, .rdx] s s' := by
  irun [load64_fr hF (o := J128) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- Then `& (2^33 - 1) | 2^60`. -/
theorem bnd3b_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.alu .and .rbx (.mem (fr MASK33)), .alu .or .rbx (.mem (fr C60))]) s fun s' =>
      s'.gpr .rbx = (s.gpr .rbx &&& fs s MASK33) ||| fs s C60 ∧ s'.mem = s.mem ∧ SFr [.rbx] s s' := by
  irun [load64_fr hF (o := MASK33) (by decide), load64_fr hF (o := C60) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `A >> 6` to `r12`, and `g₀ = (B >> 7) mod 2^26` to the frame. -/
theorem bnd4_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r12 (.reg .r9), .shift .shr .r12 6, .mov .rdx (.reg .rbx), .shift .shr .rdx 7,
      .alu32 .and .rdx (.imm 0x3ffffff), .store (fr G0) .rdx]) s fun s' =>
      s'.gpr .r12 = s.gpr .r9 >>> 6 ∧
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 G0)
        ((((s.gpr .rbx >>> 7).setWidth 32 &&& 0x3ffffff).setWidth 64)) ∧
      SFr [.r12, .rdx] s s' := by
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have h7 : 1 ≤ 7 ∧ 7 ≤ 63 := by decide
  have hw := fr_wr hF (o := G0) (k := 8) (by decide)
  have ed := ea_fr s G0
  irun [h6, h7, store64_eq, hw, execAlu32, gpr_setMem, RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags, mem_setMem,
    ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  refine ⟨by rw [ed], ?_⟩
  simp only [SFr, gpr_setMem, xmm_setMem, ymmHi_setMem, rd_setMem, wr_setMem]
  sfr

/-- `u₂ = sext₃₂((((A & -64) << 19) - g₀' v₂) f₀'⁻¹)`, with `g₀'` (`G0B`) to `rsi` and `f₀'⁻¹` to `rdx`. -/
theorem bnd5_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .rcx (.mem (fr G0B)), .mov .rsi (.reg .rcx), .imul .rcx .r13, .alu .and .r15 (.imm (-64)),
      .shift .shl .r15 19, .alu .sub .r15 (.reg .rcx), .mov .rdx (.mem (fr FIB)), .imul .r15 .rdx,
      .shift .shl .r15 32, .shift .sar .r15 32]) s fun s' =>
      s'.gpr .r15 = ((((s.gpr .r15 &&& BitVec.ofInt 64 (-64)) <<< 19 - fs s G0B * s.gpr .r13) * fs s FIB) <<< 32).sshiftRight 32 ∧
      s'.gpr .rsi = fs s G0B ∧ s'.gpr .rdx = fs s FIB ∧ s'.mem = s.mem ∧ SFr [.r15, .rcx, .rsi, .rdx] s s' := by
  have h19 : 1 ≤ 19 ∧ 19 ≤ 63 := by decide
  have h32 : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  irun [h19, h32, load64_fr hF (o := G0B) (by decide), load64_fr hF (o := FIB) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `q₂ = sext₃₂((((B & -128) << 18) - g₀' r₂) f₀'⁻¹)`. -/
theorem bnd6_ok (s : State) :
    WP isa (.block [.imul .rsi .r14, .alu .and .rax (.imm (-128)), .shift .shl .rax 18, .alu .sub .rax (.reg .rsi),
      .imul .rax .rdx, .shift .shl .rax 32, .shift .sar .rax 32]) s fun s' =>
      s'.gpr .rax = ((((s.gpr .rax &&& BitVec.ofInt 64 (-128)) <<< 18 - s.gpr .rsi * s.gpr .r14) * s.gpr .rdx) <<< 32).sshiftRight 32 ∧
      s'.mem = s.mem ∧ SFr [.rax, .rsi] s s' := by
  have h18 : 1 ≤ 18 ∧ 18 ≤ 63 := by decide
  have h32 : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  irun [h18, h32, ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

theorem boundaryScalar_eq : boundaryScalar rotB =
    ([.movImm64 .r12 0x200000000, .lea .r13 { base := .r9, index := some .r12 },
      .shift .sar .r13 34, .lea .r14 { base := .rbx, index := some .r12, scale := 2 }, .shift .sar .r14 35,
      .mov .r15 (.reg .r9), .mov .rax (.reg .rbx), .mov .r11 (.reg .r8)] : List Instr) ++
    (([.mov .rcx (.mem (fr LL)), .alu .and .r9 (.imm (-64)), .imul .r9 .rcx,
      .mov .rdx (.mem (fr J64)), .imul .rdx .r13, .alu .add .r9 (.reg .rdx), .mov32 .r9 (.reg .r9)] : List Instr) ++
    (([.mov .rbx (.reg .rax), .alu .and .rbx (.imm (-128)), .imul .rbx .rcx,
      .mov .rdx (.mem (fr J128)), .imul .rdx .r14, .alu .add .rbx (.reg .rdx)] : List Instr) ++
    (([.alu .and .rbx (.mem (fr MASK33)), .alu .or .rbx (.mem (fr C60))] : List Instr) ++
    (([.mov .r12 (.reg .r9), .shift .shr .r12 6, .mov .rdx (.reg .rbx), .shift .shr .rdx 7,
      .alu32 .and .rdx (.imm 0x3ffffff), .store (fr G0) .rdx] : List Instr) ++
    (([.mov .rcx (.mem (fr G0B)), .mov .rsi (.reg .rcx), .imul .rcx .r13, .alu .and .r15 (.imm (-64)),
      .shift .shl .r15 19, .alu .sub .r15 (.reg .rcx), .mov .rdx (.mem (fr FIB)), .imul .r15 .rdx,
      .shift .shl .r15 32, .shift .sar .r15 32] : List Instr) ++
    (([.imul .rsi .r14, .alu .and .rax (.imm (-128)), .shift .shl .rax 18, .alu .sub .rax (.reg .rsi),
      .imul .rax .rdx, .shift .shl .rax 32, .shift .sar .rax 32] : List Instr))))))) := by decide

/-- The registers the boundary's scalar part writes. -/
def bndRegs : List Reg := [.r9, .rbx, .rcx, .rdx, .rsi, .r11, .r12, .r13, .r14, .r15, .rax]

theorem SFr.trans {rs : List Reg} {s t u : State} (h : SFr rs s t) (h' : SFr rs t u) : SFr rs s u :=
  ⟨fun r hr => (h'.1 r hr).trans (h.1 r hr), h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

theorem SFr.mono {rs rs' : List Reg} {s t : State} (h : SFr rs s t) (hs : ∀ r ∈ rs, r ∈ rs') : SFr rs' s t :=
  ⟨fun r hr => h.1 r fun h' => hr (hs r h'), h.2⟩

/-- The boundary's scalar part: the next pass's `A`, `B`, `g₀`, and `u₂`, `q₂`, `v₂`, `r₂` for the matrix. -/
theorem bnd_ok {s : State} (hF : FrameOk s) :
    WP isa (.block (boundaryScalar rotB)) s fun s' =>
      let A := s.gpr .r9
      let B := s.gpr .rbx
      let v₂ := (A + 0x200000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 34
      let r₂ := (B + 0x200000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 35
      let A' := (((A &&& BitVec.ofInt 64 (-64)) * fs s LL + fs s J64 * v₂).setWidth 32).setWidth 64
      let B' := ((B &&& BitVec.ofInt 64 (-128)) * fs s LL + fs s J128 * r₂ &&& fs s MASK33) ||| fs s C60
      s'.gpr .r9 = A' ∧ s'.gpr .rbx = B' ∧ s'.gpr .r12 = A' >>> 6 ∧ s'.gpr .r13 = v₂ ∧ s'.gpr .r14 = r₂ ∧
      s'.gpr .r15 = ((((A &&& BitVec.ofInt 64 (-64)) <<< 19 - fs s G0B * v₂) * fs s FIB) <<< 32).sshiftRight 32 ∧
      s'.gpr .rax = ((((B &&& BitVec.ofInt 64 (-128)) <<< 18 - fs s G0B * r₂) * fs s FIB) <<< 32).sshiftRight 32 ∧
      s'.gpr .r11 = s.gpr .r8 ∧
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 G0) (((B' >>> 7).setWidth 32 &&& 0x3ffffff).setWidth 64) ∧
      SFr bndRegs s s' := by
  rw [boundaryScalar_eq]
  have sub : ∀ (rs : List Reg), (∀ r ∈ rs, r ∈ bndRegs) → ∀ {t u : State}, SFr rs t u → SFr bndRegs t u :=
    fun rs h _ _ k => k.mono h
  refine WP.block_append (WP.mono (bnd1_ok s) fun s1 ⟨a13, a14, a15, aax, abp, am, k1⟩ => ?_)
  have hF1 : FrameOk s1 := FrameOk.of_rdi hF (k1.1 .rdi (by decide)) k1.2.2.2.2
  have g1 : ∀ r, r ∉ [Reg.r12, .r13, .r14, .r15, .rax, .r11] → s1.gpr r = s.gpr r := k1.1
  refine WP.block_append (WP.mono (bnd2_ok hF1) fun s2 ⟨b9, bcx, bm, k2⟩ => ?_)
  have hF2 : FrameOk s2 := FrameOk.of_rdi hF1 (k2.1 .rdi (by decide)) k2.2.2.2.2
  refine WP.block_append (WP.mono (bnd3a_ok hF2) fun s3 ⟨c1, cm, k3⟩ => ?_)
  have hF3 : FrameOk s3 := FrameOk.of_rdi hF2 (k3.1 .rdi (by decide)) k3.2.2.2.2
  refine WP.block_append (WP.mono (bnd3b_ok hF3) fun s4 ⟨d1, dm, k4⟩ => ?_)
  have hF4 : FrameOk s4 := FrameOk.of_rdi hF3 (k4.1 .rdi (by decide)) k4.2.2.2.2
  refine WP.block_append (WP.mono (bnd4_ok hF4) fun s5 ⟨e12, em, k5⟩ => ?_)
  have hF5 : FrameOk s5 := FrameOk.of_rdi hF4 (k5.1 .rdi (by decide)) k5.2.2.2.2
  refine WP.block_append (WP.mono (bnd5_ok hF5) fun s6 ⟨f15, fsi, fdx, fm, k6⟩ => ?_)
  refine WP.mono (bnd6_ok s6) fun s7 ⟨gax, gm, k7⟩ => ?_
  have nm : ∀ (r : Reg) (l : List Reg), r ∉ l → ∀ {t u : State}, SFr l t u → u.gpr r = t.gpr r :=
    fun r l h _ _ k => k.1 r h
  have sp : s5.gpr .rdi = s.gpr .rdi := by
    rw [nm .rdi _ (by decide) k5, nm .rdi _ (by decide) k4, nm .rdi _ (by decide) k3, nm .rdi _ (by decide) k2,
      nm .rdi _ (by decide) k1]
  have m4 : s4.mem = s.mem := by rw [dm, cm, bm, am]
  have sp4 : s4.gpr .rdi = s.gpr .rdi := by
    rw [nm .rdi _ (by decide) k4, nm .rdi _ (by decide) k3, nm .rdi _ (by decide) k2, nm .rdi _ (by decide) k1]
  have fs4 : ∀ o, fs s4 o = fs s o := fun o => by simp only [fs, m4, sp4]
  have fs1 : ∀ o, fs s1 o = fs s o := fun o => by simp only [fs, am, nm .rdi _ (by decide) k1]
  have fs2 : ∀ o, fs s2 o = fs s o := fun o => by
    simp only [fs, bm, am, nm .rdi _ (by decide) k2, nm .rdi _ (by decide) k1]
  have fs3 : ∀ o, fs s3 o = fs s o := fun o => by
    simp only [fs, cm, bm, am, nm .rdi _ (by decide) k3, nm .rdi _ (by decide) k2, nm .rdi _ (by decide) k1]
  have fs5 : ∀ o, o + 8 ≤ G0 ∨ G0 + 8 ≤ o → o < 2 ^ 32 → fs s5 o = fs s o := fun o h h' => by
    simp only [fs, em, sp, m4, sp4]
    exact sl_write _ _ _ (by decide) (by omega) (by simp only [G0]; omega) (by omega)
  -- the values, register by register, back to `s`
  have r9_4 : s4.gpr .r9 = (((s.gpr .r9 &&& BitVec.ofInt 64 (-64)) * fs s LL +
      fs s J64 * (s.gpr .r9 + 0x200000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 34).setWidth 32).setWidth 64 := by
    rw [nm .r9 _ (by decide) k4, nm .r9 _ (by decide) k3, b9, nm .r9 _ (by decide) k1, fs1, fs1, a13]
  have rbx4 : s4.gpr .rbx = ((s.gpr .rbx &&& BitVec.ofInt 64 (-128)) * fs s LL + fs s J128 *
      (s.gpr .rbx + 0x200000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 35 &&& fs s MASK33) |||
      fs s C60 := by
    rw [d1, c1, fs3, fs3, fs2, nm .rax _ (by decide) k2, aax, bcx, fs1, nm .r14 _ (by decide) k2, a14]
  have r13_5 : s5.gpr .r13 = (s.gpr .r9 + 0x200000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 34 := by
    rw [nm .r13 _ (by decide) k5, nm .r13 _ (by decide) k4, nm .r13 _ (by decide) k3, nm .r13 _ (by decide) k2, a13]
  have r14_6 : s6.gpr .r14 = (s.gpr .rbx + 0x200000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 35 := by
    rw [nm .r14 _ (by decide) k6, nm .r14 _ (by decide) k5, nm .r14 _ (by decide) k4, nm .r14 _ (by decide) k3,
      nm .r14 _ (by decide) k2, a14]
  have fG : fs s5 G0B = fs s G0B := fs5 G0B (.inr (by decide)) (by decide)
  have fI : fs s5 FIB = fs s FIB := fs5 FIB (.inr (by decide)) (by decide)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nm .r9 _ (by decide) k7, nm .r9 _ (by decide) k6, nm .r9 _ (by decide) k5, r9_4]
  · rw [nm .rbx _ (by decide) k7, nm .rbx _ (by decide) k6, nm .rbx _ (by decide) k5, rbx4]
  · rw [nm .r12 _ (by decide) k7, nm .r12 _ (by decide) k6, e12, r9_4]
  · rw [nm .r13 _ (by decide) k7, nm .r13 _ (by decide) k6, r13_5]
  · rw [nm .r14 _ (by decide) k7, r14_6]
  · rw [nm .r15 _ (by decide) k7, f15, fG, fI, r13_5, nm .r15 _ (by decide) k5, nm .r15 _ (by decide) k4,
      nm .r15 _ (by decide) k3, nm .r15 _ (by decide) k2, a15]
  · rw [gax, fsi, fdx, fG, fI, r14_6, nm .rax _ (by decide) k6, nm .rax _ (by decide) k5, nm .rax _ (by decide) k4,
      nm .rax _ (by decide) k3, nm .rax _ (by decide) k2, aax]
  · rw [nm .r11 _ (by decide) k7, nm .r11 _ (by decide) k6, nm .r11 _ (by decide) k5, nm .r11 _ (by decide) k4,
      nm .r11 _ (by decide) k3, nm .r11 _ (by decide) k2, abp]
  · rw [gm, fm, em, sp4, m4, rbx4]
  · exact (sub _ (by decide) k1).trans ((sub _ (by decide) k2).trans ((sub _ (by decide) k3).trans
      ((sub _ (by decide) k4).trans ((sub _ (by decide) k5).trans ((sub _ (by decide) k6).trans
      (sub _ (by decide) k7))))))

/-! ## The hand-over -/

/-- The rotation after the first group. -/
def rotH : Rot := ⟨.r11, .rdx, [.rcx, .rsi, .rbx, .rax, .r8]⟩

/-- `v₁`, `r₁` by rounding shifts. -/
theorem ho1_ok (s : State) :
    WP isa (.block [.movImm64 .r12 0x100000000, .lea .r13 { base := .r9, index := some .r12 }, .shift .sar .r13 33,
      .lea .r14 { base := .r11, index := some .r12, scale := 2 }, .shift .sar .r14 34]) s fun s' =>
      s'.gpr .r13 = (s.gpr .r9 + 0x100000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 33 ∧
      s'.gpr .r14 = (s.gpr .r11 + 0x100000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 34 ∧
      s'.mem = s.mem ∧ SFr [.r12, .r13, .r14] s s' := by
  have h33 : 1 ≤ 33 ∧ 33 ≤ 63 := by decide
  have h34 : 1 ≤ 34 ∧ 34 ≤ 63 := by decide
  irun [h33, h34, State.ea, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- The second group's `A`: `(A + γ₆₄ v₁) & (2^31 - 64)`. -/
theorem ho3_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r15 (.mem (fr GAM64)), .imul .r15 .r13, .alu .add .r15 (.reg .r9),
      .alu32 .and .r15 (.imm 0x7fffffc0)]) s fun s' =>
      s'.gpr .r15 = ((fs s GAM64 * s.gpr .r13 + s.gpr .r9).setWidth 32 &&& 0x7fffffc0).setWidth 64 ∧
      s'.mem = s.mem ∧ SFr [.r15] s s' := by
  irun [load64_fr hF (o := GAM64) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- The second group's `B` before its marker: `(B + γ₁₂₈ r₁) & (2^32 - 128)`. -/
theorem ho4_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r12 (.mem (fr GAM128)), .imul .r12 .r14, .alu .add .r12 (.reg .r11),
      .alu32 .and .r12 (.imm 0xffffff80)]) s fun s' =>
      s'.gpr .r12 = ((fs s GAM128 * s.gpr .r14 + s.gpr .r11).setWidth 32 &&& 0xffffff80).setWidth 64 ∧
      s'.mem = s.mem ∧ SFr [.r12] s s' := by
  irun [load64_fr hF (o := GAM128) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- The first group's `A`, `B` to the frame. -/
theorem ho2_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.store (fr AOLD) .r9, .store (fr BOLD) .r11]) s fun s' =>
      s'.mem = (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 AOLD) (s.gpr .r9)).writeW
        (s.gpr .rdi + BitVec.ofNat 64 BOLD) (s.gpr .r11) ∧ SFr [] s s' := by
  have hw1 := fr_wr hF (o := AOLD) (k := 8) (by decide)
  have hw2 := fr_wr hF (o := BOLD) (k := 8) (by decide)
  have e1 := ea_fr s AOLD
  have e2 := ea_fr s BOLD
  irun [store64_eq, hw1, hw2, gpr_setMem, wr_setMem, mem_setMem, ea_eq (gpr_setMem _ _)]
  refine ⟨by rw [e1, e2], ?_⟩
  exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- The second group's `A` and `B` (with its marker), `A >> 6` and `g₀ = B >> 7` (to the frame). -/
theorem ho5_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r9 (.reg .r15), .mov .rcx (.reg .r12), .alu .or .rcx (.mem (fr C60)),
      .shift .shr .r15 6, .shift .shr .r12 7, .store (fr G0B) .r12]) s fun s' =>
      s'.gpr .r9 = s.gpr .r15 ∧ s'.gpr .rcx = s.gpr .r12 ||| fs s C60 ∧ s'.gpr .r15 = s.gpr .r15 >>> 6 ∧
      s'.gpr .r12 = s.gpr .r12 >>> 7 ∧
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 G0B) (s.gpr .r12 >>> 7) ∧
      SFr [.r9, .rcx, .r15, .r12] s s' := by
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have h7 : 1 ≤ 7 ∧ 7 ≤ 63 := by decide
  have hw := fr_wr hF (o := G0B) (k := 8) (by decide)
  have ed := ea_fr s G0B
  irun [h6, h7, load64_fr hF (o := C60) (by decide), store64_eq, hw, gpr_setMem, RegUpd.wr_setReg,
    RegUpd.wr_setFlags, RegUpd.wr_arithFlags, mem_setMem, ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  refine ⟨by rw [ed], ?_⟩
  simp only [SFr, gpr_setMem, xmm_setMem, ymmHi_setMem, rd_setMem, wr_setMem]
  sfr

theorem handover_eq : (handover rotH).1 =
    ([.movImm64 .r12 0x100000000, .lea .r13 { base := .r9, index := some .r12 }, .shift .sar .r13 33,
      .lea .r14 { base := .r11, index := some .r12, scale := 2 }, .shift .sar .r14 34] : List Instr) ++
    (([.store (fr AOLD) .r9, .store (fr BOLD) .r11] : List Instr) ++
    (([.mov .r15 (.mem (fr GAM64)), .imul .r15 .r13, .alu .add .r15 (.reg .r9),
      .alu32 .and .r15 (.imm 0x7fffffc0)] : List Instr) ++
    (([.mov .r12 (.mem (fr GAM128)), .imul .r12 .r14, .alu .add .r12 (.reg .r11),
      .alu32 .and .r12 (.imm 0xffffff80)] : List Instr) ++
    ([.mov .r9 (.reg .r15), .mov .rcx (.reg .r12), .alu .or .rcx (.mem (fr C60)),
      .shift .shr .r15 6, .shift .shr .r12 7, .store (fr G0B) .r12] : List Instr)))) := by decide

/-- The registers the hand-over writes. -/
def hoRegs : List Reg := [.r9, .rcx, .r12, .r13, .r14, .r15]

/-- The hand-over: `v₁`, `r₁`, the first group's `A`, `B` to the frame, the second group's `A`, `B`, and `g₀`. -/
theorem ho_ok {s : State} (hF : FrameOk s) :
    WP isa (.block (handover rotH).1) s fun s' =>
      let A := s.gpr .r9
      let B := s.gpr .r11
      let v₁ := (A + 0x100000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 33
      let r₁ := (B + 0x100000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 34
      let A' := ((fs s GAM64 * v₁ + A).setWidth 32 &&& 0x7fffffc0).setWidth 64
      let B' := ((fs s GAM128 * r₁ + B).setWidth 32 &&& 0xffffff80).setWidth 64
      s'.gpr .r9 = A' ∧ s'.gpr .rcx = B' ||| fs s C60 ∧ s'.gpr .r15 = A' >>> 6 ∧ s'.gpr .r12 = B' >>> 7 ∧
      s'.gpr .r13 = v₁ ∧ s'.gpr .r14 = r₁ ∧
      s'.mem = ((s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 AOLD) A).writeW (s.gpr .rdi + BitVec.ofNat 64 BOLD) B).writeW
        (s.gpr .rdi + BitVec.ofNat 64 G0B) (B' >>> 7) ∧
      SFr hoRegs s s' := by
  rw [handover_eq]
  have nm : ∀ (r : Reg) (l : List Reg), r ∉ l → ∀ {t u : State}, SFr l t u → u.gpr r = t.gpr r :=
    fun r l h _ _ k => k.1 r h
  have sub : ∀ (rs : List Reg), (∀ r ∈ rs, r ∈ hoRegs) → ∀ {t u : State}, SFr rs t u → SFr hoRegs t u :=
    fun rs h _ _ k => k.mono h
  refine WP.block_append (WP.mono (ho1_ok s) fun s1 ⟨a13, a14, am, k1⟩ => ?_)
  have hF1 : FrameOk s1 := FrameOk.of_rdi hF (k1.1 .rdi (by decide)) k1.2.2.2.2
  refine WP.block_append (WP.mono (ho2_ok hF1) fun s2 ⟨bm, k2⟩ => ?_)
  have hF2 : FrameOk s2 := FrameOk.of_rdi hF1 (k2.1 .rdi (by decide)) k2.2.2.2.2
  refine WP.block_append (WP.mono (ho3_ok hF2) fun s3 ⟨c15, cm, k3⟩ => ?_)
  have hF3 : FrameOk s3 := FrameOk.of_rdi hF2 (k3.1 .rdi (by decide)) k3.2.2.2.2
  refine WP.block_append (WP.mono (ho4_ok hF3) fun s4 ⟨d12, dm, k4⟩ => ?_)
  have hF4 : FrameOk s4 := FrameOk.of_rdi hF3 (k4.1 .rdi (by decide)) k4.2.2.2.2
  refine WP.mono (ho5_ok hF4) fun s5 ⟨e9, e11, e15, e12, em, k5⟩ => ?_
  have sp1 : s1.gpr .rdi = s.gpr .rdi := nm .rdi _ (by decide) k1
  have sp2 : s2.gpr .rdi = s.gpr .rdi := (nm .rdi _ (by decide) k2).trans sp1
  have sp3 : s3.gpr .rdi = s.gpr .rdi := (nm .rdi _ (by decide) k3).trans sp2
  have sp4 : s4.gpr .rdi = s.gpr .rdi := (nm .rdi _ (by decide) k4).trans sp3
  have m2 : s2.mem = (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 AOLD) (s.gpr .r9)).writeW
      (s.gpr .rdi + BitVec.ofNat 64 BOLD) (s.gpr .r11) := by
    rw [bm, am, sp1, nm .r9 _ (by decide) k1, nm .r11 _ (by decide) k1]
  have fs2 : ∀ o, o + 8 ≤ AOLD ∨ BOLD + 8 ≤ o → o < 2 ^ 32 → fs s2 o = fs s o := fun o h h' => by
    simp only [fs, m2, sp2]
    rw [sl_write _ _ _ (by decide) (by omega) (by simp only [BOLD]; omega) (by simp only [AOLD, BOLD] at h ⊢; omega),
      sl_write _ _ _ (by decide) (by omega) (by simp only [AOLD]; omega) (by simp only [AOLD, BOLD] at h ⊢; omega)]
  have fs3 : ∀ o, fs s3 o = fs s2 o := fun o => by simp only [fs, cm, nm .rdi _ (by decide) k3]
  have fs4 : ∀ o, fs s4 o = fs s2 o := fun o => by simp only [fs, dm, cm, nm .rdi _ (by decide) k4,
    nm .rdi _ (by decide) k3]
  have r13 : s3.gpr .r13 = (s.gpr .r9 + 0x100000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 33 := by
    rw [nm .r13 _ (by decide) k3, nm .r13 _ (by decide) k2, a13]
  have r14 : s4.gpr .r14 = (s.gpr .r11 + 0x100000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 34 := by
    rw [nm .r14 _ (by decide) k4, nm .r14 _ (by decide) k3, nm .r14 _ (by decide) k2, a14]
  have r15 : s4.gpr .r15 = ((fs s GAM64 * (s.gpr .r9 + 0x100000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 33
      + s.gpr .r9).setWidth 32 &&& 0x7fffffc0).setWidth 64 := by
    rw [nm .r15 _ (by decide) k4, c15, nm .r13 _ (by decide) k2, a13, fs2 _ (.inl (by decide)) (by decide),
      nm .r9 _ (by decide) k2, nm .r9 _ (by decide) k1]
  have r12 : s4.gpr .r12 = ((fs s GAM128 * (s.gpr .r11 + 0x100000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 34
      + s.gpr .r11).setWidth 32 &&& 0xffffff80).setWidth 64 := by
    rw [d12, fs3, fs2 _ (.inl (by decide)) (by decide), nm .r14 _ (by decide) k3, nm .r14 _ (by decide) k2, a14,
      nm .r11 _ (by decide) k3, nm .r11 _ (by decide) k2, nm .r11 _ (by decide) k1]
  dsimp only
  refine ⟨by rw [e9, r15], by rw [e11, r12, fs4, fs2 _ (.inr (by decide)) (by decide)], by rw [e15, r15],
    by rw [e12, r12], ?_, ?_, ?_, ?_⟩
  · rw [nm .r13 _ (by decide) k5, nm .r13 _ (by decide) k4, r13]
  · rw [nm .r14 _ (by decide) k5, r14]
  · rw [em, dm, cm, m2, sp4, r12]
  · exact (sub _ (by decide) k1).trans ((sub _ (by decide) k2).trans ((sub _ (by decide) k3).trans
      ((sub _ (by decide) k4).trans (sub _ (by decide) k5))))

/-! ## The second group's side work -/

/-- `sext₃₂`, as `shl 32; sar 32` computes it. -/
abbrev sx (x : BitVec 64) : BitVec 64 := (x <<< 32).sshiftRight 32

/-- A word to the frame. -/
theorem st_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) (r : Reg) :
    WP isa (.block [.store (fr o) r]) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) (s.gpr r) ∧ SFr [] s s' := by
  have hw := fr_wr hF ho
  have e := ea_fr s o
  irun [store64_eq, hw, gpr_setMem, mem_setMem]
  exact ⟨by rw [e], fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- `(A & -64) 2^20 - g₀ v₁`, from `v₁` in `r13`. -/
theorem u1a_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r12 (.mem (fr G0)), .imul .r13 .r12, .mov .r12 (.mem (fr AOLD)), .alu .and .r12 (.imm (-64)),
      .shift .shl .r12 20, .alu .sub .r12 (.reg .r13)]) s fun s' =>
      s'.gpr .r12 = (fs s AOLD &&& BitVec.ofInt 64 (-64)) <<< 20 - s.gpr .r13 * fs s G0 ∧ s'.mem = s.mem ∧
        SFr [.r13, .r12] s s' := by
  have h20 : 1 ≤ 20 ∧ 20 ≤ 63 := by decide
  irun [h20, load64_fr hF (o := G0) (by decide), load64_fr hF (o := AOLD) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `(B & -128) 2^19 - g₀ r₁`, from `r₁` in `r14`. -/
theorem q1a_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r12 (.mem (fr G0)), .imul .r14 .r12, .mov .r12 (.mem (fr BOLD)), .alu .and .r12 (.imm (-128)),
      .shift .shl .r12 19, .alu .sub .r12 (.reg .r14)]) s fun s' =>
      s'.gpr .r12 = (fs s BOLD &&& BitVec.ofInt 64 (-128)) <<< 19 - s.gpr .r14 * fs s G0 ∧ s'.mem = s.mem ∧
        SFr [.r14, .r12] s s' := by
  have h19 : 1 ≤ 19 ∧ 19 ≤ 63 := by decide
  irun [h19, load64_fr hF (o := G0) (by decide), load64_fr hF (o := BOLD) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- Then `u₁` (or `q₁`) `= sext₃₂(r12 f₀⁻¹)` to slot `d`. -/
theorem u1b_ok {s : State} (hF : FrameOk s) {d : Nat} (hd : d + 8 ≤ FRAME) :
    WP isa (.block [.mov .r13 (.mem (fr FI)), .imul .r12 .r13, .shift .shl .r12 32, .shift .sar .r12 32,
      .store (fr d) .r12]) s fun s' =>
      s'.gpr .r12 = sx (s.gpr .r12 * fs s FI) ∧
      s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 d) (sx (s.gpr .r12 * fs s FI)) ∧ SFr [.r13, .r12] s s' := by
  have h32 : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  have hw := fr_wr hF hd
  have ed := ea_fr s d
  irun [h32, load64_fr hF (o := FI) (by decide), store64_eq, hw, gpr_setMem, RegUpd.wr_setReg,
    RegUpd.wr_setFlags, RegUpd.wr_arithFlags, mem_setMem, sx, ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  refine ⟨by rw [ed], ?_⟩
  simp only [SFr, gpr_setMem, xmm_setMem, ymmHi_setMem, rd_setMem, wr_setMem]
  sfr

/-- `(A >> 6) - v₁ 2^27`, the start of `f₁ >> 25` (with `h`, from `A` and `v₁` at the frame). -/
theorem ka_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r12 (.mem (fr AOLD)), .shift .sar .r12 6, .mov .r14 (.mem (fr V1)), .shift .shl .r14 27,
      .alu .sub .r12 (.reg .r14)]) s fun s' =>
      s'.gpr .r12 = (fs s AOLD).sshiftRight 6 - fs s V1 <<< 27 ∧ s'.mem = s.mem ∧ SFr [.r12, .r14] s s' := by
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have h27 : 1 ≤ 27 ∧ 27 ≤ 63 := by decide
  irun [h6, h27, load64_fr hF (o := AOLD) (by decide), load64_fr hF (o := V1) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `(r12 + u₁ f_h + v₁ g_h) >> 25`: bits 25 … of `f₁` (the hand-over's `h`). -/
theorem kb_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r14 (.mem (fr U1)), .mov .r15 (.mem (fr FH)), .imul .r14 .r15, .alu .add .r12 (.reg .r14),
      .mov .r14 (.mem (fr V1)), .mov .r15 (.mem (fr GH)), .imul .r14 .r15, .alu .add .r12 (.reg .r14),
      .shift .sar .r12 25]) s fun s' =>
      s'.gpr .r12 = (s.gpr .r12 + fs s U1 * fs s FH + fs s V1 * fs s GH).sshiftRight 25 ∧ s'.mem = s.mem ∧
        SFr [.r12, .r14, .r15] s s' := by
  have h25 : 1 ≤ 25 ∧ 25 ≤ 63 := by decide
  irun [h25, load64_fr hF (o := U1) (by decide), load64_fr hF (o := FH) (by decide),
    load64_fr hF (o := V1) (by decide), load64_fr hF (o := GH) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `K = h f₀'⁻¹` (with `f₀'⁻¹` in `r13`), and `L = 1 + 2^25 K` to the frame. -/
theorem kc1_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.imul .r12 .r13, .mov .r14 (.reg .r12), .shift .shl .r14 25, .inc .r14, .store (fr LL) .r14]) s
      fun s' => s'.gpr .r12 = s.gpr .r12 * s.gpr .r13 ∧
        s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 LL) ((s.gpr .r12 * s.gpr .r13) <<< 25 + 1) ∧
        SFr [.r12, .r14] s s' := by
  have h25 : 1 ≤ 25 ∧ 25 ≤ 63 := by decide
  have hw := fr_wr hF (o := LL) (k := 8) (by decide)
  have ed := ea_fr s LL
  irun [h25, store64_eq, hw, gpr_setMem, RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags, mem_setMem,
    ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  refine ⟨by rw [ed], ?_⟩
  simp only [SFr, gpr_setMem, xmm_setMem, ymmHi_setMem, rd_setMem, wr_setMem]
  sfr

/-- `g₀' K` to `r14`. -/
theorem kc2_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r14 (.mem (fr G0B)), .imul .r14 .r12]) s fun s' =>
      s'.gpr .r14 = fs s G0B * s.gpr .r12 ∧ s'.mem = s.mem ∧ SFr [.r14] s s' := by
  irun [load64_fr hF (o := G0B) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `(B >> 7) - r₁ 2^27`. -/
theorem kd_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r15 (.mem (fr BOLD)), .shift .sar .r15 7, .mov .r13 (.mem (fr R1)), .shift .shl .r13 27,
      .alu .sub .r15 (.reg .r13)]) s fun s' =>
      s'.gpr .r15 = (fs s BOLD).sshiftRight 7 - fs s R1 <<< 27 ∧ s'.mem = s.mem ∧ SFr [.r15, .r13] s s' := by
  have h7 : 1 ≤ 7 ∧ 7 ≤ 63 := by decide
  have h27 : 1 ≤ 27 ∧ 27 ≤ 63 := by decide
  irun [h7, h27, load64_fr hF (o := BOLD) (by decide), load64_fr hF (o := R1) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `(r15 + q₁ f_h + r₁ g_h) >> 25`: bits 25 … of `g₁`. -/
theorem ke_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r12 (.mem (fr Q1)), .mov .r13 (.mem (fr FH)), .imul .r12 .r13, .alu .add .r15 (.reg .r12),
      .mov .r12 (.mem (fr R1)), .mov .r13 (.mem (fr GH)), .imul .r12 .r13, .alu .add .r15 (.reg .r12),
      .shift .sar .r15 25]) s fun s' =>
      s'.gpr .r15 = (s.gpr .r15 + fs s Q1 * fs s FH + fs s R1 * fs s GH).sshiftRight 25 ∧ s'.mem = s.mem ∧
        SFr [.r15, .r12, .r13] s s' := by
  have h25 : 1 ≤ 25 ∧ 25 ≤ 63 := by decide
  irun [h25, load64_fr hF (o := Q1) (by decide), load64_fr hF (o := FH) (by decide),
    load64_fr hF (o := R1) (by decide), load64_fr hF (o := GH) (by decide), ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- `J = r15 - r14`, `64 J` and `128 J` to the frame. -/
theorem kf_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.alu .sub .r15 (.reg .r14), .shift .shl .r15 6, .store (fr J64) .r15, .alu .add .r15 (.reg .r15),
      .store (fr J128) .r15]) s fun s' =>
      s'.mem = (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 J64) ((s.gpr .r15 - s.gpr .r14) <<< 6)).writeW
        (s.gpr .rdi + BitVec.ofNat 64 J128) ((s.gpr .r15 - s.gpr .r14) <<< 6 + (s.gpr .r15 - s.gpr .r14) <<< 6) ∧
      SFr [.r15] s s' := by
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have hw1 := fr_wr hF (o := J64) (k := 8) (by decide)
  have hw2 := fr_wr hF (o := J128) (k := 8) (by decide)
  have e1 := ea_fr s J64
  have e2 := ea_fr s J128
  irun [h6, store64_eq, hw1, hw2, gpr_setMem, RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags,
    mem_setMem, wr_setMem, ea_eq (gpr_setMem _ _), RegUpd.gpr_setReg, ea_fr_setReg, ea_setFlags,
    ea_arithFlags, load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true, fs, execImul,
    imul_lo, sxm64, sxm128, execAlu32, execInc, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  refine ⟨by rw [e1, e2], ?_⟩
  simp only [SFr, gpr_setMem, xmm_setMem, ymmHi_setMem, rd_setMem, wr_setMem]
  sfr

/-! ## The finish: from `d`'s words, `vg_inv6_ifma`'s end -/

/-- The end: the registers restored, `rdi` back at the working space. -/
def endc (C : Cfg) : List Instr :=
  [.mov .rbx (.mem (fr SAV)), .mov .r12 (.mem (fr (SAV + 8))),
    .mov .r13 (.mem (fr (SAV + 16))), .mov .r15 (.mem (fr (SAV + 24))),
    .alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb)), .vop .vzeroupper]

/-- The finish: the last update, `d`'s limbs into seven words, the words' end that `vg_inv6_ifma`
shares (`Inv52.tail_ok`, `f`'s low limb at `XV`), and the end. -/
theorem finish_eq (C : Cfg) : finish C =
    ((List.range 14).flatMap piece ++ ((List.range 7).map (fun i => (.alu32 .xor (w i) (.reg (w i)) : Instr)) ++
      (List.range 13).flatMap fun j => (List.range 7).flatMap (limbToWord j))) ++
    ((Inv52.ngcAt (fr XV) ++ (Inv52.a32 C ++ (Inv52.rdc C ++ Inv52.csc C))) ++ endc C) := by
  simp only [finish, endc, Inv52.ngcAt, Inv52.a32, Inv52.rdc, Inv52.csc, List.append_assoc]

theorem sub_fb {f : Nat} (h : f < 2 ^ 31) : (BitVec.ofNat 32 f).signExtend 64 = BitVec.ofNat 64 f :=
  Inv52.sx_fb h

/-- The end: the callee-saved registers from the frame, `rdi` back by `fb`. -/
theorem endc_ok (C : Cfg) {s : State} (hF : FrameOk s) (hfb : C.fb < 2 ^ 31) :
    WP isa (.block (endc C)) s fun t =>
      t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      Inv52.GKeep [.rbx, .r12, .r13, .r15, .rdi] s t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  irun [endc, load64_fr hF (o := SAV) (by decide), load64_fr hF (o := SAV + 8) (by decide),
    load64_fr hF (o := SAV + 16) (by decide), load64_fr hF (o := SAV + 24) (by decide), ea_fr_setReg,
    load64_setReg, ne_eq, not_false_eq_true, VOp.exec]
  refine ⟨by rw [sub_fb hfb], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h1, h2, h3, h4, h5, ↓reduceIte]

end VG.Proof.Weierstrass.X86_64.Inv30
