module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Piece
public import VerifiedGarbage.Proof.X25519.X86_64.Step
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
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
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans)

theorem load64_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 8 ≤ FRAME) :
    s.load64 (s.ea (fr o)) = some (sl s.mem (s.gpr .rsp) o 64) := by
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
      s'.gpr r = s.gpr r + (if op = .shl then sl s.mem (s.gpr .rsp) o 64 <<< n else sl s.mem (s.gpr .rsp) o 64 >>> n) ∧
      Keeps [.rax, r] s s' := by
  rcases hop with rfl | rfl
  · irun [load64_fr hF ho, hn, hr]
    keeps2
  · irun [load64_fr hF ho, hn, hr]
    keeps2

/-- A limb added into `r`. -/
theorem ltw0_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax) :
    WP isa (.block [.mov .rax (.mem (fr o)), .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + sl s.mem (s.gpr .rsp) o 64 ∧ Keeps [.rax, r] s s' := by
  irun [load64_fr hF ho, hr]
  keeps2

/-- The top limb sign-extended from its low 32 bits, shifted, added into `r`. -/
theorem ltwT_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax)
    (op : ShiftOp) (hop : op = .shl ∨ op = .sar) {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63) :
    WP isa (.block [.mov .rax (.mem (fr o)), .shift .shl .rax 32, .shift .sar .rax 32, .shift op .rax n,
      .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + (if op = .shl then (sl s.mem (s.gpr .rsp) o 64 <<< 32).sshiftRight 32 <<< n
        else ((sl s.mem (s.gpr .rsp) o 64 <<< 32).sshiftRight 32).sshiftRight n) ∧
      Keeps [.rax, r] s s' := by
  have h32 : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  rcases hop with rfl | rfl
  · irun [load64_fr hF ho, hn, h32, hr]
    keeps2
  · irun [load64_fr hF ho, hn, h32, hr]
    keeps2

theorem FrameOk.of_rsp {s t : State} (h : FrameOk s) (hg : t.gpr .rsp = s.gpr .rsp) (hw : t.wr = s.wr) :
    FrameOk t := by
  unfold FrameOk; rw [hw, hg]; exact h

theorem w_ne_rax : ∀ i, i < 7 → w i ≠ .rax := by decide

set_option linter.unusedSimpArgs false in
/-- One block of the limbs into words: `wpiece` of limb `j` (its lane-2 word at the frame) added into word `i`. -/
theorem ltw_ok {s : State} (hF : FrameOk s) {j i : Nat} (hj : j < 13) (hi : i < 7) :
    WP isa (.block (limbToWord j i)) s fun s' =>
      s'.gpr (w i) = s.gpr (w i) + wpiece (sl s.mem (s.gpr .rsp) (XV + 32 * j + 8 * 2) 64) j i ∧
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
    (ha : ∀ j', sl s.mem (s.gpr .rsp) (XV + 32 * j' + 8 * 2) 64 = a j') :
    ∀ k, k ≤ 7 → WP isa (.block ((List.range k).flatMap (limbToWord j))) s fun s' =>
      (∀ i, i < 7 → s'.gpr (w i) = if i < k then s.gpr (w i) + wpiece (a j) j i else s.gpr (w i)) ∧
      Keeps ltwRegs s s'
  | 0, _ => WP.block_nil ⟨fun _ _ => by rw [ite_eq_right (Nat.not_lt_zero _)], fun _ _ => rfl, rfl, rfl, rfl⟩
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply WP.block_append
    refine (ltwRow_ok hF hj a ha k (by omega)).mono fun s1 ⟨h1, k1⟩ => ?_
    have hF1 : FrameOk s1 := hF.of_rsp (k1.1 .rsp (by decide)) k1.2.2.2
    refine (ltw_ok hF1 hj (i := k) (by omega)).mono fun s2 ⟨h2, k2⟩ => ⟨fun i hi => ?_, ?_⟩
    · rw [show s1.mem = s.mem from k1.2.1, show s1.gpr .rsp = s.gpr .rsp from k1.1 .rsp (by decide), ha] at h2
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
    (ha : ∀ j', sl s.mem (s.gpr .rsp) (XV + 32 * j' + 8 * 2) 64 = a j') :
    ∀ n, n ≤ 13 → WP isa (.block ((List.range n).flatMap fun j => (List.range 7).flatMap (limbToWord j))) s
      fun s' => (∀ i, i < 7 → s'.gpr (w i) = s.gpr (w i) + wordUpTo a i n) ∧ Keeps ltwRegs s s'
  | 0, _ => WP.block_nil ⟨fun _ _ => (BitVec.add_zero _).symm, fun _ _ => rfl, rfl, rfl, rfl⟩
  | n + 1, hn => by
    rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    apply WP.block_append
    refine (ltws_ok hF a ha n (by omega)).mono fun s1 ⟨h1, k1⟩ => ?_
    have hF1 : FrameOk s1 := hF.of_rsp (k1.1 .rsp (by decide)) k1.2.2.2
    have ha1 : ∀ j', sl s1.mem (s1.gpr .rsp) (XV + 32 * j' + 8 * 2) 64 = a j' := fun j' => by
      rw [k1.2.1, k1.1 .rsp (by decide)]; exact ha j'
    refine (ltwRow_ok hF1 (j := n) (by omega) a ha1 7 (le_refl _)).mono fun s2 ⟨h2, k2⟩ =>
      ⟨fun i hi => ?_, k1.trans k2⟩
    rw [h2 i hi, ite_eq_left hi, h1 i hi, wordUpTo, BitVec.add_assoc]

/-! ## `f_h`, `g_h` -/

theorem store64_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 8 ≤ FRAME) (v : BitVec 64) :
    s.store64 (s.ea (fr o)) v = some (setMem s (s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 o) v)) := by
  have hw := fr_wr h hk
  rw [ea_fr] at hw ⊢
  simp only [State.store64, hw, ite_true]; rfl

/-- What a scalar side item leaves: registers but `rs`, the vector registers and the regions. -/
def SFr (rs : List Reg) (s s' : State) : Prop :=
  (∀ r, r ∉ rs → s'.gpr r = s.gpr r) ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi ∧ s'.rd = s.rd ∧ s'.wr = s.wr

/-- Closes `SFr rs s s'` after a run that writes registers and flags only. -/
macro "sfr" : tactic => `(tactic| (
  refine ⟨fun q hq => ?_, by simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags, RegUpd.xmm_arithFlags],
    by simp only [RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, RegUpd.ymmHi_arithFlags],
    by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags],
    by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hq, ↓reduceIte]))

/-- A frame address through a write of a register but `rsp`, or of the flags. -/
theorem ea_fr_setReg (t : State) {r : Reg} (hr : r ≠ .rsp) (v : BitVec 64) (o : Nat) :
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
def lf (s : State) (j l : Nat) : BitVec 64 := sl s.mem (s.gpr .rsp) (XV + 32 * j + 8 * l) 64

/-- The first item of `f_h` (or `g_h`): the low word of limbs 0 to 2 in `r14`, limb 2 in `rax`. -/
theorem fh1_ok {s : State} (hF : FrameOk s) {l : Nat} (hl : l < 4) :
    WP isa (.block [.mov .r14 (.mem (xl 1 l)), .shift .shl .r14 30, .alu .or .r14 (.mem (xl 0 l)),
      .mov .rax (.mem (xl 2 l)), .mov .rdx (.reg .rax), .shift .shl .rdx 60, .alu .or .r14 (.reg .rdx)]) s
      fun s' => s'.gpr .r14 = (lf s 1 l <<< 30 ||| lf s 0 l) ||| lf s 2 l <<< 60 ∧ s'.gpr .rax = lf s 2 l ∧
        s'.mem = s.mem ∧ SFr [.r14, .rax, .rdx] s s' := by
  have h30 : 1 ≤ 30 ∧ 30 ≤ 63 := by decide
  have h60 : 1 ≤ 60 ∧ 60 ≤ 63 := by decide
  unfold xl
  irun [load64_fr hF (o := XV + 32 * 1 + 8 * l) (by simp only [XV, FRAME]; omega),
    load64_fr hF (o := XV + 32 * 0 + 8 * l) (by simp only [XV, FRAME]; omega),
    load64_fr hF (o := XV + 32 * 2 + 8 * l) (by simp only [XV, FRAME]; omega), h30, h60, lf,
    RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags, ea_fr_setReg, ea_setFlags, ea_arithFlags,
    load64_setReg, load64_setFlags, load64_arithFlags, ne_eq, not_false_eq_true]
  sfr

section
variable (t : State) (m : Mem)
theorem xmm_setMem : (setMem t m).xmm = t.xmm := rfl
theorem ymmHi_setMem : (setMem t m).ymmHi = t.ymmHi := rfl
theorem rd_setMem : (setMem t m).rd = t.rd := rfl
theorem wr_setMem : (setMem t m).wr = t.wr := rfl
end

theorem store64_eq (t : State) (a : Addr) (v : BitVec 64) :
    t.store64 a v = if InRegions t.wr a 8 then some (setMem t (t.mem.writeW a v)) else none := rfl

/-- The second item of `f_h` (or `g_h`): bits 26 to 89 to slot `d`. -/
theorem fh2_ok {s : State} (hF : FrameOk s) {l d : Nat} (hl : l < 4) (hd : d + 8 ≤ FRAME) :
    WP isa (.block [.shift .shr .rax 4, .mov .rdx (.mem (xl 3 l)), .shift .shl .rdx 26, .alu .or .rax (.reg .rdx),
      .shld .rax .r14 38, .store (fr d) .rax]) s
      fun s' => s'.mem = s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 d)
          ((s.gpr .rax >>> 4 ||| lf s 3 l <<< 26) <<< 38 ||| s.gpr .r14 >>> (64 - 38)) ∧
        SFr [.rax, .rdx] s s' := by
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
    .mov .rax (.mem (xl 2 l)), .mov .rdx (.reg .rax), .shift .shl .rdx 60, .alu .or .r14 (.reg .rdx)]

def fhItem2 (l d : Nat) : List Instr :=
  [.shift .shr .rax 4, .mov .rdx (.mem (xl 3 l)), .shift .shl .rdx 26, .alu .or .rax (.reg .rdx),
    .shld .rax .r14 38, .store (fr d) .rax]

theorem side1b_take : side1b.take 4 = [fhItem1 0, fhItem2 0 FH, fhItem1 1, fhItem2 1 GH] := by decide

/-- After both items, with `r14` and `rax` kept between them, slot `d` holds `fhW` of the four limbs. -/
theorem fh_store {s : State} (hF : FrameOk s) {l d : Nat} (hl : l < 4) (hd : d + 8 ≤ FRAME)
    (h14 : s.gpr .r14 = (lf s 1 l <<< 30 ||| lf s 0 l) ||| lf s 2 l <<< 60) (hax : s.gpr .rax = lf s 2 l) :
    WP isa (.block (fhItem2 l d)) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 d) (fhW (lf s 0 l) (lf s 1 l) (lf s 2 l) (lf s 3 l)) ∧
        SFr [.rax, .rdx] s s' :=
  (fh2_ok hF hl hd).mono fun s' ⟨hm, hk⟩ => ⟨by rw [hm, h14, hax]; rfl, hk⟩

end VG.Proof.Weierstrass.X86_64.Inv30
