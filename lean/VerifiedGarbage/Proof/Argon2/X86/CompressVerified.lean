module

public import VerifiedGarbage.Proof.Argon2.X86.CompressLit
meta import VerifiedGarbage.Proof.Argon2.X86.CompressLit
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
public import VerifiedGarbage.Proof.Framework.X86.RelCT
meta import VerifiedGarbage.Proof.Framework.X86.RelCT
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Proof.Argon2.X86.Compress
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Argon2.Permutation
import VerifiedGarbage.Proof.Sha256.X86.Stream.Common
import VerifiedGarbage.Proof.Framework.X86.Mmx
import VerifiedGarbage.Proof.Framework.X86.McdtFrame

@[expose] public section

/-!
# Argon2 compression on x86 (32-bit): the whole function

The first loop writes X XOR Y to both halves of `scratch` (`initStep_ok`), the
rounds permute the second (`rounds_ok`), and the last loop writes the XOR of
the two to `out` (`finishStep_ok`). `correct` puts them together, and
`compress_verified` adds constant time.
-/

/-! ## The initialization -/

namespace VG.Proof.Argon2.X86

open VG VG.X86 VG.X86.Qwords VG.Spec.Argon2
open VG.Impl.Argon2.X86 (prologue initStep finishStep savedOff)
open VG.Proof.Sha512.X86 (ea_of)
open VG.Proof.Sha256.X86.Stream (wp_movm wp_store wp_mov wp_movi)

/-- The addresses of `x`, `y`, `out` and `scratch`. -/
abbrev xA (s₀ : State) : Addr := (xp s₀).setWidth 64
abbrev yA (s₀ : State) : Addr := (yp s₀).setWidth 64
abbrev oA (s₀ : State) : Addr := (op s₀).setWidth 64
abbrev sA (s₀ : State) : Addr := (scr s₀).setWidth 64

/-- The permuted block, in the second kilobyte of scratch. -/
abbrev wA (s₀ : State) : Addr := sA s₀ + BitVec.ofNat 64 1024

/-- Word `k` of X XOR Y. -/
def xy (s₀ : State) (k : Nat) : Word := wd s₀.mem (xA s₀) k ^^^ wd s₀.mem (yA s₀) k

/-- After `n` steps of the initialization. -/
structure InitInv (s₀ s : State) (n : Nat) : Prop where
  eax : s.gpr .eax = BitVec.ofNat 32 (64 - n)
  ecx : s.gpr .ecx = xp s₀ + BitVec.ofNat 32 (16 * n)
  edx : s.gpr .edx = yp s₀ + BitVec.ofNat 32 (16 * n)
  esi : s.gpr .esi = scr s₀ + BitVec.ofNat 32 (16 * n)
  regs : ∀ r, r ≠ .eax → r ≠ .esi → r ≠ .ecx → r ≠ .edx → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [scrR s₀] s₀.mem s.mem
  saved : s.mem.readW (addr (scr s₀) savedOff) 32 = s₀.gpr .esi
  low : ∀ k < 2 * n, wd s.mem (sA s₀) k = xy s₀ k
  high : ∀ k < 2 * n, wd s.mem (wA s₀) k = xy s₀ k

/-- What the loops' counters do. -/
theorem count_zf {n : Nat} (hn : n < 64) :
    (BitVec.ofNat 32 (64 - n) - 1 == 0) = decide (n + 1 = 64) ∧
      BitVec.ofNat 32 (64 - n) - 1 = BitVec.ofNat 32 (64 - (n + 1)) := by
  revert hn; revert n; decide

theorem ptr_step (B : BitVec 32) (k n : Nat) : B + BitVec.ofNat 32 (k * n) + BitVec.ofNat 32 k = B + BitVec.ofNat 32 (k * (n + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]

section
variable {s₀ : State} (hp : Pre s₀)
include hp

theorem wd_x {m : Mem} (hf : Frame [scrR s₀] s₀.mem m) {k : Nat} (hk : k < 128) :
    wd m (xA s₀) k = wd s₀.mem (xA s₀) k :=
  hf.readW (r := xR s₀) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.x_scr) (by decide)

theorem wd_y {m : Mem} (hf : Frame [scrR s₀] s₀.mem m) {k : Nat} (hk : k < 128) :
    wd m (yA s₀) k = wd s₀.mem (yA s₀) k :=
  hf.readW (r := yR s₀) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.y_scr) (by decide)

theorem prologue_ok : WP isa (.block prologue) s₀ (InitInv s₀ · 0) := by
  unfold prologue
  refine wp_movm (ea_of rfl 16) (hp.arg_in rfl (by decide) (by decide)) fun s₁ u₁ => ?_
  have e₁ : s₁.gpr .eax = scr s₀ := u₁.gpr
  refine wp_store (ea_of e₁ savedOff) (hp.scr_in u₁.wr (by decide) (by decide)) fun s₂ u₂ => ?_
  have f₂ : Frame [scrR s₀] s₀.mem s₂.mem := by
    rw [u₂.mem, u₁.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hp.scr_contains (by decide) (by decide))
  have g₂ : Frame [outR s₀, scrR s₀, ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩] s₀.mem s₂.mem := f₂.mono (by simp)
  refine wp_mov fun s₃ u₃ => ?_
  have sp₃ : s₃.gpr .esp = esp₀ s₀ := by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)]
  have rd₃ : s₃.rd = s₀.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  refine wp_movm (ea_of sp₃ 4) (hp.arg_in rd₃ (by decide) (by decide)) fun s₄ u₄ => ?_
  refine wp_movm (ea_of (by rw [u₄.other _ (by decide), sp₃]) 8)
    (hp.arg_in (u₄.rd.trans rd₃) (by decide) (by decide)) fun s₅ u₅ => ?_
  refine wp_movi fun s₆ u₆ => ?_
  have m₆ : s₆.mem = s₂.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem]
  have z : ∀ B : BitVec 32, B + BitVec.ofNat 32 (16 * 0) = B := fun B => BitVec.add_zero B
  refine WP.block_nil ⟨u₆.gpr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · rw [z, u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.mem, hp.arg_frame g₂ (by decide) (by decide)]; rfl
  · rw [z, u₆.other _ (by decide), u₅.gpr, u₄.mem, u₃.mem, hp.arg_frame g₂ (by decide) (by decide)]; rfl
  · rw [z, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.gpr, e₁]
  · intro r h0 h6 h1 h2
    rw [u₆.other _ h0, u₅.other _ h2, u₄.other _ h1, u₃.other _ h6, u₂.gpr, u₁.other _ h0]
  · rw [u₆.rd, u₅.rd, u₄.rd, rd₃]
  · rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  · rw [m₆]; exact f₂
  · rw [m₆, u₂.mem, Mem.readW_writeW_self32, u₁.other _ (by decide)]

theorem initStep_ok {s : State} {n : Nat} (hn : n < 64) (h : InitInv s₀ s n) :
    WP isa (.block initStep) s fun t => InitInv s₀ t (n + 1) ∧ t.zf = some (decide (n + 1 = 64)) := by
  have xa : addr (xp s₀) (16 * n) = xA s₀ + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [hp.x_addr (by omega_using [hn]), show 16 * n = 8 * (2 * n) by omega_using []]
  have ya : addr (yp s₀) (16 * n) = yA s₀ + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [hp.y_addr (by omega_using [hn]), show 16 * n = 8 * (2 * n) by omega_using []]
  have la : addr (scr s₀) (16 * n) = sA s₀ + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [hp.scr_addr (by omega_using [hn]), show 16 * n = 8 * (2 * n) by omega_using []]
  have ha : addr (scr s₀) (16 * n + 1024) = wA s₀ + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [hp.scr_addr (by omega_using [hn]), wA, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
      show 16 * n + 1024 = 1024 + 8 * (2 * n) by omega_using []]
  have ix := hp.x_in (s := s) h.rd (d := 16 * n) (n := 16) (by decide) (by omega_using [hn])
  have iy := hp.y_in (s := s) h.rd (d := 16 * n) (n := 16) (by decide) (by omega_using [hn])
  have il := hp.scr_in (s := s) h.wr (d := 16 * n) (n := 16) (by decide) (by omega_using [hn])
  have ih := hp.scr_in (s := s) h.wr (d := 16 * n + 1024) (n := 16) (by decide) (by omega_using [hn])
  have cl := hp.scr_contains (d := 16 * n) (n := 16) (by decide) (by omega_using [hn])
  have ch := hp.scr_contains (d := 16 * n + 1024) (n := 16) (by decide) (by omega_using [hn])
  let w : Two := (xy s₀ (2 * n), xy s₀ (2 * n + 1))
  have ev : XBinOp.eval .pxor (s.mem.readW (addr (xp s₀) (16 * n)) 128) (s.mem.readW (addr (yp s₀) (16 * n)) 128) = pr w := by
    rw [xa, ya, readW_two, readW_two, pr_pxor, wd_x hp h.frame (by omega_using [hn]), wd_x hp h.frame (by omega_using [hn]),
      wd_y hp h.frame (by omega_using [hn]), wd_y hp h.frame (by omega_using [hn])]; rfl
  apply WP.of_runBlock
  simp only [initStep, Impl.Argon2.X86.xb, Impl.Sha512.X86.at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec,
    XOp.exec, State.load128, State.store128, ea_mk, readSrc, execAlu, h.ecx, h.edx, h.esi, h.eax, addr_add, Nat.add_zero, ix, iy, il, ih,
    ite_true, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg,
    RegUpd.gpr_arithFlags,
    RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
    RegUpd.zf_setReg, RegUpd.zf_arithFlags, reduceCtorEq, not_false_eq_true, ite_false, ev]
  have hw : ∀ k < 128, ∀ m : Mem, wd (m.writeW (addr (scr s₀) (16 * n)) (pr w)) (sA s₀) k =
      if k = 2 * n then w.1 else if k = 2 * n + 1 then w.2 else wd m (sA s₀) k := fun k hk m => by
    rw [la]; exact wd_write m _ w (by omega_using [hn]) (by omega_using [hk])
  have hw' : ∀ k < 128, ∀ m : Mem, wd (m.writeW (addr (scr s₀) (16 * n + 1024)) (pr w)) (wA s₀) k =
      if k = 2 * n then w.1 else if k = 2 * n + 1 then w.2 else wd m (wA s₀) k := fun k hk m => by
    rw [ha]; exact wd_write m _ w (by omega_using [hn]) (by omega_using [hk])
  have hl : ∀ k < 128, ∀ m : Mem, wd (m.writeW (addr (scr s₀) (16 * n + 1024)) (pr w)) (sA s₀) k = wd m (sA s₀) k :=
    fun k hk m => by
      rw [hp.scr_addr (by omega_using [hn])]
      exact Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hn])) (by decide)
  have hh : ∀ k < 128, ∀ m : Mem, wd (m.writeW (addr (scr s₀) (16 * n)) (pr w)) (wA s₀) k = wd m (wA s₀) k :=
    fun k hk m => by
      rw [hp.scr_addr (by omega_using [hn]), wd, wd, wA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hn]) (by omega_using [hk]) (by omega_using [hn])) (by decide)
  refine ⟨⟨(count_zf hn).2, ptr_step _ _ _, ptr_step _ _ _, ptr_step _ _ _, fun r h0 h6 h1 h2 => ?_, h.rd, h.wr,
    (h.frame.writeW (List.mem_singleton_self _) _ cl).writeW (List.mem_singleton_self _) _ ch, ?_, fun k hk => ?_, fun k hk => ?_⟩,
    (count_zf hn).1⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h0, h6, h1, h2, ite_false]; exact h.regs r h0 h6 h1 h2
  · show ((s.mem.writeW _ (pr w)).writeW _ (pr w)).readW _ 32 = _
    rw [hp.scr_addr (d := savedOff) (by decide), hp.scr_addr (d := 16 * n + 1024) (by omega_using [hn]), hp.scr_addr (d := 16 * n) (by omega_using [hn]),
      Mem.readW_writeW_sep (Offset.sep _ (by simp only [savedOff]; omega_using [hn]) (by decide) (by omega_using [hn])) (by decide),
      Mem.readW_writeW_sep (Offset.sep _ (by simp only [savedOff]; omega_using [hn]) (by decide) (by omega_using [hn])) (by decide),
      ← hp.scr_addr (d := savedOff) (by decide)]
    exact h.saved
  · show wd ((s.mem.writeW _ (pr w)).writeW _ (pr w)) _ k = _
    rw [hl k (by omega_using [hk, hn]), hw k (by omega_using [hk, hn])]
    split
    · next e => subst e; rfl
    split
    · next e => subst e; rfl
    · next e e' => exact h.low k (by omega_using [hk, e, e'])
  · show wd ((s.mem.writeW _ (pr w)).writeW _ (pr w)) _ k = _
    rw [hw' k (by omega_using [hk, hn])]
    split
    · next e => subst e; rfl
    split
    · next e => subst e; rfl
    · next e e' => rw [hh k (by omega_using [hk, hn])]; exact h.high k (by omega_using [hk, e, e'])

omit hp in
/-- A loop of 64 steps. -/
theorem loop64 {I : State → Nat → Prop} {b : List Instr}
    (step : ∀ {s : State} {n : Nat}, n < 64 → I s n →
      WP isa (.block b) s fun t => I t (n + 1) ∧ t.zf = some (decide (n + 1 = 64)))
    {s : State} (h : I s 0) : WP isa (.loop (.block b) .ne) s (I · 64) := by
  refine WP.loop (M := isa) (fun fuel t => ∃ i < 64, fuel = 64 - i ∧ I t i) ?_ 64 s ⟨0, by decide, rfl, h⟩
  rintro fuel t ⟨i, hi, hf, ht⟩
  refine (step hi ht).mono fun u ⟨hu, hz⟩ => ?_
  by_cases e : i + 1 = 64
  · exact .inl ⟨by change u.zf.map (!·) = _; rw [hz, decide_eq_true e]; rfl, e ▸ hu⟩
  · exact .inr ⟨by change u.zf.map (!·) = _; rw [hz, decide_eq_false e]; rfl, 64 - (i + 1), by omega_using [hi, hf],
      i + 1, by omega_using [hi, e], rfl, hu⟩

end

/-! ## The rows and columns -/

/-- `t` is `s` but for registers in `ds` and the flags. -/
structure Alu (ds : List Reg) (s t : State) : Prop where
  other : ∀ r, r ∉ ds → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mcdt : t.mcdt = s.mcdt

theorem count_start (s : State) :
    WP isa (.block [.mov .eax (.imm 8)]) s fun t => Alu [.eax] s t ∧ t.gpr .eax = 8 := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, readSrc, Option.map_some, Option.some.injEq,
    exists_eq_left']
  exact ⟨⟨fun r hr => by rw [RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr)], rfl, rfl, rfl, rfl⟩, rfl⟩

theorem count_next (s : State) (next : BitVec 32) :
    WP isa (.block [.alu .add .esi (.imm next), .alu .sub .eax (.imm 1)]) s fun t => Alu [.eax, .esi] s t ∧
      t.gpr .eax = s.gpr .eax - 1 ∧ t.gpr .esi = s.gpr .esi + next ∧ t.zf = some (s.gpr .eax - 1 == 0) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, readSrc, execAlu, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem sub_esi (s : State) (d : BitVec 32) :
    WP isa (.block [.alu .sub .esi (.imm d)]) s fun t => Alu [.esi] s t ∧ t.gpr .esi = s.gpr .esi - d := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, readSrc, execAlu, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, show r ≠ .esi by simpa using hr, ite_false]

/-- After `i` of the eight applications of P: the block at `a`, `res i`, and
the pointer, `next` bytes on each time. -/
structure RndInv (a : Addr) (s : State) (next : Nat) (res : Nat → Block) (t : State) (i : Nat) : Prop where
  eax : t.gpr .eax = BitVec.ofNat 32 (8 - i)
  esi : t.gpr .esi = s.gpr .esi + BitVec.ofNat 32 (next * i)
  regs : ∀ r, r ≠ .eax → r ≠ .esi → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mcdt : t.mcdt = s.mcdt
  frame : Frame [⟨a, 1024⟩] s.mem t.mem
  blk : blockAt t.mem a = res i

theorem count8 {n : Nat} (hn : n < 8) :
    (BitVec.ofNat 32 (8 - n) - 1 == 0) = decide (n + 1 = 8) ∧
      BitVec.ofNat 32 (8 - n) - 1 = BitVec.ofNat 32 (8 - (n + 1)) := by
  revert hn; revert n; decide

theorem foldl_take_succ {α : Type} (f : α → Fin 8 → α) (b : α) {i : Nat} (hi : i < 8) :
    ((List.finRange 8).take (i + 1)).foldl f b = f (((List.finRange 8).take i).foldl f b) ⟨i, hi⟩ := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getElem_finRange]
  rfl

/-- P on each of the rows or columns `index i`, from the block's first word at `esi`. -/
theorem permutationLoop_ok {a : Addr} {index : Fin 8 → Fin 16 → Fin 128} (hi : ∀ i, Function.Injective (index i))
    {base : Fin 8 → Fin 8 → Nat}
    (hbase : ∀ i, ∀ j : Fin 16, (index i j).val = base i (half j) + j.val % 2)
    {stride next : Nat} {s : State} (hm : 0 < s.mcdt)
    (hslot : ∀ i j : Fin 8, addr (s.gpr .esi + BitVec.ofNat 32 (next * i.val)) (j.val * stride) =
      a + BitVec.ofNat 64 (8 * base i j))
    (hacc : ∀ i j : Fin 8, InRegions s.wr (a + BitVec.ofNat 64 (8 * base i j)) 16) :
    WP isa (Impl.Argon2.X86.permutationLoop stride next) s (RndInv a s next (fun i =>
      ((List.finRange 8).take i).foldl (fun b i => Spec.Argon2.permuteAt (index i) b) (blockAt s.mem a)) · 8) := by
  unfold Impl.Argon2.X86.permutationLoop
  refine WP.seq ((count_start s).mono fun s₁ ⟨u₁, c₁⟩ => ?_)
  let step := fun b (i : Fin 8) => Spec.Argon2.permuteAt (index i) b
  let res : Nat → Block := fun i => ((List.finRange 8).take i).foldl step (blockAt s.mem a)
  refine WP.loop (M := isa) (fun fuel t => ∃ i < 8, fuel = 8 - i ∧ RndInv a s next res t i) ?_ 8 s₁
    ⟨0, by decide, rfl, c₁, by rw [u₁.other _ (by decide)]; exact (BitVec.add_zero _).symm,
      fun r h _ => u₁.other r (by simpa using h), u₁.rd, u₁.wr, u₁.mcdt, by rw [u₁.mem]; exact Frame.refl _ _, by rw [u₁.mem]; rfl⟩
  rintro fuel t ⟨i, hi', hf, ht⟩
  refine WP.block_append ((permute_ok (hi ⟨i, hi'⟩) (hbase ⟨i, hi'⟩) ht.esi (ht.mcdt ▸ hm) (hslot ⟨i, hi'⟩)
    (fun j => by rw [ht.wr, hslot ⟨i, hi'⟩ j]; exact hacc _ j)).mono fun u ⟨ub, uf, ug, urd, uwr, um⟩ => ?_)
  refine (count_next u _).mono fun v ⟨k, e1, e2, zf⟩ => ?_
  have fin : RndInv a s next res v (i + 1) := by
    refine ⟨by rw [e1, ug, ht.eax]; exact (count8 hi').2, by rw [e2, ug, ht.esi]; exact ptr_step _ _ _,
      fun r h0 h6 => by rw [k.other r (by simp [h0, h6]), ug]; exact ht.regs r h0 h6, by rw [k.rd, urd, ht.rd],
      by rw [k.wr, uwr, ht.wr], by rw [k.mcdt, um, ht.mcdt], by rw [k.mem]; exact ht.frame.trans uf, ?_⟩
    rw [k.mem, ub, ht.blk]
    exact (foldl_take_succ step _ hi').symm
  rw [ug, ht.eax, (count8 hi').1] at zf
  by_cases e : i + 1 = 8
  · rw [decide_eq_true e] at zf
    exact .inl ⟨by change v.zf.map (!·) = _; rw [zf]; rfl, by rw [e] at fin; exact fin⟩
  · rw [decide_eq_false e] at zf
    exact .inr ⟨by change v.zf.map (!·) = _; rw [zf]; rfl, 8 - (i + 1), by omega_using [hi', hf], i + 1, by omega_using [hi', e], rfl, fin⟩

/-! ## The output -/

/-- After `n` steps of the last loop, from the state `s₄` before it. -/
structure FinInv (s₀ s₄ s : State) (n : Nat) : Prop where
  eax : s.gpr .eax = BitVec.ofNat 32 (64 - n)
  ecx : s.gpr .ecx = op s₀ + BitVec.ofNat 32 (16 * n)
  esi : s.gpr .esi = scr s₀ + BitVec.ofNat 32 (16 * n)
  regs : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .esi → s.gpr r = s₄.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [outR s₀] s₄.mem s.mem
  out : ∀ k < 2 * n, wd s.mem (oA s₀) k = wd s₄.mem (wA s₀) k ^^^ wd s₄.mem (sA s₀) k

section
variable {s₀ : State} (hp : Pre s₀)
include hp

/-- A word of `scratch` is unchanged while only `out` is written. -/
theorem wd_scr {m m' : Mem} (hf : Frame [outR s₀] m m') {k : Nat} (hk : k < 512) :
    wd m' (sA s₀) k = wd m (sA s₀) k :=
  hf.readW (r := scrR s₀) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.out_scr.symm) (by decide)

omit hp in
theorem wd_wA (m : Mem) (k : Nat) : wd m (wA s₀) k = wd m (sA s₀) (128 + k) := by
  rw [wd, wd, wA, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]

theorem finishStep_ok {s₄ s : State} {n : Nat} (hn : n < 64) (h : FinInv s₀ s₄ s n) :
    WP isa (.block finishStep) s fun t => FinInv s₀ s₄ t (n + 1) ∧ t.zf = some (decide (n + 1 = 64)) := by
  have oa : addr (op s₀) (16 * n) = oA s₀ + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [hp.out_addr (by omega_using [hn]), show 16 * n = 8 * (2 * n) by omega_using []]
  have la : addr (scr s₀) (16 * n) = sA s₀ + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [hp.scr_addr (by omega_using [hn]), show 16 * n = 8 * (2 * n) by omega_using []]
  have ha : addr (scr s₀) (16 * n + 1024) = sA s₀ + BitVec.ofNat 64 (8 * (128 + 2 * n)) := by
    rw [hp.scr_addr (by omega_using [hn]), show 16 * n + 1024 = 8 * (128 + 2 * n) by omega_using []]
  have rd' : ∀ {d}, InRegions s.wr (addr (scr s₀) d) 16 → InRegions (s.rd ++ s.wr) (addr (scr s₀) d) 16 :=
    fun ⟨q, hq, hc⟩ => ⟨q, List.mem_append_right _ hq, hc⟩
  have il := rd' (hp.scr_in (s := s) h.wr (d := 16 * n) (n := 16) (by decide) (by omega_using [hn]))
  have ih := rd' (hp.scr_in (s := s) h.wr (d := 16 * n + 1024) (n := 16) (by decide) (by omega_using [hn]))
  have io := hp.out_in (s := s) h.wr (d := 16 * n) (n := 16) (by decide) (by omega_using [hn])
  have co := hp.out_contains (d := 16 * n) (n := 16) (by decide) (by omega_using [hn])
  let f : Nat → Word := fun k => wd s₄.mem (wA s₀) k ^^^ wd s₄.mem (sA s₀) k
  let w : Two := (f (2 * n), f (2 * n + 1))
  have ev : XBinOp.eval .pxor (s.mem.readW (addr (scr s₀) (16 * n + 1024)) 128) (s.mem.readW (addr (scr s₀) (16 * n)) 128) = pr w := by
    rw [la, ha, readW_two, readW_two, pr_pxor, wd_scr hp h.frame (by omega_using [hn]), wd_scr hp h.frame (by omega_using [hn]),
      wd_scr hp h.frame (by omega_using [hn]), wd_scr hp h.frame (by omega_using [hn])]
    simp only [w, f, wd_wA, Nat.add_assoc]
  apply WP.of_runBlock
  simp only [finishStep, Impl.Argon2.X86.xb, Impl.Sha512.X86.at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec,
    XOp.exec, State.load128, State.store128, ea_mk, readSrc, execAlu, h.ecx, h.esi, h.eax, addr_add, Nat.add_zero, il, ih, io,
    ite_true, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg,
    RegUpd.gpr_arithFlags,
    RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
    RegUpd.zf_setReg, RegUpd.zf_arithFlags, reduceCtorEq, not_false_eq_true, ite_false, ev]
  refine ⟨⟨(count_zf hn).2, ptr_step _ _ _, ptr_step _ _ _, fun r h0 h1 h6 => ?_, h.rd, h.wr,
    h.frame.writeW (List.mem_singleton_self _) _ co, fun k hk => ?_⟩, (count_zf hn).1⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h0, h1, h6, ite_false]; exact h.regs r h0 h1 h6
  · show wd (s.mem.writeW _ (pr w)) _ k = _
    rw [oa, wd_write _ _ w (by omega_using [hn]) (by omega_using [hk, hn])]
    split
    · next e => subst e; rfl
    split
    · next e => subst e; rfl
    · next e e' => exact h.out k (by omega_using [hk, e, e'])

/-! ## The whole function -/

omit hp in
/-- The words of a block. -/
theorem block_ext {m : Mem} {a : Addr} {b : Block} (h : ∀ k (hk : k < 128), wd m a k = b[k]) : blockAt m a = b :=
  Vector.ext fun k hk => (blockAt_get m a hk).trans (h k hk)

omit hp in
theorem rows_base : ∀ i : Fin 8, ∀ j : Fin 16, (rowIndex i j).val =
    16 * i.val + 2 * (half j).val + j.val % 2 := fun i j => by
  simp only [rowIndex, half]; omega_using []

omit hp in
theorem cols_base : ∀ i : Fin 8, ∀ j : Fin 16, (colIndex i j).val =
    2 * i.val + 16 * (half j).val + j.val % 2 := fun i j => by
  simp only [colIndex, half]; omega_using []

/-- P on the rows, then on the columns. -/
theorem rounds_ok {s : State} (hm : 0 < s.mcdt) (hesi : s.gpr .esi = scr s₀ + BitVec.ofNat 32 1024)
    (hw : scrR s₀ ∈ s.wr) :
    WP isa Impl.Argon2.X86.rounds s fun t =>
      blockAt t.mem (wA s₀) = (List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (colIndex i) b)
        ((List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (rowIndex i) b) (blockAt s.mem (wA s₀))) ∧
      Frame [⟨wA s₀, 1024⟩] s.mem t.mem ∧ t.gpr .esi = scr s₀ + BitVec.ofNat 32 1152 ∧
      (∀ r, r ≠ .eax → r ≠ .esi → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.mcdt = s.mcdt := by
  have acc : ∀ {u : State}, u.wr = s.wr → ∀ b, b + 2 ≤ 128 → InRegions u.wr (wA s₀ + BitVec.ofNat 64 (8 * b)) 16 := by
    intro u hu b hb
    refine ⟨scrR s₀, by rw [hu]; exact hw, ?_⟩
    rw [wA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact Offset.contains_base _ (by omega_using [hb]) (by omega_using [hb])
  have ad : ∀ d b, 1024 + d = 1024 + 8 * b → d < 1024 →
      addr (scr s₀) (1024 + d) = wA s₀ + BitVec.ofNat 64 (8 * b) := by
    intro d b h hd
    rw [hp.scr_addr (by omega_using [hd]), h, wA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  unfold Impl.Argon2.X86.rounds
  refine WP.seq ((permutationLoop_ok (a := wA s₀) rowIndex_injective (base := fun i j => 16 * i.val + 2 * j.val)
    rows_base hm (fun i j => ?_) (fun i j => acc rfl _ (by omega_using []))).mono fun s₁ h₁ => ?_)
  · rw [hesi, addr_add, addr_add]; exact ad _ _ (by omega_using []) (by omega_using [])
  refine WP.seq ((sub_esi s₁ 1024).mono fun s₂ ⟨k, e₂⟩ => ?_)
  rw [h₁.esi, hesi, show scr s₀ + BitVec.ofNat 32 1024 + BitVec.ofNat 32 (128 * 8) - 1024 =
    scr s₀ + BitVec.ofNat 32 1024 from BitVec.add_sub_cancel _ _] at e₂
  refine (permutationLoop_ok (a := wA s₀) colIndex_injective (base := fun i j => 2 * i.val + 16 * j.val)
    cols_base (by rw [k.mcdt, h₁.mcdt]; exact hm) (fun i j => ?_)
    (fun i j => acc (k.wr.trans h₁.wr) _ (by omega_using []))).mono fun s₃ h₃ => ?_
  · rw [e₂, addr_add, addr_add]; exact ad _ _ (by omega_using []) (by omega_using [])
  have take8 : (List.finRange 8).take 8 = List.finRange 8 := by decide
  refine ⟨?_, h₁.frame.trans (k.mem ▸ h₃.frame), ?_, fun r h0 h6 => ?_, h₃.rd.trans (k.rd.trans h₁.rd),
    h₃.wr.trans (k.wr.trans h₁.wr), h₃.mcdt.trans (k.mcdt.trans h₁.mcdt)⟩
  · have b₁ := h₁.blk
    have b₃ := h₃.blk
    rw [take8] at b₁ b₃
    rw [b₃, k.mem, b₁]
  · rw [h₃.esi, e₂, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [h₃.regs r h0 h6, k.other r (by simpa using h6), h₁.regs r h0 h6]

/-- A place in the frame's twelve bytes. -/
theorem frame_addr {d : Nat} (hd : d < 12) :
    (esp₀ s₀ - 12 + BitVec.ofNat 32 d).setWidth 64 = (esp₀ s₀ - 12).setWidth 64 + BitVec.ofNat 64 d := by
  have h := hp.esp_lo
  have lt := BitVec.isLt (esp₀ s₀)
  have e : (esp₀ s₀ - 12).toNat = (esp₀ s₀).toNat - 12 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, e]
  omega_using [h, lt, hd]

/-- The return address is above the frame. -/
theorem ret_frame : (retR s₀).Disjoint ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩ := by
  have h1 := hp.esp_fits; have h2 := hp.esp_lo
  have e : (esp₀ s₀).setWidth 64 = (esp₀ s₀ - 12).setWidth 64 + BitVec.ofNat 64 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (12 : BitVec 32).toNat = 12 from rfl]
    omega_arith
  rw [retR, e]
  exact Offset.disjoint_base _ (by decide) (by decide)

omit hp in
/-- P on the rows and columns of X XOR Y. -/
def permuted (s₀ : State) : Block :=
  (List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (colIndex i) b)
    ((List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (rowIndex i) b)
      (xorBlock (blockAt s₀.mem (xA s₀)) (blockAt s₀.mem (yA s₀))))

/-- The state `t` after the MCDT frame of a run from `s₀`. -/
structure Mid (s₀ t : State) : Prop where
  esp : t.gpr .esp = esp₀ s₀
  esi : t.gpr .esi = scr s₀ + BitVec.ofNat 32 1152
  regs : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → r ≠ .esi → r ≠ .esp → t.gpr r = s₀.gpr r
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  low : ∀ k < 128, wd t.mem (sA s₀) k = xy s₀ k
  blk : blockAt t.mem (wA s₀) = permuted s₀
  frame : Frame [outR s₀, scrR s₀, ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩] s₀.mem t.mem
  saved : t.mem.readW (addr (scr s₀) savedOff) 32 = s₀.gpr .esi

/-- The rounds, in their MCDT frame. -/
theorem frame_ok {s₂ : State} (h₂ : InitInv s₀ s₂ 64) :
    WP isa (.frame (.mcdtEnter .eax) Impl.Argon2.X86.rounds .mcdtLeave) s₂ (Mid s₀) := by
  have stk_scr : Region.Disjoint ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩ (scrR s₀) := hp.stk_scr.sub_left (Pre.frame_sub (s₀ := s₀))
  have esp₂ : s₂.gpr .esp = esp₀ s₀ := h₂.regs _ (by decide) (by decide) (by decide) (by decide)
  let p := mcdtPushed .eax s₂
  have gp : ∀ r, r ≠ .eax → r ≠ .esp → p.gpr r = s₂.gpr r := fun r h0 h7 => by
    simp only [p, mcdtPushed, RegUpd.gpr_setReg, h0, h7, ite_false]
  have fp : Frame [⟨(esp₀ s₀ - 12).setWidth 64, 12⟩] s₂.mem p.mem := by
    have c := hp.esp_lo
    simp only [p, mcdtPushed, esp₂]
    refine ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_
    · have e : (esp₀ s₀ - 8).setWidth 64 = (esp₀ s₀ - 12).setWidth 64 + BitVec.ofNat 64 4 := by
        rw [← frame_addr hp (by decide), show ∀ x : BitVec 32, x - 12 + BitVec.ofNat 32 4 = x - 8 by
          intro x; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (x + ·) (by decide)]
      rw [e]; exact Offset.contains_base _ (by decide) (by decide)
    · have := Offset.contains_base ((esp₀ s₀ - 12).setWidth 64) (d := 0) (n := 32 / 8) (k := 12) (by decide) (by decide)
      rwa [show ∀ x : Addr, x + BitVec.ofNat 64 0 = x from fun x => BitVec.add_zero x] at this
  have wr₂ : scrR s₀ ∈ p.wr := by
    show _ ∈ _ :: s₂.wr; rw [h₂.wr, hp.wr]; simp
  refine WP.mcdtFrame (by decide) (by rw [esp₂]; exact hp.esp_lo) (NoSp.of_all (by decide))
    ((rounds_ok hp (s := p) (Nat.succ_pos _) (by rw [gp _ (by decide) (by decide), h₂.esi]) wr₂).mono
      fun s₃ ⟨b₃, f₃, e₃, g₃, rd₃, w₃, m₃⟩ => ⟨m₃, ?_, fun m u fm => ?_⟩)
  · have sv := mcdtPushed_saved .eax s₂ (by decide) (by rw [esp₂]; exact hp.esp_lo)
    rw [g₃ _ (by decide) (by decide), ← sv, mcdtPushed_esp _ _ (by decide), esp₂]
    refine f₃.readW (r := ⟨(esp₀ s₀ - 12 + 4).setWidth 64, 4⟩) (Region.contains_self _ _) ?_ (by decide)
    intro r hr
    rw [List.mem_singleton.mp hr]
    have e := frame_addr hp (d := 4) (by decide)
    change (esp₀ s₀ - 12 + 4).setWidth 64 = _ at e
    rw [e]
    exact (stk_scr.sub_left (Offset.sub_base _ (by decide))).sub_right (Offset.sub_base _ (by decide))
  rw [esp₂] at fm
  let t₃ : State := { mcdtPopped s₃ with mem := m, unknowns := u }
  have esp₃ : t₃.gpr .esp = esp₀ s₀ := by
    show (mcdtPopped s₃).gpr .esp = _
    rw [mcdtPopped_esp, g₃ _ (by decide) (by decide), mcdtPushed_esp _ _ (by decide), esp₂]
    exact BitVec.sub_add_cancel _ _
  have g₃' : ∀ r, r ≠ .eax → r ≠ .esi → r ≠ .esp → t₃.gpr r = s₂.gpr r := fun r h0 h6 h7 => by
    show (mcdtPopped s₃).gpr r = _
    simp only [mcdtPopped, RegUpd.gpr_setReg, h7, ite_false]
    rw [g₃ r h0 h6, gp r h0 h7]
  have esi₃ : t₃.gpr .esi = scr s₀ + BitVec.ofNat 32 1152 := by
    show (mcdtPopped s₃).gpr .esi = _
    simp only [mcdtPopped, RegUpd.gpr_setReg, reduceCtorEq, ite_false]; exact e₃
  have rd₃' : t₃.rd = s₀.rd := by
    show s₃.rd = _; rw [rd₃]; exact h₂.rd
  have wr₃' : t₃.wr = s₀.wr := by
    show s₃.wr.tail = _; rw [w₃]; exact h₂.wr
  -- What the frame leaves of `scratch`.
  have sc : ∀ {m m' : Mem}, Frame [⟨(esp₀ s₀ - 12).setWidth 64, 12⟩] m m' → ∀ k < 512, wd m' (sA s₀) k = wd m (sA s₀) k :=
    fun f k hk => f.readW (r := scrR s₀) (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk]))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact stk_scr.symm) (by decide)
  have low : ∀ k < 128, wd t₃.mem (sA s₀) k = xy s₀ k := fun k hk => by
    show wd m _ _ = _
    rw [sc fm k (by omega_using [hk]), wd_frame f₃ (.inl (by omega_using [hk])) (by omega_using [hk]) (by decide),
      sc fp k (by omega_using [hk])]
    exact h₂.low k hk
  have R : xorBlock (blockAt s₀.mem (xA s₀)) (blockAt s₀.mem (yA s₀)) = blockAt p.mem (wA s₀) :=
    (block_ext fun k hk => by
      simp only [xorBlock, Vector.getElem_zipWith, blockAt_get _ _ hk]
      rw [wd_wA, sc fp _ (by omega_using [hk]), ← wd_wA]
      exact h₂.high k hk).symm
  have mid : blockAt t₃.mem (wA s₀) = permuted s₀ := by
    refine (block_ext (b := blockAt s₃.mem (wA s₀)) fun k hk => ?_).trans (by rw [b₃, ← R]; rfl)
    show wd m _ _ = _
    rw [blockAt_get _ _ hk, wd_wA, wd_wA, sc fm _ (by omega_using [hk])]
  have frm : Frame [outR s₀, scrR s₀, ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩] s₀.mem t₃.mem := by
    refine ((h₂.frame.mono (by simp)).trans (fp.mono (by simp))).trans (Frame.trans ?_ (fm.mono (by simp)))
    exact f₃.sub fun r hr => ⟨scrR s₀, by simp, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by decide)⟩
  have sav : t₃.mem.readW (addr (scr s₀) savedOff) 32 = s₀.gpr .esi := by
    rw [← h₂.saved]
    have c := hp.scr_contains (d := savedOff) (n := 4) (by decide) (by decide)
    have d1 : ∀ r ∈ [(⟨(esp₀ s₀ - 12).setWidth 64, 12⟩ : Region)], (scrR s₀).Disjoint r := fun r hr => by
      rw [List.mem_singleton.mp hr]; exact stk_scr.symm
    show m.readW _ 32 = _
    rw [fm.readW c d1 (by decide), f₃.readW (r := ⟨addr (scr s₀) savedOff, 4⟩) (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr, hp.scr_addr (by decide)]
      exact Offset.disjoint _ (by decide) (by decide) (by decide)) (by decide), fp.readW c d1 (by decide)]
  exact ⟨esp₃, esi₃, fun r h0 h1 h2 h6 h7 => (g₃' r h0 h6 h7).trans (h₂.regs r h0 h6 h1 h2), rd₃', wr₃', low, mid, frm, sav⟩

/-- The arguments of the last loop. -/
theorem load_ok {t₃ : State} (h : Mid s₀ t₃) :
    WP isa (.block [.alu .sub .esi (.imm 1152), .mov .ecx (.mem (Impl.Sha512.X86.at_ .esp 12)), .mov .eax (.imm 64)]) t₃
      fun s₆ => FinInv s₀ s₆ s₆ 0 ∧ s₆.mem = t₃.mem ∧ ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .esi → s₆.gpr r = t₃.gpr r := by
  refine X86.Wp.wp_subi fun s₄ u₄ _ _ => ?_
  refine wp_movm (ea_of (by rw [u₄.other _ (by decide), h.esp]) 12)
    (hp.arg_in (u₄.rd.trans h.rd) (by decide) (by decide)) fun s₅ u₅ => wp_movi fun s₆ u₆ => WP.block_nil ?_
  have m₆ : s₆.mem = t₃.mem := by rw [u₆.mem, u₅.mem, u₄.mem]
  have z : ∀ B : BitVec 32, B + BitVec.ofNat 32 (16 * 0) = B := fun B => BitVec.add_zero B
  refine ⟨⟨u₆.gpr, ?_, ?_, fun _ _ _ _ => rfl, by rw [u₆.rd, u₅.rd, u₄.rd, h.rd], by rw [u₆.wr, u₅.wr, u₄.wr, h.wr],
    Frame.refl _ _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, m₆, fun r h0 h1 h6 => by
    rw [u₆.other r h0, u₅.other r h1, u₄.other r h6]⟩
  · rw [z, u₆.other _ (by decide), u₅.gpr, u₄.mem, hp.arg_frame h.frame (by decide) (by decide)]; rfl
  · rw [z, u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, h.esi]
    exact BitVec.add_sub_cancel _ _

/-- The whole function. -/
theorem correct : WP isa Impl.Argon2.X86.compress s₀ fun t => abiPreserved s₀ t ∧ compressX86.post s₀ t := by
  unfold Impl.Argon2.X86.compress
  refine WP.seq ((prologue_ok hp).mono fun s₁ h₁ => WP.seq ((loop64 (initStep_ok hp) h₁).mono fun s₂ h₂ =>
    WP.seq ((frame_ok hp h₂).mono fun t₃ h₃ => WP.seq ((load_ok hp h₃).mono fun s₆ ⟨h₆, m₆, g₆⟩ => ?_))))
  refine WP.seq ((loop64 (finishStep_ok hp) h₆).mono fun s₇ h₇ => ?_)
  refine wp_movm (a := addr (scr s₀) savedOff) (by
      rw [ea_of h₇.esi, addr_add]; rfl)
    (by obtain ⟨q, hq, hc⟩ := hp.scr_in h₇.wr (d := savedOff) (n := 4) (by decide) (by decide)
        exact ⟨q, List.mem_append_right _ hq, hc⟩) fun t u₈ => WP.block_nil ?_
  have g : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → r ≠ .esi → r ≠ .esp → t.gpr r = s₀.gpr r := fun r h0 h1 h2 h6 h7 => by
    rw [u₈.other r h6, h₇.regs r h0 h1 h6, g₆ r h0 h1 h6, h₃.regs r h0 h1 h2 h6 h7]
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact g _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [u₈.gpr, h₇.frame.readW (r := scrR s₀) (hp.scr_contains (by decide) (by decide))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.out_scr.symm) (by decide), m₆, h₃.saved]
    · exact g _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact g _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [u₈.other _ (by decide), h₇.regs _ (by decide) (by decide) (by decide), g₆ _ (by decide) (by decide) (by decide),
        h₃.esp]
  · have c := Region.contains_self (retR s₀).base 4
    have sb : (retR s₀).Sub (stkR s₀) := hp.ret_sub
    rw [u₈.mem, h₇.frame.readW (r := retR s₀) c
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.stk_out.sub_left sb) (by decide), m₆]
    refine h₃.frame.readW (r := retR s₀) c (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hp.stk_out.sub_left sb
    · exact hp.stk_scr.sub_left sb
    · exact ret_frame hp
  · show blockAt t.mem (oA s₀) = _
    rw [u₈.mem]
    refine block_ext fun k hk => ?_
    rw [h₇.out k hk, m₆, ← blockAt_get _ _ hk, h₃.blk]
    simp only [compress, permuted, xorBlock, Vector.getElem_zipWith, blockAt_get _ _ hk]
    rw [h₃.low k hk]; rfl

end

/-! ## Constant time -/

/-- The first loop's analysis starts with the stack arguments public. It
knows nothing of the writable regions: the code never reads back a public
value from them. The other parts start from public registers. -/
def τ₀ : VG.X86.Taint.T := { regs := .ofList [.esp], flags := false, argLen := 20 }

theorem wf₀ {s : State} (hp : Pre s) : VG.X86.Taint.Wf τ₀ s := by
  have hs := hp.esp_fits
  refine VG.X86.Taint.Wf.entry rfl rfl ⟨fun h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => ⟨hs, ?_⟩, fun _ h => (List.not_mem_nil h).elim⟩
  simp only [hp.wr, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega_using [hs]) (hp.stk_out.sub_left (Pre.ret_sub hp)) hp.arg_out
  · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega_using [hs]) (hp.stk_scr.sub_left (Pre.ret_sub hp)) hp.arg_scr

theorem agree₀ {s₁ s₂ : State} (h₁ : compressX86.pre s₁) (h₂ : compressX86.pre s₂)
    (hpub : compressX86.pub s₁ s₂) : VG.X86.Taint.Agree τ₀ s₁ s₂ := by
  obtain ⟨hesp, ha⟩ := hpub
  have hp₁ := pre_of _ h₁; have hp₂ := pre_of _ h₂
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => (h rfl).elim, wf₀ hp₁, wf₀ hp₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => hesp,
    fun k h4 hk => ?_⟩
  · simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact hesp
  · simp only [τ₀] at hk
    rw [show VG.X86.Taint.depth τ₀.stk = 0 from rfl, Nat.zero_add]
    rw [VG.X86.Taint.argByte_eq (by have := hp₁.esp_fits; omega) h4 hk,
      VG.X86.Taint.argByte_eq (by have := hp₂.esp_fits; omega) h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by omega_using [])), Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by omega_using []))]
    exact congrArg _ (ha _ (by omega_using [hk]))

/-- Two runs from states with the same public inputs, at states that `I` relates to where each began. -/
def Runs (I : State → State → Prop) (x y : State) : Prop :=
  ∃ s₁ s₂, compressX86.pre s₁ ∧ compressX86.pre s₂ ∧ compressX86.pub s₁ s₂ ∧ I s₁ x ∧ I s₂ y

/-- A part of the function: its correctness gives what the next part starts from. -/
theorem Runs.step {I J : State → State → Prop} {c : Prog isa} (hw : ∀ s₀ s, Pre s₀ → I s₀ s → WP isa c s (J s₀))
    (hc : RelCT isa (Runs I) c fun _ _ => True) : RelCT isa (Runs I) c (Runs J) := by
  intro x y t₁ t₂ x' y' h e₁ e₂
  obtain ⟨s₁, s₂, p₁, p₂, hp, i₁, i₂⟩ := id h
  obtain ⟨_, u₁, f₁, g₁⟩ := hw _ _ (pre_of _ p₁) i₁
  obtain ⟨_, u₂, f₂, g₂⟩ := hw _ _ (pre_of _ p₂) i₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact ⟨(hc _ _ _ _ _ _ h e₁ e₂).1, s₁, s₂, p₁, p₂, hp, g₁, g₂⟩

/-- A part whose addresses depend only on the registers `rs`, public by its precondition. -/
theorem Runs.regs {I : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (h : ∀ s₁ s₂ x y, compressX86.pub s₁ s₂ → I s₁ x → I s₂ y → ∀ r ∈ rs, x.gpr r = y.gpr r)
    {hc : Taint.Hint VG.X86.Taint.T} (hk : (sseTaint.check (τr rs) c hc).isSome = true) :
    RelCT isa (Runs I) c fun _ _ => True :=
  RelCT.taint (A := sseTaint) (τr rs) (fun _ _ ⟨_, _, _, _, hp, i₁, i₂⟩ => agree_regs (h _ _ _ _ hp i₁ i₂)) hk

theorem init_ct : RelCT isa (Runs fun s₀ s => s = s₀)
    (.seq (.block prologue) (.loop (.block initStep) .ne)) fun _ _ => True :=
  RelCT.taint (A := sseTaint) τ₀ (fun _ _ ⟨_, _, h₁, h₂, hp, e₁, e₂⟩ => by
    subst e₁; subst e₂; exact agree₀ h₁ h₂ hp) (by taint_decide)

theorem frame_ct : RelCT isa (Runs fun s₀ s => InitInv s₀ s 64)
    (.frame (.mcdtEnter .eax) Impl.Argon2.X86.rounds .mcdtLeave) fun _ _ => True := by
  refine RelCT.mcdtFrame (R := fun _ _ => True) (fun x y ⟨s₁, s₂, _, _, hp, i₁, i₂⟩ => ?_)
    (RelCT.taint (A := sseTaint) (τr [.esi]) (fun x y ⟨a, b, ⟨s₁, s₂, _, _, hp, i₁, i₂⟩, ea, eb⟩ =>
      agree_regs fun r hr => ?_) (by taint_decide))
  · rw [i₁.regs _ (by decide) (by decide) (by decide) (by decide), i₂.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact hp.1
  · rw [List.mem_singleton.mp hr, ea, eb]
    simp only [mcdtPushed, RegUpd.gpr_setReg, reduceCtorEq, ite_false]
    rw [i₁.esi, i₂.esi]
    exact congrArg (· + _) (hp.2 3 (by decide))

theorem load_ct : RelCT isa (Runs Mid)
    (.block [.alu .sub .esi (.imm 1152), .mov .ecx (.mem (Impl.Sha512.X86.at_ .esp 12)), .mov .eax (.imm 64)])
    fun _ _ => True :=
  Runs.regs [.esp] (fun _ _ _ _ hp i₁ i₂ r hr => by
    rw [List.mem_singleton.mp hr, i₁.esp, i₂.esp]; exact hp.1) (by taint_decide)

theorem finish_ct : RelCT isa (Runs fun s₀ s => FinInv s₀ s s 0)
    (.seq (.loop (.block finishStep) .ne) (.block [.mov .esi (.mem (Impl.Sha512.X86.at_ .esi 1024))]))
    fun _ _ => True :=
  Runs.regs [.eax, .ecx, .esi] (fun _ _ _ _ hp i₁ i₂ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [i₁.eax, i₂.eax]
    · rw [i₁.ecx, i₂.ecx]; exact congrArg (· + _) (hp.2 2 (by decide))
    · rw [i₁.esi, i₂.esi]; exact congrArg (· + _) (hp.2 3 (by decide))) (by taint_decide)

theorem compress_ct : ConstantTime isa compressX86.pre compressX86.pub Impl.Argon2.X86.compress := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := Runs fun s₀ s => s = s₀) ?_ (fun x y ⟨h₁, h₂, hp⟩ => ⟨x, y, h₁, h₂, hp, rfl, rfl⟩) fun _ _ h => h
  unfold Impl.Argon2.X86.compress
  refine RelCT.assoc (RelCT.seq (Runs.step (J := fun s₀ s => InitInv s₀ s 64) (fun s₀ s hp e => by
    subst e; exact WP.seq ((prologue_ok hp).mono fun s₁ h₁ => loop64 (initStep_ok hp) h₁)) init_ct) ?_)
  refine RelCT.seq (Runs.step (fun s₀ s hp h => frame_ok hp h) frame_ct) ?_
  exact RelCT.seq (Runs.step (fun s₀ s hp h => (load_ok hp h).mono fun _ h => h.1) load_ct) finish_ct

/-! ## A state satisfying the precondition -/

/-- Memory holding the arguments `0x1000, 0x1400, 0x2000, 0x3000` at `0x5004`. -/
def satMem : Mem := fun a =>
  if a = 0x5005 then 0x10 else if a = 0x5009 then 0x14 else if a = 0x500D then 0x20 else
  if a = 0x5011 then 0x30 else 0

def satState : State where
  gpr r := match r with
    | .esp => 0x5000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem
  rd := [⟨0x1000, 1024⟩, ⟨0x1400, 1024⟩, ⟨0x5004, 16⟩]
  wr := [⟨0x2000, 1024⟩, ⟨0x3000, 4096⟩]

theorem sat_pre : compressX86.pre satState := by
  have a0 : arg satState 0 = 0x1000 := by decide
  have a1 : arg satState 1 = 0x1400 := by decide
  have a2 : arg satState 2 = 0x2000 := by decide
  have a3 : arg satState 3 = 0x3000 := by decide
  have e : argAddr satState 0 = 0x5004 := by decide
  simp only [compressX86, a0, a1, a2, a3, e]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide⟩ <;>
  exact Region.disjoint_of_sep (by decide)

theorem compress_verified : Verified X86.target Impl.Argon2.X86.compress compressX86 :=
  ⟨fun s hs => correct (pre_of s hs), compress_ct, ⟨satState, sat_pre⟩⟩

end VG.Proof.Argon2.X86
