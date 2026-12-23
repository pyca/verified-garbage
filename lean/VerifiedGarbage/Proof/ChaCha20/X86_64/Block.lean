module

public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Spill
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Impl.ChaCha20.X86_64
public import VerifiedGarbage.Proof.ChaCha20.Spec
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.Range
public import VerifiedGarbage.Spec.ChaCha20.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
import VerifiedGarbage.Proof.ChaCha20.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Spill
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.ChaCha20.X86_64
meta import VerifiedGarbage.Proof.ChaCha20.Spec
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Spec.ChaCha20.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
meta import VerifiedGarbage.Proof.ChaCha20.X86_64.Lit
public import VerifiedGarbage.Spec.ChaCha20
public import VerifiedGarbage.TCB.Artifact
meta import VerifiedGarbage.Spec.ChaCha20
meta import VerifiedGarbage.TCB.Artifact

@[expose] public section

section

/-!
# ChaCha20 block function on x86-64: the rounds
-/

namespace VG.Proof.ChaCha20.X86_64

open VG VG.X86_64 VG.Impl.ChaCha20.X86_64
open VG.Spec.ChaCha20 (Word quarterRound qround innerBlock)
open VG.Proof.ChaCha20

theorem qr_ok {a b c d : Reg} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (s : State) (va vb vc vd : Word)
    (ha : s.gpr a = va.setWidth 64) (hb : s.gpr b = vb.setWidth 64)
    (hc : s.gpr c = vc.setWidth 64) (hd : s.gpr d = vd.setWidth 64) :
    WP isa (.block (qr a b c d)) s fun s' =>
      s'.gpr a = (quarterRound va vb vc vd).1.setWidth 64 ∧
      s'.gpr b = (quarterRound va vb vc vd).2.1.setWidth 64 ∧
      s'.gpr c = (quarterRound va vb vc vd).2.2.1.setWidth 64 ∧
      s'.gpr d = (quarterRound va vb vc vd).2.2.2.setWidth 64 ∧
      (∀ r, r ≠ a → r ≠ b → r ≠ c → r ≠ d → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm := by
  apply WP.of_runBlock
  simp only [↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reducePow, and_self, and_true, qr, runBlock_cons, runStep_some,
    runBlock_nil, exec, execAlu32, execShift32, readSrc32,
    isa, State.setReg32, RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    RegUpd.zf_setReg, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags,
    RegUpd.wr_arithFlags, RegUpd.zf_arithFlags, RegUpd.gpr_setFlags, RegUpd.mem_setFlags,
    RegUpd.rd_setFlags, RegUpd.wr_setFlags, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags,
    RegUpd.xmm_setFlags, ha, hb, hc, hd,
    hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  and_intros
  all_goals first
    | simp only [quarterRound_eq]
    | (intro r h1 h2 h3 h4; simp [h1, h2, h3, h4])

/-! ## Where the words are -/

/-- Word `k` is in its register `wreg k` (rather than its slot): words 8 and 9
when `p = false`, words 10 and 11 when `p = true`, and always the others. -/
def inReg (p : Bool) (k : Nat) : Bool :=
  if k = 8 ∨ k = 9 then !p else if k = 10 ∨ k = 11 then p else true

/-- The low quadword of an SSE register, as `movq r64, xmm` reads it. -/
abbrev lo64 (s : State) (x : XReg) : BitVec 64 := (s.xmm x).extractLsb' 0 64

/-- The state `v` is in the registers and home registers of layout `p`. -/
def Holds (p : Bool) (v : CState) (s : State) : Prop :=
  ∀ k (hk : k < 16), if inReg p k then s.gpr (wreg k) = v[k].setWidth 64
    else lo64 s (xhome k) = v[k].setWidth 64

theorem wreg_ne_rsp (k : Nat) : wreg k ≠ .rsp := by
  unfold wreg; split <;> decide

/-! ## One quarter round -/

/-- The side conditions of `quarter_ok`, decidable for concrete arguments:
the four words are in distinct registers, and no other word in a register
shares one of them. -/
def QSide (p : Bool) (x y z w : Nat) : Bool :=
  inReg p x && inReg p y && inReg p z && inReg p w && [x, y, z, w].Nodup &&
  [wreg x, wreg y, wreg z, wreg w].Nodup &&
  (List.range 16).all fun k => [x, y, z, w].contains k || !inReg p k ||
    !([wreg x, wreg y, wreg z, wreg w].contains (wreg k))

theorem quarter_ok {p : Bool} {x y z w : Nat} (hx : x < 16) (hy : y < 16) (hz : z < 16)
    (hw : w < 16) (hq : QSide p x y z w = true) {v : CState} {s : State}
    (h : Holds p v s) :
    WP isa (quarter x y z w) s fun s' =>
      Holds p (qround v ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩) s' ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ s'.gpr .rsp = s.gpr .rsp := by
  simp only [QSide, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hq
  obtain ⟨⟨⟨⟨⟨⟨ix, iy⟩, iz⟩, iw⟩, nd⟩, nr⟩, others⟩ := hq
  have nd' : (x ≠ y ∧ x ≠ z ∧ x ≠ w) ∧ (y ≠ z ∧ y ≠ w) ∧ z ≠ w := by simpa using nd
  have nr' : (wreg x ≠ wreg y ∧ wreg x ≠ wreg z ∧ wreg x ≠ wreg w) ∧
      (wreg y ≠ wreg z ∧ wreg y ≠ wreg w) ∧ wreg z ≠ wreg w := by simpa using nr
  obtain ⟨⟨nxy, nxz, nxw⟩, ⟨nyz, nyw⟩, nzw⟩ := nd'
  obtain ⟨⟨rxy, rxz, rxw⟩, ⟨ryz, ryw⟩, rzw⟩ := nr'
  have gx := h x hx; have gy := h y hy; have gz := h z hz; have gw := h w hw
  simp only [ix, iy, iz, iw, ite_true] at gx gy gz gw
  refine WP.mono (qr_ok rxy rxz rxw ryz ryw rzw s _ _ _ _ gx gy gz gw)
    fun s' ⟨ha, hb, hc, hd, hr, hm, hrd, hwr, hx'⟩ => ⟨fun k hk => ?_, hm, hrd, hwr, hx',
      hr _ (wreg_ne_rsp x).symm (wreg_ne_rsp y).symm (wreg_ne_rsp z).symm (wreg_ne_rsp w).symm⟩
  rw [qround_get _ _ _ _ _ k hk]
  simp only
  by_cases ew : w = k
  · subst ew; simp only [iw, ite_true]; exact hd
  by_cases ez : z = k
  · subst ez; simp only [iz, ite_true, ew]; exact hc
  by_cases ey : y = k
  · subst ey; simp only [iy, ite_true, ew, ez]; exact hb
  by_cases ex : x = k
  · subst ex; simp only [ix, ite_true, ew, ez, ey]; exact ha
  simp only [ew, ez, ey, ex, ite_false]
  have hk' := h k hk
  have ho := others k hk
  split
  · rename_i hin
    simp only [hin, ite_true] at hk'
    have ho' : wreg k ≠ wreg x ∧ wreg k ≠ wreg y ∧ wreg k ≠ wreg z ∧ wreg k ≠ wreg w := by
      simpa [Ne.symm ex, Ne.symm ey, Ne.symm ez, Ne.symm ew, hin] using ho
    rw [hr _ ho'.1 ho'.2.1 ho'.2.2.1 ho'.2.2.2]; exact hk'
  · rename_i hin
    simp only [hin] at hk'
    simp only [lo64, hx']; exact hk'

/-! ## Addresses in `buf` -/

theorem ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq; simp

theorem ea_at (s : State) (b : Reg) (d : Nat) :
    s.ea (at_ b d) = s.gpr b + BitVec.ofInt 64 (d : Int) := rfl

theorem off_sep (p : Addr) {d e n k : Nat} (hd : d < 2 ^ 32) (he : e < 2 ^ 32) (hn : n ≤ 8)
    (hk : k ≤ 8) (h : d + n ≤ e ∨ e + k ≤ d) :
    Mem.Sep (p + BitVec.ofInt 64 (d : Int)) n (p + BitVec.ofInt 64 (e : Int)) k := by
  rw [ofInt_natCast, ofInt_natCast]; exact Offset.sep p h (by lit_omega) (by lit_omega)

/-- Reading a 32-bit word after writing a (32- or 64-bit) value elsewhere in `buf`. -/
theorem readW_writeW_off (m : Mem) (p : Addr) {w' : Nat} (v : BitVec w') {d e : Nat}
    (hw' : w' = 32 ∨ w' = 64) (hd : d < 2 ^ 32) (he : e < 2 ^ 32) (h : d + 4 ≤ e ∨ e + w' / 8 ≤ d) :
    (m.writeW (p + BitVec.ofInt 64 (e : Int)) v).readW (p + BitVec.ofInt 64 (d : Int)) 32 =
      m.readW (p + BitVec.ofInt 64 (d : Int)) 32 :=
  Mem.readW_writeW_sep (off_sep p hd he (by lit_omega) (by lit_omega) h) (by decide)

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem contains_off {base : Addr} {len off n : Nat} (h : off + n ≤ len) (ho : off < 2 ^ 64) :
    (⟨base, len⟩ : Region).Contains (base + BitVec.ofInt 64 (off : Int)) n := by
  rw [ofInt_natCast]; exact Offset.contains_base base h ho

/-! ## Swapping the pair of third-row words -/

/-- The rounds invariant, relative to the state `s₀` at the start of the rounds:
`buf` waits in `xmm1`. -/
structure RI (buf : Addr) (p : Bool) (v : CState) (s₀ s : State) : Prop where
  holds : Holds p v s
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  xmm1 : lo64 s .xmm1 = buf
  rsp : s.gpr .rsp = s₀.gpr .rsp

theorem quarter_step {p : Bool} {x y z w : Nat} (hx : x < 16) (hy : y < 16) (hz : z < 16)
    (hw : w < 16) (hq : QSide p x y z w = true) {buf : Addr} {v : CState} {s₀ s : State}
    (h : RI buf p v s₀ s) :
    WP isa (quarter x y z w) s (RI buf p (qround v ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩) s₀) :=
  WP.mono (quarter_ok hx hy hz hw hq h.holds) fun _ ⟨hh, hm, hrd, hwr, hx', hrsp⟩ =>
    ⟨hh, hm.trans h.mem, hrd.trans h.rd, hwr.trans h.wr, by simp only [lo64, hx']; exact h.xmm1,
      hrsp.trans h.rsp⟩

abbrev bufR (buf : Addr) : Region := ⟨buf, 256⟩

theorem in_buf {rs ws : List Region} {buf : Addr} (hw : bufR buf ∈ ws) {d n : Nat} (h : d + n ≤ 256) :
    InRegions (rs ++ ws) (buf + BitVec.ofInt 64 (d : Int)) n :=
  ⟨bufR buf, List.mem_append_right _ hw, contains_off h (by lit_omega)⟩

theorem out_buf {ws : List Region} {buf : Addr} (hw : bufR buf ∈ ws) {d n : Nat} (h : d + n ≤ 256) :
    InRegions ws (buf + BitVec.ofInt 64 (d : Int)) n :=
  ⟨bufR buf, hw, contains_off h (by lit_omega)⟩

theorem lo64_movq (s : State) (x : XReg) (r : Reg) :
    lo64 (s.setXmm x ((0 : BitVec 64) ++ s.gpr r)) x = s.gpr r := by
  rw [lo64, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]

set_option linter.unusedSimpArgs false in
/-- The words after the swap of the third-row words `i, i + 1` (to their home
registers) and `j, j + 1` (to `r14, r15`). -/
theorem holds_swap {v : CState} {s s' : State} {p : Bool} {i j : Nat}
    (hij : (p = false ∧ i = 8 ∧ j = 10) ∨ (p = true ∧ i = 10 ∧ j = 8)) (h : Holds p v s)
    (g14 : s'.gpr .r14 = lo64 s (xhome j)) (g15 : s'.gpr .r15 = lo64 s (xhome (j + 1)))
    (g : ∀ r, r ≠ .r14 → r ≠ .r15 → s'.gpr r = s.gpr r)
    (xi : lo64 s' (xhome i) = s.gpr .r14) (xi1 : lo64 s' (xhome (i + 1)) = s.gpr .r15)
    (xj : lo64 s' (xhome j) = lo64 s (xhome j)) (xj1 : lo64 s' (xhome (j + 1)) = lo64 s (xhome (j + 1))) :
    Holds (!p) v s' := by
  intro k hk
  have hk' := h k hk
  by_cases hs : 8 ≤ k ∧ k ≤ 11
  · have hk4 : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega_using [hs]
    rcases hij with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hk4 with rfl | rfl | rfl | rfl <;>
    simp only [inReg, wreg, Nat.reduceAdd, Nat.reduceEqDiff, or_true, or_false,
      ↓reduceIte, reduceCtorEq, Bool.not_false, Bool.not_true, Bool.false_eq_true] at hk' xi xi1 xj xj1 g14 g15 ⊢ <;>
    first
      | exact xi.trans hk'
      | exact xi1.trans hk'
      | exact g14.trans hk'
      | exact g15.trans hk'
      | exact xj.trans hk'
      | exact xj1.trans hk'
  · have e1 : ¬(k = 8 ∨ k = 9) := by omega_using [hs]
    have e2 : ¬(k = 10 ∨ k = 11) := by omega_using [hs]
    have hr : inReg (!p) k = inReg p k := by simp only [inReg, e1, e2, ite_false]
    have hw : wreg k ≠ .r14 ∧ wreg k ≠ .r15 :=
      (show ∀ k < 16, ¬(8 ≤ k ∧ k ≤ 11) → wreg k ≠ .r14 ∧ wreg k ≠ .r15 by decide) k hk hs
    have hin : inReg p k = true := by simp only [inReg, e1, e2, ite_false]
    simp only [hr, hin, ite_true] at hk' ⊢
    rw [g _ hw.1 hw.2]; exact hk'

set_option linter.unusedSimpArgs false in
theorem swap_step {p : Bool} {buf : Addr} {v : CState} {s₀ s : State} (h : RI buf p v s₀ s) :
    WP isa (swap (if p then 10 else 8) (if p then 8 else 10)) s (RI buf (!p) v s₀) := by
  cases p
  · apply WP.of_runBlock
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, swap, xhome, runBlock_cons, runStep_some,
      runBlock_nil, exec, XOp.exec, isa, Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨holds_swap (i := 8) (j := 10) (.inl ⟨rfl, rfl, rfl⟩) h.holds ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [lo64, xhome, RegUpd.gpr_setReg, RegUpd.xmm_setReg,
      RegUpd.gpr_setXmm, RegUpd.mem_setReg, RegUpd.mem_setXmm, RegUpd.rd_setReg, RegUpd.rd_setXmm,
      RegUpd.wr_setReg, RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
      BitVec.extractLsb'_append_eq_right, ite_true, ite_false, h.mem, h.rd, h.wr, h.rsp] <;>
    first | rfl | exact h.xmm1 | exact BitVec.extractLsb'_append_eq_right .. | (intro r h1 h2; simp only [h1, h2, ite_false])
  · apply WP.of_runBlock
    simp only [↓reduceIte, Nat.reduceAdd, swap, xhome, runBlock_cons, runStep_some,
      runBlock_nil, exec, XOp.exec, isa, Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨holds_swap (i := 10) (j := 8) (.inr ⟨rfl, rfl, rfl⟩) h.holds ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [lo64, xhome, RegUpd.gpr_setReg, RegUpd.xmm_setReg,
      RegUpd.gpr_setXmm, RegUpd.mem_setReg, RegUpd.mem_setXmm, RegUpd.rd_setReg, RegUpd.rd_setXmm,
      RegUpd.wr_setReg, RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
      BitVec.extractLsb'_append_eq_right, ite_true, ite_false, h.mem, h.rd, h.wr, h.rsp] <;>
    first | rfl | exact h.xmm1 | exact BitVec.extractLsb'_append_eq_right .. | (intro r h1 h2; simp only [h1, h2, ite_false])

/-! ## Double rounds -/

theorem doubleRound_ok {buf : Addr} {v : CState} {s₀ s : State} (h : RI buf false v s₀ s) :
    WP isa doubleRound s (RI buf false (innerBlock v) s₀) := by
  unfold doubleRound
  refine WP.seq (WP.mono (quarter_step (x := 0) (y := 4) (z := 8) (w := 12) (by decide) (by decide)
    (by decide) (by decide) (by decide) h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (quarter_step (x := 1) (y := 5) (z := 9) (w := 13) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₁) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (swap_step (p := false) h₂) fun s₃ h₃ => ?_)
  refine WP.seq (WP.mono (quarter_step (x := 2) (y := 6) (z := 10) (w := 14) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₃) fun s₄ h₄ => ?_)
  refine WP.seq (WP.mono (quarter_step (x := 3) (y := 7) (z := 11) (w := 15) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₄) fun s₅ h₅ => ?_)
  refine WP.seq (WP.mono (quarter_step (x := 0) (y := 5) (z := 10) (w := 15) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₅) fun s₆ h₆ => ?_)
  refine WP.seq (WP.mono (quarter_step (x := 1) (y := 6) (z := 11) (w := 12) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₆) fun s₇ h₇ => ?_)
  refine WP.seq (WP.mono (swap_step (p := true) h₇) fun s₈ h₈ => ?_)
  refine WP.seq (WP.mono (quarter_step (x := 2) (y := 7) (z := 8) (w := 13) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₈) fun s₉ h₉ => ?_)
  exact WP.mono (quarter_step (x := 3) (y := 4) (z := 9) (w := 14) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₉) fun _ h => h

theorem rounds_ok {buf : Addr} {v : CState} {s₀ : State} (h : Holds false v s₀)
    (hbuf : lo64 s₀ .xmm1 = buf) :
    ∀ n, WP isa (rounds n) s₀ (RI buf false (Nat.repeat innerBlock n v) s₀)
  | 0 => WP.block_nil ⟨h, rfl, rfl, rfl, hbuf, rfl⟩
  | n + 1 => WP.seq (WP.mono (rounds_ok h hbuf n) fun _ h' => doubleRound_ok h')

end VG.Proof.ChaCha20.X86_64

end

/-!
# ChaCha20 block function on x86-64: the whole function
-/

namespace VG.Proof.ChaCha20

open Spec.ChaCha20 VG.X86_64

/-- X86-64 contract for `vg_chacha20_block(state: *const [u32; 16], buf: *mut
[u32; 64])`: writes `block` of the state at `state` to the first 16 words of
`buf`.

The code may read `state` (64 bytes) and read and write `buf` (256 bytes; its
first 64 bytes hold the result on exit, and the rest is scratch space whose
contents on exit are unspecified), and leaves `rsi` as it was. `buf` may not
overlap `state` or the return address on the stack. The pointers are public;
the state (key, counter and nonce) is secret. -/
def blockX86_64 : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 64⟩
    let buf : Region := ⟨s.gpr .rsi, 256⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [state] ∧ s.wr = [buf] ∧ buf.Disjoint state ∧ ret.Disjoint buf
  post s s' := stateAt s'.mem (s.gpr .rsi) = block (stateAt s.mem (s.gpr .rdi)) ∧
    s'.gpr .rsi = s.gpr .rsi
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi

end VG.Proof.ChaCha20

namespace VG.Proof.ChaCha20.X86_64

open VG VG.X86_64 VG.Impl.ChaCha20.X86_64
open VG.Spec.ChaCha20 (Word stateAt innerBlock)

/-- An address `buf + d` as the code computes it. -/
abbrev bufAt (buf : Addr) (d : Nat) : Addr := buf + BitVec.ofInt 64 (d : Int)

theorem in_lt {k : Nat} (hk : k < 16) : inOff k + 4 ≤ 256 := by simp only [inOff]; omega_using [hk]
theorem out_lt {k : Nat} (hk : k < 16) : outOff k + 4 ≤ 256 := by simp only [outOff]; omega_using [hk]

/-! ## Copying the state -/

set_option linter.unusedSimpArgs false in
theorem copyWord_ok {k : Nat} (hk : k < 16) {s : State} {st buf : Addr} (hrdi : s.gpr .rdi = st)
    (hrsi : s.gpr .rsi = buf) (hin : InRegions (s.rd ++ s.wr) (bufAt st (4 * k)) 4)
    (hw : bufR buf ∈ s.wr) :
    WP isa (.block (copyWord k)) s fun s' =>
      s'.mem = s.mem.writeW (bufAt buf (inOff k)) (s.mem.readW (bufAt st (4 * k)) 32) ∧
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ((k = 10 ∨ k = 11) → lo64 s' (xhome k) = (s.mem.readW (bufAt st (4 * k)) 32).setWidth 64) ∧
      (∀ x, (¬(k = 10 ∨ k = 11) ∨ x ≠ xhome k) → s'.xmm x = s.xmm x) := by
  have o₁ := out_buf hw (d := inOff k) (n := 4) (in_lt hk)
  apply WP.of_runBlock
  by_cases h : k = 10 ∨ k = 11
  · simp only [reduceCtorEq, ↓reduceIte, copyWord, h, List.cons_append,
      List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
      exec, XOp.exec, readSrc32, isa, ea_at, State.load32, State.store32,
      State.setReg32, RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
      RegUpd.xmm_setReg, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm,
      RegUpd.cf_setReg, RegUpd.zf_setReg, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
      Nat.reduceLeDiff, and_self,
      hrdi, hin, hrsi, o₁, Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, fun r hr => by simp [hr], trivial, trivial, fun _ => ?_, fun x hx => ?_⟩
    · rw [lo64, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]
    · obtain hx : x ≠ xhome k := hx.resolve_left (fun hn => hn trivial)
      exact RegUpd.xmm_setXmm_of_ne (h := hx) ..
  · simp only [reduceCtorEq, ↓reduceIte, copyWord, h, List.append_nil,
      runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32,
      isa, ea_at, State.load32, State.store32, State.setReg32,
      RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.xmm_setReg,
      RegUpd.cf_setReg, RegUpd.zf_setReg, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
      Nat.reduceLeDiff, and_self,
      hrdi, hin, hrsi, o₁, Option.map_some, Option.some.injEq, exists_eq_left']
    exact ⟨trivial, fun r hr => by simp [hr], trivial, trivial, fun h' => h'.elim, fun _ _ => trivial⟩

/-! ## Offsets -/

/-- A sub-range `[a, a + len)` of `buf` contains `[d, d + n)`. -/
theorem contains_sub (p : Addr) {a len d n : Nat} (h1 : a ≤ d) (h2 : d + n ≤ a + len)
    (h3 : a + len < 2 ^ 32) :
    (⟨bufAt p a, len⟩ : Region).Contains (bufAt p d) n := by
  simp only [bufAt, ofInt_natCast]; exact Offset.contains p h1 h2 (by lit_omega)

/-- Two sub-ranges of `buf` that do not overlap. -/
theorem disjoint_sub (p : Addr) {a la b lb : Nat} (h : a + la ≤ b ∨ b + lb ≤ a)
    (ha : a + la < 2 ^ 32) (hb : b + lb < 2 ^ 32) :
    (⟨bufAt p a, la⟩ : Region).Disjoint ⟨bufAt p b, lb⟩ := by
  simp only [bufAt, ofInt_natCast]; exact Offset.disjoint p h (by lit_omega) (by lit_omega)

/-- A sub-range of `buf` is inside `buf`. -/
theorem sub_buf (p : Addr) {a len : Nat} (h : a + len ≤ 256) :
    Region.Sub ⟨bufAt p a, len⟩ (bufR p) := by
  simp only [bufAt, ofInt_natCast]; exact Offset.sub_base p h

/-- The output area of `buf`. -/
abbrev outR (p : Addr) : Region := ⟨bufAt p 0, 64⟩
/-- Everything in `buf` but the saved registers: output, input copy and slots. -/
abbrev workR (p : Addr) : Region := ⟨bufAt p 0, 144⟩

theorem sub_work (p : Addr) {a len : Nat} (h : a + len ≤ 144) :
    Region.Sub ⟨bufAt p a, len⟩ (workR p) := by
  simp only [workR, bufAt, ofInt_natCast]; exact Offset.sub p (by lit_omega) (by lit_omega)

theorem frame_work {p : Addr} {a len : Nat} (h : a + len ≤ 144) {m m' : Mem}
    (hf : Frame [⟨bufAt p a, len⟩] m m') : Frame [workR p] m m' :=
  hf.sub fun r hr => ⟨workR p, List.mem_singleton_self _, by
    simp only [List.mem_singleton] at hr; subst hr; exact sub_work p h⟩

/-! ## The precondition -/

section
variable (s₀ : State)
abbrev st : Addr := s₀.gpr .rdi
abbrev buf : Addr := s₀.gpr .rsi
abbrev stR : Region := ⟨st s₀, 64⟩
abbrev retR : Region := ⟨s₀.gpr .rsp, 8⟩
/-- The input state. -/
abbrev V : CState := stateAt s₀.mem (st s₀)
end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [stR s₀]
  wr : s₀.wr = [bufR (buf s₀)]
  buf_st : (bufR (buf s₀)).Disjoint (stR s₀)
  ret_buf : (retR s₀).Disjoint (bufR (buf s₀))

theorem pre_of (s₀ : State) (h : Proof.ChaCha20.blockX86_64.pre s₀) : Pre s₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem Pre.hw {s₀ : State} (hp : Pre s₀) : bufR (buf s₀) ∈ s₀.wr := by simp [hp.wr]

theorem Pre.in_st {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 16) (ws : List Region) :
    InRegions (s₀.rd ++ ws) (bufAt (st s₀) (4 * k)) 4 :=
  ⟨stR s₀, by simp [hp.rd], contains_off (by lit_omega) (by lit_omega)⟩

theorem V_get (s₀ : State) {k : Nat} (hk : k < 16) :
    (V s₀)[k] = s₀.mem.readW (bufAt (st s₀) (4 * k)) 32 := by
  simp only [V, stateAt, Vector.getElem_ofFn, bufAt, ofInt_natCast]

/-- Reading the input state after writes to `buf` only. -/
theorem read_st {s₀ : State} (hp : Pre s₀) {m : Mem} (hf : Frame [bufR (buf s₀)] s₀.mem m)
    {k : Nat} (hk : k < 16) : m.readW (bufAt (st s₀) (4 * k)) 32 = (V s₀)[k] := by
  rw [V_get _ hk]
  exact hf.readW (r := stR s₀) (contains_off (by lit_omega) (by lit_omega))
    (by simpa using hp.buf_st.symm) (by decide)

/-! ## Phase 2: copying the state -/

/-- The copy invariant after `n` words, relative to the state `s₁` after the prologue's stores. -/
structure CI (s₀ s₁ : State) (n : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .rax → s.gpr r = s₁.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [⟨bufAt (buf s₀) 64, 80⟩] s₁.mem s.mem
  inw : ∀ j (hj : j < 16), j < n → s.mem.readW (bufAt (buf s₀) (inOff j)) 32 = (V s₀)[j]
  home : ∀ j (hj : j < 16), j < n → (j = 10 ∨ j = 11) → lo64 s (xhome j) = (V s₀)[j].setWidth 64

theorem copy_step {s₀ s₁ : State} (hp : Pre s₀) (h₁ : s₁.gpr = s₀.gpr)
    (hf₁ : Frame [bufR (buf s₀)] s₀.mem s₁.mem) {n : Nat} (hn : n < 16)
    {s : State} (hc : CI s₀ s₁ n s) : WP isa (.block (copyWord n)) s (CI s₀ s₁ (n + 1)) := by
  have hrdi : s.gpr .rdi = st s₀ := by rw [hc.gpr _ (by decide), h₁]
  have hrsi : s.gpr .rsi = buf s₀ := by rw [hc.gpr _ (by decide), h₁]
  have hfs : Frame [bufR (buf s₀)] s₀.mem s.mem :=
    hf₁.trans (hc.frame.sub fun r hr => ⟨bufR (buf s₀), List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact sub_buf _ (by lit_omega)⟩)
  refine WP.mono (copyWord_ok hn hrdi hrsi (by rw [hc.rd, hc.wr]; exact hp.in_st hn _)
    (by rw [hc.wr]; exact hp.hw)) fun s' ⟨hm, hg, hrd, hwr, hh, hxk⟩ => ?_
  have hx : s.mem.readW (bufAt (st s₀) (4 * n)) 32 = (V s₀)[n] := read_st hp hfs hn
  have cin : (⟨bufAt (buf s₀) 64, 80⟩ : Region).Contains (bufAt (buf s₀) (inOff n)) (32 / 8) :=
    contains_sub _ (by simp [inOff]) (by simp [inOff]; omega_using [hn]) (by lit_omega)
  refine ⟨fun r hr => (hg r hr).trans (hc.gpr r hr), hrd.trans hc.rd, hwr.trans hc.wr, ?_, ?_, ?_⟩
  · rw [hm]; exact hc.frame.writeW (List.mem_singleton_self _) _ cin
  · intro j hj hjn
    rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · rw [readW_writeW_off _ _ _ (by lit_omega) (by simp [inOff]; omega_using [hj]) (by simp [inOff]; omega_using [hn])
          (by simp [inOff]; omega_using [hjn])]
      exact hc.inw j hj hjn
    · rw [hx, Mem.readW_writeW_self32]
  · intro j hj hjn h1011
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · obtain hne : ¬(n = 10 ∨ n = 11) ∨ xhome j ≠ xhome n := by
        by_cases h : n = 10 ∨ n = 11
        · right
          obtain ⟨rfl, rfl⟩ : j = 10 ∧ n = 11 := by omega_using [h, h1011, hjn]
          decide
        · exact .inl h
      rw [lo64, hxk _ hne]; exact hc.home j hj hjn h1011
    · rw [hh h1011, hx]

/-! ## Phase 5: storing the rounds' result -/

/-- Where word `j` of the rounds' result `R` is once `buf` is back in `rsi`:
word 5 in `xmm2`, words 10 and 11 in their home registers, the others in
their registers. -/
def Final (R : CState) (s : State) (j : Nat) (hj : j < 16) : Prop :=
  if j = 5 then lo64 s .xmm2 = R[j].setWidth 64
  else if j = 10 ∨ j = 11 then lo64 s (xhome j) = R[j].setWidth 64
  else s.gpr (wreg j) = R[j].setWidth 64

/-- The store invariant after `n` words: the result `R` is in the output for
words `< n`, and still where `Final` says for the others. -/
structure SI (p : Addr) (R : CState) (sB : State) (n : Nat) (s : State) : Prop where
  out : ∀ j (hj : j < 16), j < n → s.mem.readW (bufAt p (outOff j)) 32 = R[j]
  rest : ∀ j (hj : j < 16), n ≤ j → Final R s j hj
  frame : Frame [outR p] sB.mem s.mem
  rsi : s.gpr .rsi = p
  rsp : s.gpr .rsp = sB.gpr .rsp
  rd : s.rd = sB.rd
  wr : s.wr = sB.wr

theorem wreg_ne_rax {j : Nat} (h : 1 ≤ j) (hj : j < 16) : wreg j ≠ .rax :=
  (show ∀ j < 16, 1 ≤ j → wreg j ≠ .rax by decide) j hj h

theorem setWidth_lo {v : BitVec 64} {w : Word} (h : v = w.setWidth 64) : v.setWidth 32 = w := by
  rw [h, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

set_option linter.unusedSimpArgs false in
theorem store_step {p : Addr} {R : CState} {sB : State} (hw : bufR p ∈ sB.wr) {n : Nat} (hn : n < 16)
    {s : State} (hs : SI p R sB n s) : WP isa (.block (storeWord n)) s (SI p R sB (n + 1)) := by
  have hw' : bufR p ∈ s.wr := hs.wr ▸ hw
  have o := out_buf hw' (d := outOff n) (n := 4) (out_lt hn)
  have cout : (outR p).Contains (bufAt p (outOff n)) (32 / 8) :=
    contains_sub _ (by lit_omega) (by simp [outOff]; omega_using [hn]) (by lit_omega)
  have hr := hs.rest n hn (Nat.le_refl _)
  have hrsi := hs.rsi
  /- The new memory is the old one with `R[n]` written to output word `n`. -/
  suffices key : ∀ s', s'.mem = s.mem.writeW (bufAt p (outOff n)) R[n] →
      (∀ j, j < 16 → n < j → s'.gpr (wreg j) = s.gpr (wreg j)) → s'.xmm = s.xmm →
      s'.gpr .rsi = s.gpr .rsi → s'.gpr .rsp = s.gpr .rsp → s'.rd = s.rd → s'.wr = s.wr →
      SI p R sB (n + 1) s' by
    apply WP.of_runBlock
    by_cases h5 : n = 5
    · subst h5
      simp only [Final, ite_true] at hr
      simp only [↓reduceIte, storeWord, runBlock_cons, runStep_some, runBlock_nil, exec,
        isa, ea_at, State.store32, RegUpd.gpr_setReg, RegUpd.xmm_setReg, RegUpd.mem_setReg,
        RegUpd.rd_setReg, RegUpd.wr_setReg, reduceCtorEq, ite_false, hrsi, o, Option.map_some,
        Option.some.injEq, exists_eq_left']
      refine key _ ?_ (fun j hj hnj => ?_) rfl (by simp [RegUpd.gpr_setReg])
        (by simp [RegUpd.gpr_setReg]) rfl rfl
      · simp only [RegUpd.gpr_setReg, RegUpd.mem_setReg, ite_true]
        rw [setWidth_lo hr]
      · simp [RegUpd.gpr_setReg, wreg_ne_rax (show 1 ≤ j by omega_using [hnj]) hj]
    by_cases h : n = 10 ∨ n = 11
    · simp only [Final, h5, h, ite_true, ite_false] at hr
      simp only [↓reduceIte, storeWord, h5, h, runBlock_cons, runStep_some, runBlock_nil, exec,
        isa, ea_at, State.store32, RegUpd.gpr_setReg, RegUpd.xmm_setReg, RegUpd.mem_setReg,
        RegUpd.rd_setReg, RegUpd.wr_setReg, reduceCtorEq, ite_false, hrsi, o, Option.map_some,
        Option.some.injEq, exists_eq_left']
      refine key _ ?_ (fun j hj hnj => ?_) rfl (by simp [RegUpd.gpr_setReg])
        (by simp [RegUpd.gpr_setReg]) rfl rfl
      · simp only [RegUpd.gpr_setReg, RegUpd.mem_setReg, ite_true]
        rw [setWidth_lo hr]
      · simp [RegUpd.gpr_setReg, wreg_ne_rax (show 1 ≤ j by omega_using [hnj]) hj]
    · simp only [Final, h5, h, ite_false] at hr
      simp only [↓reduceIte, storeWord, h5, h, runBlock_cons,
        runStep_some, runBlock_nil, exec, isa, ea_at,
        State.store32, hrsi, o, setWidth_lo hr, Option.some.injEq, exists_eq_left']
      exact key _ rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl
  intro s' hm hg hx hrsi' hrsp' hrd hwr
  refine ⟨fun j hj hjn => ?_, fun j hj hjn => ?_, ?_, hrsi'.trans hs.rsi, hrsp'.trans hs.rsp,
    hrd.trans hs.rd, hwr.trans hs.wr⟩
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
    · rw [readW_writeW_off _ _ _ (by lit_omega) (by simp [outOff]; omega_using [hj]) (by simp [outOff]; omega_using [hn])
        (by simp [outOff]; omega_using [hjn])]
      exact hs.out j hj hjn
    · exact Mem.readW_writeW_self32 _ _ _
  · have hr' := hs.rest j hj (by lit_omega)
    simp only [Final, lo64] at hr' ⊢
    rw [hx, hg j hj (by lit_omega)]
    exact hr'
  · rw [hm]; exact hs.frame.writeW (List.mem_singleton_self _) _ cout

/-! ## Phase 6: adding the input state -/

/-- The add invariant after `n` words. -/
structure AI (p : Addr) (R v : CState) (sB : State) (n : Nat) (s : State) : Prop where
  out : ∀ j (hj : j < 16), s.mem.readW (bufAt p (outOff j)) 32 = if j < n then R[j] + v[j] else R[j]
  inw : ∀ j (hj : j < 16), s.mem.readW (bufAt p (inOff j)) 32 = v[j]
  frame : Frame [outR p] sB.mem s.mem
  rsi : s.gpr .rsi = p
  rsp : s.gpr .rsp = sB.gpr .rsp
  rd : s.rd = sB.rd
  wr : s.wr = sB.wr

theorem add_step {p : Addr} {R v : CState} {sB : State} (hw : bufR p ∈ sB.wr) {n : Nat} (hn : n < 16)
    {s : State} (hs : AI p R v sB n s) : WP isa (.block (addWord n)) s (AI p R v sB (n + 1)) := by
  have hw' : bufR p ∈ s.wr := hs.wr ▸ hw
  have o := out_buf hw' (d := outOff n) (n := 4) (out_lt hn)
  have io := in_buf (rs := s.rd) hw' (d := outOff n) (n := 4) (out_lt hn)
  have ii := in_buf (rs := s.rd) hw' (d := inOff n) (n := 4) (in_lt hn)
  have cout : (outR p).Contains (bufAt p (outOff n)) (32 / 8) :=
    contains_sub _ (by lit_omega) (by simp [outOff]; omega_using [hn]) (by lit_omega)
  have ho := hs.out n hn
  simp only [Nat.lt_irrefl, ite_false] at ho
  have hi := hs.inw n hn
  have hrsi := hs.rsi
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLeDiff, Nat.reducePow, addWord, runBlock_cons,
    runStep_some, runBlock_nil, exec, execAlu32, readSrc32, isa, ea_at,
    State.load32, State.store32, State.setReg32, State.setReg, arithFlags, State.setFlags, hrsi, o,
    io, ii, ho, hi, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
    Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨fun j hj => ?_, fun j hj => ?_, hs.frame.writeW (List.mem_singleton_self _) _ cout,
    by simpa using hs.rsi, by simpa using hs.rsp, hs.rd, hs.wr⟩
  · by_cases hjn : j = n
    · subst hjn; simp [bufAt, Mem.readW_writeW_self32]
    · rw [readW_writeW_off _ _ _ (by lit_omega) (by simp [outOff]; omega_using [hj]) (by simp [outOff]; omega_using [hn])
        (by simp [outOff]; omega_using [hjn]), hs.out j hj]
      split <;> split <;> first | rfl | omega
  · rw [readW_writeW_off _ _ _ (by lit_omega) (by simp [inOff]; omega_using [hj]) (by simp [outOff]; omega_using [hn])
      (by simp [inOff, outOff]; omega_using [hn])]
    exact hs.inw j hj

/-! ## Phase 1: saving the callee-saved registers -/

theorem saved_bound : ∀ p ∈ saved, 144 ≤ p.2 ∧ p.2 + 8 ≤ 192 := by decide

theorem slot_buf {ws : List Region} {buf : Addr} (hw : bufR buf ∈ ws) {p : Reg × Nat}
    (hp : p ∈ saved) : InRegions ws (Spill.slot buf p.2) 8 := by
  have := saved_bound p hp
  exact ⟨bufR buf, hw, Offset.contains_base _ (by omega_using [this]) (by omega_using [this])⟩

/-- The memory after the prologue's stores. -/
abbrev saveMem (s₀ : State) : Mem := Spill.saveMem s₀.mem (buf s₀) s₀.gpr saved

/-- The callee-saved registers are saved in `buf`. -/
abbrev Saved (s₀ : State) (m : Mem) : Prop := Spill.Saved m (buf s₀) s₀.gpr saved

theorem save_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block save) s₀ fun s₁ =>
      s₁.gpr = s₀.gpr ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr ∧ s₁.mem = saveMem s₀ :=
  Spill.save_ok .rsi saved s₀ fun _ hp' => slot_buf hp.hw hp'

theorem saveMem_saved (s₀ : State) : Saved s₀ (saveMem s₀) :=
  Spill.saveMem_saved _ _ _ _ (by decide)

theorem saveMem_frame (s₀ : State) : Frame [bufR (buf s₀)] s₀.mem (saveMem s₀) :=
  Spill.saveMem_frame_base _ _ _ _ (fun p hp => by have := saved_bound p hp; omega_using [this]) (by decide)

theorem saved_frame {s₀ : State} {m m' : Mem} (h : Saved s₀ m) (hf : Frame [workR (buf s₀)] m m') :
    Saved s₀ m' := by
  refine Spill.Saved.frame h hf fun p hp r hr => ?_
  rw [List.mem_singleton.mp hr]
  have := saved_bound p hp
  have hd := disjoint_sub (buf s₀) (a := p.2) (la := 8) (b := 0) (lb := 144) (by omega_using [this]) (by omega_using [this])
    (by lit_omega)
  simp only [bufAt, ofInt_natCast] at hd
  exact hd

/-! ## Phase 3: loading the registers -/

theorem load_eq : load = [
    .mov32 .rax (.mem (at_ .rsi (inOff 0))), .mov32 .rbx (.mem (at_ .rsi (inOff 1))),
    .mov32 .rcx (.mem (at_ .rsi (inOff 2))), .mov32 .rdx (.mem (at_ .rsi (inOff 3))),
    .mov32 .rdi (.mem (at_ .rsi (inOff 4))),
    .mov32 .r8 (.mem (at_ .rsi (inOff 6))), .mov32 .r9 (.mem (at_ .rsi (inOff 7))),
    .mov32 .r14 (.mem (at_ .rsi (inOff 8))), .mov32 .r15 (.mem (at_ .rsi (inOff 9))),
    .mov32 .r10 (.mem (at_ .rsi (inOff 12))), .mov32 .r11 (.mem (at_ .rsi (inOff 13))),
    .mov32 .r12 (.mem (at_ .rsi (inOff 14))), .mov32 .r13 (.mem (at_ .rsi (inOff 15))),
    .xop (.movq .xmm1 .rsi), .mov32 .rsi (.mem (at_ .rsi (inOff 5)))] := rfl

set_option simprocs false in
set_option linter.unusedSimpArgs false in
theorem load_ok {s₀ s₁ : State} (hp : Pre s₀) (h₁ : s₁.gpr = s₀.gpr) {s : State}
    (hc : CI s₀ s₁ 16 s) :
    WP isa (.block load) s fun s' =>
      Holds false (V s₀) s' ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      lo64 s' .xmm1 = buf s₀ ∧ s'.gpr .rsp = s₀.gpr .rsp := by
  have hrsi : s.gpr .rsi = buf s₀ := by rw [hc.gpr _ (by decide), h₁]
  have hrsp : s.gpr .rsp = s₀.gpr .rsp := by rw [hc.gpr _ (by decide), h₁]
  have hw : bufR (buf s₀) ∈ s.wr := by rw [hc.wr]; exact hp.hw
  have hin : ∀ k, k < 16 → InRegions (s.rd ++ s.wr) (buf s₀ + BitVec.ofInt 64 ((inOff k : Nat) : Int)) 4 :=
    fun k hk => in_buf hw (in_lt hk)
  have v : ∀ k (hk : k < 16), s.mem.readW (buf s₀ + BitVec.ofInt 64 ((inOff k : Nat) : Int)) 32 =
      (V s₀)[k] := fun k hk => hc.inw k hk hk
  apply WP.of_runBlock
  rw [load_eq]
  simp (config := {decide := true}) only [runBlock_cons, runStep_some,
    runBlock_nil, exec, XOp.exec, readSrc32, isa, ea_at, State.load32,
    State.setReg32, RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm, hrsi,
    hin _ (show 0 < 16 by decide), hin _ (show 1 < 16 by decide),
    hin _ (show 2 < 16 by decide), hin _ (show 3 < 16 by decide), hin _ (show 4 < 16 by decide),
    hin _ (show 5 < 16 by decide), hin _ (show 6 < 16 by decide), hin _ (show 7 < 16 by decide),
    hin _ (show 8 < 16 by decide), hin _ (show 9 < 16 by decide), hin _ (show 12 < 16 by decide),
    hin _ (show 13 < 16 by decide), hin _ (show 14 < 16 by decide), hin _ (show 15 < 16 by decide),
    ite_true, ite_false, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨fun k hk => ?_, trivial, trivial, trivial, ?_, by simp [hrsp]⟩
  rotate_left
  · rw [lo64, RegUpd.xmm_setReg, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]
  have v' : ∀ k (hk : k < 16), s.mem.readW (buf s₀ + BitVec.ofNat 64 (inOff k)) 32 = (V s₀)[k] :=
    fun k hk => by rw [← ofInt_natCast]; exact v k hk
  have hm : ∀ k (hk : k < 16), (k = 10 ∨ k = 11) → lo64 s (xhome k) = (V s₀)[k].setWidth 64 :=
    fun k hk h => hc.home k hk hk h
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
  first
    | omega
    | simp (config := {decide := true}) only [wreg, xhome, lo64, ite_true, ite_false, ofInt_natCast,
        RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.xmm_setReg, RegUpd.xmm_setXmm_of_ne] <;>
      first
        | rw [v' _ (by decide)]
        | exact hm 10 (by decide) (by decide)
        | exact hm 11 (by decide) (by decide)

set_option linter.unusedSimpArgs false in
/-- After the rounds: word 5 into `xmm2` and `buf` back into `rsi`. -/
theorem unpark_ok {buf : Addr} {R : CState} {s₀ s : State} (h : RI buf false R s₀ s) :
    WP isa (.block unpark) s fun s' =>
      (∀ j (hj : j < 16), Final R s' j hj) ∧ s'.mem = s₀.mem ∧ s'.gpr .rsi = buf ∧
      s'.gpr .rsp = s₀.gpr .rsp ∧ s'.rd = s₀.rd ∧ s'.wr = s₀.wr := by
  apply WP.of_runBlock
  simp only [unpark, runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, isa,
    Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨fun j hj => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setXmm, h.mem],
    ?_, ?_, by simp only [RegUpd.rd_setReg, RegUpd.rd_setXmm, h.rd],
    by simp only [RegUpd.wr_setReg, RegUpd.wr_setXmm, h.wr]⟩
  · have hk := h.holds j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first
      | omega
      | simp only [reduceCtorEq, ↓reduceIte, Final, inReg, wreg, xhome, lo64, ite_true, ite_false,
          RegUpd.gpr_setReg, RegUpd.gpr_setXmm, RegUpd.xmm_setReg, RegUpd.xmm_setXmm_self,
          RegUpd.xmm_setXmm_of_ne, BitVec.extractLsb'_append_eq_right] at hk ⊢ <;> exact hk
  · simp only [RegUpd.gpr_setReg, ite_true, lo64, RegUpd.xmm_setXmm_of_ne (h := (show ¬(XReg.xmm1 = .xmm2) by decide))]
    exact h.xmm1
  · simp only [reduceCtorEq, ↓reduceIte, RegUpd.gpr_setReg, RegUpd.gpr_setXmm, ite_false, h.rsp]

/-! ## Phase 7: restoring the callee-saved registers -/

theorem restore_ok {s₀ : State} {s : State} (hs : Saved s₀ s.mem) (hrsi : s.gpr .rsi = buf s₀)
    (hw : bufR (buf s₀) ∈ s.wr) :
    WP isa (.block restore) s fun s' =>
      s'.mem = s.mem ∧ s'.gpr .rsp = s.gpr .rsp ∧ s'.gpr .rsi = s.gpr .rsi ∧
      ∀ r ∈ [Reg.rbx, .r12, .r13, .r14, .r15], s'.gpr r = s₀.gpr r := by
  have hsub : ∀ r ∈ [Reg.rbx, .r12, .r13, .r14, .r15], r ∈ saved.map Prod.fst := by decide
  refine WP.mono (Spill.restore_ok .rsi saved s₀.gpr s (by decide)
    (fun p hp => by rw [hrsi]; exact slot_buf (List.mem_append_right _ hw) hp) (by rw [hrsi]; exact hs))
    fun s' ⟨h₁, h₂, hm, _⟩ => ⟨hm, h₂ _ (by decide), h₂ _ (by decide), fun r hr => h₁ r (hsub r hr)⟩

/-! ## The whole function -/

/-- The result of the rounds. -/
abbrev Rs (s₀ : State) : CState := Nat.repeat innerBlock 10 (V s₀)

theorem finish_split : unpark ++ finish ++ restore =
    unpark ++ (((List.range 16).flatMap storeWord ++ (List.range 16).flatMap addWord) ++ restore) := by
  unfold finish; simp only [List.append_assoc]

theorem read_in {p : Addr} {m m' : Mem} {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, ∀ j < 16, (⟨bufAt p (inOff j), 4⟩ : Region).Disjoint r)
    {j : Nat} (hj : j < 16) :
    m'.readW (bufAt p (inOff j)) 32 = m.readW (bufAt p (inOff j)) 32 :=
  hf.readW (Region.contains_self _ _) (fun r hr => hd r hr j hj) (by decide)

theorem block_post {p : Addr} {m : Mem} {R v : CState}
    (h : ∀ j (hj : j < 16), m.readW (bufAt p (outOff j)) 32 = R[j] + v[j]) :
    stateAt m p = Vector.zipWith (· + ·) R v := by
  apply Vector.ext
  intro j hj
  simp only [stateAt, Vector.getElem_ofFn, Vector.getElem_zipWith]
  have := h j hj
  simp only [bufAt, outOff, ofInt_natCast] at this
  exact this

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa block s₀ fun s' => gprPreserved s₀ s' ∧ Proof.ChaCha20.blockX86_64.post s₀ s' := by
  have hw₀ := hp.hw
  refine WP.gprPreserved_fp (by lit_decide) (WP.seq ?_)
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (save_ok hp) fun s₁ ⟨hg₁, hrd₁, hwr₁, hm₁⟩ => ?_
  have hf₁ : Frame [bufR (buf s₀)] s₀.mem s₁.mem := hm₁ ▸ saveMem_frame s₀
  have hc₀ : CI s₀ s₁ 0 s₁ :=
    ⟨fun _ _ => rfl, hrd₁, hwr₁, Frame.refl _ _, fun _ _ h => absurd h (by lit_omega),
      fun _ _ h => absurd h (by lit_omega)⟩
  refine WP.mono (wp_range_flatMap (CI s₀ s₁) (fun k s hk hc => copy_step hp hg₁ hf₁ hk hc)
    16 (Nat.le_refl _) s₁ hc₀) fun s hc => ?_
  refine WP.mono (load_ok hp hg₁ hc) fun s₂ ⟨hh₂, hm₂, hrd₂, hwr₂, hx₂, hrsp₂⟩ => ?_
  have hw₂ : bufR (buf s₀) ∈ s₂.wr := by rw [hwr₂, hc.wr]; exact hw₀
  refine WP.seq (WP.mono (rounds_ok hh₂ hx₂ 10) fun s₃ hR => ?_)
  rw [finish_split, WP.block_append_iff]
  refine WP.mono (unpark_ok hR) fun s₃' ⟨hF, hm₃, hrsi₃, hrsp₃, hrd₃, hwr₃⟩ => ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  have hw₃ : bufR (buf s₀) ∈ s₃'.wr := by rw [hwr₃]; exact hw₂
  have hs₀ : SI (buf s₀) (Rs s₀) s₃' 0 s₃' :=
    ⟨fun _ _ h => absurd h (by lit_omega), fun j hj _ => hF j hj, Frame.refl _ _,
      hrsi₃, rfl, rfl, rfl⟩
  refine WP.mono (wp_range_flatMap (SI (buf s₀) (Rs s₀) s₃')
    (fun k s hk hs => store_step hw₃ hk hs) 16 (Nat.le_refl _) s₃' hs₀) fun s₄ hS => ?_
  have hw₄ : bufR (buf s₀) ∈ s₄.wr := by rw [hS.wr]; exact hw₃
  have hinw : ∀ j (hj : j < 16), s₄.mem.readW (bufAt (buf s₀) (inOff j)) 32 = (V s₀)[j] := by
    intro j hj
    rw [read_in hS.frame (by
        intro r hr j hj
        simp only [List.mem_singleton] at hr; subst hr
        exact disjoint_sub _ (by simp only [inOff]; omega_using []) (by simp only [inOff]; omega_using [hj]) (by lit_omega)) hj,
      hm₃, hm₂]
    exact hc.inw j hj hj
  have ha₀ : AI (buf s₀) (Rs s₀) (V s₀) s₄ 0 s₄ :=
    ⟨fun j hj => by simp only [Nat.not_lt_zero, ite_false]; exact hS.out j hj hj, hinw,
      Frame.refl _ _, hS.rsi, rfl, rfl, rfl⟩
  refine WP.mono (wp_range_flatMap (AI (buf s₀) (Rs s₀) (V s₀) s₄)
    (fun k s hk ha => add_step hw₄ hk ha) 16 (Nat.le_refl _) s₄ ha₀) fun s₅ hA => ?_
  have hw₅ : bufR (buf s₀) ∈ s₅.wr := by rw [hA.wr]; exact hw₄
  -- Everything since the prologue's stores wrote only `[buf, buf + 144)`.
  have hwork : Frame [workR (buf s₀)] s₁.mem s₅.mem := by
    refine (frame_work (a := 64) (len := 80) (by lit_omega) hc.frame).trans ?_
    rw [← hm₂, ← hm₃]
    exact (frame_work (a := 0) (len := 64) (by lit_omega) hS.frame).trans
      (frame_work (a := 0) (len := 64) (by lit_omega) hA.frame)
  have hsaved : Saved s₀ s₅.mem := saved_frame (hm₁ ▸ saveMem_saved s₀) hwork
  have hbuf : Frame [bufR (buf s₀)] s₀.mem s₅.mem :=
    hf₁.trans (hwork.sub fun r hr => ⟨bufR (buf s₀), List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact sub_buf _ (by lit_omega)⟩)
  refine WP.mono (restore_ok hsaved hA.rsi hw₅) fun s' ⟨hm', hrsp', hrsi', hg'⟩ => ?_
  refine ⟨⟨fun r hr hfp => ?_, ?_⟩, ?_, by rw [hrsi', hA.rsi]⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg' _ (by simp)
    · exact absurd rfl hfp
    · rw [hrsp', hA.rsp, hS.rsp, hrsp₃, hrsp₂]
    · exact hg' _ (by simp)
    · exact hg' _ (by simp)
    · exact hg' _ (by simp)
    · exact hg' _ (by simp)
  · rw [hm']
    exact hbuf.readW (r := retR s₀) (Region.contains_self _ _) (by simpa using hp.ret_buf)
      (by decide)
  · show stateAt s'.mem (buf s₀) = Spec.ChaCha20.block (V s₀)
    rw [hm']
    exact block_post fun j hj => by simpa [hj] using hA.out j hj

theorem block_correct (s : State) (hs : Proof.ChaCha20.blockX86_64.pre s) :
    ∃ t s', Exec isa block s t s' ∧ abiPreserved s s' ∧ Proof.ChaCha20.blockX86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct (pre_of s hs)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he h.1, h.2⟩

theorem block_ct : ConstantTime isa Proof.ChaCha20.blockX86_64.pre Proof.ChaCha20.blockX86_64.pub block := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rsi]) ?_ (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> with_reducible assumption

end VG.Proof.ChaCha20.X86_64
