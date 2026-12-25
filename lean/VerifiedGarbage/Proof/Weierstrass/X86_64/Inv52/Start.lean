module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass
public import VerifiedGarbage.Proof.Mont.X86_64.Words
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# The P-384 IFMA inversion on x86-64: the start

The start splits the modulus, the input and the constant, six words each,
into eight limbs of 52 bits (`limb`), lays out the lanes `m`, `x`, `0`,
`st` and the first matrix `-2^52`, and finds the first pass's words from the
low words of `-m` and `-x`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-! ## Limbs of six words -/

/-- Six words as a number. -/
def val6 (w : Nat → Nat) : Nat :=
  w 0 + 2 ^ 64 * (w 1 + 2 ^ 64 * (w 2 + 2 ^ 64 * (w 3 + 2 ^ 64 * (w 4 + 2 ^ 64 * w 5))))

/-- Limb `j` of the words `w`, as `limb` finds it. -/
def limbV (w : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  match j with
  | 0 => w 0 &&& 0xfffffffffffff
  | 1 => ((w 1 <<< 12) ||| (w 0 >>> 52)) &&& 0xfffffffffffff
  | 2 => ((w 2 <<< 24) ||| (w 1 >>> 40)) &&& 0xfffffffffffff
  | 3 => ((w 3 <<< 36) ||| (w 2 >>> 28)) &&& 0xfffffffffffff
  | 4 => ((w 4 <<< 48) ||| (w 3 >>> 16)) &&& 0xfffffffffffff
  | 5 => ((w 5 <<< 60) ||| (w 4 >>> 4)) &&& 0xfffffffffffff
  | 6 => ((w 5 <<< 8) ||| (w 4 >>> 56)) &&& 0xfffffffffffff
  | _ => (w 5 >>> 44) &&& 0xfffffffffffff

theorem mask52_toNat (x : BitVec 64) : (x &&& 0xfffffffffffff).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show (0xfffffffffffff : BitVec 64).toNat = 2 ^ 52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem shld_toNat (a b : BitVec 64) (k : Nat) (hk : k < 64) :
    ((a <<< k) ||| (b >>> (64 - k))).toNat = 2 ^ k * (a.toNat % 2 ^ (64 - k)) + b.toNat / 2 ^ (64 - k) := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hb : b.toNat / 2 ^ (64 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show k + (64 - k) = 64 by omega]
    exact b.isLt
  have ha : a.toNat * 2 ^ k % 2 ^ 64 = 2 ^ k * (a.toNat % 2 ^ (64 - k)) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_comm,
      Nat.mul_mod_mul_left]
  rw [ha, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem limbV_toNat (w : Nat → BitVec 64) :
    (limbV w 0).toNat = (w 0).toNat % 2 ^ 52 ∧
    (limbV w 1).toNat = (w 0).toNat / 2 ^ 52 + 2 ^ 12 * ((w 1).toNat % 2 ^ 40) ∧
    (limbV w 2).toNat = (w 1).toNat / 2 ^ 40 + 2 ^ 24 * ((w 2).toNat % 2 ^ 28) ∧
    (limbV w 3).toNat = (w 2).toNat / 2 ^ 28 + 2 ^ 36 * ((w 3).toNat % 2 ^ 16) ∧
    (limbV w 4).toNat = (w 3).toNat / 2 ^ 16 + 2 ^ 48 * ((w 4).toNat % 2 ^ 4) ∧
    (limbV w 5).toNat = (w 4).toNat / 2 ^ 4 % 2 ^ 52 ∧
    (limbV w 6).toNat = (w 4).toNat / 2 ^ 56 + 2 ^ 8 * ((w 5).toNat % 2 ^ 44) ∧
    (limbV w 7).toNat = (w 5).toNat / 2 ^ 44 := by
  have b0 := (w 0).isLt; have b1 := (w 1).isLt; have b2 := (w 2).isLt
  have b3 := (w 3).isLt; have b4 := (w 4).isLt; have b5 := (w 5).isLt
  have h1 := shld_toNat (w 1) (w 0) 12 (by decide)
  have h2 := shld_toNat (w 2) (w 1) 24 (by decide)
  have h3 := shld_toNat (w 3) (w 2) 36 (by decide)
  have h4 := shld_toNat (w 4) (w 3) 48 (by decide)
  have h5 := shld_toNat (w 5) (w 4) 60 (by decide)
  have h6 := shld_toNat (w 5) (w 4) 8 (by decide)
  simp only [Nat.reduceSub] at h1 h2 h3 h4 h5 h6
  simp only [limbV, mask52_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1, h2, h3, h4, h5, h6]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The eight limbs are the six words' number, the top one biased by `2^51`. -/
theorem limbV_val (w : Nat → BitVec 64) :
    LIn.val8 (fun j => ((limbV w j).toNat : Int) + if j = 7 then 2 ^ 51 else 0) - (2 ^ 52) ^ 7 * 2 ^ 51 =
      (val6 fun i => (w i).toNat : Int) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := limbV_toNat w
  have b4 := (w 4).isLt
  have d0 := Nat.mod_add_div (w 0).toNat (2 ^ 52)
  have d1 := Nat.mod_add_div (w 1).toNat (2 ^ 40)
  have d2 := Nat.mod_add_div (w 2).toNat (2 ^ 28)
  have d3 := Nat.mod_add_div (w 3).toNat (2 ^ 16)
  have d4 := Nat.mod_add_div (w 4).toNat (2 ^ 4)
  have d4' := Nat.mod_add_div ((w 4).toNat / 2 ^ 4) (2 ^ 52)
  have d4'' : (w 4).toNat / 2 ^ 4 / 2 ^ 52 = (w 4).toNat / 2 ^ 56 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have d5 := Nat.mod_add_div (w 5).toNat (2 ^ 44)
  simp only [LIn.val8, val6, e0, e1, e2, e3, e4, e5, e6, e7, show ((0 : Nat) = 7) = False by decide,
    show ((1 : Nat) = 7) = False by decide, show ((2 : Nat) = 7) = False by decide,
    show ((3 : Nat) = 7) = False by decide, show ((4 : Nat) = 7) = False by decide,
    show ((5 : Nat) = 7) = False by decide, show ((6 : Nat) = 7) = False by decide, ite_false, ite_true, add_zero]
  rw [d4''] at d4'
  generalize (w 0).toNat % 2 ^ 52 = p0 at *
  generalize (w 0).toNat / 2 ^ 52 = q0 at *
  generalize (w 1).toNat % 2 ^ 40 = p1 at *
  generalize (w 1).toNat / 2 ^ 40 = q1 at *
  generalize (w 2).toNat % 2 ^ 28 = p2 at *
  generalize (w 2).toNat / 2 ^ 28 = q2 at *
  generalize (w 3).toNat % 2 ^ 16 = p3 at *
  generalize (w 3).toNat / 2 ^ 16 = q3 at *
  generalize (w 4).toNat % 2 ^ 4 = p4 at *
  generalize (w 4).toNat / 2 ^ 4 % 2 ^ 52 = p4' at *
  generalize (w 4).toNat / 2 ^ 56 = q4' at *
  generalize (w 4).toNat / 2 ^ 4 = q4 at *
  generalize (w 5).toNat % 2 ^ 44 = p5 at *
  generalize (w 5).toNat / 2 ^ 44 = q5 at *
  rw [← d0, ← d1, ← d2, ← d3, ← d4, ← d4', ← d5]
  push_cast
  ring

theorem limbV_lt (w : Nat → BitVec 64) (j : Nat) : (limbV w j).toNat < 2 ^ 52 := by
  rw [show limbV w j = (limbV w j) &&& 0xfffffffffffff by
    unfold limbV; split <;> rw [BitVec.and_assoc, BitVec.and_self], mask52_toNat]
  exact Nat.mod_lt _ (by decide)

theorem limbV7_lt (w : Nat → BitVec 64) : (limbV w 7).toNat < 2 ^ 20 := by
  rw [(limbV_toNat w).2.2.2.2.2.2.2]
  have := (w 5).isLt
  omega

/-! ## The working space and the frame -/

/-- A word of the working space. -/
abbrev wd (m : Mem) (base : Addr) (d : Nat) : BitVec 64 := VG.Proof.Mont.word m base d

theorem ea_wsm (s : State) (o : Nat) : s.ea (wsm o) = s.gpr .rdi + BitVec.ofNat 64 o := by
  simp only [State.ea, wsm, BitVec.ofInt_natCast]

theorem ws_rw {s : State} {base : Addr} {Z : Nat} (hs : Proof.Mont.X86_64.Scr s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 o) 8 :=
  ⟨_, List.mem_append_right _ hs.wr, hs.contains ho (by decide)⟩

theorem load_wsm {s : State} {base : Addr} {Z : Nat} (hs : Proof.Mont.X86_64.Scr s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : s.load64 (s.ea (wsm o)) = some (wd s.mem base o) :=
  Proof.Mont.X86_64.load_sc hs ho

/-- The frame is apart from the working space. -/
def Apart (base : Addr) (Z : Nat) (sp : Addr) : Prop := Region.Disjoint ⟨base, Z⟩ ⟨sp, FRAME⟩

/-- A store to the frame keeps the working space's words. -/
theorem wd_writeW {base sp : Addr} {Z : Nat} (h : Apart base Z sp) (hn : base.toNat + Z ≤ 2 ^ 64) (m : Mem)
    {w : Nat} (v : BitVec w) {d o : Nat} (hd : d + 8 ≤ Z) (ho : o + w / 8 ≤ FRAME) :
    wd (m.writeW (sp + BitVec.ofNat 64 o) v) base d = wd m base d := by
  unfold wd VG.Proof.Mont.word
  refine Mem.readW_writeW_sep (Region.Disjoint.sep h ?_ ?_) (by decide)
  · exact Offset.contains_base base hd (by omega)
  · exact Offset.contains_base sp ho (by simp only [FRAME] at ho; omega)

/-- What the start's chunks keep beside the general-purpose registers and memory. -/
def restM (s : State) :=
  (s.xmm, s.ymmHi, s.zmmHi, s.ymmH, s.zmmHiH, s.mxcsr, s.kreg, s.rd, s.wr, s.unknowns, s.syms)

theorem restM_setMem (t : State) (m : Mem) : restM (setMem t m) = restM t := rfl
theorem restM_setReg (s : State) (r : Reg) (v : BitVec 64) : restM (s.setReg r v) = restM s := rfl
theorem restM_setFlags (s : State) (a b c d : Option Bool) : restM (s.setFlags a b c d) = restM s := rfl
theorem restM_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : restM (arithFlags s x c o) = restM s :=
  rfl
theorem restM_wr {s s' : State} (h : restM s' = restM s) : s'.wr = s.wr := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) h

/-! ## A limb -/

/-- Limb `j` of the six words at `b` into slot `d`. -/
theorem wlimb_ok {s : State} {base : Addr} {Z : Nat} (hs : Proof.Mont.X86_64.Scr s base Z) (hF : FrameOk s)
    (h15 : s.gpr .r15 = MASK52) {b d j : Nat} (hj : j < 8) (hb : b + 48 ≤ Z) (hd : d + 8 ≤ FRAME) :
    WP isa (.block (limb (fun i => wsm (b + 8 * i)) 6 false (fr d) j)) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 d) (limbV (fun i => wd s.mem base (b + 8 * i)) j) ∧
        GKeep [.rax, .rdx] s s' ∧ restM s' = restM s := by
  have hw := fr_wr hF (o := d) (k := 8) hd
  have l0 := ws_rw hs (o := b) (by omega)
  have l1 := ws_rw hs (o := b + 8) (by omega)
  have l2 := ws_rw hs (o := b + 16) (by omega)
  have l3 := ws_rw hs (o := b + 24) (by omega)
  have l4 := ws_rw hs (o := b + 32) (by omega)
  have l5 := ws_rw hs (o := b + 40) (by omega)
  have hdi := hs.rdi
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · set_option linter.unusedSimpArgs false in
    simp only [limb, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, ne_eq,
      Nat.succ_ne_zero, not_false_eq_true, true_and, Nat.reduceLT, ite_true, ite_false, decide_true,
      decide_false, Bool.false_eq_true, List.nil_append, List.cons_append, List.append_nil, and_true,
      show ¬ ((0 : Nat) ≠ 0) by decide, show ¬ (6 < 6) by decide, and_false, not_true_eq_false, Nat.add_zero]
    irun [State.load64, ea_wsm, hdi, l0, l1, l2, l3, l4, l5, store64_setMem, ea_fr, hw, execShld, h15]
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [mem_setMem, limbV, wd, VG.Proof.Mont.word, VG.Proof.Mont.off, MASK52, Nat.reduceMul, Nat.add_zero,
        Nat.reduceSub]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setMem, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ↓reduceIte]
    · simp only [restM_setMem, restM_setReg, restM_arithFlags, restM_setFlags]

end VG.Proof.Weierstrass.X86_64.Inv52
