module

import VerifiedGarbage.Proof.Rc2.CbcList
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
public import VerifiedGarbage.Proof.Rc2.CbcMemory
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Rc2.Memory
import VerifiedGarbage.Proof.Framework.AArch64.Simd
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Impl.Rc2.AArch64.CbcVec
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
public import VerifiedGarbage.Proof.Rc2.AArch64.Lookup
import VerifiedGarbage.Proof.Rc2.AArch64.Rounds

/-! ### `Rc2.AArch64.Vec.Mash`, which only this module used -/

section

/-! ### `Rc2.AArch64.Vec.Round`, which this module and modules that import it used -/

section

/-! ### `Rc2.AArch64.Vec.Mix`, which only this module used -/

section

/-! ### `Rc2.AArch64.Vec.Lanes`, which only this module used -/

section

/-!
# RC2 words in 32-bit lanes

The vector decryption keeps word `i` of block `b` of set `h` in the low 16
bits of lane `b` of `wreg h i` (`lw`, `VWords`); the high 16 bits are not
kept. These are the lane facts about the operations it uses: the bitwise
ones and subtraction act on each lane's low 16 bits alone, and masking,
shifting right by `s` and inserting the word shifted left by `16 - s`
rotates it right by `s` (`ror_lane`).
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64.Vec

/-- The low 16 bits of lane `b`. -/
abbrev lw (x : BitVec 128) (b : Nat) : BitVec 16 := (vword x b).setWidth 16

/-- The words of set `h`: word `i` of block `b` is `vs b`'s. -/
def VWords (s : State) (h : Nat) (vs : Nat → Spec.Rc2.State) : Prop :=
  ∀ i < 4, ∀ b < 4, lw (s.v (wreg h i)) b = (vs b).getD i 0

theorem vword_and (x y : BitVec 128) (c : Nat) : vword (x &&& y) c = vword x c &&& vword y c := by
  ext i hi
  simp [vword, BitVec.getElem_extractLsb', BitVec.getElem_and]

theorem vword_not (x : BitVec 128) {c : Nat} (hc : c < 4) : vword (~~~x) c = ~~~vword x c := by
  ext i hi
  simp [vword, BitVec.getElem_extractLsb', BitVec.getElem_not, show 32 * c + i < 128 by omega_using [hc, hi]]

theorem setWidth16_sub (x y : BitVec 32) : (x - y).setWidth 16 = x.setWidth 16 - y.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega_using []

theorem setWidth16_and (x y : BitVec 32) : (x &&& y).setWidth 16 = x.setWidth 16 &&& y.setWidth 16 := by
  ext i hi; simp

theorem setWidth16_not (x : BitVec 32) : (~~~x).setWidth 16 = ~~~(x.setWidth 16) := by
  ext i hi; simp [show i < 32 by omega_using [hi]]

theorem bit65535 (k : Nat) : (65535 : BitVec 32).getLsbD k = decide (k < 16) := by
  rw [show (65535 : BitVec 32) = BitVec.ofNat 32 (2 ^ 16 - 1) from rfl, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  by_cases h : k < 16
  · simp [h, show k < 32 by omega_using [h]]
  · simp [h]

/-- Masking, shifting right by `s` and inserting the masked word shifted left
by `16 - s`: the low 16 bits rotated right by `s`. -/
theorem ror_lane (x : BitVec 32) {s : Nat} (h1 : 1 ≤ s) (h2 : s < 16) :
    ((((x &&& 65535) >>> s) &&& ~~~(BitVec.allOnes 32 <<< (16 - s))) |||
      ((x &&& 65535) <<< (16 - s))).setWidth 16 = (x.setWidth 16).rotateRight s := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_rotateRight, hj, decide_true, Bool.true_and, Nat.mod_eq_of_lt h2, bit65535]
  by_cases hs : j < 16 - s
  · simp (disch := omega) [hs, show j < 32 by omega_using [hj], show s + j < 16 by omega_using [hs]]
  · simp (disch := omega) [hs, show j < 32 by omega_using [hj], show ¬ s + j < 16 by omega_using [hs],
      show j - (16 - s) < 16 by omega_using [hj]]

end VG.Proof.Rc2.AArch64.Vec

end

end


/-!
# A reverse mix on four blocks at once

`rmixCode_ok`: on registers given as variables, the eight instructions of a
reverse mix leave in each lane of the word's register the lane's word
rotated right, less the key word and the two composite terms
(`Spec.Rc2.reverseMix`). `rmix_ok` instantiates it for word `i` of set `h`.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64.Vec

/-- `0xffff` in every lane. -/
def mask16 : BitVec 128 := ofVWords 65535 65535 65535 65535

theorem vword_mask16 {b : Nat} (hb : b < 4) : vword mask16 b = 65535 := by
  rw [mask16, vword_ofVWords _ _ _ _ hb]
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- A reverse mix, on registers given as variables: the word `w`, the words
before it `a3`, `a2`, `a1`, the temporaries `t`, `u`, `v`. -/
def rmixCode (w a1 a2 a3 t u v : VReg) (s : Nat) : List Instr :=
  [.vop (.logic .and w w m16),
   .vop (.shift .ushr .s4 t w s),
   .vop (.shift .sli .s4 t w (16 - s)),
   .vop (.logic .and u a3 a2),
   .vop (.logic .bic v a1 a3),
   .vop (.sub .s4 t t kb),
   .vop (.sub .s4 t t u),
   .vop (.sub .s4 w t v)]

theorem rmix_eq (h i : Nat) : rmix h i =
    rmixCode (wreg h i) (wreg h (i + 1)) (wreg h (i + 2)) (wreg h (i + 3)) (tmp h 0) (tmp h 1)
      (tmp h 2) (Spec.Rc2.rotation i) := rfl

theorem exec_shift (s : State) (op : VShiftOp) (a : VArr) (d n : VReg) (sh : Nat)
    (h : op.ok a.esize sh = true) :
    exec (.vop (.shift op a d n sh)) s =
      some (s.setV d (a.map2 (fun w x y => op.eval sh w x y) (s.v d) (s.v n))) := by
  simp [exec, VOp.eval, h]

theorem exec_sub4 (s : State) (d n m : VReg) :
    exec (.vop (.sub .s4 d n m)) s = some (s.setV d (VArr.s4.map2 (fun _ x y => x - y) (s.v n) (s.v m))) :=
  rfl

theorem exec_and (s : State) (d n m : VReg) :
    exec (.vop (.logic .and d n m)) s = some (s.setV d (s.v n &&& s.v m)) := rfl

theorem exec_bic (s : State) (d n m : VReg) :
    exec (.vop (.logic .bic d n m)) s = some (s.setV d (s.v n &&& ~~~(s.v m))) := rfl

/-- The registers of a reverse mix: all different where it matters. -/
structure MixRegs (w a1 a2 a3 t u v : VReg) : Prop where
  tw : t ≠ w
  uw : u ≠ w
  vw : v ≠ w
  ut : u ≠ t
  vt : v ≠ t
  vu : v ≠ u
  a1w : a1 ≠ w
  a1t : a1 ≠ t
  a1u : a1 ≠ u
  a2w : a2 ≠ w
  a2t : a2 ≠ t
  a3w : a3 ≠ w
  a3t : a3 ≠ t
  a3u : a3 ≠ u
  kw : kb ≠ w
  kt : kb ≠ t
  ku : kb ≠ u
  kv : kb ≠ v
  mw : m16 ≠ w

/-- The lane value of a reverse mix. -/
theorem rmixLane (x a b c k : BitVec 32) {s : Nat} (h1 : 1 ≤ s) (h2 : s < 16) :
    ((((((x &&& 65535) >>> s) &&& ~~~(BitVec.allOnes 32 <<< (16 - s))) |||
      ((x &&& 65535) <<< (16 - s))) - k - (a &&& b) - (c &&& ~~~a)).setWidth 16) =
      (x.setWidth 16).rotateRight s - k.setWidth 16 - (a.setWidth 16 &&& b.setWidth 16) -
        (~~~(a.setWidth 16) &&& c.setWidth 16) := by
  rw [setWidth16_sub, setWidth16_sub, setWidth16_sub, ror_lane x h1 h2, setWidth16_and,
    setWidth16_and, setWidth16_not, BitVec.and_comm (c.setWidth 16)]

theorem rmixCode_ok {s : State} {w a1 a2 a3 t u v : VReg} (hr : MixRegs w a1 a2 a3 t u v)
    {sh : Nat} (h1 : 1 ≤ sh) (h2 : sh < 16) (hm : s.v m16 = mask16) :
    ∃ s', runBlock isa (rmixCode w a1 a2 a3 t u v sh) s = some s' ∧
      (∀ b < 4, lw (s'.v w) b =
        (lw (s.v w) b).rotateRight sh - lw (s.v kb) b - (lw (s.v a3) b &&& lw (s.v a2) b) -
          (~~~(lw (s.v a3) b) &&& lw (s.v a1) b)) ∧
      (∀ r, r ≠ w → r ≠ t → r ≠ u → r ≠ v → s'.v r = s.v r) ∧
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  let s₁ := s.setV w (s.v w &&& s.v m16)
  let s₂ := s₁.setV t (VArr.s4.map2 (fun ww x y => VShiftOp.ushr.eval sh ww x y) (s₁.v t) (s₁.v w))
  let s₃ := s₂.setV t (VArr.s4.map2 (fun ww x y => VShiftOp.sli.eval (16 - sh) ww x y) (s₂.v t) (s₂.v w))
  let s₄ := s₃.setV u (s₃.v a3 &&& s₃.v a2)
  let s₅ := s₄.setV v (s₄.v a1 &&& ~~~(s₄.v a3))
  let s₆ := s₅.setV t (VArr.s4.map2 (fun _ x y => x - y) (s₅.v t) (s₅.v kb))
  let s₇ := s₆.setV t (VArr.s4.map2 (fun _ x y => x - y) (s₆.v t) (s₆.v u))
  let s₈ := s₇.setV w (VArr.s4.map2 (fun _ x y => x - y) (s₇.v t) (s₇.v v))
  have ok1 : VShiftOp.ushr.ok VArr.s4.esize sh = true := by
    simp [VShiftOp.ok, VArr.esize]; omega_using [h1, h2]
  have ok2 : VShiftOp.sli.ok VArr.s4.esize (16 - sh) = true := by
    simp [VShiftOp.ok, VArr.esize]; omega_using []
  refine ⟨s₈, ?_, fun b hb => ?_, fun r h1 h2 h3 h4 => ?_,
    by simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, gpr_setV],
    by simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, mem_setV],
    by simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, rd_setV],
    by simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, wr_setV],
    by simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, sp_setV]⟩
  · rw [rmixCode, runBlock_cons, exec_and, runStep_some, runBlock_cons, exec_shift _ _ _ _ _ _ ok1,
      runStep_some, runBlock_cons, exec_shift _ _ _ _ _ _ ok2, runStep_some, runBlock_cons, exec_and,
      runStep_some, runBlock_cons, exec_bic, runStep_some, runBlock_cons, exec_sub4, runStep_some,
      runBlock_cons, exec_sub4, runStep_some, runBlock_cons, exec_sub4, runStep_some, runBlock_nil]
  · -- The values of the registers along the way.
    have w1 : s₁.v w = s.v w &&& mask16 := by simp only [s₁, v_setV_self, hm]
    have w2 : s₂.v w = s₁.v w := v_setV_of_ne _ _ hr.tw.symm
    have t3 : s₃.v t = VArr.s4.map2 (fun ww x y => VShiftOp.sli.eval (16 - sh) ww x y)
        (VArr.s4.map2 (fun ww x y => VShiftOp.ushr.eval sh ww x y) (s₁.v t) (s₁.v w)) (s₁.v w) := by
      simp only [s₃, v_setV_self, w2]; rw [show s₂.v t = _ from v_setV_self _ _ _]
    have a3s : s₃.v a3 = s.v a3 := by
      simp only [s₃, s₂, s₁, v_setV_of_ne _ _ hr.a3t, v_setV_of_ne _ _ hr.a3w]
    have a2s : s₃.v a2 = s.v a2 := by
      simp only [s₃, s₂, s₁, v_setV_of_ne _ _ hr.a2t, v_setV_of_ne _ _ hr.a2w]
    have u4 : s₄.v u = s.v a3 &&& s.v a2 := by simp only [s₄, v_setV_self, a3s, a2s]
    have a1s : s₄.v a1 = s.v a1 := by
      simp only [s₄, s₃, s₂, s₁, v_setV_of_ne _ _ hr.a1u, v_setV_of_ne _ _ hr.a1t,
        v_setV_of_ne _ _ hr.a1w]
    have a3s4 : s₄.v a3 = s.v a3 := by
      simp only [s₄, v_setV_of_ne _ _ hr.a3u, a3s]
    have v5 : s₅.v v = s.v a1 &&& ~~~(s.v a3) := by simp only [s₅, v_setV_self, a1s, a3s4]
    have t5 : s₅.v t = s₃.v t := by
      simp only [s₅, s₄, v_setV_of_ne _ _ hr.vt.symm, v_setV_of_ne _ _ hr.ut.symm]
    have k5 : s₅.v kb = s.v kb := by
      simp only [s₅, s₄, s₃, s₂, s₁, v_setV_of_ne _ _ hr.kv, v_setV_of_ne _ _ hr.ku,
        v_setV_of_ne _ _ hr.kt, v_setV_of_ne _ _ hr.kw]
    have u6 : s₆.v u = s₄.v u := by
      simp only [s₆, s₅, v_setV_of_ne _ _ hr.ut, v_setV_of_ne _ _ hr.vu.symm]
    have v7 : s₇.v v = s₅.v v := by
      simp only [s₇, s₆, v_setV_of_ne _ _ hr.vt]
    have t7 : s₇.v t = VArr.s4.map2 (fun _ x y => x - y)
        (VArr.s4.map2 (fun _ x y => x - y) (s₅.v t) (s₅.v kb)) (s₆.v u) := by
      simp only [s₇, v_setV_self]; rw [show s₆.v t = _ from v_setV_self _ _ _]
    have w8 : s₈.v w = VArr.s4.map2 (fun _ x y => x - y) (s₇.v t) (s₇.v v) := v_setV_self _ _ _
    have lane : vword (s₈.v w) b =
        (((((vword (s.v w) b &&& 65535) >>> sh) &&& ~~~(BitVec.allOnes 32 <<< (16 - sh))) |||
          ((vword (s.v w) b &&& 65535) <<< (16 - sh))) - vword (s.v kb) b -
          (vword (s.v a3) b &&& vword (s.v a2) b) - (vword (s.v a1) b &&& ~~~vword (s.v a3) b)) := by
      rw [w8, t7, v7, v5, u6, u4, k5, t5, t3, w1]
      simp only [vword_map2 _ _ _ hb, vword_and, vword_not _ hb, vword_mask16 hb, VShiftOp.eval]
    rw [lw, lane]
    exact rmixLane _ _ _ _ _ h1 h2
  · simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, v_setV_of_ne _ _ h1, v_setV_of_ne _ _ h2,
      v_setV_of_ne _ _ h3, v_setV_of_ne _ _ h4]

end VG.Proof.Rc2.AArch64.Vec

end

end


/-!
# Reverse mixing rounds on eight blocks

The schedule is in `v16`–`v23` (`SchedV`) and in memory (`SchedM`);
`keyPair_ok` broadcasts a pair of key words from memory, `rmix_ok` is a reverse mix on a set (`VWords`), and
`rmixRound_ok` a reverse mixing round on both sets.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64
  VG.Impl.Rc2.AArch64.Vec

/-- The schedule at `p` in `v16`–`v23`. -/
def SchedV (s : State) (m : Mem) (p : Addr) : Prop :=
  ∀ r < 8, s.v (treg r) = m.read (p + BitVec.ofNat 64 (16 * r)) 16

/-- A lane's low 16 bits are its first two bytes. -/
theorem lw_bytes (x : BitVec 128) (b : Nat) :
    lw x b = (vbyte x (4 * b)).setWidth 16 ||| (vbyte x (4 * b + 1)).setWidth 16 <<< 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  simp only [lw, vword, vbyte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and]
  by_cases h8 : t < 8
  · simp [h8, show t < 32 by omega_arith, show 8 * (4 * b) + t = 32 * b + t by omega_arith]
  · simp [h8, show t < 32 by omega_arith, show t - 8 < 8 by omega_arith, show t - 8 < 16 by omega_arith,
      show 8 * (4 * b + 1) + (t - 8) = 32 * b + t by omega_arith]

theorem exec_rev (s : State) (op : VRevOp) (d n : VReg) :
    exec (.vop (.rev op d n)) s = some (s.setV d (op.eval (s.v n))) := rfl

theorem vbyte_read (m : Mem) (a : Addr) {e : Nat} (he : e < 16) :
    vbyte (m.read a 16) e = m (a + BitVec.ofNat 64 e) := Mem.extractLsb'_read m a he

/-- The schedule of `m` at `p`, in the memory of `s` at `x0`. -/
structure SchedM (s : State) (m : Mem) (p : Addr) : Prop where
  x0 : s.gpr .x0 = p
  mem : ∀ o < 128, s.mem (p + BitVec.ofNat 64 o) = m (p + BitVec.ofNat 64 o)
  rd : InRegions (s.rd ++ s.wr) p 128

/-- Key words `4 j + 2 q` and `4 j + 2 q + 1` in every lane of `kb`, the latter
low; exchanged, the former. -/
theorem keyPair_ok {s : State} {m : Mem} {p : Addr} (hs : SchedM s m p) {j q : Nat} (hj : j < 16) (hq : q < 2)
    (hx : s.gpr .x12 = p + BitVec.ofNat 64 (8 * j)) :
    ∃ s', runBlock isa (keyPair q) s = some s' ∧
      (∀ b < 4, lw (s'.v kb) b = (Spec.Rc2.scheduleAt m p).getD (4 * j + (2 * q + 1)) 0) ∧
      (∀ b < 4, lw (VRevOp.rev32h.eval (s'.v kb)) b = (Spec.Rc2.scheduleAt m p).getD (4 * j + 2 * q) 0) ∧
      (∀ r, r ≠ kb → s'.v r = s.v r) ∧
      (∀ r, r ≠ .x9 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  let k := 4 * j + 2 * q
  have ha : s.gpr .x12 + BitVec.ofNat 64 (4 * q) = p + BitVec.ofNat 64 (2 * k) := by
    rw [hx, Offset.add_add, show 8 * j + 4 * q = 2 * k by simp only [k]; omega_arith]
  let W := s.mem.readW (p + BitVec.ofNat 64 (2 * k)) 32
  let s₁ := s.write .w .x9 W
  let D : BitVec 128 := ofVWords W W W W
  let s₂ := s₁.setV kb D
  let X := VRevOp.rev32h.eval D
  let s₃ := s₂.setV kb X
  have run : runBlock isa (keyPair q) s = some s₃ := by
    rw [keyPair, runBlock_cons, VG.AArch64.exec_ldr_w ⟨by omega_arith, by omega_arith⟩ (by
        rw [ha]; exact CallLay.inRegions_sub hs.rd (by simp only [k]; omega_arith) (by decide)), runStep_some, ha,
      runBlock_cons, exec_dups, runStep_some, runBlock_cons, exec_rev, runStep_some, runBlock_nil]
    have e : (s₁.gpr .x9).setWidth 32 = W := by
      simp only [s₁, gpr_write_self]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    show some ((s₁.setV kb _).setV kb _) = some s₃
    rw [e, v_setV_self]
  have kb₃ : s₃.v kb = X := v_setV_self _ _ _
  -- Byte `e` of lane `b` of the broadcast.
  have dB : ∀ b < 4, ∀ e < 4, vbyte D (4 * b + e) = m (p + BitVec.ofNat 64 (2 * k + e)) := by
    intro b hb e he
    have hv : vword D b = W := by
      simp only [D]
      rw [vword_ofVWords _ _ _ _ hb]
      rcases (by omega_arith : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> rfl
    have : vbyte D (4 * b + e) = (vword D b).extractLsb' (8 * e) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp [vbyte, vword, ht, show 8 * e + t < 32 by omega_arith, show 8 * (4 * b + e) + t = 32 * b + (8 * e + t) by omega_arith]
    rw [this, hv, ← hs.mem _ (by simp only [k]; omega_arith), ← Offset.add_add]
    exact Mem.extractLsb'_read s.mem _ he
  have swap (Y : BitVec 128) {b e : Nat} (hb : b < 4) (he : e < 4) :
      vbyte (VRevOp.rev32h.eval Y) (4 * b + e) = vbyte Y (4 * b + (e + 2) % 4) := by
    simp only [VRevOp.eval, vbyte_ofVBytes _ (show 4 * b + e < 16 by omega_arith),
      show 4 * ((4 * b + e) / 4) + ((4 * b + e) % 4 + 2) % 4 = 4 * b + (e + 2) % 4 by omega_arith]
  have lwB (Y : BitVec 128) (b : Nat) : lw Y b =
      (vbyte Y (4 * b + 0)).setWidth 16 ||| (vbyte Y (4 * b + 1)).setWidth 16 <<< 8 := lw_bytes Y b
  refine ⟨s₃, run, fun b hb => ?_, fun b hb => ?_, fun r hr => ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [kb₃, lwB, swap D hb (by decide : 0 < 4), swap D hb (by decide : 1 < 4), dB b hb _ (by decide),
      dB b hb _ (by decide), VG.Proof.Rc2.AArch64.scheduleAt_getD _ _ _ (by omega_arith),
      show 2 * k + (0 + 2) % 4 = 2 * (4 * j + (2 * q + 1)) by simp only [k] <;> omega_arith,
      show 2 * k + (1 + 2) % 4 = 2 * (4 * j + (2 * q + 1)) + 1 by simp only [k] <;> omega_arith]
  · rw [kb₃, lwB, swap X hb (by decide : 0 < 4), swap X hb (by decide : 1 < 4),
      swap D hb (by decide : (0 + 2) % 4 < 4), swap D hb (by decide : (1 + 2) % 4 < 4), dB b hb _ (by decide),
      dB b hb _ (by decide), VG.Proof.Rc2.AArch64.scheduleAt_getD _ _ _ (by omega_arith),
      show 2 * k + ((0 + 2) % 4 + 2) % 4 = 2 * (4 * j + 2 * q) by simp only [k] <;> omega_arith,
      show 2 * k + ((1 + 2) % 4 + 2) % 4 = 2 * (4 * j + 2 * q) + 1 by simp only [k] <;> omega_arith]
  · rw [show s₃.v r = s₂.v r from v_setV_of_ne _ _ hr, show s₂.v r = s₁.v r from v_setV_of_ne _ _ hr]; rfl
  · show (s.write .w .x9 W).gpr r = _
    exact gpr_write_of_ne _ _ _ hr

/-! ## A reverse mix on a set -/

theorem wreg_mod (h i : Nat) : wreg h i = wreg h (i % 4) := by simp [wreg]

theorem mixRegs (h i : Nat) (hh : h < 2) (hi : i < 4) :
    MixRegs (wreg h i) (wreg h (i + 1)) (wreg h (i + 2)) (wreg h (i + 3)) (tmp h 0) (tmp h 1)
      (tmp h 2) := by
  constructor <;> (revert hi; revert i; revert hh; revert h; decide)

/-- The registers a set's reverse mix writes, and the set's other words. -/
theorem regs_other (h i i' : Nat) (hh : h < 2) (hi : i < 4) (hi' : i' < 4) (he : i' ≠ i) :
    wreg h i' ≠ wreg h i ∧ wreg h i' ≠ tmp h 0 ∧ wreg h i' ≠ tmp h 1 ∧ wreg h i' ≠ tmp h 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (revert he; revert hi'; revert i'; revert hi; revert i; revert hh; revert h; decide)

/-- The registers a set's reverse mix writes, and the other set's words. -/
theorem regs_cross (h i i' : Nat) (hh : h < 2) (hi : i < 4) (hi' : i' < 4) :
    wreg (1 - h) i' ≠ wreg h i ∧ wreg (1 - h) i' ≠ tmp h 0 ∧ wreg (1 - h) i' ≠ tmp h 1 ∧
      wreg (1 - h) i' ≠ tmp h 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (revert hi'; revert i'; revert hi; revert i; revert hh; revert h; decide)

/-- The registers a set's reverse mix writes, and the key, mask and schedule. -/
theorem regs_fixed (h i : Nat) (hh : h < 2) (hi : i < 4) :
    kb ≠ wreg h i ∧ m16 ≠ wreg h i ∧ m16 ≠ tmp h 0 ∧ m16 ≠ tmp h 1 ∧ m16 ≠ tmp h 2 ∧
      kb ≠ tmp h 0 ∧ kb ≠ tmp h 1 ∧ kb ≠ tmp h 2 ∧
      (∀ r < 8, treg r ≠ wreg h i ∧ treg r ≠ tmp h 0 ∧ treg r ≠ tmp h 1 ∧ treg r ≠ tmp h 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    first
    | (revert hr; revert r; revert hi; revert i; revert hh; revert h; decide)
    | (revert hi; revert i; revert hh; revert h; decide)

theorem getD_set (v : Spec.Rc2.State) {i i' : Nat} (hi' : i' < 4) (x : BitVec 16) :
    (v.set! i x).getD i' 0 = if i' = i then x else v.getD i' 0 := by
  rw [vector_getD _ i' hi', vector_getD _ i' hi', Vector.getElem_set! hi']
  by_cases h : i' = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem rmix_ok {s : State} {h i : Nat} (hh : h < 2) (hi : i < 4) {vs : Nat → Spec.Rc2.State}
    (hv : VWords s h vs) {K : BitVec 16} (hk : ∀ b < 4, lw (s.v kb) b = K)
    (hm : s.v m16 = mask16) (k : Spec.Rc2.Schedule) {j : Nat} (hK : k.getD j 0 = K) :
    ∃ s', runBlock isa (rmix h i) s = some s' ∧
      VWords s' h (fun b => Spec.Rc2.reverseMix k j i (vs b)) ∧
      (∀ r, r ≠ wreg h i → r ≠ tmp h 0 → r ≠ tmp h 1 → r ≠ tmp h 2 → s'.v r = s.v r) ∧
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  have hn := VG.Proof.Rc2.AArch64.rotation_bounds i
  obtain ⟨s', run, lane, other, g, me, rd, wr, sp⟩ :=
    rmixCode_ok (s := s) (mixRegs h i hh hi) hn.1 hn.2 hm
  refine ⟨s', by rw [rmix_eq]; exact run, fun i' hi' b hb => ?_, other, g, me, rd, wr, sp⟩
  simp only [Spec.Rc2.reverseMix]
  rw [getD_set _ hi']
  by_cases he : i' = i
  · subst he
    rw [ite_eq_left rfl, lane b hb, hk b hb, hv i' hi' b hb, wreg_mod h (i' + 3), wreg_mod h (i' + 2),
      wreg_mod h (i' + 1), hv _ (Nat.mod_lt _ (by decide)) b hb, hv _ (Nat.mod_lt _ (by decide)) b hb,
      hv _ (Nat.mod_lt _ (by decide)) b hb, hK]
  · obtain ⟨o1, o2, o3, o4⟩ := regs_other h i i' hh hi hi' he
    rw [ite_eq_right he, other _ o1 o2 o3 o4, hv i' hi' b hb]

/-! ## A reverse mixing round on both sets -/

/-- The words of both sets: block `b` of the eight is `vs b`. -/
def Sets (s : State) (vs : Nat → Spec.Rc2.State) : Prop :=
  ∀ h < 2, VWords s h (fun b => vs (4 * h + b))

/-- What the rounds keep: the general registers but `x9` and `x6`, memory,
the regions, the stack pointer, the schedule and the mask. -/
structure VKeep (s s' : State) : Prop where
  keep : Keep [.x9, .x6] s s'
  sp : s'.sp = s.sp
  sched : ∀ r < 8, s'.v (treg r) = s.v (treg r)
  mask : s'.v m16 = s.v m16

theorem VKeep.trans {s s' s'' : State} (h : VKeep s s') (h' : VKeep s' s'') : VKeep s s'' :=
  ⟨h.keep.trans h'.keep, h'.sp.trans h.sp, fun r hr => (h'.sched r hr).trans (h.sched r hr),
    h'.mask.trans h.mask⟩

theorem SchedV.keep {s s' : State} {m : Mem} {p : Addr} (hs : SchedV s m p) (h : VKeep s s') :
    SchedV s' m p := fun r hr => (h.sched r hr).trans (hs r hr)

theorem VWords.keep {s s' : State} {h : Nat} {vs : Nat → Spec.Rc2.State} (hv : VWords s h vs)
    (hk : ∀ i < 4, s'.v (wreg h i) = s.v (wreg h i)) : VWords s' h vs :=
  fun i hi b hb => by rw [hk i hi]; exact hv i hi b hb

theorem treg_ne_kb : ∀ r < 8, treg r ≠ kb ∧ treg r ≠ m16 := by decide

theorem SchedM.keep {s s' : State} {m : Mem} {p : Addr} (hs : SchedM s m p) (hk : Keep [.x9, .x6, .x7, .x12] s s') :
    SchedM s' m p :=
  ⟨(hk.reg .x0 (by decide)).trans hs.x0, fun o ho => by rw [hk.mem]; exact hs.mem o ho,
    by rw [hk.rd, hk.wr]; exact hs.rd⟩

/-- Word `i` of both sets reverse mixed, with the key word `K` in `kb`. -/
theorem mixStep_ok {s : State} {m : Mem} {p : Addr} (hm : s.v m16 = mask16)
    {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) {j i : Nat} (hi : i < 4)
    (k₁ : ∀ b < 4, lw (s.v kb) b = (Spec.Rc2.scheduleAt m p).getD (4 * j + i) 0) :
    ∃ s', runBlock isa (rmix 0 i ++ rmix 1 i) s = some s' ∧
      Sets s' (fun b => Spec.Rc2.reverseMix (Spec.Rc2.scheduleAt m p) (4 * j + i) i (vs b)) ∧
      VKeep s s' ∧ s'.v kb = s.v kb ∧ s'.gpr = s.gpr := by
  obtain ⟨s₂, r₂, w₂, o₂, g₂, me₂, rd₂, wr₂, sp₂⟩ :=
    rmix_ok (h := 0) (by decide) hi (hv 0 (by decide)) k₁ hm (Spec.Rc2.scheduleAt m p) rfl
  have f₀ := regs_fixed 0 i (by decide) hi
  have kb₂ : s₂.v kb = s.v kb := o₂ kb f₀.1 f₀.2.2.2.2.2.1 f₀.2.2.2.2.2.2.1 f₀.2.2.2.2.2.2.2.1
  have k₂ : ∀ b < 4, lw (s₂.v kb) b = (Spec.Rc2.scheduleAt m p).getD (4 * j + i) 0 := by
    intro b hb; rw [kb₂]; exact k₁ b hb
  have m₂ : s₂.v m16 = mask16 := by
    rw [o₂ m16 f₀.2.1 f₀.2.2.1 f₀.2.2.2.1 f₀.2.2.2.2.1]; exact hm
  have v₂ : VWords s₂ 1 (fun b => vs (4 * 1 + b)) := (hv 1 (by decide)).keep fun i' hi' => by
    obtain ⟨a, b, c, d⟩ := regs_cross 0 i i' (by decide) hi hi'
    exact o₂ _ a b c d
  obtain ⟨s₃, r₃, w₃, o₃, g₃, me₃, rd₃, wr₃, sp₃⟩ :=
    rmix_ok (h := 1) (by decide) hi v₂ k₂ m₂ (Spec.Rc2.scheduleAt m p) rfl
  have f₁ := regs_fixed 1 i (by decide) hi
  have w₃' : VWords s₃ 0 (fun b => Spec.Rc2.reverseMix (Spec.Rc2.scheduleAt m p) (4 * j + i) i
      (vs (4 * 0 + b))) := w₂.keep fun i' hi' => by
    obtain ⟨a, b, c, d⟩ := regs_cross 1 i i' (by decide) hi hi'
    exact o₃ _ a b c d
  refine ⟨s₃, runBlock_cat_some r₂ r₃, fun h hh => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, by rw [g₃, g₂]⟩
  · match h, hh with
    | 0, _ => exact w₃'
    | 1, _ => exact w₃
  · exact ⟨fun r _ => by rw [g₃, g₂], by rw [me₃, me₂], by rw [rd₃, rd₂], by rw [wr₃, wr₂]⟩
  · rw [sp₃, sp₂]
  · intro r hr
    have f₀ := f₀.2.2.2.2.2.2.2.2 r hr
    have f₁ := f₁.2.2.2.2.2.2.2.2 r hr
    rw [o₃ _ f₁.1 f₁.2.1 f₁.2.2.1 f₁.2.2.2, o₂ _ f₀.1 f₀.2.1 f₀.2.2.1 f₀.2.2.2]
  · rw [o₃ m16 f₁.2.1 f₁.2.2.1 f₁.2.2.2.1 f₁.2.2.2.2.1, o₂ m16 f₀.2.1 f₀.2.2.1 f₀.2.2.2.1
      f₀.2.2.2.2.1]
  · rw [o₃ kb f₁.1 f₁.2.2.2.2.2.1 f₁.2.2.2.2.2.2.1 f₁.2.2.2.2.2.2.2.1, kb₂]

/-- A write of `kb` (and `x9`) leaves the rest as it was. -/
theorem kbOnly {s t : State} (hv : ∀ r, r ≠ kb → t.v r = s.v r) (hg : ∀ r, r ≠ .x9 → t.gpr r = s.gpr r)
    (hm : t.mem = s.mem) (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hsp : t.sp = s.sp) : VKeep s t :=
  ⟨⟨fun r h => hg r fun e => h (by rw [e]; exact List.mem_cons_self), hm, hr, hw⟩, hsp,
    fun r h => hv _ (treg_ne_kb r h).1, hv _ (by decide)⟩

/-- Key words `4 j + 2 q + 1` and `4 j + 2 q`, and those words of both sets reverse mixed. -/
theorem mixPair_ok {m : Mem} {p : Addr} {j q : Nat} (hj : j < 16) (hq : q < 2) {s : State}
    (hs : SchedM s m p) (hx : s.gpr .x12 = p + BitVec.ofNat 64 (8 * j)) (hm : s.v m16 = mask16)
    {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) :
    ∃ s', runBlock isa (keyPair q ++ rmix 0 (2 * q + 1) ++ rmix 1 (2 * q + 1) ++
        ([.vop (.rev .rev32h kb kb)] : List Instr) ++ rmix 0 (2 * q) ++ rmix 1 (2 * q)) s = some s' ∧
      Sets s' (fun b => Spec.Rc2.reverseMix (Spec.Rc2.scheduleAt m p) (4 * j + 2 * q) (2 * q)
        (Spec.Rc2.reverseMix (Spec.Rc2.scheduleAt m p) (4 * j + (2 * q + 1)) (2 * q + 1) (vs b))) ∧
      VKeep s s' ∧ s'.gpr .x12 = s.gpr .x12 := by
  obtain ⟨s₁, r₁, hi₁, lo₁, o₁, g₁, me₁, rd₁, wr₁, sp₁⟩ := keyPair_ok hs hj hq hx
  have K₁ := kbOnly o₁ g₁ me₁ rd₁ wr₁ sp₁
  have v₁ : Sets s₁ vs := fun h hh =>
    (hv h hh).keep fun i' hi' => o₁ _ (regs_fixed h i' hh hi').1.symm
  obtain ⟨s₂, r₂, v₂, K₂, kb₂, g₂⟩ := mixStep_ok (K₁.mask.trans hm) v₁ (i := 2 * q + 1) (by omega_arith) hi₁
  let s₃ := s₂.setV kb (VRevOp.rev32h.eval (s₂.v kb))
  have o₃ : ∀ r, r ≠ kb → s₃.v r = s₂.v r := fun r hr => v_setV_of_ne _ _ hr
  have K₃ : VKeep s₂ s₃ := kbOnly o₃ (fun _ _ => rfl) rfl rfl rfl rfl
  have v₃ : Sets s₃ (fun b => Spec.Rc2.reverseMix (Spec.Rc2.scheduleAt m p) (4 * j + (2 * q + 1)) (2 * q + 1) (vs b)) := fun h hh => (v₂ h hh).keep fun i' hi' => o₃ _ (regs_fixed h i' hh hi').1.symm
  have k₃ : ∀ b < 4, lw (s₃.v kb) b = (Spec.Rc2.scheduleAt m p).getD (4 * j + 2 * q) 0 := fun b hb => by
    rw [show s₃.v kb = _ from v_setV_self _ _ _, kb₂]; exact lo₁ b hb
  obtain ⟨s₄, r₄, v₄, K₄, -, g₄⟩ := mixStep_ok (K₃.mask.trans (K₂.mask.trans (K₁.mask.trans hm))) v₃ (i := 2 * q)
    (by omega_arith) k₃
  refine ⟨s₄, ?_, v₄, ((K₁.trans K₂).trans K₃).trans K₄, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    refine runBlock_cat_some r₁ ?_
    rw [← List.append_assoc]
    refine runBlock_cat_some r₂ ?_
    exact runBlock_cat_some (by rw [runBlock_cons, exec_rev, runStep_some, runBlock_nil]) r₄
  · rw [g₄]; show s₂.gpr .x12 = _; rw [g₂]; exact g₁ _ (by decide)

theorem rmixRound_ok {m : Mem} {p : Addr} {j : Nat} (hj : j < 16) {s : State} (hs : SchedM s m p)
    (hx : s.gpr .x12 = p + BitVec.ofNat 64 (8 * j)) (hm : s.v m16 = mask16) {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) :
    ∃ s', runBlock isa rmixRound s = some s' ∧
      Sets s' (fun b => Spec.Rc2.reverseMixRound (Spec.Rc2.scheduleAt m p) j (vs b)) ∧
      VKeep s s' ∧ s'.gpr .x12 = s.gpr .x12 := by
  obtain ⟨s₁, r₁, v₁, K₁, x₁⟩ := mixPair_ok (q := 1) hj (by decide) hs hx hm hv
  obtain ⟨s₂, r₂, v₂, K₂, x₂⟩ := mixPair_ok (q := 0) hj (by decide)
    (hs.keep (K₁.keep.weaken (by decide))) (x₁.trans hx) (K₁.mask.trans hm) v₁
  exact ⟨s₂, runBlock_cat_some r₁ (runBlock_cat_some r₂ runBlock_nil), v₂, K₁.trans K₂, x₂.trans x₁⟩

end VG.Proof.Rc2.AArch64.Vec

end

end

/-!
# Reverse mashing on eight blocks

`rmash_ok`: the reverse mash of word `i` of a set. Each lane's index is the
low six bits of the word before it, made into the bytes `2 j`, `2 j + 1`
(`514 j + 256`), which `select false` looks up in the schedule; the lane's
low 16 bits are then the schedule word `j`.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64
  VG.Impl.Rc2.AArch64.Vec

theorem exec_mul4 (s : State) (d n m : VReg) :
    exec (.vop (.mul d n m)) s = some (s.setV d (VArr.s4.map2 (fun _ x y => x * y) (s.v n) (s.v m))) :=
  rfl

theorem exec_add4 (s : State) (d n m : VReg) :
    exec (.vop (.add .s4 d n m)) s = some (s.setV d (VArr.s4.map2 (fun _ x y => x + y) (s.v n) (s.v m))) :=
  rfl

/-- Byte `c` of lane `b`. -/
theorem vbyte_lane (x : BitVec 128) {b c : Nat} (hc : c < 4) :
    vbyte x (4 * b + c) = (vword x b).extractLsb' (8 * c) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp [vbyte, vword, ht, show 8 * c + t < 32 by omega_arith,
    show 8 * (4 * b + c) + t = 32 * b + (8 * c + t) by omega_arith]

theorem index_bits : ∀ j < 64, (VShiftOp.sli.eval 8 32 (BitVec.ofNat 32 (2 * j)) (BitVec.ofNat 32 (2 * j))) +
    (BitVec.ofNat 64 256).setWidth 32 = BitVec.ofNat 32 (256 + 514 * j) := by decide

/-- A lane's index: `514 j + 256`, `j` the low six bits of its word. -/
theorem index_lane (x : BitVec 32) :
    (VShiftOp.sli.eval 8 32 (x <<< 26 >>> 25) (x <<< 26 >>> 25)) + (BitVec.ofNat 64 256).setWidth 32 =
      BitVec.ofNat 32 (256 + 514 * (x.setWidth 16 &&& 63).toNat) := by
  have hj : (x.setWidth 16 &&& 63).toNat = x.toNat % 64 := by
    rw [BitVec.toNat_and, show (63 : BitVec 16).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_setWidth]
    omega_using []
  have e : x <<< 26 >>> 25 = BitVec.ofNat 32 (2 * (x.toNat % 64)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega_using []
  rw [e, hj]
  exact index_bits _ (Nat.mod_lt _ (by decide))

theorem index_lt (x : BitVec 16) : (x &&& 63).toNat < 64 := by
  rw [BitVec.toNat_and, show (63 : BitVec 16).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega_arith

theorem vword_dup4 (w : BitVec 32) {b : Nat} (hb : b < 4) : vword (ofVWords w w w w) b = w := by
  rw [vword_ofVWords _ _ _ _ hb]
  rcases (by omega_arith : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- A block keeps the stack pointer. -/
theorem runBlock_sp {is : List Instr} {s s' : State} (hr : runBlock isa is s = some s') :
    s'.sp = s.sp := by
  induction is generalizing s with
  | nil => cases hr; rfl
  | cons i is ih =>
    cases he : exec i s with
    | none => rw [runBlock_cons, he] at hr; cases hr
    | some u => rw [runBlock_cons, he, runStep_some] at hr; rw [ih hr]; exact exec_sp he

theorem wreg_ne (h i : Nat) (hh : h < 2) : wreg h i ≠ .v0 ∧ wreg h i ≠ .v1 ∧ wreg h i ≠ .v2 ∧
    wreg h i ≠ .v3 ∧ wreg h i ≠ .v4 ∧ wreg h i ≠ .v5 ∧ wreg h i ≠ .v6 ∧ wreg h i ≠ .v7 :=
  treg_ne8 (8 + 4 * h + i % 4) (by omega_arith)

theorem rmash_ok {s : State} {m : Mem} {p : Addr} (hs : SchedV s m p) {h i : Nat} (hh : h < 2)
    (hi : i < 4) {vs : Nat → Spec.Rc2.State} (hv : VWords s h vs) :
    ∃ s', runBlock isa (rmash h i) s = some s' ∧
      VWords s' h (fun b => Spec.Rc2.reverseMash (Spec.Rc2.scheduleAt m p) i (vs b)) ∧
      (∀ r, r ≠ wreg h i → r ≠ .v0 → r ≠ .v1 → r ≠ .v2 → r ≠ .v3 → r ≠ .v4 → r ≠ .v5 →
        s'.v r = s.v r) ∧
      Keep [.x9, .x6] s s' ∧ s'.sp = s.sp := by
  have wn := wreg_ne h (i + 3) hh
  let W := s.v (wreg h (i + 3))
  let s₁ := s.setV .v0 (VArr.s4.map2 (fun w x y => VShiftOp.shl.eval 26 w x y) (s.v .v0) (s.v (wreg h (i + 3))))
  let s₂ := s₁.setV .v0 (VArr.s4.map2 (fun w x y => VShiftOp.ushr.eval 25 w x y) (s₁.v .v0) (s₁.v .v0))
  let s₃ := s₂.setV .v0 (VArr.s4.map2 (fun w x y => VShiftOp.sli.eval 8 w x y) (s₂.v .v0) (s₂.v .v0))
  let s₇ := s₃.write .x .x9 (BitVec.ofNat 64 256)
  let s₈ := s₇.setV .v1 (ofVWords ((s₇.gpr .x9).setWidth 32) ((s₇.gpr .x9).setWidth 32)
    ((s₇.gpr .x9).setWidth 32) ((s₇.gpr .x9).setWidth 32))
  let s₉ := s₈.setV .v0 (VArr.s4.map2 (fun _ x y => x + y) (s₈.v .v0) (s₈.v .v1))
  have run₉ : runBlock isa ([.vop (.shift .shl .s4 .v0 (wreg h (i + 3)) 26), .vop (.shift .ushr .s4 .v0 .v0 25),
      .vop (.shift .sli .s4 .v0 .v0 8), imm .x9 256, .vop (.dup .s4 .v1 .x9),
      .vop (.add .s4 .v0 .v0 .v1)] : List Instr) s = some s₉ := by
    rw [runBlock_cons, exec_shift _ _ _ _ _ _ rfl, runStep_some, runBlock_cons, exec_shift _ _ _ _ _ _ rfl,
      runStep_some, runBlock_cons, exec_shift _ _ _ _ _ _ rfl, runStep_some, runBlock_cons,
      exec_imm _ _ _ (by decide), runStep_some, runBlock_cons, exec_dups, runStep_some, runBlock_cons, exec_add4,
      runStep_some, runBlock_nil]
  -- The index of each lane.
  let J (b : Nat) : Nat := (lw W b &&& 63).toNat
  have l₉ : ∀ b < 4, vword (s₉.v .v0) b = BitVec.ofNat 32 (256 + 514 * J b) := by
    intro b hb
    have : vword (s₉.v .v0) b = (VShiftOp.sli.eval 8 32 (vword W b <<< 26 >>> 25) (vword W b <<< 26 >>> 25)) +
        (BitVec.ofNat 64 256).setWidth 32 := by
      simp only [s₉, s₈, s₇, s₃, s₂, s₁, v_setV_self, v_write,
        v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v1), gpr_write_self, BitVec.setWidth_eq,
        vword_map2 _ _ _ hb, vword_dup4 _ hb]
      rfl
    rw [this, index_lane]
  let I : Nat → BitVec 8 := fun e => vbyte (s₉.v .v0) e
  have hI : ∀ e < 16, (I e).toNat =
      if e % 4 = 0 then 2 * J (e / 4) else if e % 4 = 1 then 2 * J (e / 4) + 1 else 0 := by
    intro e he
    simp only [I]
    rw [show e = 4 * (e / 4) + e % 4 by omega_arith, vbyte_lane _ (by omega_arith), l₉ _ (by omega_arith),
      show (4 * (e / 4) + e % 4) / 4 = e / 4 by omega_arith, show (4 * (e / 4) + e % 4) % 4 = e % 4 by omega_arith]
    exact index_bytes _ (index_lt _) e
  obtain ⟨d, rund, d1, _, dv, dk⟩ := quarters_run false s₉
  have d0 : d.v .v0 = s₉.v .v0 := dv _ (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨f, runf, f0, fv⟩ := select_half_run (s := d) I
    (fun e he => by
      have : J (e / 4) < 64 := index_lt _
      rw [hI e he]; split <;> (try split) <;> omega_arith)
    (fun e he => by rw [d0])
    (fun e he => by rw [d1 e he])
  let s' := f.setV (wreg h i) (VArr.s4.map2 (fun _ x y => x - y) (f.v (wreg h i)) (f.v .v0))
  -- Everything but `v0`–`v5` is kept up to the subtraction.
  have keepV : ∀ r, r ≠ .v0 → r ≠ .v1 → r ≠ .v2 → r ≠ .v3 → r ≠ .v4 → r ≠ .v5 →
      f.v r = s.v r := by
    intro r a0 a1 a2 a3 a4 a5
    rw [fv.2 r (by simp [a0, a1, a2, a3]), dv r a1 a2 a3 a4 a5]
    simp only [s₉, s₈, s₇, s₃, s₂, s₁, v_setV_of_ne _ _ a0, v_setV_of_ne _ _ a1, v_write]
  have tab : ∀ k < 128, tbyte d.v k = m (p + BitVec.ofNat 64 k) := by
    intro k hk
    have : ∀ a < 16, d.v (treg a) = s.v (treg a) := by
      intro a ha
      obtain ⟨a0, a1, a2, a3, a4, a5, -, -⟩ := treg_ne8 a ha
      rw [dv _ a1 a2 a3 a4 a5]
      simp only [s₉, s₈, s₇, s₃, s₂, s₁, v_setV_of_ne _ _ a0, v_setV_of_ne _ _ a1, v_write]
    rw [tbyte_congr' this _ (by omega_arith)]
    exact tbyte_loaded m p hs k hk
  have run : runBlock isa (rmash h i) s = some s' :=
    runBlock_cat_some (runBlock_cat_some (runBlock_cat_some run₉ rund) runf)
      (by rw [runBlock_cons, exec_sub4, runStep_some, runBlock_nil])
  refine ⟨s', run, fun i' hi' b hb => ?_, fun r h0 a0 a1 a2 a3 a4 a5 => ?_, ?_, runBlock_sp run⟩
  · have wi := wreg_ne h i hh
    simp only [Spec.Rc2.reverseMash]
    rw [getD_set _ hi']
    by_cases he : i' = i
    · subst he
      rw [ite_eq_left rfl]
      have hw : lw (f.v .v0) b = (Spec.Rc2.scheduleAt m p).getD (J b) 0 := by
        have hj : J b < 64 := index_lt _
        have e0 : (I (4 * b)).toNat = 2 * J b := by
          rw [hI _ (by omega_arith), show 4 * b % 4 = 0 by omega_arith, show 4 * b / 4 = b by omega_arith]; rfl
        have e1 : (I (4 * b + 1)).toNat = 2 * J b + 1 := by
          rw [hI _ (by omega_arith), show (4 * b + 1) % 4 = 1 by omega_arith,
            show (4 * b + 1) / 4 = b by omega_arith]; rfl
        rw [lw_bytes, f0 _ (by omega_arith), f0 _ (by omega_arith), e0, e1, tab _ (by omega_arith),
          tab _ (by omega_arith), scheduleAt_getD _ _ _ hj]
      have : lw (s'.v (wreg h i')) b = lw (s.v (wreg h i')) b - lw (f.v .v0) b := by
        simp only [s', lw, v_setV_self, vword_map2 _ _ _ hb]
        rw [setWidth16_sub, keepV _ wi.1 wi.2.1 wi.2.2.1 wi.2.2.2.1 wi.2.2.2.2.1 wi.2.2.2.2.2.1]
      have hJ : J b = ((vs b).getD ((i' + 3) % 4) 0 &&& 63).toNat := by
        simp only [J, W]; rw [wreg_mod h (i' + 3), hv _ (Nat.mod_lt _ (by decide)) b hb]
      rw [this, hw, hv i' hi' b hb, hJ]
    · obtain ⟨o1, -, -, -⟩ := regs_other h i i' hh hi hi' he
      have wi' := wreg_ne h i' hh
      rw [ite_eq_right he, ← hv i' hi' b hb]
      simp only [s', v_setV_of_ne _ _ o1]
      rw [keepV _ wi'.1 wi'.2.1 wi'.2.2.1 wi'.2.2.2.1 wi'.2.2.2.2.1 wi'.2.2.2.2.2.1]
  · simp only [s', v_setV_of_ne _ _ h0]
    exact keepV r a0 a1 a2 a3 a4 a5
  · have k₉ : Keep [.x9, .x6] s s₉ :=
      ⟨fun r hr => by
        have h9 : ¬r = .x9 := fun e => hr (by simp [e])
        simp only [s₉, s₈, s₇, s₃, s₂, s₁, gpr_setV, gpr_write_of_ne _ _ _ h9],
        rfl, rfl, rfl⟩
    exact k₉.trans ((dk.weaken (by simp)).trans
      ⟨fun r _ => by simp only [s', gpr_setV, fv.gpr], by simp only [s', mem_setV, fv.mem],
        by simp only [s', rd_setV, fv.rd], by simp only [s', wr_setV, fv.wr]⟩)

end VG.Proof.Rc2.AArch64.Vec

end

end

/-! ### `Rc2.AArch64.Vec.Group`, which only this module used -/

section

/-! ### `Rc2.AArch64.Vec.Rounds`, which only this module used -/

section

/-!
# The sixteen reverse rounds on eight blocks

`rounds_ok`: on both sets, the reverse rounds of `Spec.Rc2.decryptBlock`.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64
  VG.Impl.Rc2.AArch64.Vec

/-- Word `i` of both sets reverse mashed. -/
theorem mashStep_ok {s : State} {m : Mem} {p : Addr} (hs : SchedV s m p)
    {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) {i : Nat} (hi : i < 4) :
    ∃ s', runBlock isa (rmash 0 i ++ rmash 1 i) s = some s' ∧
      Sets s' (fun b => Spec.Rc2.reverseMash (Spec.Rc2.scheduleAt m p) i (vs b)) ∧
      VKeep s s' := by
  obtain ⟨s₁, r₁, w₁, o₁, k₁, sp₁⟩ := rmash_ok hs (h := 0) (by decide) hi (hv 0 (by decide))
  have f₀ := regs_fixed 0 i (by decide) hi
  have sch₁ : ∀ r < 8, s₁.v (treg r) = s.v (treg r) := by
    intro r hr
    obtain ⟨a0, a1, a2, a3, a4, a5, -, -⟩ := treg_ne8 r (by omega_using [hr])
    exact o₁ _ (f₀.2.2.2.2.2.2.2.2 r hr).1 a0 a1 a2 a3 a4 a5
  have v₁ : VWords s₁ 1 (fun b => vs (4 * 1 + b)) := (hv 1 (by decide)).keep fun i' hi' => by
    have wn := wreg_ne 1 i' (by decide)
    exact o₁ _ (regs_cross 0 i i' (by decide) hi hi').1 wn.1 wn.2.1 wn.2.2.1 wn.2.2.2.1
      wn.2.2.2.2.1 wn.2.2.2.2.2.1
  obtain ⟨s₂, r₂, w₂, o₂, k₂, sp₂⟩ :=
    rmash_ok (fun r hr => (sch₁ r hr).trans (hs r hr)) (h := 1) (by decide) hi v₁
  have f₁ := regs_fixed 1 i (by decide) hi
  have w₂' : VWords s₂ 0 (fun b => Spec.Rc2.reverseMash (Spec.Rc2.scheduleAt m p) i
      (vs (4 * 0 + b))) := w₁.keep fun i' hi' => by
    have wn := wreg_ne 0 i' (by decide)
    exact o₂ _ (regs_cross 1 i i' (by decide) hi hi').1 wn.1 wn.2.1 wn.2.2.1 wn.2.2.2.1
      wn.2.2.2.2.1 wn.2.2.2.2.2.1
  refine ⟨s₂, runBlock_cat_some r₁ r₂, fun h hh => ?_, ⟨k₁.trans k₂, by rw [sp₂, sp₁], ?_, ?_⟩⟩
  · match h, hh with
    | 0, _ => exact w₂'
    | 1, _ => exact w₂
  · intro r hr
    obtain ⟨a0, a1, a2, a3, a4, a5, -, -⟩ := treg_ne8 r (by omega_using [hr])
    rw [o₂ _ (f₁.2.2.2.2.2.2.2.2 r hr).1 a0 a1 a2 a3 a4 a5]
    exact sch₁ r hr
  · rw [o₂ _ f₁.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      o₁ _ f₀.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

theorem mashSteps_ok {m : Mem} {p : Addr} (is : List Nat) (his : ∀ i ∈ is, i < 4) {s : State}
    (hs : SchedV s m p) {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) :
    ∃ s', runBlock isa (is.flatMap fun i => rmash 0 i ++ rmash 1 i) s = some s' ∧
      Sets s' (fun b => is.foldl (fun r i =>
        Spec.Rc2.reverseMash (Spec.Rc2.scheduleAt m p) i r) (vs b)) ∧
      VKeep s s' := by
  induction is generalizing s vs with
  | nil => exact ⟨s, rfl, hv, ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩⟩
  | cons i is ih =>
    obtain ⟨s₁, r₁, v₁, k₁⟩ := mashStep_ok hs hv (his i (by simp))
    obtain ⟨s₂, r₂, v₂, k₂⟩ := ih (fun i hi => his i (by simp [hi])) (hs.keep k₁) v₁
    exact ⟨s₂, by rw [List.flatMap_cons]; exact runBlock_cat_some r₁ r₂, v₂, k₁.trans k₂⟩

theorem rmashRound_ok {m : Mem} {p : Addr} {s : State} (hs : SchedV s m p)
    {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) :
    ∃ s', runBlock isa rmashRound s = some s' ∧
      Sets s' (fun b => Spec.Rc2.reverseMashRound (Spec.Rc2.scheduleAt m p) (vs b)) ∧
      VKeep s s' :=
  mashSteps_ok [3, 2, 1, 0] (by decide) hs hv

/-- A reverse round of `Spec.Rc2.decryptBlock`: the mixing round `15 - j`,
then the mashing round after the fifth and the eleventh. -/
def revRound (k : Spec.Rc2.Schedule) (r : Spec.Rc2.State) (j : Nat) : Spec.Rc2.State :=
  if j = 4 ∨ j = 10 then Spec.Rc2.reverseMashRound k (Spec.Rc2.reverseMixRound k (15 - j) r)
  else Spec.Rc2.reverseMixRound k (15 - j) r

theorem exec_lslx (s : State) (d n : Reg) {sh : Nat} (h : sh < 64) :
    exec (.lsl .x d n sh) s = some (s.write .x d (s.gpr n <<< sh)) := by
  simp [exec, State.read, Size.bits, h]

theorem exec_lsrx (s : State) (d n : Reg) {sh : Nat} (h : sh < 64) :
    exec (.lsr .x d n sh) s = some (s.write .x d (s.gpr n >>> sh)) := by
  simp [exec, State.read, Size.bits, h]

theorem exec_subImmx (s : State) (d n : Reg) {imm : Nat} (h : imm < 4096) :
    exec (.subImm .x d n imm) s = some (s.write .x d (s.gpr n - BitVec.ofNat 64 imm)) := by
  simp [exec, State.read, h]

/-- The bits of the rounds from `j` on. -/
def roundBitsFrom (j : Nat) : BitVec 64 := BitVec.ofNat 64 (roundBits / 4 ^ j)

theorem roundBits_low : ∀ j < 16, (roundBitsFrom j <<< 63 != 0) = decide (j = 4 ∨ j = 10) := by decide
theorem roundBits_next : ∀ j < 16, roundBitsFrom j >>> 2 = roundBitsFrom (j + 1) := by decide
theorem roundBits_end : ∀ j < 16, (roundBitsFrom (j + 1) != 0) = decide (j + 1 < 16) := by decide

/-- What the rounds keep. -/
structure RKeep (s s' : State) : Prop where
  keep : Keep [.x9, .x6, .x7, .x12] s s'
  sp : s'.sp = s.sp
  sched : ∀ r < 8, s'.v (treg r) = s.v (treg r)
  mask : s'.v m16 = s.v m16

theorem RKeep.trans {s s' s'' : State} (h : RKeep s s') (h' : RKeep s' s'') : RKeep s s'' :=
  ⟨h.keep.trans h'.keep, h'.sp.trans h.sp, fun r hr => (h'.sched r hr).trans (h.sched r hr),
    h'.mask.trans h.mask⟩

theorem VKeep.r {s s' : State} (h : VKeep s s') : RKeep s s' := ⟨h.keep.weaken (by decide), h.sp, h.sched, h.mask⟩

/-- Writes of `x7`, `x9` and `x12` alone. -/
theorem RKeep.write {s s' : State} (h : RKeep s s') {d : Reg} (hd : d ∈ [Reg.x9, .x6, .x7, .x12]) (x : BitVec 64) :
    RKeep s (s'.write .x d x) :=
  h.trans ⟨⟨fun r hr => gpr_write_of_ne _ _ _ fun e => hr (by rw [e]; exact hd), rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem round_ok {m : Mem} {p : Addr} {j : Nat} (hj : j < 16) {s : State} (hv' : SchedV s m p) (hs : SchedM s m p)
    (hx : s.gpr .x12 = p + BitVec.ofNat 64 (8 * (15 - j))) (hb : s.gpr .x7 = roundBitsFrom j)
    (hm : s.v m16 = mask16) {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) :
    WP isa Vec.round s fun s' => Sets s' (fun b => revRound (Spec.Rc2.scheduleAt m p) (vs b) j) ∧ RKeep s s' ∧
      (j + 1 < 16 → s'.gpr .x12 = p + BitVec.ofNat 64 (8 * (15 - (j + 1)))) ∧
      s'.gpr .x7 = roundBitsFrom (j + 1) := by
  obtain ⟨s₁, r₁, v₁, K₁, x₁⟩ := rmixRound_ok (j := 15 - j) (by omega_using []) hs hx hm hv
  let s₂ := s₁.write .x .x12 (s₁.gpr .x12 - BitVec.ofNat 64 8)
  let s₃ := s₂.write .x .x9 (s₂.gpr .x7 <<< 63)
  let s₄ := s₃.write .x .x7 (s₃.gpr .x7 >>> 2)
  have b₁ : s₁.gpr .x7 = roundBitsFrom j := (K₁.keep.reg _ (by decide)).trans hb
  have K₄ : RKeep s s₄ := ((K₁.r.write (by decide) _).write (by decide) _).write (by decide) _
  have x7 : s₄.gpr .x7 = roundBitsFrom (j + 1) := by
    show (s₃.write .x .x7 _).gpr .x7 = _
    rw [gpr_write_self, BitVec.setWidth_eq, gpr_write_of_ne _ _ _ (by decide), gpr_write_of_ne _ _ _ (by decide), b₁,
      roundBits_next j hj]
  have x9 : s₄.gpr .x9 = roundBitsFrom j <<< 63 := by
    show (s₃.write .x .x7 _).gpr .x9 = _
    rw [gpr_write_of_ne _ _ _ (by decide), gpr_write_self, BitVec.setWidth_eq, gpr_write_of_ne _ _ _ (by decide), b₁]
  have x12 : j + 1 < 16 → s₄.gpr .x12 = p + BitVec.ofNat 64 (8 * (15 - (j + 1))) := fun hlt => by
    show (s₃.write .x .x7 _).gpr .x12 = _
    rw [gpr_write_of_ne _ _ _ (by decide), gpr_write_of_ne _ _ _ (by decide), gpr_write_self, BitVec.setWidth_eq, x₁, hx,
      Offset.add_ofNat_sub _ (by omega_using [hlt])]
    congr 2
    omega_using [hlt]
  have v₄ : Sets s₄ (fun b => Spec.Rc2.reverseMixRound (Spec.Rc2.scheduleAt m p) (15 - j) (vs b)) := v₁
  have hV₄ : SchedV s₄ m p := fun r hr => (K₄.sched r hr).trans (hv' r hr)
  unfold Vec.round
  refine WP.seq (WP.of_runBlock ⟨s₄, runBlock_cat_some r₁ (by
    rw [runBlock_cons, exec_subImmx _ _ _ (by decide), runStep_some, runBlock_cons, exec_lslx _ _ _ (by decide),
      runStep_some, runBlock_cons, exec_lsrx _ _ _ (by decide), runStep_some, runBlock_nil]), ?_⟩)
  have he : isa.eval (.nonzero .x .x9) s₄ = some (decide (j = 4 ∨ j = 10)) := by
    show some (s₄.gpr .x9 != 0) = _
    rw [x9, roundBits_low j hj]
  refine WP.ite _ he (fun h => ?_) (fun h => ?_)
  · have hc := of_decide_eq_true h
    obtain ⟨s₅, r₅, v₅, K₅⟩ := rmashRound_ok hV₄ v₄
    refine WP.of_runBlock ⟨s₅, r₅, fun h hh i hi b hb => ?_, K₄.trans K₅.r, fun hlt => ?_, ?_⟩
    · simp only [revRound, hc, ↓reduceIte]; exact v₅ h hh i hi b hb
    · rw [K₅.keep.reg _ (by decide)]; exact x12 hlt
    · rw [K₅.keep.reg _ (by decide)]; exact x7
  · have hc := of_decide_eq_false h
    refine WP.block_nil ⟨fun h hh i hi b hb => ?_, K₄, x12, x7⟩
    simp only [revRound, hc, ↓reduceIte]; exact v₄ h hh i hi b hb

theorem revRounds_eq (k : Spec.Rc2.Schedule) (b : Spec.Rc2.Block) :
    Spec.Rc2.decryptBlock k b =
      Spec.Rc2.encodeBlock ((List.range 16).foldl (revRound k) (Spec.Rc2.decodeBlock b)) := by
  simp only [Spec.Rc2.decryptBlock]
  rfl

theorem rounds_ok {m : Mem} {p : Addr} {s : State} (hs : SchedV s m p) (hM : SchedM s m p)
    (hm : s.v m16 = mask16) {vs : Nat → Spec.Rc2.State} (hv : Sets s vs) :
    WP isa rounds s fun s' =>
      Sets s' (fun b => (List.range 16).foldl (revRound (Spec.Rc2.scheduleAt m p)) (vs b)) ∧ RKeep s s' := by
  let s₁ := s.write .x .x12 (s.gpr .x0 + BitVec.ofNat 64 120)
  let s₂ := s₁.write .x .x7 (BitVec.ofNat 64 (roundBits % 65536))
  let s₃ := s₂.write .x .x7 (roundBitsFrom 0)
  have refl : RKeep s s := ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩
  have K₃ : RKeep s s₃ := ((refl.write (by decide) _).write (by decide) _).write (by decide) _
  unfold rounds
  refine WP.seq (WP.of_runBlock ⟨s₃, by
    simp only [↓reduceIte, Nat.reduceLT, Nat.reduceMul, imm, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
      gpr_write, BitVec.setWidth_eq]
    rfl, ?_⟩)
  have x12 : s₃.gpr .x12 = p + BitVec.ofNat 64 (8 * (15 - 0)) := by
    show (s₂.write .x .x7 _).gpr .x12 = _
    rw [gpr_write_of_ne _ _ _ (by decide), gpr_write_of_ne _ _ _ (by decide), gpr_write_self, BitVec.setWidth_eq, hM.x0]
  refine WP.loop (M := isa) (fun n u => ∃ j, n = 16 - j ∧ j < 16 ∧
    Sets u (fun b => (List.range j).foldl (revRound (Spec.Rc2.scheduleAt m p)) (vs b)) ∧ RKeep s u ∧
    u.gpr .x12 = p + BitVec.ofNat 64 (8 * (15 - j)) ∧ u.gpr .x7 = roundBitsFrom j)
    (fun n u hu => ?_) 16 s₃ ⟨0, rfl, by decide, hv, K₃, x12, by
      show (s₂.write .x .x7 _).gpr .x7 = _; rw [gpr_write_self, BitVec.setWidth_eq]⟩
  obtain ⟨j, rfl, hj, hw, hk, hx, hb⟩ := hu
  refine WP.mono (round_ok hj (fun r hr => (hk.sched r hr).trans (hs r hr)) (hM.keep hk.keep) hx hb (hk.mask.trans hm) hw) ?_
  rintro w ⟨w₁, k₁, p₁, b₁⟩
  have w₂ : Sets w (fun b => (List.range (j + 1)).foldl (revRound (Spec.Rc2.scheduleAt m p)) (vs b)) := by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact w₁
  have he : isa.eval (.nonzero .x .x7) w = some (decide (j + 1 < 16)) := by
    show some (w.gpr .x7 != 0) = _
    rw [b₁, roundBits_end j hj]
  by_cases h : j + 1 < 16
  · exact .inr ⟨by rw [he, decide_eq_true h], 16 - (j + 1), by omega_using [h], j + 1, rfl, h, w₂, hk.trans k₁, p₁ h, b₁⟩
  · refine .inl ⟨by rw [he, decide_eq_false h], ?_, hk.trans k₁⟩
    rw [show 16 = j + 1 by omega_using [h, hj]]; exact w₂

end VG.Proof.Rc2.AArch64.Vec

end

end

/-! ### `Rc2.AArch64.Vec.Load`, which only this module used -/

section

/-!
# Loading a group of eight blocks

`loadGroup_ok`: the eight blocks at `x1`, loaded into `v0`–`v3` and their
words gathered into the sets by `tbl` (`inIndex`): block `b` of the eight is
`Spec.Rc2.decodeBlock` of the block at `x1 + 8 b`.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64
  VG.Impl.Rc2.AArch64.Vec

theorem exec_tbl2 (s : State) (d n m : VReg) :
    exec (.vop (.tblN false 2 d n m)) s = some (s.setV d (ofVBytes fun e =>
      if (vbyte (s.v m) e).toNat < 16 * 2 then tableByte s.v n (vbyte (s.v m) e).toNat else 0)) :=
  rfl

/-- A byte of a two-register table loaded from consecutive memory. -/
theorem tableByte_pair {v : VReg → BitVec 128} {n : VReg} {m : Mem} {a : Addr}
    (h0 : v n = m.read a 16) (h1 : v (VReg.succ n) = m.read (a + BitVec.ofNat 64 16) 16)
    {idx : Nat} (hi : idx < 32) : tableByte v n idx = m (a + BitVec.ofNat 64 idx) := by
  rw [tableByte]
  by_cases hl : idx < 16
  · rw [show idx / 16 = 0 by omega_arith, show Nat.repeat VReg.succ 0 n = n from rfl, h0,
      vbyte_read _ _ (by omega_arith), Nat.mod_eq_of_lt hl]
  · rw [show idx / 16 = 1 by omega_arith, show Nat.repeat VReg.succ 1 n = VReg.succ n from rfl, h1,
      vbyte_read _ _ (by omega_arith), Offset.add_add, show 16 + idx % 16 = idx by omega_arith]

theorem inIndex_byte (i : Nat) (hi : i < 4) {e : Nat} (he : e < 16) :
    (vbyte (inIndex i) e).toNat = if e % 4 < 2 then 8 * (e / 4) + 2 * i + e % 4 else 255 := by
  rw [inIndex, vbyte_ofVBytes _ he]
  split
  · rw [BitVec.toNat_ofNat]; omega_arith
  · rfl

/-- The block's word `i`, from its bytes. -/
theorem decode_getD (m : Mem) (a : Addr) {i : Nat} (hi : i < 4) :
    (Spec.Rc2.decodeBlock (Spec.Rc2.blockAt m a)).getD i 0 =
      (m (a + BitVec.ofNat 64 (2 * i))).setWidth 16 |||
        (m (a + BitVec.ofNat 64 (2 * i + 1))).setWidth 16 <<< 8 := by
  simp [Spec.Rc2.decodeBlock, Spec.Rc2.blockAt, Vector.getD, hi, show 2 * i < 8 by omega_arith,
    show 2 * i + 1 < 8 by omega_arith]

/-- Word `i` of set `h`, gathered from the table at `n` (`v0` or `v2`). -/
theorem gather_lane {v : VReg → BitVec 128} {n : VReg} {m : Mem} {a : Addr}
    (h0 : v n = m.read a 16) (h1 : v (VReg.succ n) = m.read (a + BitVec.ofNat 64 16) 16)
    {i : Nat} (hix : v .v4 = inIndex i) (hi : i < 4) {b : Nat} (hb : b < 4) :
    lw (ofVBytes fun e =>
      if (vbyte (v .v4) e).toNat < 16 * 2 then tableByte v n (vbyte (v .v4) e).toNat else 0) b =
      (Spec.Rc2.decodeBlock (Spec.Rc2.blockAt m (a + BitVec.ofNat 64 (8 * b)))).getD i 0 := by
  rw [lw_bytes, vbyte_ofVBytes _ (by omega_arith), vbyte_ofVBytes _ (by omega_arith), hix,
    inIndex_byte i hi (by omega_arith), inIndex_byte i hi (by omega_arith), decode_getD _ _ hi,
    Offset.add_add, Offset.add_add]
  simp only [show 4 * b % 4 = 0 by omega_arith, show (4 * b + 1) % 4 = 1 by omega_arith,
    show 4 * b / 4 = b by omega_arith, show (4 * b + 1) / 4 = b by omega_arith, show 0 < 2 by decide,
    show 1 < 2 by decide, ite_true, Nat.add_zero, show 8 * b + 2 * i + 1 = 8 * b + (2 * i + 1) by omega_arith,
    eq_true (show 8 * b + 2 * i < 16 * 2 by omega_arith), eq_true (show 8 * b + (2 * i + 1) < 16 * 2 by omega_arith)]
  rw [tableByte_pair h0 h1 (by omega_arith), tableByte_pair h0 h1 (by omega_arith)]

theorem wreg_inj {h i h' i' : Nat} (hh : h < 2) (hi : i < 4) (hh' : h' < 2) (hi' : i' < 4)
    (e : wreg h i = wreg h' i') : h = h' ∧ i = i' := by
  have := treg_inj (8 + 4 * h + i % 4) (by omega_arith) (8 + 4 * h' + i' % 4) (by omega_arith) e
  omega_arith

/-- The words the gathers of `is` leave: block `b` of the eight at `q`. -/
def Gathered (t : State) (m : Mem) (q : Addr) (i : Nat) : Prop :=
  ∀ h < 2, ∀ b < 4, lw (t.v (wreg h i)) b =
    (Spec.Rc2.decodeBlock (Spec.Rc2.blockAt m (q + BitVec.ofNat 64 (8 * (4 * h + b))))).getD i 0

theorem gathers_ok {m : Mem} {q : Addr} (is : List Nat) (his : ∀ i ∈ is, i < 4) (t : State)
    (r0 : t.v .v0 = m.read q 16) (r1 : t.v .v1 = m.read (q + BitVec.ofNat 64 16) 16)
    (r2 : t.v .v2 = m.read (q + BitVec.ofNat 64 32) 16)
    (r3 : t.v .v3 = m.read (q + BitVec.ofNat 64 48) 16) :
    WP isa (.block (is.flatMap fun i => const128 .v4 (inIndex i) ++
        ([.vop (.tblN false 2 (wreg 0 i) .v0 .v4), .vop (.tblN false 2 (wreg 1 i) .v2 .v4)] :
          List Instr))) t
      fun t' => (∀ i ∈ is, Gathered t' m q i) ∧
        (∀ w, w ≠ .v4 → (∀ i ∈ is, ∀ h < 2, w ≠ wreg h i) → t'.v w = t.v w) ∧
        (∀ g, g ≠ .x6 → g ≠ .x7 → t'.gpr g = t.gpr g) ∧
        t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp := by
  induction is generalizing t with
  | nil =>
    exact WP.block_nil ⟨fun _ h => absurd h (by simp), fun _ _ _ => rfl, fun _ _ _ => rfl,
      rfl, rfl, rfl, rfl⟩
  | cons i is ih =>
    have hi := his i (by simp)
    rw [List.flatMap_cons, WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (const128_ok t .v4 (inIndex i)) fun a ⟨a4, av, ag, am, ard, awr, asp⟩ => ?_
    have w0 := wreg_ne 0 i (by decide)
    have w1 := wreg_ne 1 i (by decide)
    have n01 : wreg 1 i ≠ wreg 0 i := fun e => absurd (wreg_inj (by decide) hi (by decide) hi e).1 (by decide)
    let c₁ := a.setV (wreg 0 i) (ofVBytes fun e => if (vbyte (a.v .v4) e).toNat < 16 * 2 then
      tableByte a.v .v0 (vbyte (a.v .v4) e).toNat else 0)
    let c₂ := c₁.setV (wreg 1 i) (ofVBytes fun e => if (vbyte (c₁.v .v4) e).toNat < 16 * 2 then
      tableByte c₁.v .v2 (vbyte (c₁.v .v4) e).toNat else 0)
    refine WP.of_runBlock ⟨c₂, by
      rw [runBlock_cons, exec_tbl2, runStep_some, runBlock_cons, exec_tbl2, runStep_some,
        runBlock_nil], ?_⟩
    have cv : ∀ w, w ≠ wreg 0 i → w ≠ wreg 1 i → c₂.v w = a.v w := fun w h0 h1 => by
      simp only [c₂, c₁, v_setV_of_ne _ _ h0, v_setV_of_ne _ _ h1]
    have keepT : ∀ w, w ≠ .v4 → w ≠ wreg 0 i → w ≠ wreg 1 i → c₂.v w = t.v w := fun w h4 h0 h1 => by
      rw [cv w h0 h1, av w h4]
    have g : Gathered c₂ m q i := by
      intro h hh b hb
      match h, hh with
      | 0, _ =>
        rw [show c₂.v (wreg 0 i) = c₁.v (wreg 0 i) from v_setV_of_ne _ _ n01.symm,
          show c₁.v (wreg 0 i) = _ from v_setV_self _ _ _,
          gather_lane (a := q) (by rw [av _ (by decide), r0])
            (by rw [show VReg.succ .v0 = .v1 from rfl, av _ (by decide), r1]) a4 hi hb,
          show 4 * 0 + b = b by omega_arith]
      | 1, _ =>
        rw [show c₂.v (wreg 1 i) = _ from v_setV_self _ _ _]
        have e4 : c₁.v .v4 = a.v .v4 := v_setV_of_ne _ _ w0.2.2.2.2.1.symm
        rw [gather_lane (a := q + BitVec.ofNat 64 32)
          (by rw [v_setV_of_ne _ _ w0.2.2.1.symm, av _ (by decide), r2])
          (by rw [show VReg.succ .v2 = .v3 from rfl, v_setV_of_ne _ _ w0.2.2.2.1.symm,
            av _ (by decide), r3, Offset.add_add]) (e4.trans a4) hi hb, Offset.add_add,
          show 32 + 8 * b = 8 * (4 * 1 + b) by omega_arith]
    have hr : ∀ r < 4, c₂.v (VReg.v0) = t.v .v0 ∧ c₂.v .v1 = t.v .v1 ∧ c₂.v .v2 = t.v .v2 ∧
        c₂.v .v3 = t.v .v3 := fun _ _ =>
      ⟨keepT _ (by decide) w0.1.symm w1.1.symm, keepT _ (by decide) w0.2.1.symm w1.2.1.symm,
        keepT _ (by decide) w0.2.2.1.symm w1.2.2.1.symm,
        keepT _ (by decide) w0.2.2.2.1.symm w1.2.2.2.1.symm⟩
    obtain ⟨e0, e1, e2, e3⟩ := hr 0 (by decide)
    refine WP.mono (ih (fun i hi => his i (by simp [hi])) c₂ (e0.trans r0) (e1.trans r1)
      (e2.trans r2) (e3.trans r3)) fun t' ⟨tg, tv, tgp, tm, trd, twr, tsp⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i' hi'
      by_cases hin : i' ∈ is
      · exact tg i' hin
      · have he : i' = i := by simpa [hin] using hi'
        subst he
        intro h hh b hb
        rw [tv _ (by have := wreg_ne h i' hh; exact this.2.2.2.2.1)
          (fun i'' hi'' h' hh' e => by
            have := wreg_inj hh hi hh' (his i'' (by simp [hi''])) e
            exact hin (this.2 ▸ hi''))]
        exact g h hh b hb
    · intro w h4 hw
      rw [tv w h4 (fun i' hi' => hw i' (by simp [hi'])),
        keepT w h4 (hw i (by simp) 0 (by decide)) (hw i (by simp) 1 (by decide))]
    · intro r h6 h7
      rw [tgp r h6 h7]
      simp only [c₂, c₁, gpr_setV]
      exact ag r h6 h7
    · rw [tm]; simp only [c₂, c₁, mem_setV]; exact am
    · rw [trd]; simp only [c₂, c₁, rd_setV]; exact ard
    · rw [twr]; simp only [c₂, c₁, wr_setV]; exact awr
    · rw [tsp]; simp only [c₂, c₁, sp_setV]; exact asp

theorem loadGroup_ok (t : State)
    (hr : ∀ c < 4, InRegions (t.rd ++ t.wr) (t.gpr .x1 + BitVec.ofNat 64 (16 * c)) 16) :
    WP isa (.block loadGroup) t fun t' =>
      Sets t' (fun b => Spec.Rc2.decodeBlock
        (Spec.Rc2.blockAt t.mem (t.gpr .x1 + BitVec.ofNat 64 (8 * b)))) ∧
      (∀ w, w ≠ .v0 → w ≠ .v1 → w ≠ .v2 → w ≠ .v3 → w ≠ .v4 → (∀ i < 4, ∀ h < 2, w ≠ wreg h i) →
        t'.v w = t.v w) ∧
      (∀ g, g ≠ .x6 → g ≠ .x7 → t'.gpr g = t.gpr g) ∧
      t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp := by
  let q := t.gpr .x1
  let s₁ := t.setV .v0 (t.mem.read (q + BitVec.ofNat 64 0) 16)
  let s₂ := s₁.setV .v1 (t.mem.read (q + BitVec.ofNat 64 16) 16)
  let s₃ := s₂.setV .v2 (t.mem.read (q + BitVec.ofNat 64 32) 16)
  let s₄ := s₃.setV .v3 (t.mem.read (q + BitVec.ofNat 64 48) 16)
  rw [loadGroup, WP.block_append_iff]
  have e₁ : exec (.ldrq .v0 .x1 0) t = some s₁ :=
    exec_ldrq' t _ _ 0 ⟨by decide, by decide⟩ (hr 0 (by decide))
  have e₂ : exec (.ldrq .v1 .x1 16) s₁ = some s₂ :=
    exec_ldrq' s₁ _ _ 16 ⟨by decide, by decide⟩ (hr 1 (by decide))
  have e₃ : exec (.ldrq .v2 .x1 32) s₂ = some s₃ :=
    exec_ldrq' s₂ _ _ 32 ⟨by decide, by decide⟩ (hr 2 (by decide))
  have e₄ : exec (.ldrq .v3 .x1 48) s₃ = some s₄ :=
    exec_ldrq' s₃ _ _ 48 ⟨by decide, by decide⟩ (hr 3 (by decide))
  refine WP.of_runBlock ⟨s₄, by
    rw [runBlock_cons, e₁, runStep_some, runBlock_cons, e₂, runStep_some, runBlock_cons, e₃,
      runStep_some, runBlock_cons, e₄, runStep_some, runBlock_nil], ?_⟩
  have z : q + BitVec.ofNat 64 0 = q := BitVec.add_zero q
  refine WP.mono (gathers_ok (m := t.mem) (q := q) (List.range 4) (fun i hi => List.mem_range.mp hi) s₄
    (by simp only [s₄, s₃, s₂, s₁, v_setV_self, v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v1),
      v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v2), v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v3), z])
    (by simp only [s₄, s₃, s₂, v_setV_self, v_setV_of_ne _ _ (by decide : VReg.v1 ≠ .v2),
      v_setV_of_ne _ _ (by decide : VReg.v1 ≠ .v3)])
    (by simp only [s₄, s₃, v_setV_self, v_setV_of_ne _ _ (by decide : VReg.v2 ≠ .v3)])
    (by simp only [s₄, v_setV_self])) fun t' ⟨tg, tv, tgp, tm, trd, twr, tsp⟩ =>
      ⟨fun h hh i hi b hb => tg i (List.mem_range.mpr hi) h hh b hb, fun w a0 a1 a2 a3 a4 hw => ?_,
        fun g h6 h7 => (tgp g h6 h7).trans rfl, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [tm]; simp only [s₄, s₃, s₂, s₁, mem_setV]
  · rw [trd]; simp only [s₄, s₃, s₂, s₁, rd_setV]
  · rw [twr]; simp only [s₄, s₃, s₂, s₁, wr_setV]
  · rw [tsp]; simp only [s₄, s₃, s₂, s₁, sp_setV]
  rw [tv w a4 (fun i hi h hh => hw i (List.mem_range.mp hi) h hh)]
  simp only [s₄, s₃, s₂, s₁, v_setV_of_ne _ _ a0, v_setV_of_ne _ _ a1, v_setV_of_ne _ _ a2,
    v_setV_of_ne _ _ a3]

end VG.Proof.Rc2.AArch64.Vec

end

end

/-! ### `Rc2.AArch64.Vec.Store`, which only this module used -/

section

/-!
# Storing a group of eight blocks

`scatter_ok`: `tbl` scatters the sets' words back into blocks, blocks `4 h +
2 k` and `4 h + 2 k + 1` into `v(2 h + k)` (`outIndex`). `xorStore_ok`: each
XORed with the ciphertext block before it and stored in place.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64
  VG.Impl.Rc2.AArch64.Vec

/-- Byte `j` of a block with words `r` (`Spec.Rc2.encodeBlock`). -/
def encByte (r : Spec.Rc2.State) (j : Nat) : BitVec 8 :=
  ((r.getD (j / 2) 0) >>> (8 * (j % 2))).setWidth 8

theorem encodeBlock_getElem (r : Spec.Rc2.State) {j : Nat} (hj : j < 8) :
    (Spec.Rc2.encodeBlock r)[j] = encByte r j := by
  simp [Spec.Rc2.encodeBlock, encByte]

theorem exec_tbl4 (s : State) (d n m : VReg) :
    exec (.vop (.tblN false 4 d n m)) s = some (s.setV d (ofVBytes fun e =>
      if (vbyte (s.v m) e).toNat < 16 * 4 then tableByte s.v n (vbyte (s.v m) e).toNat else 0)) :=
  rfl

/-- The low two bytes of a lane, from its low 16 bits. -/
theorem vbyte_lw (x : BitVec 128) (b : Nat) {c : Nat} (hc : c < 2) :
    vbyte x (4 * b + c) = ((lw x b) >>> (8 * c)).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [vbyte, lw, vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, ht, decide_true, Bool.true_and]
  simp [show 8 * c + t < 16 by omega_arith, show 8 * c + t < 32 by omega_arith,
    show 8 * (4 * b + c) + t = 32 * b + (8 * c + t) by omega_arith]

theorem outIndex_byte (k : Nat) (hk : k < 2) {e : Nat} (he : e < 16) :
    (vbyte (outIndex k) e).toNat = 16 * (e % 8 / 2) + 4 * (2 * k + e / 8) + e % 2 := by
  rw [outIndex, vbyte_ofVBytes _ he, BitVec.toNat_ofNat]
  omega_arith

theorem repeat_wreg : ∀ h < 2, ∀ w < 4, Nat.repeat VReg.succ w (wreg h 0) = wreg h w := by
  decide

/-- Byte `e` of `tbl` of set `h` at `outIndex k`: byte `e % 8` of block `4 h + 2 k + e / 8`. -/
theorem scatter_byte {v : VReg → BitVec 128} {h k : Nat} (hh : h < 2) (hk : k < 2)
    (hix : v .v4 = outIndex k) {R : Nat → Spec.Rc2.State}
    (hw : ∀ i < 4, ∀ b < 4, lw (v (wreg h i)) b = (R (4 * h + b)).getD i 0) {e : Nat} (he : e < 16) :
    vbyte (ofVBytes fun e =>
      if (vbyte (v .v4) e).toNat < 16 * 4 then tableByte v (wreg h 0) (vbyte (v .v4) e).toNat else 0) e =
      encByte (R (4 * h + 2 * k + e / 8)) (e % 8) := by
  rw [vbyte_ofVBytes _ he, hix, outIndex_byte k hk he,
    ite_eq_left (show 16 * (e % 8 / 2) + 4 * (2 * k + e / 8) + e % 2 < 16 * 4 by omega_arith), tableByte,
    show (16 * (e % 8 / 2) + 4 * (2 * k + e / 8) + e % 2) / 16 = e % 8 / 2 by omega_arith,
    show (16 * (e % 8 / 2) + 4 * (2 * k + e / 8) + e % 2) % 16 = 4 * (2 * k + e / 8) + e % 2 by omega_arith,
    repeat_wreg h hh _ (by omega_arith), vbyte_lw _ _ (by omega_arith), hw _ (by omega_arith) _ (by omega_arith), encByte,
    show 4 * h + (2 * k + e / 8) = 4 * h + 2 * k + e / 8 by omega_arith,
    show e % 8 % 2 = e % 2 by omega_arith]

/-- The scattering: the blocks into `v0`–`v3`. -/
def scatterCode : List Instr :=
  const128 .v4 (outIndex 0) ++
  [.vop (.tblN false 4 .v0 (wreg 0 0) .v4), .vop (.tblN false 4 .v2 (wreg 1 0) .v4)] ++
  const128 .v4 (outIndex 1) ++
  [.vop (.tblN false 4 .v1 (wreg 0 0) .v4), .vop (.tblN false 4 .v3 (wreg 1 0) .v4)]

/-- The XOR with the ciphertext blocks, and the stores. -/
def xorCode : List Instr :=
  [.ldr .x .x9 .x1 0, .vop (.ins .d2 .v4 0 .x11), .vop (.ins .d2 .v4 1 .x9),
   .addImm .x .x12 .x1 8, .ldrq .v5 .x12 0,
   .vop (.logic .eor .v0 .v0 .v4), .vop (.logic .eor .v1 .v1 .v5),
   .ldrq .v4 .x12 16, .ldrq .v5 .x12 32,
   .vop (.logic .eor .v2 .v2 .v4), .vop (.logic .eor .v3 .v3 .v5),
   .ldr .x .x11 .x1 56,
   .strq .v0 .x1 0, .strq .v1 .x1 16, .strq .v2 .x1 32, .strq .v3 .x1 48]

theorem storeGroup_eq : storeGroup = scatterCode ++ xorCode := by
  simp only [storeGroup, scatterCode, xorCode, List.append_assoc, List.cons_append, List.nil_append]

/-- Byte `e` of `v0`–`v3` after the scattering: byte `16 c + e` of the eight blocks. -/
def Scattered (v : VReg → BitVec 128) (R : Nat → Spec.Rc2.State) : Prop :=
  ∀ e < 16, vbyte (v .v0) e = encByte (R (e / 8)) (e % 8) ∧
    vbyte (v .v1) e = encByte (R (2 + e / 8)) (e % 8) ∧
    vbyte (v .v2) e = encByte (R (4 + e / 8)) (e % 8) ∧
    vbyte (v .v3) e = encByte (R (6 + e / 8)) (e % 8)

theorem scatter_ok (t : State) {R : Nat → Spec.Rc2.State} (hS : Sets t R) :
    WP isa (.block scatterCode) t fun t' => Scattered t'.v R ∧
      (∀ w, w ≠ .v0 → w ≠ .v1 → w ≠ .v2 → w ≠ .v3 → w ≠ .v4 → t'.v w = t.v w) ∧
      (∀ g, g ≠ .x6 → g ≠ .x7 → t'.gpr g = t.gpr g) ∧
      t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp := by
  rw [scatterCode, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (const128_ok t .v4 (outIndex 0)) fun a ⟨a4, av, ag, am, ard, awr, asp⟩ => ?_
  let c₁ := a.setV .v0 (ofVBytes fun e => if (vbyte (a.v .v4) e).toNat < 16 * 4 then
    tableByte a.v (wreg 0 0) (vbyte (a.v .v4) e).toNat else 0)
  let c₂ := c₁.setV .v2 (ofVBytes fun e => if (vbyte (c₁.v .v4) e).toNat < 16 * 4 then
    tableByte c₁.v (wreg 1 0) (vbyte (c₁.v .v4) e).toNat else 0)
  refine WP.of_runBlock ⟨c₂, by
    rw [runBlock_cons, exec_tbl4, runStep_some, runBlock_cons, exec_tbl4, runStep_some,
      runBlock_nil], ?_⟩
  refine WP.mono (const128_ok c₂ .v4 (outIndex 1)) fun b ⟨b4, bv, bg, bm, brd, bwr, bsp⟩ => ?_
  let d₁ := b.setV .v1 (ofVBytes fun e => if (vbyte (b.v .v4) e).toNat < 16 * 4 then
    tableByte b.v (wreg 0 0) (vbyte (b.v .v4) e).toNat else 0)
  let d₂ := d₁.setV .v3 (ofVBytes fun e => if (vbyte (d₁.v .v4) e).toNat < 16 * 4 then
    tableByte d₁.v (wreg 1 0) (vbyte (d₁.v .v4) e).toNat else 0)
  refine WP.of_runBlock ⟨d₂, by
    rw [runBlock_cons, exec_tbl4, runStep_some, runBlock_cons, exec_tbl4, runStep_some,
      runBlock_nil], ?_⟩
  -- The sets, kept until the end.
  obtain ws : ∀ h < 2, ∀ i < 4, a.v (wreg h i) = t.v (wreg h i) ∧ c₁.v (wreg h i) = t.v (wreg h i) ∧
      b.v (wreg h i) = t.v (wreg h i) ∧ d₁.v (wreg h i) = t.v (wreg h i) := by
    intro h hh i hi
    obtain wn := wreg_ne h i hh
    obtain e₁ : a.v (wreg h i) = t.v (wreg h i) := av _ wn.2.2.2.2.1
    obtain e₂ : c₁.v (wreg h i) = t.v (wreg h i) := by
      simp only [c₁, v_setV_of_ne _ _ wn.1]; exact e₁
    obtain e₃ : b.v (wreg h i) = t.v (wreg h i) := by
      rw [bv _ wn.2.2.2.2.1]; simp only [c₂, v_setV_of_ne _ _ wn.2.2.1]; exact e₂
    refine ⟨e₁, e₂, e₃, ?_⟩
    simp only [d₁, v_setV_of_ne _ _ wn.2.1]; exact e₃
  obtain hw : ∀ (f : VReg → BitVec 128), (∀ h < 2, ∀ i < 4, f (wreg h i) = t.v (wreg h i)) →
      ∀ h < 2, ∀ i < 4, ∀ b < 4, lw (f (wreg h i)) b = (R (4 * h + b)).getD i 0 :=
    fun f hf h hh i hi b hb => by rw [hf h hh i hi]; exact hS h hh i hi b hb
  obtain c4 : c₁.v .v4 = outIndex 0 := by simp only [c₁, v_setV_of_ne _ _ (by decide : VReg.v4 ≠ .v0)]; exact a4
  obtain d4 : d₁.v .v4 = outIndex 1 := by simp only [d₁, v_setV_of_ne _ _ (by decide : VReg.v4 ≠ .v1)]; exact b4
  refine ⟨fun e he => ⟨?_, ?_, ?_, ?_⟩, fun w h0 h1 h2 h3 h4 => ?_, fun g h6 h7 => ?_, ?_, ?_, ?_, ?_⟩
  · have : d₂.v .v0 = c₁.v .v0 := by
      simp only [d₂, d₁, v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v3),
        v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v1)]
      rw [bv _ (by decide)]; simp only [c₂, v_setV_of_ne _ _ (by decide : VReg.v0 ≠ .v2)]
    rw [this, show c₁.v .v0 = _ from v_setV_self _ _ _,
      scatter_byte (h := 0) (k := 0) (by decide) (by decide) a4
        (hw a.v (fun h hh i hi => (ws h hh i hi).1) 0 (by decide)) he,
      show 4 * 0 + 2 * 0 + e / 8 = e / 8 by omega_arith]
  · rw [show d₂.v .v1 = d₁.v .v1 from v_setV_of_ne _ _ (by decide),
      show d₁.v .v1 = _ from v_setV_self _ _ _,
      scatter_byte (h := 0) (k := 1) (by decide) (by decide) b4
        (hw b.v (fun h hh i hi => (ws h hh i hi).2.2.1) 0 (by decide)) he]
  · have : d₂.v .v2 = c₂.v .v2 := by
      simp only [d₂, d₁, v_setV_of_ne _ _ (by decide : VReg.v2 ≠ .v3),
        v_setV_of_ne _ _ (by decide : VReg.v2 ≠ .v1)]
      exact bv _ (by decide)
    rw [this, show c₂.v .v2 = _ from v_setV_self _ _ _,
      scatter_byte (h := 1) (k := 0) (by decide) (by decide) c4
        (hw c₁.v (fun h hh i hi => (ws h hh i hi).2.1) 1 (by decide)) he]
  · rw [show d₂.v .v3 = _ from v_setV_self _ _ _,
      scatter_byte (h := 1) (k := 1) (by decide) (by decide) d4
        (hw d₁.v (fun h hh i hi => (ws h hh i hi).2.2.2) 1 (by decide)) he]
  · simp only [d₂, d₁, v_setV_of_ne _ _ h3, v_setV_of_ne _ _ h1]
    rw [bv _ h4]
    simp only [c₂, c₁, v_setV_of_ne _ _ h2, v_setV_of_ne _ _ h0]
    exact av _ h4
  · simp only [d₂, d₁, gpr_setV]; rw [bg g h6 h7]; simp only [c₂, c₁, gpr_setV]; exact ag g h6 h7
  · simp only [d₂, d₁, mem_setV]; rw [bm]; simp only [c₂, c₁, mem_setV]; exact am
  · simp only [d₂, d₁, rd_setV]; rw [brd]; simp only [c₂, c₁, rd_setV]; exact ard
  · simp only [d₂, d₁, wr_setV]; rw [bwr]; simp only [c₂, c₁, wr_setV]; exact awr
  · simp only [d₂, d₁, sp_setV]; rw [bsp]; simp only [c₂, c₁, sp_setV]; exact asp

theorem exec_addImmx (s : State) (d n : Reg) {imm : Nat} (h : imm < 4096) :
    exec (.addImm .x d n imm) s = some (s.write .x d (s.gpr n + BitVec.ofNat 64 imm)) := by
  simp [exec, State.read, h]

theorem exec_strq (s : State) (t : VReg) (n : Reg) (off : Nat) (ho : off % 16 = 0 ∧ off < 65536)
    (h : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off) 16) :
    exec (.strq t n off) s =
      some { s with mem := s.mem.write (s.gpr n + BitVec.ofNat 64 off) 16 (s.v t) } := by
  simp only [exec, addr, show 4096 * 16 = 65536 from rfl, ho, and_self, ite_true, State.store, h,
    Option.bind_some]

/-- A 16-byte write at offset `d`, read at offset `j`. -/
theorem write16_at (m : Mem) (q : Addr) {d j : Nat} (hd : d + 16 ≤ 64) (hj : j < 64)
    (v : BitVec (8 * 16)) :
    (m.write (q + BitVec.ofNat 64 d) 16 v) (q + BitVec.ofNat 64 j) =
      if d ≤ j ∧ j < d + 16 then vbyte v (j - d) else m (q + BitVec.ofNat 64 j) := by
  simp only [Mem.write, Offset.add_sub_add_left]
  by_cases h : d ≤ j ∧ j < d + 16
  · rw [Offset.ofNat_sub_ofNat h.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
    simp only [show j - d < 16 by omega_arith, h, and_self, ite_true]
    rfl
  · have : ¬ (BitVec.ofNat 64 j - BitVec.ofNat 64 d).toNat < 16 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega_arith
    simp only [this, h, ite_false]

theorem write4_at (m : Mem) (q : Addr) (V0 V1 V2 V3 : BitVec (8 * 16)) {o : Nat} (ho : o < 64) :
    ((((m.write (q + BitVec.ofNat 64 0) 16 V0).write (q + BitVec.ofNat 64 16) 16 V1).write
      (q + BitVec.ofNat 64 32) 16 V2).write (q + BitVec.ofNat 64 48) 16 V3) (q + BitVec.ofNat 64 o) =
      vbyte (if o < 16 then V0 else if o < 32 then V1 else if o < 48 then V2 else V3) (o % 16) := by
  rw [write16_at _ _ (by decide) ho, write16_at _ _ (by decide) ho, write16_at _ _ (by decide) ho,
    write16_at _ _ (by decide) ho]
  rcases (by omega_arith : o < 16 ∨ (16 ≤ o ∧ o < 32) ∨ (32 ≤ o ∧ o < 48) ∨ 48 ≤ o) with h | h | h | h <;>
    simp (disch := omega_arith) only [↓ite_eq_left, ↓ite_eq_right] <;>
    exact congrArg _ (by omega_arith)

theorem vbyte_ofVDwords (a b : BitVec 64) {e : Nat} (he : e < 16) :
    vbyte (ofVDwords a b) e =
      if e < 8 then a.extractLsb' (8 * e) 8 else b.extractLsb' (8 * (e - 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [vbyte, ofVDwords, BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  by_cases h : e < 8
  · simp only [h, ite_true, show 8 * e + t < 64 by omega_arith, BitVec.getLsbD_extractLsb', ht,
      decide_true, Bool.true_and]
  · simp only [h, ite_false, show ¬ 8 * e + t < 64 by omega_arith, BitVec.getLsbD_extractLsb', ht,
      decide_true, Bool.true_and, show 8 * e + t - 64 = 8 * (e - 8) + t by omega_arith]

/-- The ciphertext byte before byte `o` of the group: the chaining value's
in the first block. -/
def prevByte (X : BitVec 64) (m : Mem) (q : Addr) (o : Nat) : BitVec 8 :=
  if o < 8 then X.extractLsb' (8 * o) 8 else m (q + BitVec.ofNat 64 (o - 8))

theorem xorStore_ok (t : State) {R : Nat → Spec.Rc2.State} (hsc : Scattered t.v R)
    (hrd : InRegions (t.rd ++ t.wr) (t.gpr .x1) 64) (hwr : InRegions t.wr (t.gpr .x1) 64) :
    ∃ t', runBlock isa xorCode t = some t' ∧
      (∀ o < 64, t'.mem (t.gpr .x1 + BitVec.ofNat 64 o) =
        encByte (R (o / 8)) (o % 8) ^^^ prevByte (t.gpr .x11) t.mem (t.gpr .x1) o) ∧
      Frame [⟨t.gpr .x1, 64⟩] t.mem t'.mem ∧
      t'.gpr .x11 = t.mem.readW (t.gpr .x1 + BitVec.ofNat 64 56) 64 ∧
      (∀ g, g ≠ .x9 → g ≠ .x11 → g ≠ .x12 → t'.gpr g = t.gpr g) ∧
      (∀ w, w ≠ .v0 → w ≠ .v1 → w ≠ .v2 → w ≠ .v3 → w ≠ .v4 → w ≠ .v5 → t'.v w = t.v w) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp := by
  let q := t.gpr .x1
  let M := t.mem
  let X := t.gpr .x11
  obtain rd : ∀ off, off + 16 ≤ 64 → InRegions (t.rd ++ t.wr) (q + BitVec.ofNat 64 off) 16 :=
    fun off h => CallLay.inRegions_sub hrd h (by decide)
  let d₁ := t.write .x .x9 (t.mem.readW (t.gpr .x1 + BitVec.ofNat 64 0) 64)
  let d₂ := d₁.setV .v4 (setLane (d₁.v .v4) 64 0 (d₁.gpr .x11))
  let d₃ := d₂.setV .v4 (setLane (d₂.v .v4) 64 1 (d₂.gpr .x9))
  let d₄ := d₃.write .x .x12 (d₃.gpr .x1 + BitVec.ofNat 64 8)
  let d₅ := d₄.setV .v5 (d₄.mem.read (d₄.gpr .x12 + BitVec.ofNat 64 0) 16)
  let d₆ := d₅.setV .v0 (d₅.v .v0 ^^^ d₅.v .v4)
  let d₇ := d₆.setV .v1 (d₆.v .v1 ^^^ d₆.v .v5)
  let d₈ := d₇.setV .v4 (d₇.mem.read (d₇.gpr .x12 + BitVec.ofNat 64 16) 16)
  let d₉ := d₈.setV .v5 (d₈.mem.read (d₈.gpr .x12 + BitVec.ofNat 64 32) 16)
  let d₁₀ := d₉.setV .v2 (d₉.v .v2 ^^^ d₉.v .v4)
  let d₁₁ := d₁₀.setV .v3 (d₁₀.v .v3 ^^^ d₁₀.v .v5)
  let d₁₂ := d₁₁.write .x .x11 (d₁₁.mem.readW (d₁₁.gpr .x1 + BitVec.ofNat 64 56) 64)
  let d₁₃ : State := { d₁₂ with mem := d₁₂.mem.write (d₁₂.gpr .x1 + BitVec.ofNat 64 0) 16 (d₁₂.v .v0) }
  let d₁₄ : State := { d₁₃ with mem := d₁₃.mem.write (d₁₃.gpr .x1 + BitVec.ofNat 64 16) 16 (d₁₃.v .v1) }
  let d₁₅ : State := { d₁₄ with mem := d₁₄.mem.write (d₁₄.gpr .x1 + BitVec.ofNat 64 32) 16 (d₁₄.v .v2) }
  let d₁₆ : State := { d₁₅ with mem := d₁₅.mem.write (d₁₅.gpr .x1 + BitVec.ofNat 64 48) 16 (d₁₅.v .v3) }
  -- The general registers along the way.
  obtain x1₄ : d₄.gpr .x1 = q := by
    simp only [d₄, d₃, d₂, d₁, gpr_write_of_ne _ _ _ (by decide : ¬Reg.x1 = .x12), gpr_setV,
      gpr_write_of_ne _ _ _ (by decide : ¬Reg.x1 = .x9)]; rfl
  obtain x12₄ : d₄.gpr .x12 = q + BitVec.ofNat 64 8 := by
    simp only [d₄, gpr_write_self, BitVec.setWidth_eq]
    rw [show d₃.gpr .x1 = d₄.gpr .x1 from (gpr_write_of_ne _ _ _ (by decide)).symm, x1₄]
  obtain x1₁₂ : d₁₂.gpr .x1 = q := by
    simp only [d₁₂, d₁₁, d₁₀, d₉, d₈, d₇, d₆, d₅, gpr_write_of_ne _ _ _ (by decide : ¬Reg.x1 = .x11),
      gpr_setV]; exact x1₄
  obtain x12₇ : d₇.gpr .x12 = q + BitVec.ofNat 64 8 := by
    simp only [d₇, d₆, d₅, gpr_setV]; exact x12₄
  obtain e₁ : exec (.ldr .x .x9 .x1 0) t = some d₁ :=
    exec_ldr_x ⟨by decide, by decide⟩ (CallLay.inRegions_sub hrd (by decide : 0 + 8 ≤ 64) (by decide))
  obtain e₄ : exec (.addImm .x .x12 .x1 8) d₃ = some d₄ := exec_addImmx _ _ _ (by decide)
  obtain e₅ : exec (.ldrq .v5 .x12 0) d₄ = some d₅ := exec_ldrq' d₄ _ _ 0 ⟨by decide, by decide⟩
    (by rw [x12₄, Offset.add_add]; exact rd _ (by decide))
  obtain e₈ : exec (.ldrq .v4 .x12 16) d₇ = some d₈ := exec_ldrq' d₇ _ _ 16 ⟨by decide, by decide⟩
    (by rw [x12₇, Offset.add_add]; exact rd _ (by decide))
  obtain e₉ : exec (.ldrq .v5 .x12 32) d₈ = some d₉ := exec_ldrq' d₈ _ _ 32 ⟨by decide, by decide⟩
    (by rw [show d₈.gpr .x12 = d₇.gpr .x12 from rfl, x12₇, Offset.add_add]; exact rd _ (by decide))
  obtain e₁₂ : exec (.ldr .x .x11 .x1 56) d₁₁ = some d₁₂ := exec_ldr_x ⟨by decide, by decide⟩
    (by
      rw [show d₁₁.gpr .x1 = d₁₂.gpr .x1 from (gpr_write_of_ne _ _ _ (by decide)).symm, x1₁₂]
      exact CallLay.inRegions_sub hrd (by decide : 56 + 8 ≤ 64) (by decide))
  obtain wr : ∀ off, off + 16 ≤ 64 → InRegions d₁₂.wr (d₁₂.gpr .x1 + BitVec.ofNat 64 off) 16 :=
    fun off h => by rw [x1₁₂]; exact CallLay.inRegions_sub hwr h (by decide)
  obtain e₁₃ : exec (.strq .v0 .x1 0) d₁₂ = some d₁₃ := exec_strq _ _ _ 0 ⟨by decide, by decide⟩ (wr 0 (by decide))
  obtain e₁₄ : exec (.strq .v1 .x1 16) d₁₃ = some d₁₄ := exec_strq _ _ _ 16 ⟨by decide, by decide⟩ (wr 16 (by decide))
  obtain e₁₅ : exec (.strq .v2 .x1 32) d₁₄ = some d₁₅ := exec_strq _ _ _ 32 ⟨by decide, by decide⟩ (wr 32 (by decide))
  obtain e₁₆ : exec (.strq .v3 .x1 48) d₁₅ = some d₁₆ := exec_strq _ _ _ 48 ⟨by decide, by decide⟩ (wr 48 (by decide))
  obtain run : runBlock isa xorCode t = some d₁₆ := by
    rw [xorCode, runBlock_cons, e₁, runStep_some, runBlock_cons, exec_insd _ _ _ (by decide),
      runStep_some, runBlock_cons, exec_insd _ _ _ (by decide), runStep_some, runBlock_cons, e₄,
      runStep_some, runBlock_cons, e₅, runStep_some, runBlock_cons, exec_eorv, runStep_some,
      runBlock_cons, exec_eorv, runStep_some, runBlock_cons, e₈, runStep_some, runBlock_cons, e₉,
      runStep_some, runBlock_cons, exec_eorv, runStep_some, runBlock_cons, exec_eorv, runStep_some,
      runBlock_cons, e₁₂, runStep_some, runBlock_cons, e₁₃, runStep_some, runBlock_cons, e₁₄,
      runStep_some, runBlock_cons, e₁₅, runStep_some, runBlock_cons, e₁₆, runStep_some, runBlock_nil]
  -- The values stored.
  obtain V0 : d₁₂.v .v0 = t.v .v0 ^^^ ofVDwords X (M.readW (q + BitVec.ofNat 64 0) 64) := by
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, d₁₂, d₁₁, d₁₀, d₉, d₈, d₇, d₆, d₅, d₄, d₃, d₂, d₁, v_write, v_setV_self, v_setV_of_ne, gpr_setV, gpr_write_self, gpr_write_of_ne, BitVec.setWidth_eq,
      setLane_two] <;> rfl
  obtain V1 : d₁₂.v .v1 = t.v .v1 ^^^ M.read (q + BitVec.ofNat 64 8 + BitVec.ofNat 64 0) 16 := by
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, d₁₂, d₁₁, d₁₀, d₉, d₈, d₇, d₆, d₅, d₄, d₃, d₂, d₁, v_write, v_setV_self, v_setV_of_ne, gpr_setV, gpr_write_self, gpr_write_of_ne, BitVec.setWidth_eq] <;> rfl
  obtain V2 : d₁₂.v .v2 = t.v .v2 ^^^ M.read (q + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) 16 := by
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, d₁₂, d₁₁, d₁₀, d₉, d₈, d₇, d₆, d₅, d₄, d₃, d₂, d₁, v_write, v_setV_self, v_setV_of_ne, gpr_setV, gpr_write_self, gpr_write_of_ne, BitVec.setWidth_eq] <;> rfl
  obtain V3 : d₁₂.v .v3 = t.v .v3 ^^^ M.read (q + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) 16 := by
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, d₁₂, d₁₁, d₁₀, d₉, d₈, d₇, d₆, d₅, d₄, d₃, d₂, d₁, v_write, v_setV_self, v_setV_of_ne, gpr_setV, gpr_write_self, gpr_write_of_ne, BitVec.setWidth_eq] <;> rfl
  obtain mem : d₁₆.mem = (((M.write (q + BitVec.ofNat 64 0) 16 (d₁₂.v .v0)).write
      (q + BitVec.ofNat 64 16) 16 (d₁₂.v .v1)).write (q + BitVec.ofNat 64 32) 16 (d₁₂.v .v2)).write
      (q + BitVec.ofNat 64 48) 16 (d₁₂.v .v3) := by
    simp only [d₁₆, d₁₅, d₁₄, d₁₃, x1₁₂]
    rfl
  refine ⟨d₁₆, run, fun o ho => ?_, ?_, ?_, fun g h9 h11 h12 => ?_, fun w h0 h1 h2 h3 h4 h5 => ?_,
    rfl, rfl, rfl⟩
  · rw [mem, write4_at _ _ _ _ _ _ ho, prevByte]
    rcases (by omega_arith : o < 16 ∨ (16 ≤ o ∧ o < 32) ∨ (32 ≤ o ∧ o < 48) ∨ 48 ≤ o) with h | h | h | h <;>
      simp (disch := omega_arith) only [↓ite_eq_left, ↓ite_eq_right]
    · rw [V0, vbyte_xor, (hsc _ (by omega_arith)).1, vbyte_ofVDwords _ _ (by omega_arith),
        show o % 16 = o by omega_arith]
      by_cases h8 : o < 8
      · simp only [h8, ite_true] <;> rfl
      · simp only [h8, ite_false]
        rw [read64_byte _ _ _ (by omega_arith), Offset.add_add, show 0 + (o - 8) = o - 8 by omega_arith]
    · rw [V1, vbyte_xor, (hsc _ (by omega_arith)).2.1, vbyte_read _ _ (by omega_arith), Offset.add_add,
        Offset.add_add, show o / 8 = 2 + o % 16 / 8 by omega_arith, show o % 8 = o % 16 % 8 by omega_arith,
        show 8 + (0 + o % 16) = o - 8 by omega_arith]
    · rw [V2, vbyte_xor, (hsc _ (by omega_arith)).2.2.1, vbyte_read _ _ (by omega_arith), Offset.add_add,
        Offset.add_add, show o / 8 = 4 + o % 16 / 8 by omega_arith, show o % 8 = o % 16 % 8 by omega_arith,
        show 8 + (16 + o % 16) = o - 8 by omega_arith]
    · rw [V3, vbyte_xor, (hsc _ (by omega_arith)).2.2.2, vbyte_read _ _ (by omega_arith), Offset.add_add,
        Offset.add_add, show o / 8 = 6 + o % 16 / 8 by omega_arith, show o % 8 = o % 16 % 8 by omega_arith,
        show 8 + (32 + o % 16) = o - 8 by omega_arith]
  · rw [mem]
    obtain c : ∀ d, d + 16 ≤ 64 → (⟨q, 64⟩ : Region).Contains (q + BitVec.ofNat 64 d) 16 :=
      fun d h => Offset.contains_base q h (by omega_arith)
    exact (((((Frame.refl _ M).write (List.mem_singleton_self _) _ (c 0 (by decide))).write
      (List.mem_singleton_self _) _ (c 16 (by decide))).write (List.mem_singleton_self _) _
      (c 32 (by decide))).write (List.mem_singleton_self _) _ (c 48 (by decide)))
  · show d₁₂.gpr .x11 = _
    simp only [d₁₂, gpr_write_self, BitVec.setWidth_eq]
    rw [show d₁₁.gpr .x1 = d₁₂.gpr .x1 from (gpr_write_of_ne _ _ _ (by decide)).symm, x1₁₂]
    rfl
  · show d₁₂.gpr g = t.gpr g
    simp only [d₁₂, d₁₁, d₁₀, d₉, d₈, d₇, d₆, d₅, d₄, d₃, d₂, d₁, gpr_write_of_ne _ _ _ h11, gpr_setV,
      gpr_write_of_ne _ _ _ h12, gpr_write_of_ne _ _ _ h9]
  · show d₁₂.v w = t.v w
    simp only [d₁₂, d₁₁, d₁₀, d₉, d₈, d₇, d₆, d₅, d₄, d₃, d₂, d₁, v_write, v_setV_of_ne _ _ h0,
      v_setV_of_ne _ _ h1, v_setV_of_ne _ _ h2, v_setV_of_ne _ _ h3, v_setV_of_ne _ _ h4,
      v_setV_of_ne _ _ h5]

end VG.Proof.Rc2.AArch64.Vec

end

end

/-!
# One group of eight blocks

`group_ok`: the eight blocks at `x1` decrypted, each XORed with the
ciphertext block before it (the chaining value in `x11` before the first),
in place; the last ciphertext block into `x11`, and `x1` and `x10` advanced.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64
  VG.Impl.Rc2.AArch64.Vec VG.Proof.Rc2

/-- The block before block `b` of the group at `q`: the chaining value `X` before the first. -/
def prevBlock (X : BitVec 64) (m : Mem) (q : Addr) (b : Nat) : Spec.Rc2.Block :=
  if b = 0 then wordBlock X else Spec.Rc2.blockAt m (q + BitVec.ofNat 64 (8 * (b - 1)))

structure GroupPost (m : Mem) (p : Addr) (t t' : State) : Prop where
  data : ∀ b < 8, Spec.Rc2.blockAt t'.mem (t.gpr .x1 + BitVec.ofNat 64 (8 * b)) =
    Proof.Rc2.xorBlock (Spec.Rc2.decryptBlock (Spec.Rc2.scheduleAt m p)
        (Spec.Rc2.blockAt t.mem (t.gpr .x1 + BitVec.ofNat 64 (8 * b))))
      (prevBlock (t.gpr .x11) t.mem (t.gpr .x1) b)
  frame : Frame [⟨t.gpr .x1, 64⟩] t.mem t'.mem
  chain : t'.gpr .x11 = t.mem.readW (t.gpr .x1 + BitVec.ofNat 64 56) 64
  ptr : t'.gpr .x1 = t.gpr .x1 + BitVec.ofNat 64 64
  count : t'.gpr .x10 = t.gpr .x10 - BitVec.ofNat 64 1
  reg : ∀ g, g ≠ .x1 → g ≠ .x6 → g ≠ .x7 → g ≠ .x9 → g ≠ .x10 → g ≠ .x11 → g ≠ .x12 →
    t'.gpr g = t.gpr g
  sched : SchedV t' m p
  mask : t'.v m16 = mask16
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  sp : t'.sp = t.sp

/-- The output byte, as a block. -/
theorem out_block {m m' : Mem} {q : Addr} {X : BitVec 64} {R : Nat → Spec.Rc2.State}
    (h : ∀ o < 64, m' (q + BitVec.ofNat 64 o) = encByte (R (o / 8)) (o % 8) ^^^ prevByte X m q o)
    {b : Nat} (hb : b < 8) :
    Spec.Rc2.blockAt m' (q + BitVec.ofNat 64 (8 * b)) =
      Proof.Rc2.xorBlock (Spec.Rc2.encodeBlock (R b)) (prevBlock X m q b) := by
  apply Vector.ext
  intro j hj
  simp only [Spec.Rc2.blockAt, Proof.Rc2.xorBlock, Vector.getElem_ofFn, Offset.add_add, Fin.getElem_fin]
  rw [h _ (by omega_using [hb, hj]), encodeBlock_getElem _ hj, show (8 * b + j) / 8 = b by omega_using [hj],
    show (8 * b + j) % 8 = j by omega_using [hj], prevByte, prevBlock]
  by_cases h0 : b = 0
  · subst h0
    simp only [ite_true, wordBlock, Vector.getElem_ofFn, show 8 * 0 + j = j by omega_using [], hj]
  · simp only [show ¬ 8 * b + j < 8 by omega_using [h0], h0, ite_false, Spec.Rc2.blockAt, Vector.getElem_ofFn,
      Offset.add_add, show 8 * (b - 1) + j = 8 * b + j - 8 by omega_using [h0]]

theorem group_ok {m : Mem} {p : Addr} (t : State) (hs : SchedV t m p) (hM : SchedM t m p) (hm : t.v m16 = mask16)
    (hrd : InRegions (t.rd ++ t.wr) (t.gpr .x1) 64) (hwr : InRegions t.wr (t.gpr .x1) 64) :
    WP isa group t (GroupPost m p t) := by
  rw [group, storeGroup_eq]
  simp only [List.append_assoc]
  refine WP.seq (WP.mono (loadGroup_ok t fun c hc => CallLay.inRegions_sub hrd (by omega_using [hc]) (by decide))
    fun a ⟨aS, av, ag, am, ard, awr, asp⟩ => ?_)
  have aw : ∀ w, w ≠ .v0 → w ≠ .v1 → w ≠ .v2 → w ≠ .v3 → w ≠ .v4 → w ≠ .v5 →
      (∀ i < 4, ∀ h < 2, w ≠ wreg h i) → a.v w = t.v w := fun w a0 a1 a2 a3 a4 _ hw =>
    av w a0 a1 a2 a3 a4 hw
  have hsA : SchedV a m p := fun r hr => by
    obtain ⟨a0, a1, a2, a3, a4, a5, -, -⟩ := treg_ne8 r (by omega_using [hr])
    rw [aw _ a0 a1 a2 a3 a4 a5 fun i hi h hh => ((regs_fixed h i hh hi).2.2.2.2.2.2.2.2 r hr).1]
    exact hs r hr
  have hmA : a.v m16 = mask16 := by
    rw [aw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun i hi h hh => (regs_fixed h i hh hi).2.1]
    exact hm
  let R : Nat → Spec.Rc2.State := fun b => (List.range 16).foldl (revRound (Spec.Rc2.scheduleAt m p))
    (Spec.Rc2.decodeBlock (Spec.Rc2.blockAt t.mem (t.gpr .x1 + BitVec.ofNat 64 (8 * b))))
  have hMA : SchedM a m p := ⟨(ag .x0 (by decide) (by decide)).trans hM.x0, fun o ho => by rw [am]; exact hM.mem o ho,
    by rw [ard, awr]; exact hM.rd⟩
  refine WP.seq (WP.mono (rounds_ok hsA hMA hmA aS) fun b ⟨bS, bk⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (scatter_ok b (R := R) bS) fun c ⟨cS, cv, cg, cm, crd, cwr, csp⟩ => ?_
  have cx : ∀ g, g ≠ .x6 → g ≠ .x7 → g ≠ .x9 → g ≠ .x12 → c.gpr g = t.gpr g := fun g h6 h7 h9 h12 => by
    rw [cg g h6 h7, bk.keep.reg g (by simp [h6, h7, h9, h12]), ag g h6 h7]
  have q₁ : c.gpr .x1 = t.gpr .x1 := cx _ (by decide) (by decide) (by decide) (by decide)
  have mc : c.mem = t.mem := by rw [cm, bk.keep.mem, am]
  have rdc : c.rd = t.rd := by rw [crd, bk.keep.rd, ard]
  have wrc : c.wr = t.wr := by rw [cwr, bk.keep.wr, awr]
  obtain ⟨d, rund, dmem, dframe, d11, dg, dv, drd, dwr, dsp⟩ := xorStore_ok c (R := R) cS
    (by rw [rdc, wrc, q₁]; exact hrd) (by rw [wrc, q₁]; exact hwr)
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨d, rund, ?_⟩
  let e := d.write .x .x1 (d.gpr .x1 + BitVec.ofNat 64 64)
  let f := e.write .x .x10 (e.gpr .x10 - BitVec.ofNat 64 1)
  refine WP.of_runBlock ⟨f, by
    rw [runBlock_cons, exec_addImmx _ _ _ (by decide), runStep_some, runBlock_cons,
      exec_subImmx _ _ _ (by decide), runStep_some, runBlock_nil], ?_⟩
  have fg : ∀ g, g ≠ .x1 → g ≠ .x10 → f.gpr g = d.gpr g := fun g h1 h10 => by
    simp only [f, e, gpr_write_of_ne _ _ _ h10, gpr_write_of_ne _ _ _ h1]
  have x11 : c.gpr .x11 = t.gpr .x11 := cx _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨fun b hb => ?_, ?_, ?_, ?_, ?_, fun g h1 h6 h7 h9 h10 h11 h12 => ?_, fun r hr => ?_, ?_,
    by simp only [f, e, rd_write]; rw [drd, rdc], by simp only [f, e, wr_write]; rw [dwr, wrc],
    by simp only [f, e, sp_write]; rw [dsp, csp, bk.sp, asp]⟩
  · have := out_block (R := R) dmem hb
    rw [q₁, x11, mc] at this
    simp only [f, e, mem_write]
    rw [this, revRounds_eq]
  · simp only [f, e, mem_write]; rw [← mc, ← q₁]; exact dframe
  · rw [fg _ (by decide) (by decide), d11, mc, q₁]
  · simp only [f, e, gpr_write_of_ne _ _ _ (by decide : ¬Reg.x1 = .x10), gpr_write_self,
      BitVec.setWidth_eq]
    rw [dg _ (by decide) (by decide) (by decide), q₁]
  · simp only [f, gpr_write_self, BitVec.setWidth_eq, e, gpr_write_of_ne _ _ _ (by decide : ¬Reg.x10 = .x1)]
    rw [dg _ (by decide) (by decide) (by decide), cx _ (by decide) (by decide) (by decide) (by decide)]
  · rw [fg g h1 h10, dg g h9 h11 h12, cx g h6 h7 h9 h12]
  · simp only [f, e, v_write]
    obtain ⟨a0, a1, a2, a3, a4, a5, -, -⟩ := treg_ne8 r (by omega_using [hr])
    rw [dv _ a0 a1 a2 a3 a4 a5, cv _ a0 a1 a2 a3 a4, bk.sched r hr]
    exact hsA r hr
  · simp only [f, e, v_write]
    rw [dv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      cv _ (by decide) (by decide) (by decide) (by decide) (by decide), bk.mask]
    exact hmA

end VG.Proof.Rc2.AArch64.Vec

end

end

/-!
# The loop over groups

`loopV_ok`: `j` groups of eight blocks at `x1`, decrypted in CBC mode from the
chaining value in `x11`, which is left the last ciphertext block.
-/

@[expose] public section

namespace VG.Proof.Rc2.AArch64.Vec

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl VG.Impl.Tbl.AArch64 VG.Impl.Rc2.AArch64
  VG.Impl.Rc2.AArch64.Vec VG.Proof.Rc2

/-- A group, as CBC on its eight blocks. -/
theorem GroupPost.cbc {m : Mem} {p : Addr} {t t' : State} (h : GroupPost m p t t') :
    Spec.Rc2.blocksAt t'.mem (t.gpr .x1) 8 = (Proof.Rc2.cbcBlocks (Spec.Rc2.scheduleAt m p) .decrypt
      (wordBlock (t.gpr .x11)) (Spec.Rc2.blocksAt t.mem (t.gpr .x1) 8)).1 ∧
    wordBlock (t'.gpr .x11) = (Proof.Rc2.cbcBlocks (Spec.Rc2.scheduleAt m p) .decrypt
      (wordBlock (t.gpr .x11)) (Spec.Rc2.blocksAt t.mem (t.gpr .x1) 8)).2 := by
  rw [cbc_decrypt]
  constructor
  · apply List.ext_getElem (by simp [blocksAt_length])
    intro i h₁ h₂
    have hi : i < 8 := by simpa [blocksAt_length] using h₁
    rw [List.getElem_zipWith, blocksAt_getElem, blocksAt_getElem, h.data i hi, prevBlock]
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.getElem_cons_succ, blocksAt_getElem, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ite_false]
  · rw [h.chain, ← blockAt_read64, List.getLast_eq_getElem]
    simp only [List.length_cons, blocksAt_length, Nat.add_sub_cancel, List.getElem_cons_succ,
      blocksAt_getElem]

structure LoopVPost (m : Mem) (p : Addr) (t : State) (j : Nat) (t' : State) : Prop where
  ptr : t'.gpr .x1 = t.gpr .x1 + BitVec.ofNat 64 (64 * j)
  count : t'.gpr .x10 = 0
  reg : ∀ g, g ≠ .x1 → g ≠ .x6 → g ≠ .x7 → g ≠ .x9 → g ≠ .x10 → g ≠ .x11 → g ≠ .x12 →
    t'.gpr g = t.gpr g
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  sp : t'.sp = t.sp
  frame : Frame [⟨t.gpr .x1, 64 * j⟩] t.mem t'.mem
  data : Spec.Rc2.blocksAt t'.mem (t.gpr .x1) (8 * j) = (Proof.Rc2.cbcBlocks (Spec.Rc2.scheduleAt m p)
    .decrypt (wordBlock (t.gpr .x11)) (Spec.Rc2.blocksAt t.mem (t.gpr .x1) (8 * j))).1
  chain : wordBlock (t'.gpr .x11) = (Proof.Rc2.cbcBlocks (Spec.Rc2.scheduleAt m p)
    .decrypt (wordBlock (t.gpr .x11)) (Spec.Rc2.blocksAt t.mem (t.gpr .x1) (8 * j))).2

theorem ofNat_ne_zero {a : Nat} (h : 0 < a) (h' : a < 2 ^ 64) : BitVec.ofNat 64 a ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h', show (0 : BitVec 64).toNat = 0 from rfl] at this
  omega_using [h, this]

theorem loopV_ok (m : Mem) (p : Addr) (j : Nat) :
    ∀ t : State, 1 ≤ j → 64 * j < 2 ^ 64 → SchedV t m p → SchedM t m p → Region.Disjoint ⟨p, 128⟩ ⟨t.gpr .x1, 64 * j⟩ →
      t.v m16 = mask16 →
      t.gpr .x10 = BitVec.ofNat 64 j →
      InRegions (t.rd ++ t.wr) (t.gpr .x1) (64 * j) → InRegions t.wr (t.gpr .x1) (64 * j) →
      WP isa (.loop group (.nonzero .x .x10)) t (LoopVPost m p t j) := by
  induction j with
  | zero => intro t h; omega
  | succ j ih =>
    intro t _ bound hs hM dis hm count hrd hwr
    have z : t.gpr .x1 + BitVec.ofNat 64 0 = t.gpr .x1 := BitVec.add_zero _
    obtain ⟨t₀, s₁, exec₁, h₁⟩ := group_ok (m := m) (p := p) t hs hM hm
      (by have := CallLay.inRegions_sub hrd (by omega_using [] : 0 + 64 ≤ 64 * (j + 1)) (by omega_using [bound])
          rwa [z] at this)
      (by have := CallLay.inRegions_sub hwr (by omega_using [] : 0 + 64 ≤ 64 * (j + 1)) (by omega_using [bound])
          rwa [z] at this)
    have c₁ : s₁.gpr .x10 = BitVec.ofNat 64 j := by
      rw [h₁.count, count, Offset.ofNat_sub_ofNat (by omega_using [])]; rfl
    have g8 := h₁.cbc
    by_cases hz : j = 0
    · subst hz
      refine ⟨_, s₁, Exec.loopExit exec₁ (by simp [eval, State.read, c₁]), ?_⟩
      refine ⟨by rw [h₁.ptr], c₁, fun g a b c d e f i => h₁.reg g a b c d e f i, h₁.rd, h₁.wr,
        h₁.sp, h₁.frame, g8.1, g8.2⟩
    · obtain ⟨t₂, s₂, exec₂, h₂⟩ := ih s₁ (by omega_using [hz]) (by omega_using [bound]) h₁.sched
        ⟨(h₁.reg .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM.x0,
          fun o ho => (h₁.frame.bytes (R := ⟨p, 128⟩) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact dis.sub_right (Region.sub_prefix (by omega_using []))) (by show (128 : Nat) ≤ 2 ^ 64; decide) ho).trans (hM.mem o ho),
          by rw [h₁.rd, h₁.wr]; exact hM.rd⟩
        (by rw [h₁.ptr]; exact dis.sub_right (Offset.sub_base _ (by omega_using []))) h₁.mask c₁
        (by rw [h₁.rd, h₁.wr, h₁.ptr]; exact CallLay.inRegions_sub hrd (by omega_using []) (by omega_using [bound]))
        (by rw [h₁.wr, h₁.ptr]; exact CallLay.inRegions_sub hwr (by omega_using []) (by omega_using [bound]))
      refine ⟨_, s₂, Exec.loopNext exec₁ (by
        simp [eval, State.read, c₁]; exact ofNat_ne_zero (by omega_using [hz]) (by omega_using [bound])) exec₂, ?_⟩
      let q := t.gpr .x1
      have q₁ : s₁.gpr .x1 = q + BitVec.ofNat 64 64 := h₁.ptr
      -- The first group's blocks, left by the rest; the rest's, by the first.
      have keepFirst : Spec.Rc2.blocksAt s₂.mem q 8 = Spec.Rc2.blocksAt s₁.mem q 8 :=
        blocksAt_frame h₂.frame q 8 (by
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          rw [q₁]
          exact Offset.base_disjoint q (by omega_using []) (by omega_using [bound]))
      have keepRest : Spec.Rc2.blocksAt s₁.mem (q + BitVec.ofNat 64 64) (8 * j) =
          Spec.Rc2.blocksAt t.mem (q + BitVec.ofNat 64 64) (8 * j) :=
        blocksAt_frame h₁.frame _ _ (by
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact Offset.disjoint_base q (by omega_using []) (by omega_using [bound]))
      have split : ∀ mm : Mem, Spec.Rc2.blocksAt mm q (8 * (j + 1)) =
          Spec.Rc2.blocksAt mm q 8 ++ Spec.Rc2.blocksAt mm (q + BitVec.ofNat 64 64) (8 * j) :=
        fun mm => by rw [show 8 * (j + 1) = 8 + 8 * j by omega_using [], blocksAt_add]
      have data₂ := h₂.data
      have chain₂ := h₂.chain
      rw [q₁, keepRest, g8.2] at data₂ chain₂
      refine ⟨?_, h₂.count, fun g a b c d e f i => (h₂.reg g a b c d e f i).trans
        (h₁.reg g a b c d e f i), h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp, ?_, ?_, ?_⟩
      · rw [h₂.ptr, q₁, Offset.add_add, show 64 + 64 * j = 64 * (j + 1) by omega_using []]
      · refine (h₁.frame.sub ?_).trans (h₂.frame.sub ?_)
        · intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
        · intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          rw [q₁]
          exact ⟨_, List.mem_singleton_self _, Offset.sub_base q (by omega_using [])⟩
      · rw [split, split, keepFirst, g8.1, cbc_append, data₂]
      · rw [chain₂, split, cbc_append]

end VG.Proof.Rc2.AArch64.Vec
