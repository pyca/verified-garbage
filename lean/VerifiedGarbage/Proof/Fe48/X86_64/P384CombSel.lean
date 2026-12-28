module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384HalfSel
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Weierstrass.Unch

/-!
# P-384 on x86-64 with AVX512_IFMA: what the comb's selection computes, a quadword at a time

The registers' quadwords (`Q`) are followed through the code as a function of the register's number (`RegsAre`),
updated at each instruction (`upd`). The digits of a leaf's lanes (`colEnt`, `top`), the words chosen from a table's columns
(`sel_val`), and the coordinate's limbs of 48 bits (`lmb`), which `P384HalfComb.lean` puts together.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.CombSel

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384.CombSel
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Mont (word off ofs)
open VG.Proof.Weierstrass (Unch)

/-! ## Quadwords of the registers -/

/-- Quadword `q` (of 8) of vector register `r`. -/
def Q (s : State) (r : VReg) (q : Nat) : BitVec 64 := qword (s.vz r (q / 2)) (q % 2)

/-- `vreg n` holds `E n`, for each of the 32. -/
def RegsAre (s : State) (E : Nat → Nat → BitVec 64) : Prop := ∀ n < 32, ∀ q < 8, Q s (vreg n) q = E n q

/-- `E` with register `d` holding `v`. -/
def upd (E : Nat → Nat → BitVec 64) (d : Nat) (v : Nat → BitVec 64) : Nat → Nat → BitVec 64 :=
  fun n => if n = d then v else E n

theorem vreg_inj' : ∀ r < 32, ∀ k < 32, (vreg r = vreg k ↔ r = k) := by decide

theorem vreg_inj {r k : Nat} (hr : r < 32) (hk : k < 32) : vreg r = vreg k ↔ r = k := vreg_inj' r hr k hk

/-- The state that a vector instruction leaves: what is not a vector register is the same. -/
structure Same (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  kreg : t.kreg = s.kreg

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {s t u : State} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.kreg.trans h.kreg⟩

theorem regs_setVz {s : State} {E : Nat → Nat → BitVec 64} (h : RegsAre s E) {d : Nat} (hd : d < 32)
    (f : Nat → BitVec 128) {v : Nat → BitVec 64} (hv : ∀ q < 8, qword (f (q / 2)) (q % 2) = v q) :
    RegsAre (s.setVz (vreg d) (f 0) (f 1) (f 2) (f 3)) (upd E d v) := fun n hn q hq => by
  show qword ((s.setVz (vreg d) (f 0) (f 1) (f 2) (f 3)).vz (vreg n) (q / 2)) (q % 2) = _
  rw [vz_setVz _ _ _ f (by omega), upd]
  by_cases e : n = d
  · rw [ite_eq_left ((vreg_inj hn hd).2 e), ite_eq_left e]; exact hv q hq
  · rw [ite_eq_right (fun h => e ((vreg_inj hn hd).1 h)), ite_eq_right e]; exact h n hn q hq

/-- An instruction that writes all four lanes of `vreg d`, quadword `q` with `v q`, and nothing else. -/
theorem step_ok {i : Instr} {s₀ s : State} {E : Nat → Nat → BitVec 64} {d : Nat} (hd : d < 32) {f : Nat → BitVec 128}
    (hx : exec i s = some (s.setVz (vreg d) (f 0) (f 1) (f 2) (f 3))) {v : Nat → BitVec 64}
    (hv : ∀ q < 8, qword (f (q / 2)) (q % 2) = v q) (h0 : Same s₀ s) (h : RegsAre s E) {is : List Instr} {P : State → Prop}
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d v) → WP isa (.block is) t P) : WP isa (.block (i :: is)) s P := by
  refine WP.block_cons_iff.2 ⟨_, hx, k _ (h0.trans ?_) (regs_setVz h hd f hv)⟩
  cases hvd : vreg d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ea_at (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d :=
  VG.Proof.MlKem.X86_64.ea_at s b d

theorem Q_reg {s : State} {E : Nat → Nat → BitVec 64} (h : RegsAre s E) {n : Nat} (hn : n < 32) {q : Nat} (hq : q < 8) :
    qword (s.vz (vreg n) (q / 2)) (q % 2) = E n q := h n hn q hq

/-! ## The instructions, a quadword at a time -/

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

theorem sll_ok {d a : Nat} (hd : d < 32) (ha : a < 32) {n : BitVec 8} (hn : n.toNat ≤ 63) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => E a q <<< n.toNat) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.shift .vpsllq (vreg d) (vreg a) n) :: is)) s P :=
  step_ok (f := fun i => XShiftOp.eval .psllq (s.vz (vreg a) i) n) hd rfl (fun q hq => by
    show qword (XShiftOp.eval .psllq _ n) _ = _
    rw [VG.X86_64.StraightY.qword_psllq _ hn (Nat.mod_lt _ (by decide)), Q_reg h ha hq]) h0 h k

theorem srl_ok {d a : Nat} (hd : d < 32) (ha : a < 32) {n : BitVec 8} (hn : n.toNat ≤ 63) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => E a q >>> n.toNat) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.shift .vpsrlq (vreg d) (vreg a) n) :: is)) s P :=
  step_ok (f := fun i => XShiftOp.eval .psrlq (s.vz (vreg a) i) n) hd rfl (fun q hq => by
    show qword (XShiftOp.eval .psrlq _ n) _ = _
    rw [VG.X86_64.StraightY.qword_psrlq _ hn (Nat.mod_lt _ (by decide)), Q_reg h ha hq]) h0 h k

theorem qword_r10 (x y : BitVec 64) {i : Nat} (hi : i < 2) : qword (x ++ y) i = if i = 0 then y else x :=
  VG.X86_64.StraightY.qword_app x y hi

theorem sra_ok {d a : Nat} (hd : d < 32) (ha : a < 32) (n : BitVec 8) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => (E a q).sshiftRight (min n.toNat 64)) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vpsraq (vreg d) (vreg a) n) :: is)) s P :=
  step_ok (f := fun i => sraQwords (s.vz (vreg a) i) n) hd rfl (fun q hq => by
    show qword (sraQwords _ n) _ = _
    simp only [sraQwords]
    rw [qword_r10 _ _ (Nat.mod_lt _ (by decide)), ← Q_reg h ha hq]
    rcases Nat.mod_two_eq_zero_or_one q with e | e <;> rw [e] <;> rfl) h0 h k

theorem and_ok {d a b : Nat} (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => E a q &&& E b q) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.bin .vpandq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  step_ok (f := fun i => XBinOp.eval .pand (s.vz (vreg a) i) (s.vz (vreg b) i)) hd rfl (fun q hq => by
    show qword (_ &&& _) _ = _
    rw [VG.X86_64.StraightY.qword_and, Q_reg h ha hq, Q_reg h hb hq]) h0 h k

theorem or_ok {d a b : Nat} (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => E a q ||| E b q) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.bin .vporq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  step_ok (f := fun i => XBinOp.eval .por (s.vz (vreg a) i) (s.vz (vreg b) i)) hd rfl (fun q hq => by
    show qword (_ ||| _) _ = _
    rw [VG.X86_64.StraightY.qword_or, Q_reg h ha hq, Q_reg h hb hq]) h0 h k

theorem sub_ok {d a b : Nat} (hd : d < 32) (ha : a < 32) (hb : b < 32) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => E a q - E b q) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.bin .vpsubq (vreg d) (vreg a) (vreg b)) :: is)) s P :=
  step_ok (f := fun i => XBinOp.eval .psubq (s.vz (vreg a) i) (s.vz (vreg b) i)) hd rfl (fun q hq => by
    show qword ((qword _ 1 - qword _ 1) ++ (qword _ 0 - qword _ 0)) _ = _
    rw [qword_r10 _ _ (Nat.mod_lt _ (by decide)), ← Q_reg h ha hq, ← Q_reg h hb hq]
    rcases Nat.mod_two_eq_zero_or_one q with e | e <;> rw [e] <;> rfl) h0 h k

/-- `vpternlogq` at the width `w`, as `ternlog` computes it. -/
def ternW {w : Nat} (a b c : BitVec w) (imm : BitVec 8) : BitVec w :=
  let sel (bit : Bool) (x : BitVec w) : BitVec w := if bit then x else ~~~x
  (List.range 8).foldl (fun acc m =>
    if imm.getLsbD m then acc ||| (sel (m.testBit 2) a &&& sel (m.testBit 1) b &&& sel (m.testBit 0) c)
    else acc) 0

set_option linter.unusedSimpArgs false in
theorem ternW_fold {w : Nat} (a b c : BitVec w) (imm : BitVec 8) {i : Nat} (hi : i < w) : ∀ (l : List Nat) (acc : BitVec w),
    (l.foldl (fun acc m =>
      if imm.getLsbD m then acc ||| ((if m.testBit 2 then a else ~~~a) &&& (if m.testBit 1 then b else ~~~b) &&&
        (if m.testBit 0 then c else ~~~c)) else acc) acc).getLsbD i =
      (acc.getLsbD i || l.any fun m => imm.getLsbD m && (m.testBit 2 == a.getLsbD i) && (m.testBit 1 == b.getLsbD i) &&
        (m.testBit 0 == c.getLsbD i))
  | [], acc => by simp
  | m :: l, acc => by
    rw [List.foldl_cons, ternW_fold a b c imm hi l, List.any_cons]
    cases hm : imm.getLsbD m
    · simp
    · simp only [ite_true, BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.true_and]
      cases m.testBit 2 <;> cases m.testBit 1 <;> cases m.testBit 0 <;>
        simp [BitVec.getLsbD_not, hi, Bool.or_assoc]

/-- Bit `i` of `vpternlogq`'s result: bit `4 a + 2 b + c` of the immediate. -/
theorem ternW_bit {w : Nat} (a b c : BitVec w) (imm : BitVec 8) {i : Nat} (hi : i < w) :
    (ternW a b c imm).getLsbD i = imm.getLsbD (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (c.getLsbD i).toNat) := by
  unfold ternW
  rw [ternW_fold a b c imm hi]
  rw [show BitVec.getLsbD (0 : BitVec w) i = false from BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
    simp [List.range, List.range.loop, List.any, Nat.testBit]

theorem qword_ternlog (a b c : BitVec 128) (imm : BitVec 8) {k : Nat} (hk : k < 2) :
    qword (ternlog a b c imm) k = ternW (qword a k) (qword b k) (qword c k) imm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : 64 * k + i < 128 := by omega
  have e := ternW_bit a b c imm h1
  rw [ternW_bit _ _ _ _ hi]
  simp only [qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact e

theorem tern_ok {d a b : Nat} (hd : d < 32) (ha : a < 32) (hb : b < 32) (imm : BitVec 8) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => ternW (E d q) (E a q) (E b q) imm) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vpternlogq (vreg d) (vreg a) (vreg b) imm) :: is)) s P :=
  step_ok (f := fun i => ternlog (s.vz (vreg d) i) (s.vz (vreg a) i) (s.vz (vreg b) i) imm) hd rfl (fun q hq => by
    show qword (ternlog _ _ _ imm) _ = _
    rw [qword_ternlog _ _ _ _ (Nat.mod_lt _ (by decide)), Q_reg h hd hq, Q_reg h ha hq, Q_reg h hb hq]) h0 h k

theorem load_ok {d : Nat} (hd : d < 32) {b : Reg} {o : Nat} (hr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr b + BitVec.ofNat 64 o) 64)
    {V : Nat → BitVec 64} (hV : ∀ q < 8, s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * q)) 64 = V q)
    (h0 : Same s₀ s) (h : RegsAre s E) (k : ∀ t, Same s₀ t → RegsAre t (upd E d V) → WP isa (.block is) t P) :
    WP isa (.block (.e5Load (vreg d) (at_ b o) :: is)) s P := by
  have ea : s.ea (at_ b o) = s₀.gpr b + BitVec.ofNat 64 o := by rw [ea_at, h0.gpr]
  refine step_ok (f := fun i => (s.mem.readW (s.ea (at_ b o)) 512).extractLsb' (128 * i) 128) hd ?_ (fun q hq => ?_) h0 h k
  · simp only [exec, State.load512, ea, h0.rd, h0.wr, hr, ite_true, Option.map_some]
  · rw [← hV q hq, ← h0.mem, ← ea, ← readW_extract s.mem (s.ea (at_ b o)) (w := 512) (k := 8 * q) (n := 8) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 64 * (q % 2) + i < 128 by omega]
    exact congrArg _ (by omega)

theorem upd_eq (E : Nat → Nat → BitVec 64) (d : Nat) (v : Nat → BitVec 64) : upd E d v d = v := ite_eq_left rfl

theorem upd_ne (E : Nat → Nat → BitVec 64) {d n : Nat} (v : Nat → BitVec 64) (h : n ≠ d) : upd E d v n = E n := ite_eq_right h

theorem vreg_xr : ∀ n < 16, vreg n = .lo (xr n) := by decide

/-- `vprolvq`: each quadword of `zmm a` rotated by the same of `zmm b`. -/
theorem rolv_ok {d a b : Nat} (hd : d < 16) (ha : a < 16) (hb : b < 16) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => (E a q).rotateLeft ((E b q).toNat % 64)) → WP isa (.block is) t P) :
    WP isa (.block (.zop (.vprolvq (xr d) (xr a) (xr b)) :: is)) s P := by
  have zq : ∀ n < 16, ∀ q < 8, s.zqword (xr n) q = E n q := fun n hn q hq => by
    rw [← h n (by omega) q hq, vreg_xr n hn]; rfl
  refine step_ok (d := d) (f := fun i => s.rolvQword (xr a) (xr b) (2 * i + 1) ++ s.rolvQword (xr a) (xr b) (2 * i)) (by omega)
    (by rw [vreg_xr d hd]; rfl) (fun q hq => ?_) h0 h k
  rw [qword_r10 _ _ (Nat.mod_lt _ (by decide))]
  simp only [State.rolvQword]
  rcases Nat.mod_two_eq_zero_or_one q with e | e <;> simp only [e, ite_true, Nat.one_ne_zero, ite_false]
  · rw [show 2 * (q / 2) = q by omega, zq a ha q hq, zq b hb q hq]
  · rw [show 2 * (q / 2) + 1 = q by omega, zq a ha q hq, zq b hb q hq]

theorem dword_qword (x : BitVec 128) {k r : Nat} (hk : k < 2) (hr : r < 2) :
    dword x (2 * k + r) = (qword x k).extractLsb' (32 * r) 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dword, qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 32 * r + i < 64 by omega]
  exact congrArg _ (by omega)

theorem qword_ofDwords (d0 d1 d2 d3 : BitVec 32) {k : Nat} (hk : k < 2) :
    qword (ofDwords d0 d1 d2 d3) k = if k = 0 then d1 ++ d0 else d3 ++ d2 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [qword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    by_cases h : i < 32
    · simp [h]
    · simp [h, show i - 32 < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [qword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      ↓reduceIte, Nat.one_ne_zero, Nat.mul_one, show ¬ 64 + i < 32 by omega, show ¬ 64 + i - 32 < 32 by omega,
      show 64 + i - 32 - 32 = i by omega]

/-- An index quadword of `vpermt2d`: the doublewords `2 L` and `2 L + 1`. -/
def qI (L : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * L + 2 ^ 32 * (2 * L + 1))

theorem qI_ext : ∀ L < 16, ∀ r < 2, ((qI L).extractLsb' (32 * r) 32).toNat % 32 = 2 * L + r := by
  decide

theorem ext_halves (x : BitVec 64) : x.extractLsb' (32 * 1) 32 ++ x.extractLsb' (32 * 0) 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32
  · simp [h]
  · simp [h, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem zd_ok (h : RegsAre s E) {n : Nat} (hn : n < 16) {j r : Nat} (hj : j < 8) (hr : r < 2) :
    s.zdword (xr n) (2 * j + r) = (E n j).extractLsb' (32 * r) 32 := by
  show dword (s.zlane (xr n) ((2 * j + r) / 4)) ((2 * j + r) % 4) = _
  rw [show (2 * j + r) / 4 = j / 2 by omega, show (2 * j + r) % 4 = 2 * (j % 2) + r by omega,
    dword_qword _ (Nat.mod_lt _ (by decide)) hr, ← h n (by omega) j hj, vreg_xr n hn]
  rfl

/-- `vpermt2d zmm d, zmm4, zmm b` with the index pairs `(2 L, 2 L + 1)` in `zmm4`: quadword `L` of the 16 of `zmm d`
and `zmm b`. -/
theorem perm_ok {d b : Nat} (hd : d < 16) (hb : b < 16) {L : Nat → Nat} (hL : ∀ q < 8, L q < 16)
    (h0 : Same s₀ s) (h : RegsAre s E) (h4 : ∀ q < 8, E 4 q = qI (L q))
    (k : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => if L q < 8 then E d (L q) else E b (L q - 8)) →
      WP isa (.block is) t P) :
    WP isa (.block (.zop (.vpermt2d (xr d) (xr 4) (xr b)) :: is)) s P := by
  have pd : ∀ q < 8, ∀ r < 2, s.perm2Dword (xr d) (xr 4) (xr b) (2 * q + r) =
      (if L q < 8 then E d (L q) else E b (L q - 8)).extractLsb' (32 * r) 32 := fun q hq r hr => by
    simp only [State.perm2Dword]
    rw [zd_ok h (by decide) hq hr, h4 q hq, qI_ext (L q) (hL q hq) r hr]
    by_cases e : L q < 8
    · rw [ite_eq_left (by omega : 2 * L q + r < 16), ite_eq_left e, zd_ok h hd e hr]
    · rw [ite_eq_right (by omega : ¬ 2 * L q + r < 16), ite_eq_right e, show 2 * L q + r - 16 = 2 * (L q - 8) + r by omega,
        zd_ok h hb (by have := hL q hq; omega) hr]
  refine step_ok (d := d) (f := fun i => ofDwords (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i))
      (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i + 1)) (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i + 2))
      (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i + 3))) (by omega) (by rw [vreg_xr d hd]; rfl) (fun q hq => ?_) h0 h k
  rw [qword_ofDwords _ _ _ _ (Nat.mod_lt _ (by decide)), ← ext_halves (if L q < 8 then E d (L q) else E b (L q - 8)),
    ← pd q hq 1 (by decide), ← pd q hq 0 (by decide)]
  rcases Nat.mod_two_eq_zero_or_one q with e | e <;> simp only [e, ite_true, Nat.one_ne_zero, ite_false]
  · rw [show 4 * (q / 2) + 1 = 2 * q + 1 by omega, show 4 * (q / 2) = 2 * q + 0 by omega]
  · rw [show 4 * (q / 2) + 2 = 2 * q + 0 by omega, show 4 * (q / 2) + 3 = 2 * q + 1 by omega]

end

/-! ## The instructions of the selection's masks and broadcasts -/

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

theorem qword_blend (mask : BitVec 64) (a b : BitVec 128) {q : Nat} (hq : q < 8) :
    qword (maskBlendQ mask a b (q / 2)) (q % 2) =
      if mask.getLsbD q then qword b (q % 2) else qword a (q % 2) := by
  unfold maskBlendQ
  rw [qword_r10 _ _ (Nat.mod_lt _ (by decide))]
  rcases Nat.mod_two_eq_zero_or_one q with e | e
  · rw [e, ite_eq_left rfl, show 2 * (q / 2) = q by omega]; split <;> rfl
  · rw [e, ite_eq_right (by decide), show 2 * (q / 2) + 1 = q by omega]; split <;> rfl

/-- `mov eax, c` and `kmovw k, eax`: the mask `c` in `k`, `rax` changed, and nothing else. -/
theorem kmov_ok {k : KReg} {c : Nat} (hc : kmovw ((BitVec.ofNat 32 c).setWidth 64) = BitVec.ofNat 64 c)
    (h : RegsAre s E)
    (kk : ∀ t, (∀ x, x ≠ .rax → t.gpr x = s.gpr x) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      t.kreg k = BitVec.ofNat 64 c → (∀ k', k' ≠ k → t.kreg k' = s.kreg k') → RegsAre t E → WP isa (.block is) t P) :
    WP isa (.block (.mov32 .rax (.imm (BitVec.ofNat 32 c)) :: .kmovwK k .rax :: is)) s P := by
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, kk _ (fun x hx => ?_) rfl rfl rfl ?_ (fun k' hk' => ?_) h⟩⟩
  · show (s.setReg .rax _).gpr x = _; rw [RegUpd.gpr_setReg, ite_eq_right hx]
  · show (if k = k then _ else _) = _; rw [ite_eq_left rfl]
    show kmovw ((s.setReg .rax ((BitVec.ofNat 32 c).setWidth 64)).gpr .rax) = _
    rw [RegUpd.gpr_setReg, ite_eq_left rfl, hc]
  · show (if k' = k then _ else _) = _; rw [ite_eq_right hk']; rfl

/-- `vpblendmq zmm d {k}, zmm a, zmm b`: each quadword of `zmm b` that `k` enables, else of `zmm a`. -/
theorem blend_ok {d a b : Nat} (hd : d < 32) (ha : a < 32) (hb : b < 32) {k : KReg} (hk : k ≠ .k0) (h0 : Same s₀ s)
    (h : RegsAre s E)
    (kk : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => if (s₀.kreg k).getLsbD q then E b q else E a q) →
      WP isa (.block is) t P) :
    WP isa (.block (.vpblendmq (vreg d) k (vreg a) (vreg b) :: is)) s P := by
  refine step_ok (f := fun i => maskBlendQ (s.kreg k) (s.vz (vreg a) i) (s.vz (vreg b) i) i) hd ?_ (fun q hq => ?_) h0 h kk
  · cases k <;> first | exact absurd rfl hk | rfl
  · rw [qword_blend _ _ _ hq, Q_reg h ha hq, Q_reg h hb hq, h0.kreg]

theorem setVy_same (s : State) (d : VReg) (v : BitVec 256) : Same s (s.setVy d v) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end

/-! ## The digits' bits -/

/-- All ones if `b`. -/
def mask (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

theorem sra_top (y : BitVec 64) {b : Nat} (hb : b < 64) : (y <<< (63 - b)).sshiftRight (min 63 64) = mask (y.getLsbD b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, show min 63 64 = 63 from rfl, BitVec.msb_eq_getLsbD_last]
  have e : (y <<< (63 - b)).getLsbD 63 = y.getLsbD b := by
    rw [BitVec.getLsbD_shiftLeft]; simp only [show 63 < 64 by decide, decide_true, Bool.true_and,
      show ¬ 63 < 63 - b by omega, decide_false, Bool.not_false, show 63 - (63 - b) = b by omega]
  unfold mask
  by_cases h0 : i = 0
  · subst h0; simp only [show ¬ 64 ≤ 0 by decide, decide_false, Bool.not_false, Bool.true_and, Nat.add_zero, show 63 < 64 by decide,
      ↓reduceIte, e]
    cases y.getLsbD b <;> simp
  · simp only [show ¬ 64 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and, show ¬ 63 + i < 64 by omega, ↓reduceIte,
      show 64 - 1 = 63 from rfl, e]
    cases y.getLsbD b
    · exact (show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero).symm
    · rw [ite_eq_left rfl, BitVec.getLsbD_allOnes, decide_eq_true hi]

theorem rot_bit (x : BitVec 64) {t i : Nat} (ht : t < 8) (hi : i + t < 64) :
    (x.rotateLeft ((64 - t) % 64)).getLsbD i = x.getLsbD (i + t) := by
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h0 : t = 0
  · subst h0; simp [show i < 64 by omega]
  · rw [Nat.mod_eq_of_lt (by omega : 64 - t < 64), Nat.mod_eq_of_lt (by omega : 64 - t < 64), ite_eq_left (by omega)]
    exact congrArg _ (by omega)

/-- The bits `0`, `4`, `8`, `12` of a quadword, in place. -/
def spread4 (b0 b1 b2 b3 : Bool) : BitVec 64 := BitVec.ofNat 64 (b0.toNat + 2 ^ 4 * b1.toNat + 2 ^ 8 * b2.toNat + 2 ^ 12 * b3.toNat)

theorem spread4_bit : ∀ b0 b1 b2 b3 : Bool, ∀ i < 64, (spread4 b0 b1 b2 b3).getLsbD i =
    (decide (i = 0) && b0 || decide (i = 4) && b1 || decide (i = 8) && b2 || decide (i = 12) && b3) := by decide

theorem k4_bit : ∀ i < 64, (BitVec.ofNat 64 0x1111).getLsbD i = (decide (i = 0) || decide (i = 4) || decide (i = 8) || decide (i = 12)) := by
  decide

theorem and_k4 (y : BitVec 64) : y &&& BitVec.ofNat 64 0x1111 = spread4 (y.getLsbD 0) (y.getLsbD 4) (y.getLsbD 8) (y.getLsbD 12) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, k4_bit i hi, spread4_bit _ _ _ _ i hi]
  by_cases h0 : i = 0
  · subst h0; simp
  by_cases h4 : i = 4
  · subst h4; simp
  by_cases h8 : i = 8
  · subst h8; simp
  by_cases h12 : i = 12
  · subst h12; simp
  simp [h0, h4, h8, h12]

/-- The index pair from the four bits, as the code gathers them. -/
def idxF (z : BitVec 64) : BitVec 64 :=
  let h := ternW z (z >>> 3) (z >>> 6) (tl fun a b c => a || b || c) ||| z >>> 9
  ternW (BitVec.ofNat 64 (0x1E + 0x1E * 2 ^ 32)) (h <<< 1) (h <<< 33) (tl fun a b c => a && (b || c)) |||
    BitVec.ofNat 64 (2 ^ 32)

theorem idxF_spread : ∀ b0 b1 b2 b3 : Bool, idxF (spread4 b0 b1 b2 b3) = qI (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat) := by
  decide

/-! ## The digits of a leaf's four lanes -/

/-- The scalar's bits `X` rotated by the round `t`. -/
def Yv (X : BitVec 64) (t : Nat) : BitVec 64 := X.rotateLeft ((BitVec.ofNat 64 ((64 - t) % 64)).toNat % 64)

/-- Whether the top tooth of the digit of round `t` is set. -/
def top (X : BitVec 64) (t : Nat) : Bool := X.getLsbD (20 + t)

/-- Bit `j < 5` of the index of the entry of round `t`. -/
def eb (X : BitVec 64) (t j : Nat) : Bool := X.getLsbD (4 * j + t) ^^ !top X t

/-- The index's bits 3:0. -/
def Ld (X : BitVec 64) (t : Nat) : Nat :=
  (eb X t 0).toNat + 2 * (eb X t 1).toNat + 4 * (eb X t 2).toNat + 8 * (eb X t 3).toNat

/-- The entry of round `t`. -/
def colEnt (X : BitVec 64) (t : Nat) : Nat := Ld X t + 16 * (eb X t 4).toNat

theorem Ld_lt (X : BitVec 64) (t : Nat) : Ld X t < 16 := by
  unfold Ld; cases eb X t 0 <;> cases eb X t 1 <;> cases eb X t 2 <;> cases eb X t 3 <;> decide

theorem colEnt_lt (X : BitVec 64) (t : Nat) : colEnt X t < 32 := by
  have := Ld_lt X t; unfold colEnt; cases eb X t 4 <;> simp <;> omega

theorem Yv_bit (X : BitVec 64) {t i : Nat} (ht : t < 4) (hi : i + t < 64) : (Yv X t).getLsbD i = X.getLsbD (i + t) := by
  unfold Yv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (64 - t) % 64 < 2 ^ 64), Nat.mod_mod]
  exact rot_bit X (by omega) hi

/-- The digit's top tooth as all ones or zeros. -/
def Mv (X : BitVec 64) (t : Nat) : BitVec 64 := (Yv X t <<< (43 : BitVec 8).toNat).sshiftRight (min (63 : BitVec 8).toNat 64)

theorem Mv_eq (X : BitVec 64) {t : Nat} (ht : t < 4) : Mv X t = mask (top X t) := by
  have := sra_top (Yv X t) (b := 20) (by decide)
  show (Yv X t <<< (63 - 20)).sshiftRight (min 63 64) = _
  rw [this, Yv_bit X ht (by omega), top, Nat.add_comm]

/-- The five low teeth complemented where the top tooth is clear. -/
def Y5 (X : BitVec 64) (t : Nat) : BitVec 64 :=
  ternW (Yv X t) (Mv X t) (BitVec.ofNat 64 0x11111) (tl fun a b c => a ^^ (!b && c))

theorem k01_bit : ∀ j < 5, (BitVec.ofNat 64 0x11111).getLsbD (4 * j) = true := by decide

set_option linter.unusedSimpArgs false in
theorem Y5_bit (X : BitVec 64) {t j : Nat} (ht : t < 4) (hj : j < 5) : (Y5 X t).getLsbD (4 * j) = eb X t j := by
  unfold Y5
  rw [ternW_bit _ _ _ _ (by omega), k01_bit j hj, Mv_eq X ht, Yv_bit X ht (by omega)]
  unfold eb mask
  cases X.getLsbD (4 * j + t) <;> cases top X t <;>
    simp only [BitVec.getLsbD_allOnes, show (0 : BitVec 64).getLsbD (4 * j) = false from BitVec.getLsbD_zero,
      show 4 * j < 64 by omega, decide_true, ite_true, ite_false, Bool.false_eq_true] <;> decide

theorem hi_eq (X : BitVec 64) {t : Nat} (ht : t < 4) :
    (Y5 X t <<< (47 : BitVec 8).toNat).sshiftRight (min (63 : BitVec 8).toNat 64) = mask (eb X t 4) := by
  have := sra_top (Y5 X t) (b := 16) (by decide)
  show (Y5 X t <<< (63 - 16)).sshiftRight (min 63 64) = _
  rw [this, ← Y5_bit X ht (by decide : 4 < 5)]

theorem idx_eq (X : BitVec 64) {t : Nat} (ht : t < 4) : idxF (Y5 X t &&& BitVec.ofNat 64 0x1111) = qI (Ld X t) := by
  rw [and_k4, idxF_spread, show (0 : Nat) = 4 * 0 from rfl, Y5_bit X ht (by decide), Y5_bit X ht (by decide : 1 < 5),
    Y5_bit X ht (by decide : 2 < 5), Y5_bit X ht (by decide : 3 < 5)]
  rfl

theorem contains_off {r : Region} {T : Addr} {L d n : Nat} (h : r.Contains T L) (hd : d + n ≤ L) :
    r.Contains (T + BitVec.ofNat 64 d) n := by
  unfold Region.Contains at *
  have e : T + BitVec.ofNat 64 d - r.base = (T - r.base) + BitVec.ofNat 64 d := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 d),
      ← BitVec.add_assoc]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le ((T - r.base).toNat + d % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le d (2 ^ 64)
  omega

theorem sub_in {L : List Region} {T : Addr} {n o k : Nat} (h : InRegions L T n) (ho : o + k ≤ n) :
    InRegions L (T + BitVec.ofNat 64 o) k :=
  let ⟨r, hr, c⟩ := h; ⟨r, hr, contains_off c ho⟩

theorem tern_sel (a b : BitVec 64) (c : Bool) : ternW a b (mask c) (tl fun a b c => if c then b else a) = if c then b else a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ternW_bit _ _ _ _ hi]
  unfold mask
  cases c
  · simp only [Bool.false_eq_true, ite_false, show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero, Bool.toNat_false]
    cases a.getLsbD i <;> cases b.getLsbD i <;> decide
  · simp only [ite_true, BitVec.getLsbD_allOnes, decide_eq_true hi, Bool.toNat_true]
    cases a.getLsbD i <;> cases b.getLsbD i <;> decide

theorem vy_ext (s : State) (r : VReg) {k : Nat} (hk : k < 4) : (s.vy r).extractLsb' (64 * k) 64 = Q s r k := by
  unfold Q
  rw [vz_lo s r (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane256, qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 64 * (k % 2) + i < 128 by omega]
  exact congrArg _ (by omega)

theorem hi_ext (s : State) (r : VReg) {k : Nat} (hk : k < 4) : (s.vz r 3 ++ s.vz r 2).extractLsb' (64 * k) 64 = Q s r (4 + k) := by
  unfold Q
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [show i < 128 by omega, show 64 + i < 128 by omega, show ¬ 128 + i < 128 by omega, show ¬ 192 + i < 128 by omega,
      show 128 + i - 128 = i by omega, show 192 + i - 128 = 64 + i by omega]

section
variable {s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

theorem perm_val (m : Mem) (T : Addr) (l : Nat) {L : Nat} (hL : L < 16) :
    (if L < 8 then m.readW (T + BitVec.ofNat 64 (256 * l + 8 * L)) 64 else m.readW (T + BitVec.ofNat 64 (256 * l + 64 + 8 * (L - 8))) 64) =
      m.readW (T + BitVec.ofNat 64 (256 * l + 8 * L)) 64 := by
  by_cases e : L < 8
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, show 256 * l + 64 + 8 * (L - 8) = 256 * l + 8 * L by omega]

theorem perm_val2 (m : Mem) (T : Addr) (l : Nat) {L : Nat} (hL : L < 16) :
    (if L < 8 then m.readW (T + BitVec.ofNat 64 (256 * l + 128 + 8 * L)) 64
      else m.readW (T + BitVec.ofNat 64 (256 * l + 192 + 8 * (L - 8))) 64) =
      m.readW (T + BitVec.ofNat 64 (256 * l + 128 + 8 * L)) 64 := by
  by_cases e : L < 8
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, show 256 * l + 192 + 8 * (L - 8) = 256 * l + 128 + 8 * L by omega]

theorem sel_val (m : Mem) (T : Addr) (l L : Nat) (H : Bool) :
    (if H then m.readW (T + BitVec.ofNat 64 (256 * l + 128 + 8 * L)) 64 else m.readW (T + BitVec.ofNat 64 (256 * l + 8 * L)) 64) =
      m.readW (T + BitVec.ofNat 64 (256 * l + 8 * (L + 16 * H.toNat))) 64 := by
  cases H
  · rfl
  · rw [ite_eq_left rfl, show 256 * l + 8 * (L + 16 * true.toNat) = 256 * l + 128 + 8 * L by simp; omega]

end

theorem ofNat_add_ofNat (x : Addr) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-! ## The limbs of 48 bits from the words -/

/-- Word `i` of `z`, and limb `j` of 48 bits. -/
def wd (z i : Nat) : BitVec 64 := BitVec.ofNat 64 (z / 2 ^ (64 * i) % 2 ^ 64)
def lmb (z j : Nat) : Nat := z / 2 ^ (48 * j) % 2 ^ 48

theorem wd_bit (z i b : Nat) : (wd z i).getLsbD b = (decide (b < 64) && z.testBit (64 * i + b)) := by
  unfold wd
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm b]
  cases decide (b < 64) <;> rfl

theorem lmb_bit (z j b : Nat) : (BitVec.ofNat 64 (lmb z j)).getLsbD b = (decide (b < 48) && z.testBit (48 * j + b)) := by
  unfold lmb
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm b]
  by_cases h : b < 48
  · simp [h, show b < 64 by omega]
  · simp [h]

theorem m48_bit (b : Nat) : (BitVec.ofNat 64 (2 ^ 48 - 1)).getLsbD b = decide (b < 48) := by
  rw [BitVec.getLsbD_ofNat, show 2 ^ 48 - 1 = 2 ^ 48 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : b < 48
  · simp [h, show b < 64 by omega]
  · simp [h]

theorem tern_or_and (x y m : BitVec 64) : ternW x y m (tl fun a b c => a || (b && c)) = x ||| (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ternW_bit _ _ _ _ hi, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> decide

theorem limb0 (z : Nat) : wd z 0 &&& BitVec.ofNat 64 (2 ^ 48 - 1) = BitVec.ofNat 64 (lmb z 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_and, wd_bit, m48_bit, lmb_bit]
  by_cases h : b < 48 <;> simp [h, hb]

theorem limb1 (z : Nat) : wd z 0 >>> 48 ||| (wd z 1 <<< 16 &&& BitVec.ofNat 64 (2 ^ 48 - 1)) = BitVec.ofNat 64 (lmb z 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, wd_bit, wd_bit,
    m48_bit, lmb_bit]
  by_cases h1 : b < 16
  · simp [h1, hb, show b + 48 < 64 by omega, show b < 48 by omega, Nat.add_comm]
  · by_cases h2 : b < 48
    · simp [h1, h2, hb, show ¬ 48 + b < 64 by omega, show b - 16 < 64 by omega, show 64 * 1 + (b - 16) = 48 * 1 + b by omega]
    · simp [h2, show ¬ 48 + b < 64 by omega]

theorem limb2 (z : Nat) : wd z 1 >>> 32 ||| (wd z 2 <<< 32 &&& BitVec.ofNat 64 (2 ^ 48 - 1)) = BitVec.ofNat 64 (lmb z 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, wd_bit, wd_bit,
    m48_bit, lmb_bit]
  by_cases h1 : b < 32
  · simp [h1, hb, show 32 + b < 64 by omega, show b < 48 by omega, show 64 * 1 + (32 + b) = 48 * 2 + b by omega]
  · by_cases h2 : b < 48
    · simp [h1, h2, hb, show ¬ 32 + b < 64 by omega, show b - 32 < 64 by omega, show 64 * 2 + (b - 32) = 48 * 2 + b by omega]
    · simp [h2, show ¬ 32 + b < 64 by omega]

theorem limb3 (z : Nat) : wd z 2 >>> 16 = BitVec.ofNat 64 (lmb z 3) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_ushiftRight, wd_bit, lmb_bit]
  by_cases h : b < 48
  · simp [h, show 16 + b < 64 by omega, show 64 * 2 + (16 + b) = 48 * 3 + b by omega]
  · simp [h, show ¬ 16 + b < 64 by omega]

theorem wd_hi (z i : Nat) : wd z (3 + i) = wd (z / 2 ^ 192) i := by
  unfold wd; rw [show 64 * (3 + i) = 192 + 64 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]

theorem lmb_hi (z j : Nat) : lmb z (4 + j) = lmb (z / 2 ^ 192) j := by
  unfold lmb; rw [show 48 * (4 + j) = 192 + 48 * j by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-! ## The limbs, to the slot -/

/-- `2p`'s limb `j`, as the code holds it in `zmm27`. -/
def tpv (p j : Nat) : BitVec 64 := BitVec.ofNat 64 ((twoP p).getD j 0)

/-- Limb `j` of the value `z` of coordinate `a` (`x` if `a = 0`) as the selection stores it: `2p - z` for `y` where `n`. -/
def outV (p a z : Nat) (n : Bool) (j : Nat) : BitVec 64 :=
  if a = 0 then BitVec.ofNat 64 (lmb z j)
  else if n then tpv p j - BitVec.ofNat 64 (lmb z j) else BitVec.ofNat 64 (lmb z j)

/-! ## One input of the comb step (`selItem`) -/

/-- The tables' words: word `i` of entry `e` of comb `c`'s `x` in column `i`, of its `y` in column `6 + i`. -/
def TabOk (m : Mem) (T : Addr) (ent : Nat → Nat → Nat × Nat) : Prop :=
  ∀ c < 16, ∀ e < 32, ∀ i < 6, m.readW (T + BitVec.ofNat 64 (3072 * c + (256 * i + 8 * e))) 64 = wd (ent c e).1 i ∧
    m.readW (T + BitVec.ofNat 64 (3072 * c + (256 * (6 + i) + 8 * e))) 64 = wd (ent c e).2 i

end VG.Proof.Fe48.X86_64.P384.CombSel
