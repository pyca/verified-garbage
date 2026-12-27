module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384CombSel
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
# P-384 on x86-64 with AVX512_IFMA: the comb's entries from `VG_P384_HCOMB64` (`CombSel.selItem`)

The registers' quadwords (`Q`) are followed through the code as a function of the register's number (`RegsAre`),
updated at each instruction (`upd`). A selection's results are in quadwords 0 to 3, which the facts about its digits
are stated of; the constants it broadcasts leave the other quadwords zero.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.CombSel

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.SlotProg (poff)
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

theorem upd_upd (E : Nat → Nat → BitVec 64) (d : Nat) (v v' : Nat → BitVec 64) : upd (upd E d v) d v' = upd E d v' := by
  funext n; unfold upd; by_cases e : n = d <;> simp [e]

theorem vz_setV_ne (s : State) {d : XReg} (lo hi : BitVec 128) {r : VReg} (hr : r ≠ .lo d) {i : Nat} (hi4 : i < 4) :
    (s.setV .l128 d lo hi).vz r i = s.vz r i := by
  cases r with
  | lo r => exact (State.zlane_setV128 s d r lo hi hi4).trans (ite_eq_right fun h => hr (by rw [h]))
  | hi r => rfl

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

theorem rep4_bit (x : BitVec 64) {q i : Nat} (hq : q < 4) (hi : i < 64) :
    (x ++ x ++ x ++ x).getLsbD (64 * q + i) = x.getLsbD i := by
  rw [BitVec.getLsbD_append]
  split
  · exact congrArg x.getLsbD (by omega)
  · rw [BitVec.getLsbD_append]; split
    · exact congrArg x.getLsbD (by omega)
    · rw [BitVec.getLsbD_append]; split
      · exact congrArg x.getLsbD (by omega)
      · exact congrArg x.getLsbD (by omega)

theorem qword_bc (x : BitVec 64) {q : Nat} (hq : q < 4) : qword (lane256 (x ++ x ++ x ++ x) (q / 2)) (q % 2) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, lane256, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show 64 * (q % 2) + i < 128 by omega]
  rw [show 128 * (q / 2) + (64 * (q % 2) + i) = 64 * q + i by omega, rep4_bit x hq hi]

theorem qword_zero (k : Nat) : qword (0 : BitVec 128) k = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [qword]

theorem setVy_same (s : State) (d : VReg) (v : BitVec 256) : Same s (s.setVy d v) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `vpbroadcastq ymm d, [b + o]` (`EVEX.256`): the quadword at `b + o` in quadwords 0 to 3, zeros above. -/
theorem bcy_ok {d : Nat} (hd : d < 32) {b : Reg} {o : Nat}
    (hr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr b + BitVec.ofNat 64 o) 8) {x : BitVec 64}
    (hx : s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 o) 64 = x) (h0 : Same s₀ s) (h : RegsAre s E)
    (kk : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => if q < 4 then x else 0) → WP isa (.block is) t P) :
    WP isa (.block (.evBroadcastLoad (vreg d) (at_ b o) :: is)) s P := by
  have ea : s.ea (at_ b o) = s₀.gpr b + BitVec.ofNat 64 o := by rw [ea_at, h0.gpr]
  refine WP.block_cons_iff.2 ⟨s.setVy (vreg d) (x ++ x ++ x ++ x),
    by simp only [exec, State.load64, ea, h0.rd, h0.wr, hr, ite_true, Option.map_some, ← hx, h0.mem], kk _
      (h0.trans (setVy_same _ _ _)) fun n hn q hq => ?_⟩
  show qword ((s.setVy (vreg d) _).vz (vreg n) (q / 2)) (q % 2) = _
  rw [VG.X86_64.vz_setVy _ _ _ _ (by omega), upd]
  by_cases e : n = d
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hq4 : q < 4
    · rw [ite_eq_left (by omega), ite_eq_left hq4]; exact qword_bc x hq4
    · rw [ite_eq_right (by omega), ite_eq_right hq4]; exact qword_zero _
  · rw [ite_eq_right (fun h' => e ((vreg_inj hn hd).1 h')), ite_eq_right e]; exact h n hn q hq

/-- `vmovdqa64 zmm d, zmm a`. -/
theorem mova_ok {d a : Nat} (hd : d < 32) (ha : a < 32) (h0 : Same s₀ s) (h : RegsAre s E)
    (kk : ∀ t, Same s₀ t → RegsAre t (upd E d fun q => E a q) → WP isa (.block is) t P) :
    WP isa (.block (.e5op (.vmovdqa64 (vreg d) (vreg a)) :: is)) s P :=
  step_ok (f := fun i => s.vz (vreg a) i) hd rfl (fun _ hq => Q_reg h ha hq) h0 h kk

/-- `vpermt2d zmm d, zmm4, zmm b` with the index pairs `(2 L, 2 L + 1)` in quadwords 0 to 3 of `zmm4`: quadword `L` of
the 16 of `zmm d` and `zmm b` in quadwords 0 to 3, and some quadwords above. -/
theorem perm4_ok {d b : Nat} (hd : d < 16) (hb : b < 16) {L : Nat → Nat} (hL : ∀ q < 4, L q < 16)
    (h0 : Same s₀ s) (h : RegsAre s E) (h4 : ∀ q < 4, E 4 q = qI (L q))
    (k : ∀ t v, Same s₀ t → (∀ q < 4, v q = if L q < 8 then E d (L q) else E b (L q - 8)) → RegsAre t (upd E d v) →
      WP isa (.block is) t P) :
    WP isa (.block (.zop (.vpermt2d (xr d) (xr 4) (xr b)) :: is)) s P := by
  have pd : ∀ q < 4, ∀ r < 2, s.perm2Dword (xr d) (xr 4) (xr b) (2 * q + r) =
      (if L q < 8 then E d (L q) else E b (L q - 8)).extractLsb' (32 * r) 32 := fun q hq r hr => by
    simp only [State.perm2Dword]
    rw [zd_ok h (by decide) (by omega) hr, h4 q hq, qI_ext (L q) (hL q hq) r hr]
    by_cases e : L q < 8
    · rw [ite_eq_left (by omega : 2 * L q + r < 16), ite_eq_left e, zd_ok h hd e hr]
    · rw [ite_eq_right (by omega : ¬ 2 * L q + r < 16), ite_eq_right e, show 2 * L q + r - 16 = 2 * (L q - 8) + r by omega,
        zd_ok h hb (by have := hL q hq; omega) hr]
  let f := fun i => ofDwords (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i))
      (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i + 1)) (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i + 2))
      (s.perm2Dword (xr d) (xr 4) (xr b) (4 * i + 3))
  refine step_ok (d := d) (f := f) (v := fun q => qword (f (q / 2)) (q % 2)) (by omega) (by rw [vreg_xr d hd]; rfl)
    (fun _ _ => rfl) h0 h fun t ht hr => k t _ ht (fun q hq => ?_) hr
  show qword (f (q / 2)) (q % 2) = _
  simp only [f]
  rw [qword_ofDwords _ _ _ _ (Nat.mod_lt _ (by decide)), ← ext_halves (if L q < 8 then E d (L q) else E b (L q - 8)),
    ← pd q hq 1 (by decide), ← pd q hq 0 (by decide)]
  rcases Nat.mod_two_eq_zero_or_one q with e | e <;> simp only [e, ite_true, Nat.one_ne_zero, ite_false]
  · rw [show 4 * (q / 2) + 1 = 2 * q + 1 by omega, show 4 * (q / 2) = 2 * q + 0 by omega]
  · rw [show 4 * (q / 2) + 2 = 2 * q + 0 by omega, show 4 * (q / 2) + 3 = 2 * q + 1 by omega]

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

/-- The round of quadword `q` of a leaf of row `h`. -/
def tq (h q : Nat) : Nat := h + 2 * (q % 2)

/-- The scalar's bits of quadword `q`: comb `c`'s (`XA`) in quadwords 0 and 1, comb `c + 8`'s (`XB`) in 2 and 3. -/
def Xq (XA XB : BitVec 64) (q : Nat) : BitVec 64 := if q < 2 then XA else XB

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

/-- Whether the `y` of the entry of round `t` of a leaf of row `h` is negated: the top tooth clear, or the leaf of the
second row, but not both. -/
def negB (X : BitVec 64) (t h : Nat) : Bool := !top X t ^^ decide (h = 1)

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

set_option linter.unusedSimpArgs false in
theorem neg0_eq (a : BitVec 64) (X : BitVec 64) {t : Nat} (ht : t < 4) :
    ternW a (Mv X t) (Mv X t) (tl fun _ b _ => !b) = mask (negB X t 0) := by
  rw [Mv_eq X ht]
  unfold negB mask
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ternW_bit _ _ _ _ hi]
  cases top X t <;>
    simp only [BitVec.getLsbD_allOnes, show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero, hi, decide_true,
      ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_xor, Bool.true_xor, show ¬ (0 : Nat) = 1 by decide, decide_false] <;>
    cases a.getLsbD i <;> decide

theorem neg1_eq (X : BitVec 64) {t : Nat} (ht : t < 4) : Mv X t = mask (negB X t 1) := by
  rw [Mv_eq X ht]; unfold negB; cases top X t <;> rfl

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

theorem RegsAre.congr {s : State} {E E' : Nat → Nat → BitVec 64} (h : RegsAre s E)
    (e : ∀ n < 32, ∀ q < 8, E n q = E' n q) : RegsAre s E' := fun n hn q hq => (h n hn q hq).trans (e n hn q hq)

theorem consts_get (p : Nat) {i : Nat} (hi : i < 9) :
    (consts p).getD i 0 = [0, 62, 63, 61, 0x11111, 0x1111, 0x1E + 0x1E * 2 ^ 32, 2 ^ 32, 2 ^ 48 - 1].getD i 0 := by
  rw [consts, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi), ← List.getD_eq_getElem?_getD]

theorem consts_lo (p : Nat) : (consts p).getD 4 0 = 0x11111 ∧ (consts p).getD 5 0 = 0x1111 ∧
    (consts p).getD 6 0 = 0x1E + 0x1E * 2 ^ 32 ∧ (consts p).getD 7 0 = 2 ^ 32 ∧ (consts p).getD 8 0 = 2 ^ 48 - 1 := by
  rw [consts_get p (by decide), consts_get p (by decide), consts_get p (by decide), consts_get p (by decide),
    consts_get p (by decide)]
  decide

theorem lanes5 (XA XB : BitVec 64) : ∀ q < 8,
    (if (BitVec.ofNat 64 12).getLsbD q then (if q < 4 then XB else 0) else if q < 4 then XA else 0) =
      if q < 4 then Xq XA XB q else 0 := by
  intro q hq
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lanes6 (p : Nat) {h : Nat} (hh : h < 2) : ∀ q < 8,
    (if (BitVec.ofNat 64 10).getLsbD q then (if q < 4 then BitVec.ofNat 64 ((consts p).getD (2 * h + 1) 0) else 0)
      else if q < 4 then BitVec.ofNat 64 ((consts p).getD (2 * h) 0) else 0) =
      if q < 4 then BitVec.ofNat 64 ((64 - tq h q) % 64) else 0 := by
  intro q hq
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem rot_lane (XA XB : BitVec 64) (h : Nat) : ∀ q < 8,
    (if q < 4 then Xq XA XB q else 0).rotateLeft ((if q < 4 then BitVec.ofNat 64 ((64 - tq h q) % 64) else 0).toNat % 64) =
      if q < 4 then Yv (Xq XA XB q) (tq h q) else 0 := by
  intro q _
  by_cases e : q < 4
  · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e]; rfl
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_rotateLeft]
    split <;> simp

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- A step's result with the registers as an opaque function: register `d` holds `v`, the others what they held. -/
theorem abs_k {d : Nat} {v : Nat → BitVec 64}
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, n ≠ d → E' n = E n) → (∀ q, E' d q = v q) → WP isa (.block is) t P) :
    ∀ t, Same s₀ t → RegsAre t (upd E d v) → WP isa (.block is) t P :=
  fun t h r => k t _ h r (fun n hn => upd_ne E v hn) (fun q => by rw [upd_eq])

/-- The negation of `y`: of the top tooth's mask in `zmm7`, complemented for the first row. -/
theorem neg_ok {h : Nat} (hh : h < 2) {X : Nat → BitVec 64} {T : Nat → Nat} (hT : ∀ q < 4, T q < 4) (h0 : Same s₀ s)
    (hE : RegsAre s E) (h7 : ∀ q < 4, E 7 q = Mv (X q) (T q))
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, n ≠ 17 → E' n = E n) →
      (∀ q < 4, E' 17 q = mask (negB (X q) (T q) h)) → WP isa (.block is) t P) :
    WP isa (.block ((if h = 0 then .e5op (.vpternlogq (vreg 17) (vreg 7) (vreg 7) (tl fun _ b _ => !b))
      else .e5op (.vmovdqa64 (vreg 17) (vreg 7))) :: is)) s P := by
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · rw [ite_eq_left rfl]
    refine tern_ok (d := 17) (a := 7) (b := 7) (by decide) (by decide) (by decide) _ h0 hE fun t ht hr =>
      k t _ ht hr (fun n hn => upd_ne _ _ hn) fun q hq => ?_
    rw [upd_eq, h7 q hq]; exact neg0_eq _ _ (hT q hq)
  · rw [ite_eq_right (by decide)]
    refine mova_ok (d := 17) (a := 7) (by decide) (by decide) h0 hE fun t ht hr =>
      k t _ ht hr (fun n hn => upd_ne _ _ hn) fun q hq => ?_
    rw [upd_eq, h7 q hq]; exact neg1_eq _ (hT q hq)

end

section
variable {s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- The digits of a leaf of row `h`, from the scalar's bits at `rbx = A` (comb `c`'s, and comb `c + 8`'s 24 bytes on) and
the constants at `r8 = K`: the masks `k1` and `k2`, and in quadwords 0 to 3 the index pairs in `zmm4`, the choice of the
last 16 entries in `zmm16`, and the negation in `zmm17`. -/
theorem digits_ok {p h : Nat} (hh : h < 2) {A K : Addr} (hsi : s.gpr .rbx = A) (hr8 : s.gpr .r8 = K)
    (hA : InRegions (s.rd ++ s.wr) A 32) (hKr : InRegions (s.rd ++ s.wr) K 64)
    (hK : ∀ i < 8, s.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 ((consts p).getD i 0))
    (hE : RegsAre s E)
    (k : ∀ t E', (∀ x, x ≠ .rax → t.gpr x = s.gpr x) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      t.kreg .k1 = BitVec.ofNat 64 12 → RegsAre t E' →
      (∀ q < 4, E' 4 q = qI (Ld (Xq (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64) q) (tq h q))) →
      (∀ q < 4, E' 16 q = mask (eb (Xq (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64) q) (tq h q) 4)) →
      (∀ q < 4, E' 17 q = mask (negB (Xq (s.mem.readW A 64) (s.mem.readW (A + BitVec.ofNat 64 24) 64) q) (tq h q) h)) →
      WP isa (.block is) t P) :
    WP isa (.block (digits h ++ is)) s P := by
  generalize hXA : s.mem.readW A 64 = XA at k
  generalize hXB : s.mem.readW (A + BitVec.ofNat 64 24) 64 = XB at k
  simp only [digits, List.cons_append, List.nil_append]
  refine kmov_ok (k := .k1) (c := 12) (by decide) hE fun s1 g1 m1 rd1 wr1 kk1 _ r1 => ?_
  refine kmov_ok (k := .k2) (c := 10) (by decide) r1 fun s2 g2 m2 rd2 wr2 kk2 ko2 r2 => ?_
  have kk1' : s2.kreg .k1 = BitVec.ofNat 64 12 := (ko2 _ (by decide)).trans kk1
  have g12 : ∀ x, x ≠ .rax → s2.gpr x = s.gpr x := fun x hx => (g2 x hx).trans (g1 x hx)
  have m12 : s2.mem = s.mem := m2.trans m1
  have rd12 : s2.rd = s.rd := rd2.trans rd1
  have wr12 : s2.wr = s.wr := wr2.trans wr1
  have kr : ∀ o, o + 8 ≤ 64 → InRegions (s2.rd ++ s2.wr) (s2.gpr .r8 + BitVec.ofNat 64 o) 8 := fun o ho => by
    rw [g12 _ (by decide), hr8, rd12, wr12]; exact sub_in hKr ho
  have kv : ∀ i < 8, s2.mem.readW (s2.gpr .r8 + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 ((consts p).getD i 0) :=
    fun i hi => by rw [g12 _ (by decide), hr8, m12]; exact hK i hi
  refine bcy_ok (s₀ := s2) (d := 5) (b := .rbx) (o := 0) (by decide)
    (by rw [g12 _ (by decide), hsi, rd12, wr12]; exact sub_in hA (by omega))
    (x := XA) (by rw [g12 _ (by decide), hsi, m12, ← hXA, show A + BitVec.ofNat 64 0 = A from BitVec.add_zero A])
    (Same.refl s2) r2 fun t3 h3 r3 => ?_
  refine bcy_ok (d := 7) (b := .rbx) (o := 24) (by decide)
    (by rw [g12 _ (by decide), hsi, rd12, wr12]; exact sub_in hA (by omega)) (x := XB)
    (by rw [g12 _ (by decide), hsi, m12, hXB]) h3 r3 fun t3' h3' r3' => ?_
  refine blend_ok (d := 5) (a := 5) (b := 7) (by decide) (by decide) (by decide) (k := .k1) (by decide) h3' r3'
    fun t4 h4 r4 => ?_
  refine bcy_ok (d := 6) (b := .r8) (o := 16 * h) (by decide) (kr _ (by omega)) (x := BitVec.ofNat 64 ((consts p).getD (2 * h) 0))
    (by rw [show 16 * h = 8 * (2 * h) by omega]; exact kv _ (by omega)) h4 r4 fun t5 h5 r5 => ?_
  refine bcy_ok (d := 8) (b := .r8) (o := 16 * h + 8) (by decide) (kr _ (by omega))
    (x := BitVec.ofNat 64 ((consts p).getD (2 * h + 1) 0))
    (by rw [show 16 * h + 8 = 8 * (2 * h + 1) by omega]; exact kv _ (by omega)) h5 r5 fun t5' h5' r5' => ?_
  refine blend_ok (d := 6) (a := 6) (b := 8) (by decide) (by decide) (by decide) (k := .k2) (by decide) h5' r5'
    fun t6 h6 r6 => ?_
  -- the scalar's bits and the rotations, in quadwords 0 to 3
  have r6' := r6.congr (E' := upd (upd (upd (upd E 7 fun q => if q < 4 then XB else 0) 8
      fun q => if q < 4 then BitVec.ofNat 64 ((consts p).getD (2 * h + 1) 0) else 0) 5
      fun q => if q < 4 then Xq XA XB q else 0) 6
      fun q => if q < 4 then BitVec.ofNat 64 ((64 - tq h q) % 64) else 0) fun n _ q hq => by
    unfold upd
    by_cases e6 : n = 6
    · subst e6; simp only [ite_true, Nat.reduceEqDiff, ite_false]
      rw [kk2, lanes6 p hh q hq]
    by_cases e8 : n = 8
    · subst e8; simp only [ite_true, Nat.reduceEqDiff, ite_false]
    by_cases e5 : n = 5
    · subst e5; simp only [ite_true, Nat.reduceEqDiff, ite_false]
      rw [kk1', lanes5 XA XB q hq]
    by_cases e7 : n = 7
    · subst e7; simp only [ite_true, Nat.reduceEqDiff, ite_false]
    simp only [e5, e6, e7, e8, ite_false]
  refine rolv_ok (d := 5) (a := 5) (b := 6) (by decide) (by decide) (by decide) h6 r6' fun t7 h7 r7 => ?_
  have r7' := r7.congr (E' := upd (upd (upd (upd (upd E 7 fun q => if q < 4 then XB else 0) 8
      fun q => if q < 4 then BitVec.ofNat 64 ((consts p).getD (2 * h + 1) 0) else 0) 5
      fun q => if q < 4 then Xq XA XB q else 0) 6
      fun q => if q < 4 then BitVec.ofNat 64 ((64 - tq h q) % 64) else 0) 5
      fun q => if q < 4 then Yv (Xq XA XB q) (tq h q) else 0) fun n _ q hq => by
    unfold upd
    by_cases e5 : n = 5
    · subst e5; simp only [ite_true, show ¬ (5 : Nat) = 6 by decide, ite_false]; exact rot_lane XA XB h q hq
    simp only [e5, ite_false]
  have hT : ∀ q < 4, tq h q < 4 := fun q hq => by unfold tq; omega
  have Y7 : ∀ q < 4, (upd (upd (upd (upd (upd E 7 fun q => if q < 4 then XB else 0) 8
      fun q => if q < 4 then BitVec.ofNat 64 ((consts p).getD (2 * h + 1) 0) else 0) 5
      fun q => if q < 4 then Xq XA XB q else 0) 6
      fun q => if q < 4 then BitVec.ofNat 64 ((64 - tq h q) % 64) else 0) 5
      fun q => if q < 4 then Yv (Xq XA XB q) (tq h q) else 0) 5 q = Yv (Xq XA XB q) (tq h q) := fun q hq => by
    rw [upd_eq, ite_eq_left hq]
  generalize (upd (upd (upd (upd (upd E 7 fun q => if q < 4 then XB else 0) 8
      fun q => if q < 4 then BitVec.ofNat 64 ((consts p).getD (2 * h + 1) 0) else 0) 5
      fun q => if q < 4 then Xq XA XB q else 0) 6
      fun q => if q < 4 then BitVec.ofNat 64 ((64 - tq h q) % 64) else 0) 5
      fun q => if q < 4 then Yv (Xq XA XB q) (tq h q) else 0) = E7 at r7' Y7
  refine sll_ok (d := 7) (a := 5) (by decide) (by decide) (by decide) h7 r7' (abs_k fun t8 E8 h8 r8 o8 n8 => ?_)
  refine sra_ok (d := 7) (a := 7) (by decide) (by decide) _ h8 r8 (abs_k fun t9 E9 h9 r9 o9 n9 => ?_)
  refine bcy_ok (d := 8) (b := .r8) (o := 32) (by decide) (kr _ (by omega)) (x := BitVec.ofNat 64 ((consts p).getD 4 0))
    (kv 4 (by decide)) h9 r9 (abs_k fun t10 E10 h10 r10 o10 n10 => ?_)
  refine tern_ok (d := 5) (a := 7) (b := 8) (by decide) (by decide) (by decide) _ h10 r10
    (abs_k fun t11 E11 h11 r11 o11 n11 => ?_)
  refine sll_ok (d := 16) (a := 5) (by decide) (by decide) (by decide) h11 r11 (abs_k fun t12 E12 h12 r12 o12 n12 => ?_)
  refine sra_ok (d := 16) (a := 16) (by decide) (by decide) _ h12 r12 (abs_k fun t13 E13 h13 r13 o13 n13 => ?_)
  have M13 : ∀ q < 4, E13 7 q = Mv (Xq XA XB q) (tq h q) := fun q hq => by
    rw [o13 7 (by decide), o12 7 (by decide), o11 7 (by decide), o10 7 (by decide), n9, n8, Y7 q hq]; rfl
  refine neg_ok (X := Xq XA XB) (T := tq h) hh hT h13 r13 M13 fun t14 E14 h14 r14 o14 e14 => ?_
  refine bcy_ok (d := 9) (b := .r8) (o := 40) (by decide) (kr _ (by omega)) (x := BitVec.ofNat 64 ((consts p).getD 5 0))
    (kv 5 (by decide)) h14 r14 (abs_k fun t15 E15 h15 r15 o15 n15 => ?_)
  refine and_ok (d := 11) (a := 5) (b := 9) (by decide) (by decide) (by decide) h15 r15
    (abs_k fun t16 E16 h16 r16 o16 n16 => ?_)
  refine srl_ok (d := 12) (a := 11) (by decide) (by decide) (by decide) h16 r16 (abs_k fun t17 E17 h17 r17 o17 n17 => ?_)
  refine srl_ok (d := 13) (a := 11) (by decide) (by decide) (by decide) h17 r17 (abs_k fun t18 E18 h18 r18 o18 n18 => ?_)
  refine srl_ok (d := 14) (a := 11) (by decide) (by decide) (by decide) h18 r18 (abs_k fun t19 E19 h19 r19 o19 n19 => ?_)
  refine tern_ok (d := 11) (a := 12) (b := 13) (by decide) (by decide) (by decide) _ h19 r19
    (abs_k fun t20 E20 h20 r20 o20 n20 => ?_)
  refine or_ok (d := 11) (a := 11) (b := 14) (by decide) (by decide) (by decide) h20 r20
    (abs_k fun t21 E21 h21 r21 o21 n21 => ?_)
  refine sll_ok (d := 12) (a := 11) (by decide) (by decide) (by decide) h21 r21 (abs_k fun t22 E22 h22 r22 o22 n22 => ?_)
  refine sll_ok (d := 13) (a := 11) (by decide) (by decide) (by decide) h22 r22 (abs_k fun t23 E23 h23 r23 o23 n23 => ?_)
  refine bcy_ok (d := 4) (b := .r8) (o := 48) (by decide) (kr _ (by omega)) (x := BitVec.ofNat 64 ((consts p).getD 6 0))
    (kv 6 (by decide)) h23 r23 (abs_k fun t24 E24 h24 r24 o24 n24 => ?_)
  refine tern_ok (d := 4) (a := 12) (b := 13) (by decide) (by decide) (by decide) _ h24 r24
    (abs_k fun t25 E25 h25 r25 o25 n25 => ?_)
  refine bcy_ok (d := 15) (b := .r8) (o := 56) (by decide) (kr _ (by omega)) (x := BitVec.ofNat 64 ((consts p).getD 7 0))
    (kv 7 (by decide)) h25 r25 (abs_k fun t26 E26 h26 r26 o26 n26 => ?_)
  refine or_ok (d := 4) (a := 4) (b := 15) (by decide) (by decide) (by decide) h26 r26
    (abs_k fun t27 E27 h27 r27 o27 n27 => ?_)
  have Y11 : ∀ q < 4, E11 5 q = Y5 (Xq XA XB q) (tq h q) := fun q hq => by
    rw [n11, o10 5 (by decide), o9 5 (by decide), o8 5 (by decide), Y7 q hq, n10, ite_eq_left hq, (consts_lo p).1,
      o10 7 (by decide), n9, n8, Y7 q hq]; rfl
  refine k t27 E27 (fun x hx => by rw [h27.gpr, g12 x hx]) (by rw [h27.mem, m12]) (by rw [h27.rd, rd12])
    (by rw [h27.wr, wr12]) (by rw [h27.kreg, kk1']) r27 (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
  · have Y15 : E15 5 q = Y5 (Xq XA XB q) (tq h q) := by
      rw [o15 5 (by decide), o14 5 (by decide), o13 5 (by decide), o12 5 (by decide), Y11 q hq]
    have z16 : E16 11 q = Y5 (Xq XA XB q) (tq h q) &&& BitVec.ofNat 64 0x1111 := by
      rw [n16, Y15, n15, ite_eq_left hq, (consts_lo p).2.1]
    have z21 : E21 11 q = ternW (Y5 (Xq XA XB q) (tq h q) &&& BitVec.ofNat 64 0x1111)
        ((Y5 (Xq XA XB q) (tq h q) &&& BitVec.ofNat 64 0x1111) >>> (3 : BitVec 8).toNat)
        ((Y5 (Xq XA XB q) (tq h q) &&& BitVec.ofNat 64 0x1111) >>> (6 : BitVec 8).toNat)
        (tl fun a b c => a || b || c) ||| (Y5 (Xq XA XB q) (tq h q) &&& BitVec.ofNat 64 0x1111) >>> (9 : BitVec 8).toNat := by
      simp (disch := decide) only [n21, n20, n19, n18, n17, o20, o19, o18, o17]
      rw [z16]
    simp (disch := decide) only [n27, n26, n25, n24, n23, n22, o26, o24, o23, o22]
    rw [z21]
    simp only [hq, ↓reduceIte, (consts_lo p).2.2.1, (consts_lo p).2.2.2.1]
    exact idx_eq _ (hT q hq)
  · rw [o27 16 (by decide), o26 16 (by decide), o25 16 (by decide), o24 16 (by decide), o23 16 (by decide),
      o22 16 (by decide), o21 16 (by decide), o20 16 (by decide), o19 16 (by decide), o18 16 (by decide),
      o17 16 (by decide), o16 16 (by decide), o15 16 (by decide), o14 16 (by decide), n13, n12, Y11 q hq]
    exact hi_eq _ (hT q hq)
  · rw [o27 17 (by decide), o26 17 (by decide), o25 17 (by decide), o24 17 (by decide), o23 17 (by decide),
      o22 17 (by decide), o21 17 (by decide), o20 17 (by decide), o19 17 (by decide), o18 17 (by decide),
      o17 17 (by decide), o16 17 (by decide), o15 17 (by decide)]
    exact e14 q hq
end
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

/-- A store of 32 bytes at `B + d`. -/
theorem st_ok {i : Instr} {a B : Addr} {d : Nat} {v : BitVec 256} (hx : exec i s = s.store256 a v) (hw : InRegions s.wr a 32)
    (hB : a = B + BitVec.ofNat 64 d) (hd : d + 32 < 2 ^ 64) (h : RegsAre s E)
    (k : ∀ t, t.gpr = s.gpr → t.rd = s.rd → t.wr = s.wr → RegsAre t E → Unch B [(d, 32)] s.mem t.mem →
      (∀ j < 4, word t.mem B (d + 8 * j) = v.extractLsb' (64 * j) 64) → WP isa (.block is) t P) :
    WP isa (.block (i :: is)) s P := by
  refine WP.block_cons_iff.2 ⟨{ s with mem := s.mem.writeW a v }, by show exec i s = _; rw [hx, State.store256, ite_eq_left hw],
    k _ rfl rfl rfl h (fun y hy => ?_) (fun j hj => ?_)⟩
  · have h1 := hy (d, 32) (List.mem_singleton.2 rfl)
    refine writeW_byte_off _ _ _ _ ?_
    rw [hB]
    simp only [VG.Offset.sub_add_eq, VG.Offset.toNat_sub_ofNat, Nat.reduceDiv]
    have := (y - B).isLt
    simp only [ofs] at h1
    rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    by_cases hlt : (y - B).toNat < d
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show 2 ^ 64 - d + (y - B).toNat = (y - B).toNat - d + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · show (s.mem.writeW a v).readW (B + BitVec.ofNat 64 (d + 8 * j)) (8 * 8) = _
    rw [← VG.Offset.add_add, ← hB, readW_writeW_inside _ _ _ (by omega) (by decide)]
    rw [show 8 * (8 * j) = 64 * j by omega]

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

section
variable {s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

theorem addi_ok {r : Reg} {c : Nat} (hc : (BitVec.ofNat 32 c).signExtend 64 = BitVec.ofNat 64 c) (h : RegsAre s E)
    (k : ∀ t, (∀ x, t.gpr x = if x = r then s.gpr r + BitVec.ofNat 64 c else s.gpr x) → t.mem = s.mem → t.rd = s.rd →
      t.wr = s.wr → RegsAre t E → WP isa (.block is) t P) :
    WP isa (.block (.alu .add r (.imm (BitVec.ofNat 32 c)) :: is)) s P := by
  refine WP.block_cons_iff.2 ⟨_, rfl, k _ (fun x => ?_) rfl rfl rfl h⟩
  rw [RegUpd.gpr_setReg]
  show (if x = r then s.gpr r + (BitVec.ofNat 32 c).signExtend 64 else s.gpr x) = _
  rw [hc]

end

section
variable {s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

theorem mov_ok {r a : Reg} (h : RegsAre s E)
    (k : ∀ t, (∀ x, t.gpr x = if x = r then s.gpr a else s.gpr x) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      RegsAre t E → WP isa (.block is) t P) :
    WP isa (.block (.mov r (.reg a) :: is)) s P :=
  WP.block_cons_iff.2 ⟨_, rfl, k _ (fun x => RegUpd.gpr_setReg _ _ _ x) rfl rfl rfl h⟩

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


/-! ## A column of both combs -/

theorem k12 : ∀ q < 4, (BitVec.ofNat 64 12).getLsbD q = decide (2 ≤ q) := by decide

/-- The table of quadword `q`'s comb: `T` for quadwords 0 and 1, `T + 24576` (eight combs on) for 2 and 3. -/
def Tq (T : Addr) (q : Nat) : Addr := if q < 2 then T else T + BitVec.ofNat 64 24576

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- Column `l` of the combs at `rdx = T` and `T + 24576`, chosen into `zmm r`: in quadword `q < 4`, word `l` of entry
`L q + 16 H q` of quadword `q`'s comb. -/
theorem col_ok {l r : Nat} (hl : l < 12) (hr : 20 ≤ r) (hr' : r < 32) {T : Addr} (hdx : s₀.gpr .rdx = T)
    (hT : InRegions (s₀.rd ++ s₀.wr) T 27648) (h0 : Same s₀ s) (hE : RegsAre s E) {L : Nat → Nat}
    (hL : ∀ q < 4, L q < 16) (h4 : ∀ q < 4, E 4 q = qI (L q)) {H : Nat → Bool} (h16 : ∀ q < 4, E 16 q = mask (H q))
    (hk1 : s₀.kreg .k1 = BitVec.ofNat 64 12)
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, (n = 4 ∨ 9 ≤ n) → n ≠ r → E' n = E n) →
      (∀ q < 4, E' r q = s₀.mem.readW (Tq T q + BitVec.ofNat 64 (256 * l + 8 * (L q + 16 * (H q).toNat))) 64) →
      WP isa (.block is) t P) :
    WP isa (.block (column l r ++ is)) s P := by
  have ld : ∀ o, o + 64 ≤ 27648 → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdx + BitVec.ofNat 64 o) 64 := fun o ho => by
    rw [hdx]; exact sub_in hT ho
  have lA : ∀ c, ∀ q < 8, s₀.mem.readW (s₀.gpr .rdx + BitVec.ofNat 64 (256 * l + c) + BitVec.ofNat 64 (8 * q)) 64 =
      s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + c + 8 * q)) 64 := fun c q _ => by rw [hdx, ofNat_add_ofNat]
  have lB : ∀ c, ∀ q < 8, s₀.mem.readW (s₀.gpr .rdx + BitVec.ofNat 64 (24576 + 256 * l + c) + BitVec.ofNat 64 (8 * q)) 64 =
      s₀.mem.readW (T + BitVec.ofNat 64 24576 + BitVec.ofNat 64 (256 * l + c + 8 * q)) 64 := fun c q _ => by
    rw [hdx, ofNat_add_ofNat, ofNat_add_ofNat, show 24576 + 256 * l + c + 8 * q = 24576 + (256 * l + c + 8 * q) by omega]
  have lA0 := lA 0; have lB0 := lB 0
  simp only [Nat.add_zero] at lA0 lB0
  unfold column
  simp only [List.cons_append, List.nil_append]
  refine load_ok (d := 0) (o := 256 * l) (by decide) (ld _ (by omega)) lA0 h0 hE (abs_k fun t1 E1 h1 r1 o1 n1 => ?_)
  refine load_ok (d := 1) (o := 256 * l + 64) (by decide) (ld _ (by omega)) (lA 64) h1 r1 (abs_k fun t2 E2 h2 r2 o2 n2 => ?_)
  refine load_ok (d := 2) (o := 256 * l + 128) (by decide) (ld _ (by omega)) (lA 128) h2 r2 (abs_k fun t3 E3 h3 r3 o3 n3 => ?_)
  refine load_ok (d := 3) (o := 256 * l + 192) (by decide) (ld _ (by omega)) (lA 192) h3 r3 (abs_k fun t4 E4 h4' r4 o4 n4 => ?_)
  refine load_ok (d := 5) (o := 24576 + 256 * l) (by decide) (ld _ (by omega)) lB0 h4' r4 (abs_k fun t5 E5 h5 r5 o5 n5 => ?_)
  refine load_ok (d := 6) (o := 24576 + 256 * l + 64) (by decide) (ld _ (by omega)) (lB 64) h5 r5
    (abs_k fun t6 E6 h6 r6 o6 n6 => ?_)
  refine load_ok (d := 7) (o := 24576 + 256 * l + 128) (by decide) (ld _ (by omega)) (lB 128) h6 r6
    (abs_k fun t7 E7 h7 r7 o7 n7 => ?_)
  refine load_ok (d := 8) (o := 24576 + 256 * l + 192) (by decide) (ld _ (by omega)) (lB 192) h7 r7
    (abs_k fun t8 E8 h8 r8 o8 n8 => ?_)
  have i8 : ∀ q < 4, E8 4 q = qI (L q) := fun q hq => by
    simp (disch := decide) only [o8, o7, o6, o5, o4, o3, o2, o1]; exact h4 q hq
  refine perm4_ok (d := 0) (b := 1) (by decide) (by decide) hL h8 r8 i8 fun t9 v9 h9 hv9 r9 =>
    abs_k (fun t9 E9 h9 r9 o9 n9 => ?_) t9 h9 r9
  have i9 : ∀ q < 4, E9 4 q = qI (L q) := fun q hq => by rw [o9 4 (by decide)]; exact i8 q hq
  refine perm4_ok (d := 2) (b := 3) (by decide) (by decide) hL h9 r9 i9 fun t10 v10 h10 hv10 r10 =>
    abs_k (fun t10 E10 h10 r10 o10 n10 => ?_) t10 h10 r10
  refine tern_ok (d := 0) (a := 2) (b := 16) (by decide) (by decide) (by decide) _ h10 r10
    (abs_k fun t11 E11 h11 r11 o11 n11 => ?_)
  have i11 : ∀ q < 4, E11 4 q = qI (L q) := fun q hq => by rw [o11 4 (by decide), o10 4 (by decide)]; exact i9 q hq
  refine perm4_ok (d := 5) (b := 6) (by decide) (by decide) hL h11 r11 i11 fun t12 v12 h12 hv12 r12 =>
    abs_k (fun t12 E12 h12 r12 o12 n12 => ?_) t12 h12 r12
  have i12 : ∀ q < 4, E12 4 q = qI (L q) := fun q hq => by rw [o12 4 (by decide)]; exact i11 q hq
  refine perm4_ok (d := 7) (b := 8) (by decide) (by decide) hL h12 r12 i12 fun t13 v13 h13 hv13 r13 =>
    abs_k (fun t13 E13 h13 r13 o13 n13 => ?_) t13 h13 r13
  refine tern_ok (d := 5) (a := 7) (b := 16) (by decide) (by decide) (by decide) _ h13 r13
    (abs_k fun t14 E14 h14 r14 o14 n14 => ?_)
  refine blend_ok (d := r) (a := 0) (b := 5) (by omega) (by decide) (by decide) (k := .k1) (by decide) h14 r14
    (abs_k fun t15 E15 h15 r15 o15 n15 => ?_)
  refine k t15 E15 h15 r15 (fun n hn hnr => ?_) (fun q hq => ?_)
  · rw [o15 n hnr]
    simp (disch := omega) only [o14, o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]
  · have hLq := hL q hq
    have e16 : E10 16 q = mask (H q) := by
      simp (disch := decide) only [o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]; exact h16 q hq
    have e16' : E13 16 q = mask (H q) := by
      simp (disch := decide) only [o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]; exact h16 q hq
    have a9 : E9 0 q = s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + 8 * L q)) 64 := by
      rw [n9, hv9 q hq]
      simp (disch := decide) only [o8, o7, o6, o5, o4, o3, o2]
      rw [n1, n2]; exact perm_val _ _ _ hLq
    have a10 : E10 2 q = s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + 128 + 8 * L q)) 64 := by
      rw [n10, hv10 q hq]
      simp (disch := decide) only [o9, o8, o7, o6, o5, o4]
      rw [n3, n4]; exact perm_val2 _ _ _ hLq
    have a11 : E11 0 q = s₀.mem.readW (T + BitVec.ofNat 64 (256 * l + 8 * (L q + 16 * (H q).toNat))) 64 := by
      rw [n11, o10 0 (by decide), a9, a10, e16, tern_sel, sel_val]
    have b12 : E12 5 q = s₀.mem.readW (T + BitVec.ofNat 64 24576 + BitVec.ofNat 64 (256 * l + 8 * L q)) 64 := by
      rw [n12, hv12 q hq]
      simp (disch := decide) only [o11, o10, o9, o8, o7, o6]
      rw [n5, n6]; exact perm_val _ _ _ hLq
    have b13 : E13 7 q = s₀.mem.readW (T + BitVec.ofNat 64 24576 + BitVec.ofNat 64 (256 * l + 128 + 8 * L q)) 64 := by
      rw [n13, hv13 q hq]
      simp (disch := decide) only [o12, o11, o10, o9, o8]
      rw [n7, n8]; exact perm_val2 _ _ _ hLq
    have b14 : E14 5 q = s₀.mem.readW (T + BitVec.ofNat 64 24576 +
        BitVec.ofNat 64 (256 * l + 8 * (L q + 16 * (H q).toNat))) 64 := by
      rw [n14, o13 5 (by decide), b12, b13, e16', tern_sel, sel_val]
    rw [n15, hk1, k12 q hq, o14 0 (by decide), o13 0 (by decide), o12 0 (by decide), a11, b14]
    unfold Tq
    by_cases e : q < 2
    · rw [ite_eq_left e, decide_eq_false (by omega)]; rfl
    · rw [ite_eq_right e, decide_eq_true (by omega)]; rfl
end

/-! ## The limbs, to the slot -/

/-- `2p`'s limb `j`, as the code holds it in `zmm27`. -/
def tpv (p j : Nat) : BitVec 64 := BitVec.ofNat 64 ((twoP p).getD j 0)

/-- Limb `j` of the value `z` of coordinate `a` (`x` if `a = 0`) as the selection stores it: `2p - z` for `y` where `n`. -/
def outV (p a z : Nat) (n : Bool) (j : Nat) : BitVec 64 :=
  if a = 0 then BitVec.ofNat 64 (lmb z j)
  else if n then tpv p j - BitVec.ofNat 64 (lmb z j) else BitVec.ofNat 64 (lmb z j)

theorem consts_tp (p j : Nat) : (consts p).getD (9 + j) 0 = (twoP p).getD j 0 := by
  rw [consts, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD]
  simp

/-- `limb`'s code: limb `m` of the three words from `zmm w`. -/
def limbAt (m w : Nat) : List Instr :=
  match m with
  | 0 => [.e5op (.bin .vpandq (vreg 26) (vreg w) (vreg 15))]
  | 1 => [.e5op (.shift .vpsrlq (vreg 26) (vreg w) 48), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 1)) 16),
      .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | 2 => [.e5op (.shift .vpsrlq (vreg 26) (vreg (w + 1)) 32), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 2)) 32),
      .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | _ => [.e5op (.shift .vpsrlq (vreg 26) (vreg (w + 2)) 16)]

theorem limb_at (j : Nat) : limb j = limbAt (j % 4) (20 + 3 * (j / 4)) := rfl

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- Limb `m` of the three words from `zmm w` into `zmm26`, with the mask of 48 bits in `zmm15`. -/
theorem limbm_ok {m w : Nat} (hm : m < 4) (hw : 20 ≤ w) (hw' : w + 2 < 26) (h0 : Same s₀ s) (hE : RegsAre s E)
    {Z : Nat → Nat} (hW : ∀ i < 3, ∀ q < 4, E (w + i) q = wd (Z q) i)
    (h15 : ∀ q < 4, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1))
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, n ≠ 26 → n ≠ 27 → E' n = E n) →
      (∀ q < 4, E' 26 q = BitVec.ofNat 64 (lmb (Z q) m)) → WP isa (.block is) t P) :
    WP isa (.block (limbAt m w ++ is)) s P := by
  have w0 : ∀ q < 4, E w q = wd (Z q) 0 := fun q hq => hW 0 (by decide) q hq
  have w1 : ∀ q < 4, E (w + 1) q = wd (Z q) 1 := fun q hq => hW 1 (by decide) q hq
  have w2 : ∀ q < 4, E (w + 2) q = wd (Z q) 2 := fun q hq => hW 2 (by decide) q hq
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> simp only [limbAt]
  · refine and_ok (d := 26) (a := w) (b := 15) (by decide) (by omega) (by decide) h0 hE
      (abs_k fun t E' ht hr o n => k t E' ht hr (fun x h1 _ => o x h1) fun q hq => ?_)
    rw [n, w0 q hq, h15 q hq, limb0]
  · simp only [List.cons_append, List.nil_append]
    refine srl_ok (d := 26) (a := w) (by decide) (by omega) (by decide) h0 hE (abs_k fun t1 E1 h1 r1 o1 n1 => ?_)
    refine sll_ok (d := 27) (a := w + 1) (by decide) (by omega) (by decide) h1 r1 (abs_k fun t2 E2 h2 r2 o2 n2 => ?_)
    refine tern_ok (d := 26) (a := 27) (b := 15) (by decide) (by decide) (by decide) _ h2 r2
      (abs_k fun t3 E3 h3 r3 o3 n3 => k t3 E3 h3 r3 (fun x a b => by rw [o3 x a, o2 x b, o1 x a]) fun q hq => ?_)
    rw [n3, o2 26 (by decide), n1, n2, o2 15 (by decide), o1 15 (by decide), o1 (w + 1) (by omega), w0 q hq, w1 q hq,
      h15 q hq, tern_or_and]
    exact limb1 _
  · simp only [List.cons_append, List.nil_append]
    refine srl_ok (d := 26) (a := w + 1) (by decide) (by omega) (by decide) h0 hE (abs_k fun t1 E1 h1 r1 o1 n1 => ?_)
    refine sll_ok (d := 27) (a := w + 2) (by decide) (by omega) (by decide) h1 r1 (abs_k fun t2 E2 h2 r2 o2 n2 => ?_)
    refine tern_ok (d := 26) (a := 27) (b := 15) (by decide) (by decide) (by decide) _ h2 r2
      (abs_k fun t3 E3 h3 r3 o3 n3 => k t3 E3 h3 r3 (fun x a b => by rw [o3 x a, o2 x b, o1 x a]) fun q hq => ?_)
    rw [n3, o2 26 (by decide), n1, n2, o2 15 (by decide), o1 15 (by decide), o1 (w + 2) (by omega), w1 q hq, w2 q hq,
      h15 q hq, tern_or_and]
    exact limb2 _
  · refine srl_ok (d := 26) (a := w + 2) (by decide) (by omega) (by decide) h0 hE
      (abs_k fun t E' ht hr o n => k t E' ht hr (fun x h1 _ => o x h1) fun q hq => ?_)
    rw [n, w2 q hq]; exact limb3 _

/-- Limb `j` of the coordinate's six words in `zmm20`–`zmm25` into `zmm26`. -/
theorem limb_ok {j : Nat} (hj : j < 8) (h0 : Same s₀ s) (hE : RegsAre s E) {Z : Nat → Nat}
    (hW : ∀ i < 6, ∀ q < 4, E (20 + i) q = wd (Z q) i) (h15 : ∀ q < 4, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1))
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, n ≠ 26 → n ≠ 27 → E' n = E n) →
      (∀ q < 4, E' 26 q = BitVec.ofNat 64 (lmb (Z q) j)) → WP isa (.block is) t P) :
    WP isa (.block (limb j ++ is)) s P := by
  have hg : j / 4 = 0 ∨ j / 4 = 1 := by omega
  rw [limb_at]
  rcases hg with hg | hg <;> rw [hg]
  · refine limbm_ok (m := j % 4) (w := 20 + 3 * 0) (Nat.mod_lt _ (by decide)) (by decide) (by decide) h0 hE
      (fun i hi q hq => by rw [show 20 + 3 * 0 + i = 20 + i by omega]; exact hW i (by omega) q hq) h15
      fun t E' ht hr o n => k t E' ht hr o fun q hq => ?_
    rw [n q hq, show j % 4 = j by omega]
  · refine limbm_ok (m := j % 4) (w := 20 + 3 * 1) (Z := fun q => Z q / 2 ^ 192) (Nat.mod_lt _ (by decide)) (by decide)
      (by decide) h0 hE (fun i hi q hq => by
        rw [show 20 + 3 * 1 + i = 20 + (3 + i) by omega, hW _ (by omega) q hq, wd_hi]) h15
      fun t E' ht hr o n => k t E' ht hr o fun q hq => ?_
    rw [n q hq, ← lmb_hi, show 4 + j % 4 = j by omega]
end

/-- The stores of the selection: `Unch` outside the slot. -/
theorem readW_unch256 {B : Addr} {o : Nat} {m m' : Mem} (h : Unch B [(o, 256)] m m') {a : Addr}
    (ha : ∀ i < 8, ofs B (a + BitVec.ofNat 64 i) < o ∨ o + 256 ≤ ofs B (a + BitVec.ofNat 64 i)) :
    m'.readW a 64 = m.readW a 64 :=
  (Mem.readW_congr fun i hi => (h _ fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact ha i hi).symm).symm

/-- After the first `n` stores of coordinate `a` from `s`, the constants at `K`. -/
structure SK (s : State) (B K : Addr) (o p a : Nat) (Z : Nat → Nat) (N : Nat → Bool) (n : Nat) (t : State) : Prop where
  gpr : t.gpr = s.gpr
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  regs : ∃ E, RegsAre t E ∧ (∀ i < 6, ∀ q < 4, E (20 + i) q = wd (Z q) i) ∧
    (∀ q < 4, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1)) ∧ ∀ q < 4, E 17 q = mask (N q)
  unch : Unch B [(o, 256)] s.mem t.mem
  w : ∀ j < n, ∀ q < 4, word t.mem B (o + 32 * j + 8 * q) = outV p a (Z q) (N q) j

/-- The stores of the eight limbs of coordinate `a`, to the slot at `rcx = B + o`. -/
theorem stores_ok {s : State} {B K : Addr} {o p a : Nat} {Z : Nat → Nat} {N : Nat → Bool} (ha : a < 2)
    (ho : o + 256 < 2 ^ 64) (hcx : s.gpr .rcx = B + BitVec.ofNat 64 o) (hr8 : s.gpr .r8 = K)
    (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 256) (hKr : InRegions (s.rd ++ s.wr) K 136)
    (hK : ∀ i < 17, s.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 ((consts p).getD i 0))
    (hKF : ∀ i < 136, ofs B (K + BitVec.ofNat 64 i) < o ∨ o + 256 ≤ ofs B (K + BitVec.ofNat 64 i))
    {E : Nat → Nat → BitVec 64} (hE : RegsAre s E) (hZ : ∀ i < 6, ∀ q < 4, E (20 + i) q = wd (Z q) i)
    (h15 : ∀ q < 4, E 15 q = BitVec.ofNat 64 (2 ^ 48 - 1)) (h17 : ∀ q < 4, E 17 q = mask (N q)) :
    ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap (store a))) s (SK s B K o p a Z N n)
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, ⟨E, hE, hZ, h15, h17⟩, VG.Proof.Weierstrass.Unch.refl _ _ _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (stores_ok ha ho hcx hr8 hW hKr hK hKF hE hZ h15 h17 n (by omega)) fun t ck => ?_
    obtain ⟨E1, r1, z1, f1, n1⟩ := ck.regs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold store
    rw [List.append_assoc]
    refine limb_ok (s₀ := t) (j := n) (by omega) (Same.refl t) r1 z1 f1 fun t2 E2 h2 r2 o2 n2 => ?_
    -- `y`: `2p` less it where negated
    suffices H : ∀ t3 E3, Same t t3 → RegsAre t3 E3 → (∀ i < 6, ∀ q < 4, E3 (20 + i) q = wd (Z q) i) →
        (∀ q < 4, E3 15 q = BitVec.ofNat 64 (2 ^ 48 - 1)) → (∀ q < 4, E3 17 q = mask (N q)) →
        (∀ q < 4, E3 26 q = outV p a (Z q) (N q) n) →
        WP isa (.block [.evStore (at_ .rcx (32 * n)) (vreg 26)]) t3 (SK s B K o p a Z N (n + 1)) by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simp only [ite_true, List.nil_append]
        refine H t2 E2 h2 r2 (fun i hi q hq => by rw [o2 _ (by omega) (by omega)]; exact z1 i hi q hq)
          (fun q hq => by rw [o2 15 (by decide) (by decide)]; exact f1 q hq)
          (fun q hq => by rw [o2 17 (by decide) (by decide)]; exact n1 q hq) fun q hq => ?_
        rw [n2 q hq]; rfl
      · simp only [show (1 : Nat) ≠ 0 by decide, ite_false, List.cons_append, List.nil_append]
        have kr : InRegions (t2.rd ++ t2.wr) (t2.gpr .r8 + BitVec.ofNat 64 (TWOP n)) 8 := by
          rw [h2.gpr, h2.rd, h2.wr, ck.gpr, ck.rd, ck.wr, hr8]; exact sub_in hKr (by unfold TWOP; omega)
        have kv : t2.mem.readW (t2.gpr .r8 + BitVec.ofNat 64 (TWOP n)) 64 = tpv p n := by
          rw [h2.gpr, h2.mem, ck.gpr, hr8, readW_unch256 ck.unch fun i hi => by
            rw [ofNat_add_ofNat]; exact hKF _ (by unfold TWOP; omega),
            show TWOP n = 8 * (9 + n) by unfold TWOP; omega, hK _ (by omega), consts_tp p n]; rfl
        refine bcy_ok (d := 27) (by decide) kr kv (Same.refl t2) r2 (abs_k fun t3 E3 h3 r3 o3 n3 => ?_)
        refine sub_ok (d := 27) (a := 27) (b := 26) (by decide) (by decide) (by decide) h3 r3
          (abs_k fun t4 E4 h4 r4 o4 n4 => ?_)
        refine tern_ok (d := 26) (a := 27) (b := 17) (by decide) (by decide) (by decide) _ h4 r4
          (abs_k fun t5 E5 h5 r5 o5 n5 => ?_)
        have kept : ∀ x, x ≠ 26 → x ≠ 27 → E5 x = E1 x := fun x a b => by rw [o5 x a, o4 x b, o3 x b, o2 x a b]
        refine H t5 E5 (h2.trans h5) r5
          (fun i hi q hq => by rw [kept _ (by omega) (by omega)]; exact z1 i hi q hq)
          (fun q hq => by rw [kept 15 (by decide) (by decide)]; exact f1 q hq)
          (fun q hq => by rw [kept 17 (by decide) (by decide)]; exact n1 q hq) fun q hq => ?_
        rw [n5, n4, o4 26 (by decide), o3 26 (by decide), n3, ite_eq_left hq, n2 q hq, o4 17 (by decide), o3 17 (by decide),
          o2 17 (by decide) (by decide), n1 q hq, tern_sel]
        unfold outV; rw [ite_eq_right (show ¬ (1 : Nat) = 0 by decide)]
    intro t3 E3 h3 r3 z3 f3 g3 v3
    have ea : t3.ea (at_ .rcx (32 * n)) = B + BitVec.ofNat 64 (o + 32 * n) := by
      rw [ea_at, h3.gpr, ck.gpr, hcx, ofNat_add_ofNat]
    refine st_ok (v := t3.vy (vreg 26)) rfl (by rw [ea, h3.wr, ck.wr, ← ofNat_add_ofNat]; exact sub_in hW (by omega)) ea
      (by omega) r3
      fun u gu rdu wru ru uu wu => WP.block_nil ⟨by rw [gu, h3.gpr, ck.gpr], by rw [rdu, h3.rd, ck.rd],
        by rw [wru, h3.wr, ck.wr], ⟨E3, ru, z3, f3, g3⟩, ?_, fun j hj q hq => ?_⟩
    · rw [h3.mem] at uu
      exact (ck.unch.trans uu).cover fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(o, 256), List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩
    · by_cases e : j = n
      · subst e
        rw [wu q hq, vy_ext _ _ hq, r3 26 (by decide) q (by omega)]; exact v3 q hq
      · rw [uu.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega),
          h3.mem]
        exact ck.w j (by omega) q hq


/-! ## One input of the comb step (`selItem`) -/

/-- The tables' words: word `i` of entry `e` of comb `c`'s `x` in column `i`, of its `y` in column `6 + i`. -/
def TabOk (m : Mem) (T : Addr) (ent : Nat → Nat → Nat × Nat) : Prop :=
  ∀ c < 16, ∀ e < 32, ∀ i < 6, m.readW (T + BitVec.ofNat 64 (3072 * c + (256 * i + 8 * e))) 64 = wd (ent c e).1 i ∧
    m.readW (T + BitVec.ofNat 64 (3072 * c + (256 * (6 + i) + 8 * e))) 64 = wd (ent c e).2 i

/-- After the first `n` columns of coordinate `a` from `s₀`. -/
structure CK (s₀ : State) (T : Addr) (a : Nat) (L : Nat → Nat) (H N : Nat → Bool) (n : Nat) (t : State) : Prop where
  same : Same s₀ t
  regs : ∃ E, RegsAre t E ∧ (∀ q < 4, E 4 q = qI (L q)) ∧ (∀ q < 4, E 16 q = mask (H q)) ∧ (∀ q < 4, E 17 q = mask (N q)) ∧
    ∀ w < n, ∀ q < 4, E (20 + w) q =
      s₀.mem.readW (Tq T q + BitVec.ofNat 64 (256 * (6 * a + w) + 8 * (L q + 16 * (H q).toNat))) 64

theorem cols_ok {s₀ : State} {T : Addr} {a : Nat} (ha : a < 2) (hdx : s₀.gpr .rdx = T)
    (hT : InRegions (s₀.rd ++ s₀.wr) T 27648) (hk1 : s₀.kreg .k1 = BitVec.ofNat 64 12) {E : Nat → Nat → BitVec 64}
    (hE : RegsAre s₀ E) {L : Nat → Nat} (hL : ∀ q < 4, L q < 16) (h4 : ∀ q < 4, E 4 q = qI (L q)) {H N : Nat → Bool}
    (h16 : ∀ q < 4, E 16 q = mask (H q)) (h17 : ∀ q < 4, E 17 q = mask (N q)) :
    ∀ n ≤ 6, WP isa (.block ((List.range n).flatMap fun w => column (6 * a + w) (20 + w))) s₀ (CK s₀ T a L H N n)
  | 0, _ => WP.block_nil ⟨Same.refl _, ⟨E, hE, h4, h16, h17, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (cols_ok ha hdx hT hk1 hE hL h4 h16 h17 n (by omega)) fun t ck => ?_
    obtain ⟨E1, r1, i1, g1, f1, w1⟩ := ck.regs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_nil (column (6 * a + n) (20 + n))]
    refine col_ok (l := 6 * a + n) (r := 20 + n) (by omega) (by omega) (by omega) hdx hT ck.same r1 hL i1 g1 hk1
      fun t2 E2 h2 r2 o2 v2 => WP.block_nil ⟨h2, ⟨E2, r2, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun w hw q hq => ?_⟩⟩
    · rw [o2 4 (Or.inl rfl) (by omega)]; exact i1 q hq
    · rw [o2 16 (Or.inr (by decide)) (by omega)]; exact g1 q hq
    · rw [o2 17 (Or.inr (by decide)) (by omega)]; exact f1 q hq
    · by_cases e : w = n
      · subst e; exact v2 q hq
      · rw [o2 (20 + w) (Or.inr (by omega)) (by omega)]; exact w1 w (by omega) q hq

/-- What an input's selection from `s` leaves: in its slot, limb `j` of lane `q`'s coordinate `Z q`, negated where
`N q`. -/
structure ItemPost (s : State) (B : Addr) (o p a : Nat) (Z : Nat → Nat) (N : Nat → Bool) (t : State) : Prop where
  gpr : ∀ r, r ≠ .rbx → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .rax → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  unch : Unch B [(o, 256)] s.mem t.mem
  w : ∀ j < 8, ∀ q < 4, word t.mem B (o + 32 * j + 8 * q) = outV p a (Z q) (N q) j

/-- Coordinate `a` of lane `q`'s entry of a leaf of comb `c` in row `h`, from the scalar's bits `XA` and `XB`. -/
def coordQ (ent : Nat → Nat → Nat × Nat) (c h a : Nat) (XA XB : BitVec 64) (q : Nat) : Nat :=
  if a = 0 then (ent (c + 8 * (q / 2)) (colEnt (Xq XA XB q) (tq h q))).1
  else (ent (c + 8 * (q / 2)) (colEnt (Xq XA XB q) (tq h q))).2

theorem imm3072 : ∀ c < 8, (BitVec.ofNat 32 (3072 * c)).signExtend 64 = BitVec.ofNat 64 (3072 * c) := by decide

theorem imm3 : ∀ c < 8, (BitVec.ofNat 32 (3 * c)).signExtend 64 = BitVec.ofNat 64 (3 * c) := by decide

theorem tq_addr (T : Addr) (c x : Nat) {q : Nat} (hq : q < 4) :
    Tq (T + BitVec.ofNat 64 (3072 * c)) q + BitVec.ofNat 64 x = T + BitVec.ofNat 64 (3072 * (c + 8 * (q / 2)) + x) := by
  unfold Tq
  by_cases e : q < 2
  · rw [ite_eq_left e, ofNat_add_ofNat, show q / 2 = 0 by omega]; rfl
  · rw [ite_eq_right e, ofNat_add_ofNat, ofNat_add_ofNat, show q / 2 = 1 by omega,
      show 3072 * c + (24576 + x) = 3072 * (c + 8 * 1) + x by omega]

theorem add_zero_ofNat (x : Addr) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

set_option linter.unusedSimpArgs false in
theorem item_ok {s : State} {al pS p v sl c h a : Nat} {D A T B : Addr} {o : Nat} {ent : Nat → Nat → Nat × Nat}
    (ho : o + 256 < 2 ^ 64) (hc : v / 2 % 8 = c) (hh : v / 2 / 8 = h) (ha : v % 2 = a) (hv : v < 32)
    (hpo : (BitVec.ofNat 32 (poff al (pS + 8 * sl))).signExtend 64 = BitVec.ofNat 64 (poff al (pS + 8 * sl)))
    (hdi : s.gpr .rdi = D) (hsb : s.gpr .r11 = A) (h9 : s.gpr .r9 = T)
    (hcx : D + BitVec.ofNat 64 (poff al (pS + 8 * sl)) = B + BitVec.ofNat 64 o)
    (hA : InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (3 * c)) 32)
    (hKr : InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 304) 136)
    (hC : ∀ i < 17, s.mem.readW (A + BitVec.ofNat 64 304 + BitVec.ofNat 64 (8 * i)) 64 =
      BitVec.ofNat 64 ((consts p).getD i 0))
    (hT : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (3072 * c)) 27648)
    (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 256)
    (hKF : ∀ i < 136, ofs B (A + BitVec.ofNat 64 304 + BitVec.ofNat 64 i) < o ∨
      o + 256 ≤ ofs B (A + BitVec.ofNat 64 304 + BitVec.ofNat 64 i))
    (hTab : TabOk s.mem T ent) :
    WP isa (.block (selItem al pS v sl)) s
      (ItemPost s B o p a (coordQ ent c h a (s.mem.readW (A + BitVec.ofNat 64 (3 * c)) 64)
          (s.mem.readW (A + BitVec.ofNat 64 (3 * c) + BitVec.ofNat 64 24) 64))
        (fun q => negB (Xq (s.mem.readW (A + BitVec.ofNat 64 (3 * c)) 64)
          (s.mem.readW (A + BitVec.ofNat 64 (3 * c) + BitVec.ofNat 64 24) 64) q) (tq h q) h)) := by
  have hE : RegsAre s (fun n q => Q s (vreg n) q) := fun _ _ _ _ => rfl
  have hc8 : c < 8 := by omega
  have hh2 : h < 2 := by omega
  have ha2 : a < 2 := by omega
  unfold selItem selPtrs selBody
  simp only [hc, hh, ha]
  simp only [List.cons_append, List.append_assoc]
  refine mov_ok hE fun t1 g1 m1 rd1 wr1 r1 => ?_
  refine addi_ok (c := 304) (by decide) r1 fun t2 g2 m2 rd2 wr2 r2 => ?_
  refine mov_ok r2 fun t3 g3 m3 rd3 wr3 r3 => ?_
  refine addi_ok (imm3072 c hc8) r3 fun t4 g4 m4 rd4 wr4 r4 => ?_
  refine mov_ok r4 fun t5 g5 m5 rd5 wr5 r5 => ?_
  refine addi_ok (imm3 c hc8) r5 fun t6 g6 m6 rd6 wr6 r6 => ?_
  refine mov_ok r6 fun t7 g7 m7 rd7 wr7 r7 => ?_
  refine addi_ok hpo r7 fun t8 g8 m8 rd8 wr8 r8 => ?_
  have gx : ∀ r, t8.gpr r = if r = .rcx then B + BitVec.ofNat 64 o else if r = .rbx then A + BitVec.ofNat 64 (3 * c)
      else if r = .rdx then T + BitVec.ofNat 64 (3072 * c) else if r = .r8 then A + BitVec.ofNat 64 304
      else s.gpr r := by
    intro r; simp only [g8, g7, g6, g5, g4, g3, g2, g1]
    cases r <;> simp [hdi, hsb, h9, hcx]
  have mt : t8.mem = s.mem := by rw [m8, m7, m6, m5, m4, m3, m2, m1]
  have rdt : t8.rd = s.rd := by rw [rd8, rd7, rd6, rd5, rd4, rd3, rd2, rd1]
  have wrt : t8.wr = s.wr := by rw [wr8, wr7, wr6, wr5, wr4, wr3, wr2, wr1]
  generalize hXA : s.mem.readW (A + BitVec.ofNat 64 (3 * c)) 64 = XA
  generalize hXB : s.mem.readW (A + BitVec.ofNat 64 (3 * c) + BitVec.ofNat 64 24) 64 = XB
  refine digits_ok (s := t8) (p := p) (A := A + BitVec.ofNat 64 (3 * c)) (K := A + BitVec.ofNat 64 304) hh2
    (by rw [gx]; simp) (by rw [gx]; simp) (by rw [rdt, wrt]; exact hA)
    (by have := sub_in (o := 0) (k := 64) hKr (by omega); rwa [add_zero_ofNat, ← rdt, ← wrt] at this)
    (fun i hi => by rw [mt]; exact hC i (by omega)) r8 fun t9 E9 g9 m9 rd9 wr9 kk9 r9 h4 h16 h17 => ?_
  rw [mt, hXA, hXB] at h4 h16 h17
  rw [WP.block_append_iff]
  refine WP.mono (cols_ok (s₀ := t9) (a := a) (T := T + BitVec.ofNat 64 (3072 * c)) ha2
    (by rw [g9 _ (by decide), gx]; simp) (by rw [rd9, wr9, rdt, wrt]; exact hT) kk9 r9 (fun q _ => Ld_lt _ _) h4 h16 h17 6
    (Nat.le_refl _)) fun t10 ck => ?_
  obtain ⟨E10, r10, -, -, f10, w10⟩ := ck.regs
  have m10 : t10.mem = s.mem := by rw [ck.same.mem, m9, mt]
  have g10 : ∀ r, r ≠ .rax → t10.gpr r = t8.gpr r := fun r hr => by rw [ck.same.gpr, g9 r hr]
  simp only [List.cons_append]
  refine bcy_ok (s₀ := t10) (d := 15) (b := .r8) (o := 64) (by decide)
    (by rw [g10 _ (by decide), gx]; simp only [reduceCtorEq, ite_false, ite_true]; rw [ck.same.rd, ck.same.wr, rd9, wr9, rdt, wrt]
        exact sub_in hKr (by omega))
    (x := BitVec.ofNat 64 ((consts p).getD 8 0))
    (by rw [g10 _ (by decide), gx]; simp only [reduceCtorEq, ite_false, ite_true]; rw [m10]
        exact hC 8 (by decide))
    (Same.refl t10) r10 (abs_k fun t11 E11 h11 r11 o11 n11 => ?_)
  have g11 : ∀ r, r ≠ .rax → t11.gpr r = t8.gpr r := fun r hr => by rw [h11.gpr, g10 r hr]
  have m11 : t11.mem = s.mem := by rw [h11.mem, m10]
  refine WP.mono (stores_ok (s := t11) (B := B) (K := A + BitVec.ofNat 64 304) (o := o) (p := p) (a := a)
    (Z := coordQ ent c h a XA XB) (N := fun q => negB (Xq XA XB q) (tq h q) h) ha2 ho
    (by rw [g11 _ (by decide), gx]; simp) (by rw [g11 _ (by decide), gx]; simp)
    (by rw [h11.wr, ck.same.wr, wr9, wrt]; exact hW) (by rw [h11.rd, h11.wr, ck.same.rd, ck.same.wr, rd9, wr9, rdt, wrt]; exact hKr)
    (fun i hi => by rw [m11]; exact hC i hi) hKF r11 (fun i hi q hq => ?_)
    (fun q hq => by rw [n11, ite_eq_left hq, (consts_lo p).2.2.2.2])
    (fun q hq => by rw [o11 17 (by decide)]; exact f10 q hq) 8 (Nat.le_refl _)) fun u sk => ?_
  · rw [o11 (20 + i) (by omega), w10 i hi q hq, m9, mt, tq_addr _ _ _ hq]
    have hcq : c + 8 * (q / 2) < 16 := by omega
    have he := colEnt_lt (Xq XA XB q) (tq h q)
    unfold coordQ
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · rw [ite_eq_left rfl, show 6 * 0 + i = i by omega]
      exact (hTab _ hcq _ he i hi).1
    · rw [ite_eq_right (by decide), show 6 * 1 + i = 6 + i by omega]
      exact (hTab _ hcq _ he i hi).2
  refine ⟨fun r a1 a2 a3 a4 a5 => ?_, by rw [sk.rd, h11.rd, ck.same.rd, rd9, rdt], by rw [sk.wr, h11.wr, ck.same.wr, wr9, wrt],
    by rw [← m11]; exact sk.unch, fun j hj q hq => sk.w j hj q hq⟩
  rw [sk.gpr, g11 r a5, gx]; simp [a1, a2, a3, a4]


end VG.Proof.Fe48.X86_64.P384.CombSel
