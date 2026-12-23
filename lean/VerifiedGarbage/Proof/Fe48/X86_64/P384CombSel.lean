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
# P-384 on x86-64 with AVX512_IFMA: the comb's 64 entries (`CombSel.selCode`)

The registers' quadwords (`Q`) are followed through the code as a function of the register's number (`RegsAre`),
updated at each instruction (`upd`).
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

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {s t u : State} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr⟩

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
  cases hvd : vreg d <;> exact ⟨rfl, rfl, rfl, rfl⟩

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

/-- `vmovq xmm5, [b + o]` and `vpbroadcastq zmm5, xmm5`: the quadword at `b + o` in each quadword of `zmm5`. -/
theorem bcast_ok {b : Reg} {o : Nat} (hr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr b + BitVec.ofNat 64 o) 8) {x : BitVec 64}
    (hx : s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 o) 64 = x) (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t, Same s₀ t → RegsAre t (upd E 5 fun _ => x) → WP isa (.block is) t P) :
    WP isa (.block (.vmovqLoad .xmm5 (at_ b o) :: .zop (.vpbroadcastq .xmm5 .xmm5) :: is)) s P := by
  have ea : s.ea (at_ b o) = s₀.gpr b + BitVec.ofNat 64 o := by rw [ea_at, h0.gpr]
  have e1 : exec (.vmovqLoad .xmm5 (at_ b o)) s = some (s.setV .l128 .xmm5 ((0 : BitVec 64) ++ x) 0) := by
    simp only [exec, State.load64, ea, h0.rd, h0.wr, hr, ite_true, Option.map_some, ← hx, h0.mem]
  let s1 := s.setV .l128 .xmm5 ((0 : BitVec 64) ++ x) 0
  have h1 : RegsAre s1 (upd E 5 fun q => Q s1 (vreg 5) q) := fun n hn q hq => by
    unfold upd
    by_cases e : n = 5
    · subst e; rw [ite_eq_left rfl]
    · rw [ite_eq_right e, ← h n hn q hq]
      exact congrArg (qword · (q % 2)) (vz_setV_ne s _ _ (fun h' => e ((vreg_inj hn (by decide)).1 h')) (by omega))
  refine WP.block_cons_iff.2 ⟨s1, e1, ?_⟩
  have := step_ok (s₀ := s₀) (i := .zop (.vpbroadcastq .xmm5 .xmm5)) (s := s1) (E := upd E 5 fun q => Q s1 (vreg 5) q) (d := 5)
    (f := fun _ => qword (s1.xmm .xmm5) 0 ++ qword (s1.xmm .xmm5) 0) (v := fun _ => x) (by decide) rfl (fun q hq => ?_)
    (h0.trans ⟨rfl, rfl, rfl, rfl⟩) h1 (is := is) (P := P) (fun t ht hr => k t ht (by rw [upd_upd] at hr; exact hr))
  · exact this
  · have hq : qword (s1.xmm .xmm5) 0 = x := by
      show qword (if XReg.xmm5 = .xmm5 then (0 : BitVec 64) ++ x else s.xmm .xmm5) 0 = x
      rw [ite_eq_left rfl, qword_r10 _ _ (by decide)]; rfl
    rw [qword_r10 _ _ (Nat.mod_lt _ (by decide)), hq]; split <;> rfl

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

/-- The bits `0`, `8`, `16`, `24` of a quadword, in place. -/
def spread4 (b0 b1 b2 b3 : Bool) : BitVec 64 := BitVec.ofNat 64 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat)

theorem spread4_bit : ∀ b0 b1 b2 b3 : Bool, ∀ i < 64, (spread4 b0 b1 b2 b3).getLsbD i =
    (decide (i = 0) && b0 || decide (i = 8) && b1 || decide (i = 16) && b2 || decide (i = 24) && b3) := by decide

theorem k4_bit : ∀ i < 64, (BitVec.ofNat 64 0x01010101).getLsbD i = (decide (i = 0) || decide (i = 8) || decide (i = 16) || decide (i = 24)) := by
  decide

theorem and_k4 (y : BitVec 64) : y &&& BitVec.ofNat 64 0x01010101 = spread4 (y.getLsbD 0) (y.getLsbD 8) (y.getLsbD 16) (y.getLsbD 24) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, k4_bit i hi, spread4_bit _ _ _ _ i hi]
  by_cases h0 : i = 0
  · subst h0; simp
  by_cases h8 : i = 8
  · subst h8; simp
  by_cases h16 : i = 16
  · subst h16; simp
  by_cases h24 : i = 24
  · subst h24; simp
  simp [h0, h8, h16, h24]

/-- The index pair from the four bits, as the code gathers them. -/
def idxF (z : BitVec 64) : BitVec 64 :=
  let h := ternW z (z >>> 7) (z >>> 14) (tl fun a b c => a || b || c) ||| z >>> 21
  ternW (BitVec.ofNat 64 (0x1E + 0x1E * 2 ^ 32)) (h <<< 1) (h <<< 33) (tl fun a b c => a && (b || c)) |||
    BitVec.ofNat 64 (2 ^ 32)

theorem idxF_spread : ∀ b0 b1 b2 b3 : Bool, idxF (spread4 b0 b1 b2 b3) = qI (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat) := by
  decide

/-! ## The digits -/

/-- The constants before `2p`'s limbs: six registers of eight quadwords. -/
def constsLo : List Nat :=
  rounds.map (fun t => (64 - t) % 64) ++ List.replicate 8 0x0101010101 ++ List.replicate 8 0x01010101 ++
    List.replicate 8 (0x1E + 0x1E * 2 ^ 32) ++ List.replicate 8 (2 ^ 32) ++
    sgnQ.map (fun b => if b then 2 ^ 64 - 1 else 0)

theorem consts_eq (p : Nat) : consts p = constsLo ++ (twoP p).flatMap (List.replicate 8) := rfl

/-- Quadword `q`'s round. -/
def tq (q : Nat) : Nat := rounds.getD q 0

/-- The scalar's quadword `X` rotated by quadword `q`'s round. -/
def Yv (X : BitVec 64) (q : Nat) : BitVec 64 := X.rotateLeft ((BitVec.ofNat 64 ((64 - tq q) % 64)).toNat % 64)

/-- Whether the top bit of quadword `q`'s digit is set. -/
def top (X : BitVec 64) (q : Nat) : Bool := X.getLsbD (40 + tq q)

/-- Bit `j < 5` of the index of quadword `q`'s entry. -/
def eb (X : BitVec 64) (q j : Nat) : Bool := X.getLsbD (8 * j + tq q) ^^ !top X q

/-- The index's bits 3:0. -/
def Ld (X : BitVec 64) (q : Nat) : Nat :=
  (eb X q 0).toNat + 2 * (eb X q 1).toNat + 4 * (eb X q 2).toNat + 8 * (eb X q 3).toNat

/-- Whether quadword `q`'s `y` is negated. -/
def negB (X : BitVec 64) (q : Nat) : Bool := !top X q ^^ sgnQ.getD q false

theorem tq_lt : ∀ q < 8, tq q < 8 := by decide

theorem Yv_bit (X : BitVec 64) {q i : Nat} (hq : q < 8) (hi : i + tq q < 64) : (Yv X q).getLsbD i = X.getLsbD (i + tq q) := by
  have ht := tq_lt q hq
  unfold Yv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (64 - tq q) % 64 < 2 ^ 64), Nat.mod_mod]
  exact rot_bit X ht hi

/-- The digit's top bit as all ones or zeros. -/
def Mv (X : BitVec 64) (q : Nat) : BitVec 64 := (Yv X q <<< (23 : BitVec 8).toNat).sshiftRight (min (63 : BitVec 8).toNat 64)

theorem Mv_eq (X : BitVec 64) {q : Nat} (hq : q < 8) : Mv X q = mask (top X q) := by
  have := sra_top (Yv X q) (b := 40) (by decide)
  show (Yv X q <<< (63 - 40)).sshiftRight (min 63 64) = _
  rw [this, Yv_bit X hq (by have := tq_lt q hq; omega), top, Nat.add_comm]

/-- The five low bits complemented where the top bit is clear. -/
def Y5 (X : BitVec 64) (q : Nat) : BitVec 64 :=
  ternW (Yv X q) (Mv X q) (BitVec.ofNat 64 0x0101010101) (tl fun a b c => a ^^ (!b && c))

theorem k01_bit : ∀ j < 5, (BitVec.ofNat 64 0x0101010101).getLsbD (8 * j) = true := by decide

set_option linter.unusedSimpArgs false in
theorem Y5_bit (X : BitVec 64) {q j : Nat} (hq : q < 8) (hj : j < 5) : (Y5 X q).getLsbD (8 * j) = eb X q j := by
  unfold Y5
  rw [ternW_bit _ _ _ _ (by omega), k01_bit j hj, Mv_eq X hq, Yv_bit X hq (by have := tq_lt q hq; omega)]
  unfold eb mask
  cases X.getLsbD (8 * j + tq q) <;> cases top X q <;>
    simp only [BitVec.getLsbD_allOnes, show (0 : BitVec 64).getLsbD (8 * j) = false from BitVec.getLsbD_zero,
      show 8 * j < 64 by omega, decide_true, ite_true, ite_false, Bool.false_eq_true] <;> decide

set_option linter.unusedSimpArgs false in
theorem negB_eq (X : BitVec 64) {q : Nat} (hq : q < 8) :
    ternW (BitVec.ofNat 64 ((sgnQ.map fun b => if b then 2 ^ 64 - 1 else 0).getD q 0)) (Mv X q)
      (BitVec.ofNat 64 ((sgnQ.map fun b => if b then 2 ^ 64 - 1 else 0).getD q 0)) (tl fun a b _ => !b ^^ a) = mask (negB X q) := by
  have hs : BitVec.ofNat 64 ((sgnQ.map fun b => if b then 2 ^ 64 - 1 else 0).getD q 0) = mask (sgnQ.getD q false) := by
    revert q; decide
  rw [hs, Mv_eq X hq]
  unfold negB mask
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ternW_bit _ _ _ _ hi]
  cases top X q <;> cases sgnQ.getD q false <;>
    simp only [BitVec.getLsbD_allOnes, show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero, hi, decide_true,
      ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_xor, Bool.true_xor] <;> decide

theorem hi_eq (X : BitVec 64) {q : Nat} (hq : q < 8) :
    (Y5 X q <<< (31 : BitVec 8).toNat).sshiftRight (min (63 : BitVec 8).toNat 64) = mask (eb X q 4) := by
  have := sra_top (Y5 X q) (b := 32) (by decide)
  show (Y5 X q <<< (63 - 32)).sshiftRight (min 63 64) = _
  rw [this, ← Y5_bit X hq (by decide : 4 < 5)]

theorem idx_eq (X : BitVec 64) {q : Nat} (hq : q < 8) : idxF (Y5 X q &&& BitVec.ofNat 64 0x01010101) = qI (Ld X q) := by
  rw [and_k4, idxF_spread, show (0 : Nat) = 8 * 0 from rfl, Y5_bit X hq (by decide), Y5_bit X hq (by decide : 1 < 5),
    Y5_bit X hq (by decide : 2 < 5), Y5_bit X hq (by decide : 3 < 5)]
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

theorem cst_ok {s₀ : State} {K : Addr}
    (hK : ∀ i < 48, s₀.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (constsLo.getD i 0)) {sl : Nat} (hsl : sl < 6)
    {c : Nat → Nat} (hc : ∀ q < 8, constsLo.getD (8 * sl + q) 0 = c q) :
    ∀ q < 8, s₀.mem.readW (K + BitVec.ofNat 64 (64 * sl) + BitVec.ofNat 64 (8 * q)) 64 = BitVec.ofNat 64 (c q) := fun q hq => by
  rw [VG.Offset.add_add, show 64 * sl + 8 * q = 8 * (8 * sl + q) by omega, hK _ (by omega), hc q hq]

theorem cst1 : ∀ q < 8, constsLo.getD (8 * 1 + q) 0 = 0x0101010101 := by decide
theorem cst2 : ∀ q < 8, constsLo.getD (8 * 2 + q) 0 = 0x01010101 := by decide
theorem cst3 : ∀ q < 8, constsLo.getD (8 * 3 + q) 0 = 0x1E + 0x1E * 2 ^ 32 := by decide
theorem cst4 : ∀ q < 8, constsLo.getD (8 * 4 + q) 0 = 2 ^ 32 := by decide
theorem cst0 : ∀ q < 8, constsLo.getD (8 * 0 + q) 0 = (64 - tq q) % 64 := by decide
theorem cst5 : ∀ q < 8, constsLo.getD (8 * 5 + q) 0 = (sgnQ.map fun b => if b then 2 ^ 64 - 1 else 0).getD q 0 := by decide

section
variable {s₀ s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

/-- The digits of a pass, from the scalar's quadword at `rbx = A` and the constants at `r8 = K`. -/
theorem digits_ok {A K : Addr} (hsi : s₀.gpr .rbx = A) (hr8 : s₀.gpr .r8 = K) (hA : InRegions (s₀.rd ++ s₀.wr) A 8)
    (hKr : InRegions (s₀.rd ++ s₀.wr) K 384)
    (hK : ∀ i < 48, s₀.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (constsLo.getD i 0))
    (h0 : Same s₀ s) (h : RegsAre s E)
    (k : ∀ t E', Same s₀ t → RegsAre t E' → (∀ n, 18 ≤ n → E' n = E n) →
      (∀ q < 8, E' 4 q = qI (Ld (s₀.mem.readW A 64) q)) → (∀ q < 8, E' 16 q = mask (eb (s₀.mem.readW A 64) q 4)) →
      (∀ q < 8, E' 17 q = mask (negB (s₀.mem.readW A 64) q)) → WP isa (.block is) t P) :
    WP isa (.block (digits ++ is)) s P := by
  have kr : ∀ sl < 6, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .r8 + BitVec.ofNat 64 (64 * sl)) 64 := fun sl hsl => by
    rw [hr8]; exact sub_in hKr (by omega)
  have kv := fun sl hsl c hc q hq => (show s₀.gpr .r8 = K from hr8) ▸ cst_ok hK (sl := sl) hsl (c := c) hc q hq
  simp only [digits, List.cons_append, List.nil_append]
  refine bcast_ok (b := .rbx) (o := 0) (by rw [hsi, BitVec.add_zero]; exact hA) (x := s₀.mem.readW A 64)
    (by rw [hsi, BitVec.add_zero]) h0 h fun t1 h1 r1 => ?_
  refine load_ok (d := 6) (o := 64 * 0) (by decide) (kr 0 (by decide)) (kv 0 (by decide) _ cst0) h1 r1 fun t2 h2 r2 => ?_
  refine rolv_ok (d := 5) (a := 5) (b := 6) (by decide) (by decide) (by decide) h2 r2 fun t3 h3 r3 => ?_
  refine sll_ok (d := 7) (a := 5) (by decide) (by decide) (by decide) h3 r3 fun t4 h4 r4 => ?_
  refine sra_ok (d := 7) (a := 7) (by decide) (by decide) _ h4 r4 fun t5 h5 r5 => ?_
  refine load_ok (d := 8) (o := 64 * 1) (by decide) (kr 1 (by decide)) (kv 1 (by decide) _ cst1) h5 r5 fun t6 h6 r6 => ?_
  refine tern_ok (d := 5) (a := 7) (b := 8) (by decide) (by decide) (by decide) _ h6 r6 fun t7 h7 r7 => ?_
  refine sll_ok (d := 16) (a := 5) (by decide) (by decide) (by decide) h7 r7 fun t8 h8 r8 => ?_
  refine sra_ok (d := 16) (a := 16) (by decide) (by decide) _ h8 r8 fun t9 h9 r9 => ?_
  refine load_ok (d := 17) (o := 64 * 5) (by decide) (kr 5 (by decide)) (kv 5 (by decide) _ cst5) h9 r9 fun t10 h10 r10 => ?_
  refine tern_ok (d := 17) (a := 7) (b := 17) (by decide) (by decide) (by decide) _ h10 r10 fun t11 h11 r11 => ?_
  refine load_ok (d := 9) (o := 64 * 2) (by decide) (kr 2 (by decide)) (kv 2 (by decide) _ cst2) h11 r11 fun t12 h12 r12 => ?_
  refine and_ok (d := 11) (a := 5) (b := 9) (by decide) (by decide) (by decide) h12 r12 fun t13 h13 r13 => ?_
  refine srl_ok (d := 12) (a := 11) (by decide) (by decide) (by decide) h13 r13 fun t14 h14 r14 => ?_
  refine srl_ok (d := 13) (a := 11) (by decide) (by decide) (by decide) h14 r14 fun t15 h15 r15 => ?_
  refine srl_ok (d := 14) (a := 11) (by decide) (by decide) (by decide) h15 r15 fun t16 h16 r16 => ?_
  refine tern_ok (d := 11) (a := 12) (b := 13) (by decide) (by decide) (by decide) _ h16 r16 fun t17 h17 r17 => ?_
  refine or_ok (d := 11) (a := 11) (b := 14) (by decide) (by decide) (by decide) h17 r17 fun t18 h18 r18 => ?_
  refine sll_ok (d := 12) (a := 11) (by decide) (by decide) (by decide) h18 r18 fun t19 h19 r19 => ?_
  refine sll_ok (d := 13) (a := 11) (by decide) (by decide) (by decide) h19 r19 fun t20 h20 r20 => ?_
  refine load_ok (d := 4) (o := 64 * 3) (by decide) (kr 3 (by decide)) (kv 3 (by decide) _ cst3) h20 r20 fun t21 h21 r21 => ?_
  refine tern_ok (d := 4) (a := 12) (b := 13) (by decide) (by decide) (by decide) _ h21 r21 fun t22 h22 r22 => ?_
  refine load_ok (d := 15) (o := 64 * 4) (by decide) (kr 4 (by decide)) (kv 4 (by decide) _ cst4) h22 r22 fun t23 h23 r23 => ?_
  refine or_ok (d := 4) (a := 4) (b := 15) (by decide) (by decide) (by decide) h23 r23 fun t24 h24 r24 => ?_
  refine k _ _ h24 r24 (fun n hn => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
  · unfold upd
    simp only [show ¬ n = 4 by omega, show ¬ n = 5 by omega, show ¬ n = 6 by omega, show ¬ n = 7 by omega, show ¬ n = 8 by omega,
      show ¬ n = 9 by omega, show ¬ n = 11 by omega, show ¬ n = 12 by omega, show ¬ n = 13 by omega, show ¬ n = 14 by omega,
      show ¬ n = 15 by omega, show ¬ n = 16 by omega, show ¬ n = 17 by omega, ite_false]
  · exact idx_eq _ hq
  · exact hi_eq _ hq
  · exact negB_eq _ hq

end

/-! ## A column -/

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

/-- Quadword `q` of column `l`: entry `e` of the table at `T`, or `2p` less it if `n` (`tp`, `2p`'s limb). -/
def colV (m : Mem) (T : Addr) (l e : Nat) (n : Bool) (tp : BitVec 64) : BitVec 64 :=
  if l < 8 then m.readW (T + BitVec.ofNat 64 (256 * l + 8 * e)) 64
  else if n then tp - m.readW (T + BitVec.ofNat 64 (256 * l + 8 * e)) 64 else m.readW (T + BitVec.ofNat 64 (256 * l + 8 * e)) 64

/-- The offset of quadword `q`'s store in column `l`'s, from `rcx`. -/
def qOff (l q : Nat) : Nat := dst l + (if q < 4 then 8 * q else 4096 + 8 * (q - 4))

/-- The two stores of a column: the low half of `zmm0` to `rcx + dst l`, the high half 4096 bytes after. -/
theorem stores_ok {l : Nat} {B : Addr} {o : Nat} (ho : o + 4608 < 2 ^ 64) (hcx : s.gpr .rcx = B + BitVec.ofNat 64 o)
    (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 4608) (hd : dst l + 32 ≤ 512) (h : RegsAre s E)
    (k : ∀ t, t.gpr = s.gpr → t.rd = s.rd → t.wr = s.wr → RegsAre t E → Unch B [(o + dst l, 32), (o + 4096 + dst l, 32)] s.mem t.mem →
      (∀ q < 8, word t.mem B (o + qOff l q) = E 0 q) → WP isa (.block is) t P) :
    WP isa (.block (.evStore (at_ .rcx (dst l)) (vreg 0) :: .e5ExtractStore (at_ .rcx (4096 + dst l)) (vreg 0) 1 :: is)) s P := by
  have ea1 : s.ea (at_ .rcx (dst l)) = B + BitVec.ofNat 64 (o + dst l) := by rw [ea_at, hcx, VG.Offset.add_add]
  refine st_ok (v := s.vy (vreg 0)) rfl (by rw [ea1, ← VG.Offset.add_add]; exact sub_in hW (by omega)) ea1 (by omega) h
    fun t1 g1 rd1 wr1 h1 u1 w1 => ?_
  have ea2 : t1.ea (at_ .rcx (4096 + dst l)) = B + BitVec.ofNat 64 (o + 4096 + dst l) := by
    rw [ea_at, g1, hcx, VG.Offset.add_add, Nat.add_assoc]
  refine st_ok (v := t1.vz (vreg 0) 3 ++ t1.vz (vreg 0) 2) rfl
    (by rw [ea2, wr1, show o + 4096 + dst l = o + (4096 + dst l) by omega, ← VG.Offset.add_add]; exact sub_in hW (by omega))
    ea2 (by omega) h1 fun t2 g2 rd2 wr2 h2 u2 w2 => ?_
  refine k t2 (g2.trans g1) (rd2.trans rd1) (wr2.trans wr1) h2 (u1.trans u2) fun q hq => ?_
  unfold qOff
  by_cases e : q < 4
  · rw [ite_eq_left e, ← Nat.add_assoc,
      u2.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega), w1 q e, vy_ext _ _ e]
    exact h 0 (by decide) q hq
  · rw [ite_eq_right e, show o + (dst l + (4096 + 8 * (q - 4))) = o + 4096 + dst l + 8 * (q - 4) by omega, w2 (q - 4) (by omega),
      hi_ext _ _ (by omega), show 4 + (q - 4) = q by omega]
    exact h1 0 (by decide) q hq

theorem dst_lt (l : Nat) : dst l + 32 ≤ 512 ∨ 16 ≤ l := by unfold dst; split <;> omega

/-- Column `l`'s choice, from the tables at `rdx = T`: quadword `q` of `zmm0` is its entry. -/
theorem body_ok {l : Nat} (hl : l < 16) {T : Addr} (hdx : s.gpr .rdx = T)
    (hT : InRegions (s.rd ++ s.wr) T 4096)
    (h : RegsAre s E) {L : Nat → Nat} (hL : ∀ q < 8, L q < 16) (h4 : ∀ q < 8, E 4 q = qI (L q))
    {H : Nat → Bool} (h16 : ∀ q < 8, E 16 q = mask (H q)) {N : Nat → Bool} (h17 : ∀ q < 8, E 17 q = mask (N q))
    (k : ∀ t E', Same s t → RegsAre t E' → (∀ n, 4 ≤ n → E' n = E n) →
      (∀ q < 8, E' 0 q = colV s.mem T l (L q + 16 * (H q).toNat) (N q) (E (18 + (l - 8)) q)) →
      WP isa (.block is) t P) :
    WP isa (.block (colBody l ++ is)) s P := by
  have rT : ∀ c, c + 64 ≤ 256 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (256 * l + c)) 64 := fun c hc => by
    rw [hdx]; exact sub_in hT (by omega)
  have vT : ∀ c, ∀ q < 8, s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (256 * l + c) + BitVec.ofNat 64 (8 * q)) 64 =
      s.mem.readW (T + BitVec.ofNat 64 (256 * l + c + 8 * q)) 64 := fun c q _ => by rw [hdx, VG.Offset.add_add]
  have hk1 := vT 0; have hk2 := vT 64; have hk3 := vT 128; have hk4 := vT 192
  simp only [Nat.add_zero] at hk1
  have r1 := rT 0 (by decide); simp only [Nat.add_zero] at r1
  unfold colBody
  simp only [List.append_assoc]
  refine load_ok (s₀ := s) (d := 0) (by decide) r1 hk1 (Same.refl s) h fun t1 h1 g1 => ?_
  refine load_ok (d := 1) (by decide) (rT 64 (by decide)) hk2 h1 g1 fun t2 h2 g2 => ?_
  refine load_ok (d := 2) (by decide) (rT 128 (by decide)) hk3 h2 g2 fun t3 h3 g3 => ?_
  refine load_ok (d := 3) (by decide) (rT 192 (by decide)) hk4 h3 g3 fun t4 h4' g4 => ?_
  refine perm_ok (d := 0) (b := 1) (by decide) (by decide) hL h4' g4 h4 fun t5 h5 g5 => ?_
  refine perm_ok (d := 2) (b := 3) (by decide) (by decide) hL h5 g5 h4 fun t6 h6 g6 => ?_
  refine tern_ok (d := 0) (a := 2) (b := 16) (by decide) (by decide) (by decide) _ h6 g6 fun t7 h7 g7 => ?_
  by_cases hl8 : l < 8
  · simp only [hl8, ite_true, List.nil_append]
    refine k t7 _ h7 g7 (fun n hn => ?_) fun q hq => ?_
    · simp (disch := omega) only [upd_ne]
    · simp (disch := decide) only [upd_eq, upd_ne]
      rw [perm_val _ _ _ (hL q hq), perm_val2 _ _ _ (hL q hq), h16 q hq, tern_sel, sel_val]
      unfold colV; rw [ite_eq_left hl8]
  · simp only [hl8, ite_false, List.cons_append, List.nil_append]
    refine sub_ok (d := 1) (a := 18 + (l - 8)) (b := 0) (by decide) (by omega) (by decide) h7 g7 fun t8 h8 g8 => ?_
    refine tern_ok (d := 0) (a := 1) (b := 17) (by decide) (by decide) (by decide) _ h8 g8 fun t9 h9 g9 => ?_
    refine k t9 _ h9 g9 (fun n hn => ?_) fun q hq => ?_
    · simp (disch := omega) only [upd_ne]
    · simp (disch := omega) only [upd_eq, upd_ne]
      rw [perm_val _ _ _ (hL q hq), perm_val2 _ _ _ (hL q hq), h16 q hq, tern_sel, sel_val, h17 q hq, tern_sel]
      unfold colV; rw [ite_eq_right hl8]

/-- Column `l`, from the tables at `rdx = T` to the slots at `rcx = B + o`. -/
theorem col_ok {l : Nat} (hl : l < 16) {B T : Addr} {o : Nat} (ho : o + 4608 < 2 ^ 64)
    (hdx : s.gpr .rdx = T) (hcx : s.gpr .rcx = B + BitVec.ofNat 64 o)
    (hT : InRegions (s.rd ++ s.wr) T 4096) (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 4608)
    (h : RegsAre s E) {L : Nat → Nat} (hL : ∀ q < 8, L q < 16) (h4 : ∀ q < 8, E 4 q = qI (L q))
    {H : Nat → Bool} (h16 : ∀ q < 8, E 16 q = mask (H q)) {N : Nat → Bool} (h17 : ∀ q < 8, E 17 q = mask (N q))
    (k : ∀ t E', t.gpr = s.gpr → t.rd = s.rd → t.wr = s.wr → RegsAre t E' → (∀ n, 4 ≤ n → E' n = E n) →
      Unch B [(o + dst l, 32), (o + 4096 + dst l, 32)] s.mem t.mem →
      (∀ q < 8, word t.mem B (o + qOff l q) = colV s.mem T l (L q + 16 * (H q).toNat) (N q) (E (18 + (l - 8)) q)) →
      WP isa (.block is) t P) :
    WP isa (.block (column l ++ is)) s P := by
  have hdl : dst l + 32 ≤ 512 := by unfold dst; split <;> omega
  unfold column
  rw [List.append_assoc]
  refine body_ok hl hdx hT h hL h4 h16 h17 fun t1 E1 s1 g1 e1 v1 => ?_
  simp only [List.cons_append, List.nil_append]
  refine stores_ok ho (by rw [s1.gpr]; exact hcx) (by rw [s1.wr]; exact hW) hdl g1 fun t g rd wr ht u w => ?_
  refine k t E1 (g.trans s1.gpr) (rd.trans s1.rd) (wr.trans s1.wr) ht e1 (by rw [← s1.mem]; exact u) fun q hq => ?_
  rw [w q hq, v1 q hq]

/-- Column `l`, chosen, and the half of its quadwords that `h` names stored at `rcx = B + o`. -/
theorem half_ok {h l : Nat} (hh : h < 2) (hl : l < 16) {B T : Addr} {o : Nat} (ho : o + 256 < 2 ^ 64)
    (hdx : s.gpr .rdx = T) (hcx : s.gpr .rcx = B + BitVec.ofNat 64 o)
    (hT : InRegions (s.rd ++ s.wr) T 4096) (hW : InRegions s.wr (B + BitVec.ofNat 64 (o + 32 * (l % 8))) 32)
    (hE : RegsAre s E) {L : Nat → Nat} (hL : ∀ q < 8, L q < 16) (h4 : ∀ q < 8, E 4 q = qI (L q))
    {H : Nat → Bool} (h16 : ∀ q < 8, E 16 q = mask (H q)) {N : Nat → Bool} (h17 : ∀ q < 8, E 17 q = mask (N q))
    (k : ∀ t E', t.gpr = s.gpr → t.rd = s.rd → t.wr = s.wr → RegsAre t E' → (∀ n, 4 ≤ n → E' n = E n) →
      Unch B [(o + 32 * (l % 8), 32)] s.mem t.mem →
      (∀ j < 4, word t.mem B (o + 32 * (l % 8) + 8 * j) =
        colV s.mem T l (L (4 * h + j) + 16 * (H (4 * h + j)).toNat) (N (4 * h + j)) (E (18 + (l - 8)) (4 * h + j))) →
      WP isa (.block is) t P) :
    WP isa (.block (colHalf h l ++ is)) s P := by
  unfold colHalf
  rw [List.append_assoc]
  refine body_ok hl hdx hT hE hL h4 h16 h17 fun t1 E1 s1 g1 e1 v1 => ?_
  have ea : t1.ea (at_ .rcx (32 * (l % 8))) = B + BitVec.ofNat 64 (o + 32 * (l % 8)) := by
    rw [ea_at, s1.gpr, hcx, VG.Offset.add_add]
  have hW1 : InRegions t1.wr (t1.ea (at_ .rcx (32 * (l % 8)))) 32 := by rw [ea, s1.wr]; exact hW
  have hd : o + 32 * (l % 8) + 32 < 2 ^ 64 := by omega
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · simp only [ite_true, List.cons_append, List.nil_append]
    refine st_ok (v := t1.vy (vreg 0)) rfl hW1 ea hd g1 fun t g rd wr ht u w => ?_
    refine k t E1 (g.trans s1.gpr) (rd.trans s1.rd) (wr.trans s1.wr) ht e1 (by rw [← s1.mem]; exact u) fun j hj => ?_
    rw [w j hj, vy_ext _ _ hj, g1 0 (by decide) j (by omega), v1 j (by omega), Nat.mul_zero, Nat.zero_add]
  · simp only [show (1 : Nat) ≠ 0 by decide, ite_false, List.cons_append, List.nil_append]
    refine st_ok (v := t1.vz (vreg 0) 3 ++ t1.vz (vreg 0) 2) rfl hW1 ea hd g1 fun t g rd wr ht u w => ?_
    refine k t E1 (g.trans s1.gpr) (rd.trans s1.rd) (wr.trans s1.wr) ht e1 (by rw [← s1.mem]; exact u) fun j hj => ?_
    rw [w j hj, hi_ext _ _ hj, g1 0 (by decide) (4 + j) (by omega), v1 (4 + j) (by omega), Nat.mul_one]

end

/-! ## The columns of a pass -/

theorem dst_eq {l : Nat} (hl : l < 16) : dst l = 32 * l := by unfold dst; split <;> omega

theorem Ld_lt (X : BitVec 64) (q : Nat) : Ld X q < 16 := by
  unfold Ld; cases eb X q 0 <;> cases eb X q 1 <;> cases eb X q 2 <;> cases eb X q 3 <;> decide

/-- The entry of quadword `q`. -/
def colEnt (X : BitVec 64) (q : Nat) : Nat := Ld X q + 16 * (eb X q 4).toNat

theorem colV_congr {m m' : Mem} {T : Addr} {l : Nat} (h : ∀ e < 32, m'.readW (T + BitVec.ofNat 64 (256 * l + 8 * e)) 64 =
    m.readW (T + BitVec.ofNat 64 (256 * l + 8 * e)) 64) {e : Nat} (he : e < 32) (n : Bool) (tp : BitVec 64) :
    colV m' T l e n tp = colV m T l e n tp := by
  unfold colV; rw [h e he]

/-- After the first `n` columns of a pass from `s`. -/
structure CK (s : State) (B T : Addr) (o : Nat) (E : Nat → Nat → BitVec 64) (X : BitVec 64) (n : Nat) (t : State) : Prop where
  gpr : t.gpr = s.gpr
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  regs : ∃ E', RegsAre t E' ∧ ∀ m, 4 ≤ m → E' m = E m
  unch : Unch B [(o, 512), (o + 4096, 512)] s.mem t.mem
  w : ∀ l < n, ∀ q < 8, word t.mem B (o + qOff l q) = colV s.mem T l (colEnt X q) (negB X q) (E (18 + (l - 8)) q)

theorem colEnt_lt (X : BitVec 64) (q : Nat) : colEnt X q < 32 := by
  have := Ld_lt X q; unfold colEnt; cases eb X q 4 <;> simp <;> omega

set_option linter.unusedSimpArgs false in
theorem cols_ok {s : State} {B T : Addr} {o : Nat} {E : Nat → Nat → BitVec 64} {X : BitVec 64} (ho : o + 4608 < 2 ^ 64)
    (hdx : s.gpr .rdx = T) (hcx : s.gpr .rcx = B + BitVec.ofNat 64 o)
    (hT : InRegions (s.rd ++ s.wr) T 4096) (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 4608)
    (hTF : ∀ i < 4096, ofs B (T + BitVec.ofNat 64 i) < o ∨ o + 4608 ≤ ofs B (T + BitVec.ofNat 64 i))
    (h : RegsAre s E) (h4 : ∀ q < 8, E 4 q = qI (Ld X q)) (h16 : ∀ q < 8, E 16 q = mask (eb X q 4))
    (h17 : ∀ q < 8, E 17 q = mask (negB X q)) :
    ∀ n ≤ 16, WP isa (.block ((List.range n).flatMap column)) s (CK s B T o E X n)
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, ⟨E, h, fun _ _ => rfl⟩, VG.Proof.Weierstrass.Unch.refl _ _ _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (cols_ok ho hdx hcx hT hW hTF h h4 h16 h17 n (by omega)) fun t ck => ?_
    obtain ⟨E', r', hE'⟩ := ck.regs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_nil (column n)]
    have hdn := dst_eq (show n < 16 by omega)
    refine col_ok (s := t) (E := E') (l := n) (B := B) (T := T) (by omega) ho ((congrFun ck.gpr _).trans hdx)
      ((congrFun ck.gpr _).trans hcx) (by rw [ck.rd, ck.wr]; exact hT) (by rw [ck.wr]; exact hW) r' (fun q _ => Ld_lt X q)
      (fun q hq => (congrFun (hE' 4 (by decide)) q).trans (h4 q hq)) (fun q hq => (congrFun (hE' 16 (by decide)) q).trans (h16 q hq))
      (fun q hq => (congrFun (hE' 17 (by decide)) q).trans (h17 q hq)) fun u E'' g rd wr ru hE'' uu wu => WP.block_nil ?_
    refine ⟨g.trans ck.gpr, rd.trans ck.rd, wr.trans ck.wr, ⟨E'', ru, fun m hm => (hE'' m hm).trans (hE' m hm)⟩,
      (ck.unch.trans uu).cover fun w hw => ?_, fun l hl q hq => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl)
      · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(o, 512), List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(o + 4096, 512), List.mem_cons_of_mem _ List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩
    · have hql : qOff l q + 8 ≤ 4096 + 512 := by unfold qOff; rw [dst_eq (by omega)]; split <;> omega
      by_cases e : l = n
      · subst e
        rw [wu q hq, hE' _ (by omega)]
        refine colV_congr (fun e he => Mem.readW_congr fun i hi => ?_) (colEnt_lt X q) _ _
        rw [VG.Offset.add_add]
        refine ck.unch _ fun w hw => ?_
        have := hTF (256 * l + 8 * e + i) (by omega)
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> (dsimp only; omega)
      · rw [uu.word (fun w hw => ?_) (by omega), ck.w l (by omega) q hq]
        have hdl := dst_eq (show l < 16 by omega)
        unfold qOff at hql ⊢
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> (dsimp only; split <;> omega)

/-! ## A pass -/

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

theorem subi_ok {r : Reg} (h : RegsAre s E)
    (k : ∀ t, (∀ x, t.gpr x = if x = r then s.gpr r - BitVec.ofNat 64 1 else s.gpr x) →
      t.zf = some (s.gpr r - BitVec.ofNat 64 1 == 0#64) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr → RegsAre t E →
      WP isa (.block is) t P) :
    WP isa (.block (.alu .sub r (.imm (BitVec.ofNat 32 1)) :: is)) s P := by
  refine WP.block_cons_iff.2 ⟨_, rfl, k _ (fun x => ?_) rfl rfl rfl rfl h⟩
  rw [RegUpd.gpr_setReg]
  rfl

end

/-- What a pass from `s` leaves. -/
structure PassPost (s : State) (A B T : Addr) (o n : Nat) (E : Nat → Nat → BitVec 64) (t : State) : Prop where
  rbx : t.gpr .rbx = A + BitVec.ofNat 64 6
  rdx : t.gpr .rdx = T + BitVec.ofNat 64 4096
  rcx : t.gpr .rcx = B + BitVec.ofNat 64 (o + 512)
  rax : t.gpr .rax = BitVec.ofNat 64 n - BitVec.ofNat 64 1
  zf : t.zf = some (BitVec.ofNat 64 n - BitVec.ofNat 64 1 == 0#64)
  oth : ∀ r, r ≠ .rbx → r ≠ .rdx → r ≠ .rcx → r ≠ .rax → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  regs : ∃ E', RegsAre t E' ∧ ∀ m, 18 ≤ m → E' m = E m
  unch : Unch B [(o, 512), (o + 4096, 512)] s.mem t.mem
  w : ∀ l < 16, ∀ q < 8, word t.mem B (o + qOff l q) =
    colV s.mem T l (colEnt (s.mem.readW A 64) q) (negB (s.mem.readW A 64) q) (E (18 + (l - 8)) q)

theorem pass_ok {s : State} {E : Nat → Nat → BitVec 64} {A K B T : Addr} {o n : Nat} (ho : o + 4608 < 2 ^ 64)
    (hsi : s.gpr .rbx = A) (hr8 : s.gpr .r8 = K) (hdx : s.gpr .rdx = T) (hcx : s.gpr .rcx = B + BitVec.ofNat 64 o)
    (hax : s.gpr .rax = BitVec.ofNat 64 n)
    (hA : InRegions (s.rd ++ s.wr) A 8) (hKr : InRegions (s.rd ++ s.wr) K 384)
    (hK : ∀ i < 48, s.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (constsLo.getD i 0))
    (hT : InRegions (s.rd ++ s.wr) T 4096) (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 4608)
    (hTF : ∀ i < 4096, ofs B (T + BitVec.ofNat 64 i) < o ∨ o + 4608 ≤ ofs B (T + BitVec.ofNat 64 i))
    (h : RegsAre s E) : WP isa (.block pass) s (PassPost s A B T o n E) := by
  unfold pass
  rw [List.append_assoc]
  refine digits_ok (s₀ := s) hsi hr8 hA hKr hK (Same.refl s) h fun t1 E1 h1 r1 hE1 h4 h16 h17 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cols_ok (s := t1) (B := B) (T := T) ho (by rw [h1.gpr]; exact hdx) (by rw [h1.gpr]; exact hcx)
    (by rw [h1.rd, h1.wr]; exact hT) (by rw [h1.wr]; exact hW) hTF r1 h4 h16 h17 16 (Nat.le_refl _)) fun t2 ck => ?_
  obtain ⟨E2, r2, hE2⟩ := ck.regs
  have g2 : t2.gpr = s.gpr := ck.gpr.trans h1.gpr
  refine addi_ok (c := 4096) (by decide) r2 fun t3 g3 m3 rd3 wr3 r3 => ?_
  refine addi_ok (c := 6) (by decide) r3 fun t4 g4 m4 rd4 wr4 r4 => ?_
  refine addi_ok (c := 512) (by decide) r4 fun t5 g5 m5 rd5 wr5 r5 => ?_
  refine subi_ok r5 fun t6 g6 z6 m6 rd6 wr6 r6 => WP.block_nil ?_
  have G : ∀ x, x ≠ .rbx → x ≠ .rdx → x ≠ .rcx → x ≠ .rax → t6.gpr x = s.gpr x := fun x a b c d => by
    rw [g6, ite_eq_right d, g5, ite_eq_right c, g4, ite_eq_right a, g3, ite_eq_right b, g2]
  have m : t6.mem = t2.mem := m6.trans (m5.trans (m4.trans m3))
  refine ⟨?_, ?_, ?_, ?_, ?_, G, ?_, ?_, ⟨E2, r6, fun m hm => (hE2 m (by omega)).trans (hE1 m hm)⟩, ?_, fun l hl q hq => ?_⟩
  · rw [g6, ite_eq_right (by decide), g5, ite_eq_right (by decide), g4, ite_eq_left rfl, g3, ite_eq_right (by decide), g2, hsi]
  · rw [g6, ite_eq_right (by decide), g5, ite_eq_right (by decide), g4, ite_eq_right (by decide), g3, ite_eq_left rfl, g2, hdx]
  · rw [g6, ite_eq_right (by decide), g5, ite_eq_left rfl, g4, ite_eq_right (by decide), g3, ite_eq_right (by decide), g2, hcx,
      VG.Offset.add_add]
  · rw [g6, ite_eq_left rfl, g5, ite_eq_right (by decide), g4, ite_eq_right (by decide), g3, ite_eq_right (by decide), g2, hax]
  · rw [z6, g5, ite_eq_right (by decide), g4, ite_eq_right (by decide), g3, ite_eq_right (by decide), g2, hax]
  · rw [rd6, rd5, rd4, rd3, ck.rd, h1.rd]
  · rw [wr6, wr5, wr4, wr3, ck.wr, h1.wr]
  · rw [m, ← h1.mem]; exact ck.unch
  · rw [m, ck.w l hl q hq, h1.mem, hE1 _ (by omega)]

/-! ## The eight passes -/

section
variable {s : State} {E : Nat → Nat → BitVec 64} {is : List Instr} {P : State → Prop}

theorem mov_ok {r a : Reg} (h : RegsAre s E)
    (k : ∀ t, (∀ x, t.gpr x = if x = r then s.gpr a else s.gpr x) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      RegsAre t E → WP isa (.block is) t P) :
    WP isa (.block (.mov r (.reg a) :: is)) s P :=
  WP.block_cons_iff.2 ⟨_, rfl, k _ (fun x => RegUpd.gpr_setReg _ _ _ x) rfl rfl rfl h⟩

theorem mov32_ok {r : Reg} {c : Nat} (hc : (BitVec.ofNat 32 c).setWidth 64 = BitVec.ofNat 64 c) (h : RegsAre s E)
    (k : ∀ t, (∀ x, t.gpr x = if x = r then BitVec.ofNat 64 c else s.gpr x) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      RegsAre t E → WP isa (.block is) t P) :
    WP isa (.block (.mov32 r (.imm (BitVec.ofNat 32 c)) :: is)) s P :=
  WP.block_cons_iff.2 ⟨_, rfl, k _ (fun x => by
    show (s.setReg r ((BitVec.ofNat 32 c).setWidth 64)).gpr x = _; rw [RegUpd.gpr_setReg, hc]) rfl rfl rfl h⟩

end

/-- `2p`'s limb `j`, as the code holds it in `zmm(18 + j)`. -/
def tpv (p j : Nat) : BitVec 64 := BitVec.ofNat 64 ((twoP p).getD j 0)

theorem constsLo_len : constsLo.length = 48 := by decide

theorem consts_lo (p : Nat) {i : Nat} (hi : i < 48) : (consts p).getD i 0 = constsLo.getD i 0 := by
  rw [consts_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [constsLo_len]; exact hi),
    ← List.getD_eq_getElem?_getD]

theorem getD_flatMap_rep : ∀ (l : List Nat) (j q : Nat), q < 8 →
    (l.flatMap (List.replicate 8)).getD (8 * j + q) 0 = l.getD j 0
  | [], j, q, _ => by simp
  | a :: l, 0, q, hq => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, ite_eq_left (by omega : 8 * 0 + q < 8)]
    rfl
  | a :: l, j + 1, q, hq => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_replicate,
      show 8 * (j + 1) + q - 8 = 8 * j + q by omega, ← List.getD_eq_getElem?_getD, getD_flatMap_rep l j q hq]
    simp

theorem consts_hi (p : Nat) {j q : Nat} (hj : j < 8) (hq : q < 8) : (consts p).getD (48 + 8 * j + q) 0 = (twoP p).getD j 0 := by
  rw [consts_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [constsLo_len]; omega), constsLo_len,
    show 48 + 8 * j + q - 48 = 8 * j + q by omega, ← List.getD_eq_getElem?_getD]
  exact getD_flatMap_rep _ j q hq

theorem readW_unch {B : Addr} {o : Nat} {m m' : Mem} (h : Unch B [(o, 8192)] m m') {a : Addr}
    (ha : ∀ i < 8, ofs B (a + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (a + BitVec.ofNat 64 i)) :
    m'.readW a 64 = m.readW a 64 :=
  (Mem.readW_congr fun i hi => (h _ fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact ha i hi).symm).symm

theorem ofNat_add_ofNat (x : Addr) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- After `8 - m` of the eight passes from `s₀`. -/
structure LInv (s₀ : State) (A B T : Addr) (o : Nat) (E : Nat → Nat → BitVec 64) (m : Nat) (t : State) : Prop where
  rbx : t.gpr .rbx = A + BitVec.ofNat 64 (6 * (8 - m))
  rdx : t.gpr .rdx = T + BitVec.ofNat 64 (4096 * (8 - m))
  rcx : t.gpr .rcx = B + BitVec.ofNat 64 (o + 512 * (8 - m))
  rax : t.gpr .rax = BitVec.ofNat 64 m
  oth : ∀ r, r ≠ .rbx → r ≠ .rdx → r ≠ .rcx → r ≠ .rax → t.gpr r = s₀.gpr r
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  regs : ∃ E', RegsAre t E' ∧ ∀ n, 18 ≤ n → E' n = E n
  unch : Unch B [(o, 8192)] s₀.mem t.mem
  w : ∀ c < 8 - m, ∀ l < 16, ∀ q < 8, word t.mem B (o + 512 * c + qOff l q) =
    colV s₀.mem (T + BitVec.ofNat 64 (4096 * c)) l (colEnt (s₀.mem.readW (A + BitVec.ofNat 64 (6 * c)) 64) q)
      (negB (s₀.mem.readW (A + BitVec.ofNat 64 (6 * c)) 64) q) (E (18 + (l - 8)) q)

theorem qOff_lt {l q : Nat} (hl : l < 16) (hq : q < 8) :
    qOff l q + 8 ≤ 512 ∨ (4096 ≤ qOff l q ∧ qOff l q + 8 ≤ 4608) := by
  unfold qOff; rw [dst_eq hl]; split <;> omega

theorem loop_step {s₀ : State} {E : Nat → Nat → BitVec 64} {A K B T : Addr} {o : Nat} (ho : o + 8192 < 2 ^ 64)
    (hr8 : s₀.gpr .r8 = K) (hA : InRegions (s₀.rd ++ s₀.wr) A 50) (hKr : InRegions (s₀.rd ++ s₀.wr) K 384)
    (hK : ∀ i < 48, s₀.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (constsLo.getD i 0))
    (hT : InRegions (s₀.rd ++ s₀.wr) T 32768) (hW : InRegions s₀.wr (B + BitVec.ofNat 64 o) 8192)
    (hTF : ∀ i < 32768, ofs B (T + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (T + BitVec.ofNat 64 i))
    (hKF : ∀ i < 384, ofs B (K + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (K + BitVec.ofNat 64 i))
    (hAF : ∀ i < 50, ofs B (A + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (A + BitVec.ofNat 64 i))
    {m : Nat} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) {t : State} (I : LInv s₀ A B T o E m t) :
    WP isa (.block pass) t (fun u => (isa.eval .ne u = some false ∧ LInv s₀ A B T o E 0 u) ∨
      (isa.eval .ne u = some true ∧ ∃ m' < m, 1 ≤ m' ∧ m' ≤ 8 ∧ LInv s₀ A B T o E m' u)) := by
  obtain ⟨E', hR, hE'⟩ := I.regs
  have hc : 8 - m < 8 := by omega
  have hsrc : ∀ x, (∀ i < 8, ofs B (x + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (x + BitVec.ofNat 64 i)) →
      t.mem.readW x 64 = s₀.mem.readW x 64 := fun x hx => readW_unch I.unch hx
  refine WP.mono (pass_ok (s := t) (E := E') (A := A + BitVec.ofNat 64 (6 * (8 - m))) (K := K)
    (B := B) (T := T + BitVec.ofNat 64 (4096 * (8 - m))) (o := o + 512 * (8 - m)) (n := m) (by omega)
    I.rbx (by rw [I.oth _ (by decide) (by decide) (by decide) (by decide)]; exact hr8) I.rdx I.rcx I.rax
    (by rw [I.rd, I.wr]; exact sub_in hA (by omega)) (by rw [I.rd, I.wr]; exact hKr)
    (fun i hi => by
      rw [hsrc _ (fun k hk => by rw [ofNat_add_ofNat]; exact hKF _ (by omega)), hK i hi])
    (by rw [I.rd, I.wr]; exact sub_in hT (by omega))
    (by rw [I.wr, ← ofNat_add_ofNat]; exact sub_in hW (by omega))
    (fun i hi => by rw [ofNat_add_ofNat]; have := hTF _ (show 4096 * (8 - m) + i < 32768 by omega); omega)
    hR) fun u P => ?_
  have hX : t.mem.readW (A + BitVec.ofNat 64 (6 * (8 - m))) 64 = s₀.mem.readW (A + BitVec.ofNat 64 (6 * (8 - m))) 64 :=
    hsrc _ fun k hk => by rw [ofNat_add_ofNat]; exact hAF _ (by omega)
  have hU : Unch B [(o, 8192)] s₀.mem u.mem :=
    (I.unch.trans P.unch).cover fun w hw => ⟨(o, 8192), List.mem_singleton_self _, by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega⟩
  have hI : LInv s₀ A B T o E (m - 1) u := {
    rbx := by rw [P.rbx, ofNat_add_ofNat]; congr 2; omega
    rdx := by rw [P.rdx, ofNat_add_ofNat]; congr 2; omega
    rcx := by rw [P.rcx]; congr 2; omega
    rax := by
      rw [P.rax]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    oth := fun r h1 h2 h3 h4 => (P.oth r h1 h2 h3 h4).trans (I.oth r h1 h2 h3 h4)
    rd := P.rd.trans I.rd
    wr := P.wr.trans I.wr
    regs := by
      obtain ⟨E2, h2, hE2⟩ := P.regs
      exact ⟨E2, h2, fun n hn => (hE2 n hn).trans (hE' n hn)⟩
    unch := hU
    w := fun c hc' l hl q hq => by
      by_cases hcm : c < 8 - m
      · rw [P.unch.word (fun w hw => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            have := qOff_lt hl hq
            rcases hw with rfl | rfl <;> dsimp only <;> omega) (by have := qOff_lt hl hq; omega)]
        exact I.w c hcm l hl q hq
      · obtain rfl : c = 8 - m := by omega
        rw [show o + 512 * (8 - m) + qOff l q = o + 512 * (8 - m) + qOff l q from rfl, P.w l hl q hq, hX,
          hE' _ (by omega)]
        refine colV_congr (fun e he => hsrc _ fun k hk => ?_) (colEnt_lt _ _) _ _
        rw [ofNat_add_ofNat, ofNat_add_ofNat]
        exact hTF _ (by omega) }
  by_cases h1 : m = 1
  · subst h1
    refine Or.inl ⟨?_, hI⟩
    show u.zf.map (!·) = some false
    rw [P.zf]; rfl
  · refine Or.inr ⟨?_, m - 1, by omega, by omega, by omega, hI⟩
    show u.zf.map (!·) = some true
    rw [P.zf, ← hI.rax.symm.trans P.rax]
    have : (BitVec.ofNat 64 (m - 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; omega
    rw [this]; rfl

theorem loop_ok {s₀ : State} {E : Nat → Nat → BitVec 64} {A K B T : Addr} {o : Nat} (ho : o + 8192 < 2 ^ 64)
    (hr8 : s₀.gpr .r8 = K) (hA : InRegions (s₀.rd ++ s₀.wr) A 50) (hKr : InRegions (s₀.rd ++ s₀.wr) K 384)
    (hK : ∀ i < 48, s₀.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (constsLo.getD i 0))
    (hT : InRegions (s₀.rd ++ s₀.wr) T 32768) (hW : InRegions s₀.wr (B + BitVec.ofNat 64 o) 8192)
    (hTF : ∀ i < 32768, ofs B (T + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (T + BitVec.ofNat 64 i))
    (hKF : ∀ i < 384, ofs B (K + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (K + BitVec.ofNat 64 i))
    (hAF : ∀ i < 50, ofs B (A + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (A + BitVec.ofNat 64 i))
    {t : State} (I : LInv s₀ A B T o E 8 t) :
    WP isa (.loop (.block pass) .ne) t (LInv s₀ A B T o E 0) :=
  WP.loop (fun m u => 1 ≤ m ∧ m ≤ 8 ∧ LInv s₀ A B T o E m u)
    (fun _ _ ⟨h1, h8, hI⟩ => WP.mono (loop_step ho hr8 hA hKr hK hT hW hTF hKF hAF h1 h8 hI) fun _ h => by
      rcases h with h | ⟨hc, m', hm, h1', h8', hI'⟩
      · exact Or.inl h
      · exact Or.inr ⟨hc, m', hm, h1', h8', hI'⟩)
    8 t ⟨by decide, by decide, I⟩

/-- What the selection leaves, from `s`: the 64 leaves' entries in the slots, signed. -/
structure SelPost (s : State) (A B T : Addr) (o p : Nat) (t : State) : Prop where
  gpr : ∀ r, r ≠ .rbx → r ≠ .rdx → r ≠ .rcx → r ≠ .rax → r ≠ .r8 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  unch : Unch B [(o, 8192)] s.mem t.mem
  w : ∀ c < 8, ∀ l < 16, ∀ q < 8, word t.mem B (o + 512 * c + qOff l q) =
    colV s.mem (T + BitVec.ofNat 64 (4096 * c)) l (colEnt (s.mem.readW (A + BitVec.ofNat 64 (6 * c)) 64) q)
      (negB (s.mem.readW (A + BitVec.ofNat 64 (6 * c)) 64) q) (tpv p (l - 8))

theorem sel_ok {s : State} {al pS bOff p : Nat} {D T K B : Addr} {o : Nat} (ho : o + 8192 < 2 ^ 64)
    (hbo : (BitVec.ofNat 32 bOff).signExtend 64 = BitVec.ofNat 64 bOff)
    (hpo : (BitVec.ofNat 32 (poff al pS)).signExtend 64 = BitVec.ofNat 64 (poff al pS))
    (hdi : s.gpr .rdi = D) (hdx : s.gpr .rdx = T) (hK0 : T + BitVec.ofNat 64 tablesSize = K)
    (hcx : D + BitVec.ofNat 64 (poff al pS) = B + BitVec.ofNat 64 o)
    (hA : InRegions (s.rd ++ s.wr) (D + BitVec.ofNat 64 bOff) 50) (hKr : InRegions (s.rd ++ s.wr) K 896)
    (hC : ∀ i < 112, s.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 ((consts p).getD i 0))
    (hT : InRegions (s.rd ++ s.wr) T 32768) (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 8192)
    (hTF : ∀ i < 32768, ofs B (T + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (T + BitVec.ofNat 64 i))
    (hKF : ∀ i < 896, ofs B (K + BitVec.ofNat 64 i) < o ∨ o + 8192 ≤ ofs B (K + BitVec.ofNat 64 i))
    (hAF : ∀ i < 50, ofs B (D + BitVec.ofNat 64 bOff + BitVec.ofNat 64 i) < o ∨
      o + 8192 ≤ ofs B (D + BitVec.ofNat 64 bOff + BitVec.ofNat 64 i)) :
    WP isa (selCode al pS bOff) s (SelPost s (D + BitVec.ofNat 64 bOff) B T o p) := by
  have h : RegsAre s (fun n q => Q s (vreg n) q) := fun _ _ _ _ => rfl
  unfold selCode
  refine WP.seq ?_
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine mov_ok h fun t1 g1 m1 rd1 wr1 r1 => ?_
  refine addi_ok (c := tablesSize) (by decide) r1 fun t2 g2 m2 rd2 wr2 r2 => ?_
  have kK : t2.gpr .r8 = K := by simp only [g2, g1, ↓reduceIte, hdx, hK0]
  have hL : ∀ j < 8, InRegions (t2.rd ++ t2.wr) (t2.gpr .r8 + BitVec.ofNat 64 (TWOP j)) 64 ∧
      ∀ q < 8, t2.mem.readW (t2.gpr .r8 + BitVec.ofNat 64 (TWOP j) + BitVec.ofNat 64 (8 * q)) 64 =
        (fun _ => tpv p j) q := fun j hj =>
    ⟨by rw [kK, rd2, rd1, wr2, wr1]; exact sub_in hKr (by unfold TWOP; omega), fun q hq => by
      rw [kK, m2, m1, ofNat_add_ofNat, show TWOP j + 8 * q = 8 * (48 + 8 * j + q) by unfold TWOP; omega,
        hC _ (by omega), consts_hi p hj hq]; rfl⟩
  refine load_ok (by decide) (hL 0 (by decide)).1 (hL 0 (by decide)).2 (Same.refl t2) r2 fun t3 h3 r3 => ?_
  refine load_ok (by decide) (hL 1 (by decide)).1 (hL 1 (by decide)).2 h3 r3 fun t4 h4 r4 => ?_
  refine load_ok (by decide) (hL 2 (by decide)).1 (hL 2 (by decide)).2 h4 r4 fun t5 h5 r5 => ?_
  refine load_ok (by decide) (hL 3 (by decide)).1 (hL 3 (by decide)).2 h5 r5 fun t6 h6 r6 => ?_
  refine load_ok (by decide) (hL 4 (by decide)).1 (hL 4 (by decide)).2 h6 r6 fun t7 h7 r7 => ?_
  refine load_ok (by decide) (hL 5 (by decide)).1 (hL 5 (by decide)).2 h7 r7 fun t8 h8 r8 => ?_
  refine load_ok (by decide) (hL 6 (by decide)).1 (hL 6 (by decide)).2 h8 r8 fun t9 h9 r9 => ?_
  refine load_ok (by decide) (hL 7 (by decide)).1 (hL 7 (by decide)).2 h9 r9 fun t10 h10 r10 => ?_
  refine mov_ok r10 fun t11 g11 m11 rd11 wr11 r11 => ?_
  refine addi_ok hbo r11 fun t12 g12 m12 rd12 wr12 r12 => ?_
  refine mov_ok r12 fun t13 g13 m13 rd13 wr13 r13 => ?_
  refine addi_ok hpo r13 fun t14 g14 m14 rd14 wr14 r14 => ?_
  refine mov32_ok (c := 8) (by decide) r14 fun t15 g15 m15 rd15 wr15 r15 => ?_
  refine WP.block_nil ?_
  have gx : ∀ r, t15.gpr r = if r = .rax then BitVec.ofNat 64 8 else if r = .rcx then B + BitVec.ofNat 64 o
      else if r = .rbx then D + BitVec.ofNat 64 bOff else if r = .r8 then K else s.gpr r := by
    intro r; simp only [g15, g14, g13, g12, g11, h10.gpr, g2, g1]
    cases r <;> simp [hdi, hdx, hK0, hcx]
  have mt : t15.mem = s.mem := by rw [m15, m14, m13, m12, m11, h10.mem, m2, m1]
  have rdt : t15.rd = s.rd := by rw [rd15, rd14, rd13, rd12, rd11, h10.rd, rd2, rd1]
  have wrt : t15.wr = s.wr := by rw [wr15, wr14, wr13, wr12, wr11, h10.wr, wr2, wr1]
  have hKr' : InRegions (s.rd ++ s.wr) K 384 := by
    have := sub_in (o := 0) (k := 384) hKr (by omega); simpa using this
  refine WP.mono (loop_ok (s₀ := t15) (A := D + BitVec.ofNat 64 bOff) (K := K) (B := B) (T := T) (o := o) ho
    (by rw [gx]; rfl) (by rw [rdt, wrt]; exact hA) (by rw [rdt, wrt]; exact hKr')
    (fun i hi => by rw [mt, hC i (by omega), consts_lo p hi]) (by rw [rdt, wrt]; exact hT) (by rw [wrt]; exact hW)
    hTF (fun i hi => hKF i (by omega)) hAF
    { rbx := by rw [gx]; simp
      rdx := by rw [gx]; simp [hdx]
      rcx := by rw [gx]; simp
      rax := by rw [gx]; simp
      oth := fun _ _ _ _ _ => rfl
      rd := rfl
      wr := rfl
      regs := ⟨_, r15, fun _ _ => rfl⟩
      unch := Unch.refl _ _ _
      w := fun c hc => absurd hc (by omega) }) fun u hu => ?_
  refine ⟨fun r h1 h2 h3 h4 h5 => by rw [hu.oth r h1 h2 h3 h4, gx]; simp [h1, h3, h4, h5], hu.rd.trans rdt,
    hu.wr.trans wrt, mt ▸ hu.unch, fun c hc l hl q hq => ?_⟩
  rw [hu.w c (by omega) l hl q hq, mt]
  by_cases hl8 : l < 8
  · unfold colV; simp only [hl8, ↓reduceIte]
  · obtain ⟨j, rfl⟩ : ∃ j, l = 8 + j := ⟨l - 8, by omega⟩
    have hj : j < 8 := by omega
    simp only [Nat.add_sub_cancel_left]
    refine congrArg (colV _ _ _ _ _) ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## One input of the comb step (`selItem`) -/

theorem colV_lo {m : Mem} {T : Addr} {l e : Nat} (hl : l < 8) (n : Bool) (tp tp' : BitVec 64) :
    colV m T l e n tp = colV m T l e n tp' := by
  unfold colV; rw [ite_eq_left hl, ite_eq_left hl]

/-- After the first `n` columns of coordinate `a` (`x` or `y`) of a leaf in half `h` of the quadwords, from `s`. -/
structure CKH (s : State) (B T : Addr) (o p : Nat) (E : Nat → Nat → BitVec 64) (X : BitVec 64) (h a n : Nat) (t : State) :
    Prop where
  gpr : t.gpr = s.gpr
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  regs : ∃ E', RegsAre t E' ∧ ∀ m, 4 ≤ m → E' m = E m
  unch : Unch B [(o, 256)] s.mem t.mem
  w : ∀ j < n, ∀ k < 4, word t.mem B (o + 32 * j + 8 * k) =
    colV s.mem T (8 * a + j) (colEnt X (4 * h + k)) (negB X (4 * h + k)) (tpv p j)

set_option linter.unusedSimpArgs false in
theorem halves_ok {s : State} {B T : Addr} {o p : Nat} {E : Nat → Nat → BitVec 64} {X : BitVec 64} {h a : Nat}
    (hh : h < 2) (ha : a < 2) (ho : o + 256 < 2 ^ 64)
    (hdx : s.gpr .rdx = T) (hcx : s.gpr .rcx = B + BitVec.ofNat 64 o)
    (hT : InRegions (s.rd ++ s.wr) T 4096) (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 256)
    (hTF : ∀ i < 4096, ofs B (T + BitVec.ofNat 64 i) < o ∨ o + 256 ≤ ofs B (T + BitVec.ofNat 64 i))
    (hE : RegsAre s E) (h4 : ∀ q < 8, E 4 q = qI (Ld X q)) (h16 : ∀ q < 8, E 16 q = mask (eb X q 4))
    (h17 : ∀ q < 8, E 17 q = mask (negB X q)) (h18 : a = 1 → ∀ j < 8, ∀ q < 8, E (18 + j) q = tpv p j) :
    ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap fun j => colHalf h (8 * a + j))) s (CKH s B T o p E X h a n)
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, ⟨E, hE, fun _ _ => rfl⟩, VG.Proof.Weierstrass.Unch.refl _ _ _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (halves_ok hh ha ho hdx hcx hT hW hTF hE h4 h16 h17 h18 n (by omega)) fun t ck => ?_
    obtain ⟨E', r', hE'⟩ := ck.regs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_nil (colHalf h (8 * a + n))]
    have hm : (8 * a + n) % 8 = n := by omega
    refine half_ok (s := t) (E := E') (h := h) (l := 8 * a + n) (B := B) (T := T) hh (by omega) ho
      ((congrFun ck.gpr _).trans hdx) ((congrFun ck.gpr _).trans hcx) (by rw [ck.rd, ck.wr]; exact hT)
      (by rw [ck.wr, hm, ← VG.Offset.add_add]; exact sub_in hW (by omega)) r' (fun q _ => Ld_lt X q)
      (fun q hq => (congrFun (hE' 4 (by decide)) q).trans (h4 q hq))
      (fun q hq => (congrFun (hE' 16 (by decide)) q).trans (h16 q hq))
      (fun q hq => (congrFun (hE' 17 (by decide)) q).trans (h17 q hq)) fun u E'' g rd wr ru hE'' uu wu => WP.block_nil ?_
    rw [hm] at uu wu
    refine ⟨g.trans ck.gpr, rd.trans ck.rd, wr.trans ck.wr, ⟨E'', ru, fun m hm => (hE'' m hm).trans (hE' m hm)⟩,
      (ck.unch.trans uu).cover fun w hw => ?_, fun j hj k hk => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(o, 256), List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩
    · by_cases e : j = n
      · subst e
        rw [wu k hk, hE' _ (by omega),
          ← show colEnt X (4 * h + k) = Ld X (4 * h + k) + 16 * (eb X (4 * h + k) 4).toNat from rfl]
        have hq : 4 * h + k < 8 := by omega
        rw [colV_congr (m := s.mem) (m' := t.mem) (fun e he => Mem.readW_congr fun i hi => ?_) (colEnt_lt X _) _ _]
        · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
          · exact colV_lo (by omega) _ _ _
          · rw [show 8 * 1 + j - 8 = j by omega, h18 rfl j (by omega) _ hq]
        · rw [VG.Offset.add_add]
          refine ck.unch _ fun w hw => ?_
          have := hTF (256 * (8 * a + j) + 8 * e + i) (by omega)
          simp only [List.mem_singleton] at hw
          subst hw; dsimp only; omega
      · rw [uu.word (fun w hw => ?_) (by omega), ck.w j (by omega) k hk]
        simp only [List.mem_singleton] at hw
        subst hw; dsimp only; omega

/-- What an input's selection from `s` leaves: words `4 h + k` of column `8 a + j` of its table, in its slot. -/
structure ItemPost (s : State) (X : BitVec 64) (B T : Addr) (o p h a : Nat) (t : State) : Prop where
  gpr : ∀ r, r ≠ .rbx → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  unch : Unch B [(o, 256)] s.mem t.mem
  w : ∀ j < 8, ∀ k < 4, word t.mem B (o + 32 * j + 8 * k) =
    colV s.mem T (8 * a + j) (colEnt X (4 * h + k)) (negB X (4 * h + k)) (tpv p j)

theorem imm4096 : ∀ c < 8, (BitVec.ofNat 32 (4096 * c)).signExtend 64 = BitVec.ofNat 64 (4096 * c) := by decide

theorem imm6 : ∀ c < 8, (BitVec.ofNat 32 (6 * c)).signExtend 64 = BitVec.ofNat 64 (6 * c) := by decide

set_option linter.unusedSimpArgs false in
theorem item_ok {s : State} {al pS p v sl c h a : Nat} {D S0 T K B : Addr} {o : Nat} (ho : o + 256 < 2 ^ 64)
    (hc : v / 2 % 8 = c) (hh : v / 2 / 8 = h) (ha : v % 2 = a) (hv : v < 32)
    (hpo : (BitVec.ofNat 32 (poff al (pS + 8 * sl))).signExtend 64 = BitVec.ofNat 64 (poff al (pS + 8 * sl)))
    (hdi : s.gpr .rdi = D) (hsb : s.gpr .r11 = S0) (h9 : s.gpr .r9 = T) (hK0 : T + BitVec.ofNat 64 tablesSize = K)
    (hcx : D + BitVec.ofNat 64 (poff al (pS + 8 * sl)) = B + BitVec.ofNat 64 o)
    (hA : InRegions (s.rd ++ s.wr) (S0 + BitVec.ofNat 64 (6 * c)) 8) (hKr : InRegions (s.rd ++ s.wr) K 896)
    (hC : ∀ i < 112, s.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 ((consts p).getD i 0))
    (hT : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (4096 * c)) 4096) (hW : InRegions s.wr (B + BitVec.ofNat 64 o) 256)
    (hTF : ∀ i < 4096, ofs B (T + BitVec.ofNat 64 (4096 * c) + BitVec.ofNat 64 i) < o ∨
      o + 256 ≤ ofs B (T + BitVec.ofNat 64 (4096 * c) + BitVec.ofNat 64 i)) :
    WP isa (.block (selItem al pS v sl)) s
      (ItemPost s (s.mem.readW (S0 + BitVec.ofNat 64 (6 * c)) 64) B (T + BitVec.ofNat 64 (4096 * c)) o p h a) := by
  have hE : RegsAre s (fun n q => Q s (vreg n) q) := fun _ _ _ _ => rfl
  have hc8 : c < 8 := by omega
  have hh2 : h < 2 := by omega
  have ha2 : a < 2 := by omega
  unfold selItem selPtrs selBody
  simp only [hc, hh, ha]
  simp only [List.cons_append, List.append_assoc]
  refine mov_ok hE fun t1 g1 m1 rd1 wr1 r1 => ?_
  refine addi_ok (c := tablesSize) (by decide) r1 fun t2 g2 m2 rd2 wr2 r2 => ?_
  refine mov_ok r2 fun t3 g3 m3 rd3 wr3 r3 => ?_
  refine addi_ok (imm4096 c hc8) r3 fun t4 g4 m4 rd4 wr4 r4 => ?_
  refine mov_ok r4 fun t5 g5 m5 rd5 wr5 r5 => ?_
  refine addi_ok (imm6 c hc8) r5 fun t6 g6 m6 rd6 wr6 r6 => ?_
  refine mov_ok r6 fun t7 g7 m7 rd7 wr7 r7 => ?_
  refine addi_ok hpo r7 fun t8 g8 m8 rd8 wr8 r8 => ?_
  have gx : ∀ r, t8.gpr r = if r = .rcx then B + BitVec.ofNat 64 o else if r = .rbx then S0 + BitVec.ofNat 64 (6 * c)
      else if r = .rdx then T + BitVec.ofNat 64 (4096 * c) else if r = .r8 then K else s.gpr r := by
    intro r; simp only [g8, g7, g6, g5, g4, g3, g2, g1]
    cases r <;> simp [hdi, hsb, h9, hK0, hcx]
  have mt : t8.mem = s.mem := by rw [m8, m7, m6, m5, m4, m3, m2, m1]
  have rdt : t8.rd = s.rd := by rw [rd8, rd7, rd6, rd5, rd4, rd3, rd2, rd1]
  have wrt : t8.wr = s.wr := by rw [wr8, wr7, wr6, wr5, wr4, wr3, wr2, wr1]
  have hKr' : InRegions (t8.rd ++ t8.wr) K 384 := by
    have := sub_in (o := 0) (k := 384) hKr (by omega); rw [rdt, wrt]; simpa using this
  refine digits_ok (s₀ := t8) (A := S0 + BitVec.ofNat 64 (6 * c)) (K := K) (by rw [gx]; simp) (by rw [gx]; simp)
    (by rw [rdt, wrt]; exact hA) hKr' (fun i hi => by rw [mt, hC i (by omega), consts_lo p hi]) (Same.refl t8) r8
    fun t9 E9 s9 r9 hE9 h4 h16 h17 => ?_
  rw [mt] at h4 h16 h17
  -- the rest from `t10`, with `2p` in `zmm18`–`zmm25` for `y`
  suffices H : ∀ t10 E10, Same t8 t10 → RegsAre t10 E10 → (∀ n, 4 ≤ n → n < 18 → E10 n = E9 n) →
      (a = 1 → ∀ j < 8, ∀ q < 8, E10 (18 + j) q = tpv p j) →
      WP isa (.block ((List.range 8).flatMap fun j => colHalf h (8 * a + j))) t10
        (ItemPost s (s.mem.readW (S0 + BitVec.ofNat 64 (6 * c)) 64) B (T + BitVec.ofNat 64 (4096 * c)) o p h a) by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · simp only [ite_true, List.nil_append]
      exact H t9 E9 s9 r9 (fun _ _ _ => rfl) (fun e => absurd e (by decide))
    · simp only [show (1 : Nat) ≠ 0 by decide, ite_false, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
      have kK : t9.gpr .r8 = K := by rw [s9.gpr, gx]; simp
      have hL : ∀ j < 8, InRegions (t9.rd ++ t9.wr) (t9.gpr .r8 + BitVec.ofNat 64 (TWOP j)) 64 ∧
          ∀ q < 8, t9.mem.readW (t9.gpr .r8 + BitVec.ofNat 64 (TWOP j) + BitVec.ofNat 64 (8 * q)) 64 =
            (fun _ => tpv p j) q := fun j hj =>
        ⟨by rw [kK, s9.rd, s9.wr, rdt, wrt]; exact sub_in hKr (by unfold TWOP; omega), fun q hq => by
          rw [kK, s9.mem, mt, ofNat_add_ofNat, show TWOP j + 8 * q = 8 * (48 + 8 * j + q) by unfold TWOP; omega,
            hC _ (by omega), consts_hi p hj hq]; rfl⟩
      refine load_ok (by decide) (hL 0 (by decide)).1 (hL 0 (by decide)).2 (Same.refl t9) r9 fun u1 k1 q1 => ?_
      refine load_ok (by decide) (hL 1 (by decide)).1 (hL 1 (by decide)).2 k1 q1 fun u2 k2 q2 => ?_
      refine load_ok (by decide) (hL 2 (by decide)).1 (hL 2 (by decide)).2 k2 q2 fun u3 k3 q3 => ?_
      refine load_ok (by decide) (hL 3 (by decide)).1 (hL 3 (by decide)).2 k3 q3 fun u4 k4 q4 => ?_
      refine load_ok (by decide) (hL 4 (by decide)).1 (hL 4 (by decide)).2 k4 q4 fun u5 k5 q5 => ?_
      refine load_ok (by decide) (hL 5 (by decide)).1 (hL 5 (by decide)).2 k5 q5 fun u6 k6 q6 => ?_
      refine load_ok (by decide) (hL 6 (by decide)).1 (hL 6 (by decide)).2 k6 q6 fun u7 k7 q7 => ?_
      refine load_ok (by decide) (hL 7 (by decide)).1 (hL 7 (by decide)).2 k7 q7 fun u8 k8 q8 => ?_
      refine H u8 _ ⟨k8.gpr.trans s9.gpr, k8.mem.trans s9.mem, k8.rd.trans s9.rd, k8.wr.trans s9.wr⟩ q8
        (fun n h1 h2 => ?_) (fun _ j hj q hq => ?_)
      · simp (disch := omega) only [upd_ne]
      · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [upd_eq, upd_ne]
  intro t10 E10 s10 r10 e10 h18
  refine WP.mono (halves_ok (s := t10) (B := B) (T := T + BitVec.ofNat 64 (4096 * c)) (o := o) (p := p) (X :=
      s.mem.readW (S0 + BitVec.ofNat 64 (6 * c)) 64) hh2 ha2 ho
    (by rw [s10.gpr, gx]; simp) (by rw [s10.gpr, gx]; simp) (by rw [s10.rd, s10.wr, rdt, wrt]; exact hT)
    (by rw [s10.wr, wrt]; exact hW) hTF r10 (fun q hq => (congrFun (e10 4 (by decide) (by decide)) q).trans (h4 q hq))
    (fun q hq => (congrFun (e10 16 (by decide) (by decide)) q).trans (h16 q hq))
    (fun q hq => (congrFun (e10 17 (by decide) (by decide)) q).trans (h17 q hq)) h18 8 (Nat.le_refl _)) fun u ck => ?_
  refine ⟨fun r a1 a2 a3 a4 => ?_, ?_, ?_, ?_, fun j hj k hk => ?_⟩
  · rw [congrFun ck.gpr r, congrFun s10.gpr r, gx]; simp [a1, a2, a3, a4]
  · rw [ck.rd, s10.rd, rdt]
  · rw [ck.wr, s10.wr, wrt]
  · have := ck.unch; rwa [s10.mem, mt] at this
  · rw [ck.w j hj k hk, s10.mem, mt]

end VG.Proof.Fe48.X86_64.P384.CombSel
