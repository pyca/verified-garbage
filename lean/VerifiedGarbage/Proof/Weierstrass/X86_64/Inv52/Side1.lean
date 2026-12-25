module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Slots
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Step
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# The P-384 IFMA inversion on x86-64: the scalar side work of a pass

`f_0⁻¹` by Newton's steps (`newton_ok`), and `γ` (`gam_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-- What a scalar block keeps: the vector and mask registers, the regions. -/
def VFr (s s' : State) : Prop :=
  s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi ∧ s'.ymmH = s.ymmH ∧ s'.kreg = s.kreg ∧ s'.rd = s.rd ∧ s'.wr = s.wr

theorem VFr.vy {s s' : State} (h : VFr s s') (r : VReg) : s'.vy r = s.vy r := by
  obtain ⟨h1, h2, h3, -⟩ := h
  cases r <;> simp only [State.vy, State.ymm, h1, h2, h3]

/-- One Newton step: `x (2 - f x)`. -/
def nstep (f x : BitVec 64) : BitVec 64 := x * (0 - f * x + 2)

/-- The registers but `rs` keep their values. -/
def GKeep (rs : List Reg) (s s' : State) : Prop := ∀ r, r ∉ rs → s'.gpr r = s.gpr r

/-- The slots outside `[lo, hi)` keep their values. -/
def SlFr (lo hi : Nat) (s s' : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ lo ∨ hi ≤ o) →
    sl s'.mem (s.gpr .rsp) o n = sl s.mem (s.gpr .rsp) o n

/-- The first Newton value, `3 f ⊕ 2`. -/
def x0 (f : BitVec 64) : BitVec 64 := (f + f * BitVec.ofNat 64 2) ^^^ 2
def xi (f : BitVec 64) : Nat → BitVec 64
  | 0 => x0 f
  | n + 1 => nstep f (xi f n)
/-- `f_0⁻¹`. -/
def fiW (f : BitVec 64) : BitVec 64 := xi f 3
/-- `γ = (g_h - g_0 f_0⁻¹ f_h) mod 2^25`. -/
def gamW (f g0 fh gh : BitVec 64) : BitVec 64 := (gh - g0 * fiW f * fh) &&& 0x1ffffff

/-- The scalar side work of the first group, item by item. -/
def nw0 : List Instr := [.lea .r13 { base := .r12, index := some .r12, scale := 2 }, .alu .xor .r13 (.imm 2)]
def nw1 : List Instr := [.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]
def sc1 : List (List Instr) :=
  [nw0, nw1, nw1, nw1, [.store (fr FI) .r13],
   [.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r15 (.mem (fr FH)), .imul .r14 .r15],
   [.mov .r15 (.mem (fr GH)), .alu .sub .r15 (.reg .r14), .alu32 .and .r15 (.imm 0x1ffffff)],
   [.shift .shl .r15 6, .store (fr GAM64) .r15, .alu .add .r15 (.reg .r15), .store (fr GAM128) .r15]]

theorem sc1_eq : sc1 = newton .r12 .r13 .r14 ++
    [[.store (fr FI) .r13],
     [.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r15 (.mem (fr FH)), .imul .r14 .r15],
     [.mov .r15 (.mem (fr GH)), .alu .sub .r15 (.reg .r14), .alu32 .and .r15 (.imm 0x1ffffff)],
     [.shift .shl .r15 6, .store (fr GAM64) .r15, .alu .add .r15 (.reg .r15), .store (fr GAM128) .r15]] := rfl

/-- Where the first group's scalar side work is after `i` items. -/
def Sc1 (f g0 fh gh : BitVec 64) (sp : Addr) (i : Nat) (s : State) : Prop :=
  FrameOk s ∧ s.gpr .rsp = sp ∧ s.gpr .r12 = f ∧ sl s.mem sp G0 64 = g0 ∧ sl s.mem sp FH 64 = fh ∧
    sl s.mem sp GH 64 = gh ∧
    match i with
    | 0 => True
    | 1 => s.gpr .r13 = xi f 0
    | 2 => s.gpr .r13 = xi f 1
    | 3 => s.gpr .r13 = xi f 2
    | 4 => s.gpr .r13 = fiW f
    | 5 => s.gpr .r13 = fiW f ∧ sl s.mem sp FI 64 = fiW f
    | 6 => s.gpr .r13 = fiW f ∧ sl s.mem sp FI 64 = fiW f ∧ s.gpr .r14 = g0 * fiW f * fh
    | 7 => sl s.mem sp FI 64 = fiW f ∧ s.gpr .r15 = gamW f g0 fh gh
    | _ => sl s.mem sp FI 64 = fiW f ∧ sl s.mem sp GAM64 64 = gamW f g0 fh gh <<< 6 ∧
      sl s.mem sp GAM128 64 = (gamW f g0 fh gh <<< 6) + (gamW f g0 fh gh <<< 6)

theorem ymmH_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).ymmH = s.ymmH := rfl
theorem kreg_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).kreg = s.kreg := rfl
theorem ymmH_setFlags (s : State) (a b c d : Option Bool) : (s.setFlags a b c d).ymmH = s.ymmH := rfl
theorem kreg_setFlags (s : State) (a b c d : Option Bool) : (s.setFlags a b c d).kreg = s.kreg := rfl
theorem ymmH_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).ymmH = s.ymmH := rfl
theorem kreg_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).kreg = s.kreg := rfl

theorem ofInt0 : BitVec.ofInt 64 0 = 0 := rfl
theorem ea_idx (t : State) (b i : Reg) (k : Nat) :
    t.ea { base := b, index := some i, scale := k } = t.gpr b + t.gpr i * BitVec.ofNat 64 k := by
  show _ + _ + BitVec.ofInt 64 0 = _
  rw [ofInt0]; exact BitVec.add_zero _

theorem imul_eq (a b : BitVec 64) : BitVec.ofInt 64 (a.toInt * b.toInt) = a * b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem load64_at {t : State} {o : Nat} (hF : (⟨t.gpr .rsp, FRAME⟩ : Region) ∈ t.wr) (hk : o + 8 ≤ FRAME) :
    t.load64 (t.ea (fr o)) = some (sl t.mem (t.gpr .rsp) o 64) := load64_fr hF hk

theorem store64_at {t : State} {o : Nat} (hF : (⟨t.gpr .rsp, FRAME⟩ : Region) ∈ t.wr) (hk : o + 8 ≤ FRAME)
    (v : BitVec 64) :
    t.store64 (t.ea (fr o)) v = some { t with mem := t.mem.writeW (t.gpr .rsp + BitVec.ofNat 64 o) v } :=
  store64_fr hF hk v

/-- A read of an 8-byte slot after a store to another. -/
theorem sl_w (m : Mem) (sp : Addr) (v : BitVec 64) {d e : Nat} (h : d + 8 ≤ e ∨ e + 8 ≤ d) (hd : d < 2 ^ 62)
    (he : e < 2 ^ 62) : sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp d 64 = sl m sp d 64 :=
  sl_write m sp v (by decide) (by omega) (by omega) (by omega)

theorem readW_sl (m : Mem) (sp : Addr) (o n : Nat) : m.readW (sp + BitVec.ofNat 64 o) n = sl m sp o n := rfl

theorem SlFr.of_mem {lo hi : Nat} {s s' : State} (h : s'.mem = s.mem) : SlFr lo hi s s' := by
  intro o n _ _ _; rw [h]

theorem SlFr.write {lo hi : Nat} {s : State} {m : Mem} {e : Nat} {w : Nat} {v : BitVec w}
    (h : SlFr lo hi s { s with mem := m }) (he : lo ≤ e) (he' : e + w / 8 ≤ hi) (hh : hi < 2 ^ 63) :
    SlFr lo hi s { s with mem := m.writeW (s.gpr .rsp + BitVec.ofNat 64 e) v } := by
  intro o n h1 h2 h3
  rw [show ({ s with mem := m.writeW (s.gpr .rsp + BitVec.ofNat 64 e) v } : State).mem =
    m.writeW (s.gpr .rsp + BitVec.ofNat 64 e) v from rfl, sl_write _ _ _ h1 h2 (by omega) (by omega)]
  exact h o n h1 h2 h3

theorem and32_zext (x : BitVec 64) :
    ((x.setWidth 32 &&& (0x1ffffff : BitVec 32)).setWidth 64) = x &&& 0x1ffffff := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  have e1 : (0x1ffffff : BitVec 32).toNat = 2 ^ 25 - 1 := rfl
  have e2 : (0x1ffffff : BitVec 64).toNat = 2 ^ 25 - 1 := rfl
  rw [e1, e2, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The bookkeeping after a scalar item run by `irun`. -/
macro "sc_fin" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (set_option linter.unusedSimpArgs false in
    simp (config := { contextual := true }) only [Sc1, VFr, GKeep, FrameOk, SlFr, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags,
      RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, RegUpd.rd_setReg, RegUpd.rd_arithFlags,
      RegUpd.rd_setFlags, RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setFlags, RegUpd.xmm_setReg,
      RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags, RegUpd.ymmHi_setReg, RegUpd.ymmHi_arithFlags,
      RegUpd.ymmHi_setFlags, ymmH_setReg, ymmH_setFlags, ymmH_arithFlags, kreg_setReg, kreg_setFlags,
      kreg_arithFlags, reduceCtorEq, ↓reduceIte, true_and, and_true, and_self, ne_eq, List.mem_cons,
      List.not_mem_nil, or_false, not_or, implies_true, $ls,*]))

theorem sc1_ok0 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 0 s) :
    WP isa (.block (sc1.getD 0 [])) s fun s' => Sc1 f g0 fh gh sp (0 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_zero, nw0]
  irun [ea_idx]
  sc_fin [hF, h12, hg0, hfh, hgh, xi, x0]

theorem sc1_ok1 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 1 s) :
    WP isa (.block (sc1.getD 1 [])) s fun s' => Sc1 f g0 fh gh sp (1 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero, nw1] at hi ⊢
  irun [execImul, execNeg, imul_eq]
  sc_fin [hF, h12, hg0, hfh, hgh, xi, hi, nstep]

theorem sc1_ok2 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 2 s) :
    WP isa (.block (sc1.getD 2 [])) s fun s' => Sc1 f g0 fh gh sp (2 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero, nw1] at hi ⊢
  irun [execImul, execNeg, imul_eq]
  sc_fin [hF, h12, hg0, hfh, hgh, xi, hi, nstep]

theorem sc1_ok3 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 3 s) :
    WP isa (.block (sc1.getD 3 [])) s fun s' => Sc1 f g0 fh gh sp (3 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero, nw1] at hi ⊢
  irun [execImul, execNeg, imul_eq]
  sc_fin [hF, h12, hg0, hfh, hgh, fiW, xi, hi, nstep]

theorem sc1_ok4 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 4 s) :
    WP isa (.block (sc1.getD 4 [])) s fun s' => Sc1 f g0 fh gh sp (4 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have w1 := fr_wr hF (o := FI) (k := 8) (by decide)
  irun [State.store64, ea_fr, w1]
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, ?_⟩
  · sc_fin [hF, h12, hi, sl_write_self, sl_w _ _ _ (d := G0) (e := FI) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FH) (e := FI) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GH) (e := FI) (by decide) (by decide) (by decide), hg0, hfh, hgh]
  · intro o n h1 h2 h3
    exact sl_write _ _ _ h1 h2 (by decide) (by simp only [FI, GAM128] at h3 ⊢; omega)

theorem sc1_ok5 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 5 s) :
    WP isa (.block (sc1.getD 5 [])) s fun s' => Sc1 f g0 fh gh sp (5 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have r1 := fr_rw hF (o := G0) (k := 8) (by decide)
  have r2 := fr_rw hF (o := FH) (k := 8) (by decide)
  irun [execImul, imul_eq, State.load64, ea_fr, r1, r2]
  sc_fin [hF, h12, hi, readW_sl, hg0, hfh, hgh]

theorem sc1_ok6 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 6 s) :
    WP isa (.block (sc1.getD 6 [])) s fun s' => Sc1 f g0 fh gh sp (6 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have r1 := fr_rw hF (o := GH) (k := 8) (by decide)
  irun [State.load64, ea_fr, r1, execAlu32, readSrc32, State.setReg32, and32_zext]
  sc_fin [hF, h12, hi, readW_sl, hg0, hfh, hgh, gamW]

theorem sc1_ok7 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 7 s) :
    WP isa (.block (sc1.getD 7 [])) s fun s' => Sc1 f g0 fh gh sp (7 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have w1 := fr_wr hF (o := GAM64) (k := 8) (by decide)
  have w2 := fr_wr hF (o := GAM128) (k := 8) (by decide)
  irun [State.store64, ea_fr, w1, w2]
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · sc_fin [hF, h12, hi, sl_write_self, sl_w _ _ _ (d := G0) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FH) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GH) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FI) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := G0) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FH) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GH) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FI) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GAM64) (e := GAM128) (by decide) (by decide) (by decide), hg0, hfh, hgh]
  · sc_fin []
  · intro o n h1 h2 h3
    rw [sl_write _ _ _ h1 h2 (by decide) (by simp only [FI, GAM128] at h3 ⊢; omega),
      sl_write _ _ _ h1 h2 (by decide) (by simp only [FI, GAM64, GAM128] at h3 ⊢; omega)]

theorem sc1_ok {f g0 fh gh : BitVec 64} {sp : Addr} {i : Nat} (hi : i < 8) {s : State}
    (h : Sc1 f g0 fh gh sp i s) :
    WP isa (.block (sc1.getD i [])) s fun s' => Sc1 f g0 fh gh sp (i + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' :=
  match i, hi with
  | 0, _ => sc1_ok0 h
  | 1, _ => sc1_ok1 h
  | 2, _ => sc1_ok2 h
  | 3, _ => sc1_ok3 h
  | 4, _ => sc1_ok4 h
  | 5, _ => sc1_ok5 h
  | 6, _ => sc1_ok6 h
  | 7, _ => sc1_ok7 h

end VG.Proof.Weierstrass.X86_64.Inv52
