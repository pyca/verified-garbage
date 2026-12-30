module

import VerifiedGarbage.Proof.Framework.Range
public import VerifiedGarbage.Proof.Blake2.X86.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.Sse
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Proof.Framework.X86.SseQword
public import VerifiedGarbage.Proof.Sha512.X86.Rounds
public import VerifiedGarbage.Proof.Blake2.Spec
public import VerifiedGarbage.Impl.Blake2.X86.CompressB

/-!
# BLAKE2b on x86 (32-bit): the rounds, and the parts of one block

`g_ok` is `G` on two columns or diagonals at once; `steps_ok` moves it and the
round's other steps to the registers and the pairs of words in `scratch`
(`Pairs`), on which `roundSteps_eq` shows that a round's steps compute
`Spec.Blake2.round`; `rounds_ok` is the loop over the rounds. Then come the
precondition (`Pre`), and the instructions that store the IV and advance the
parameters to the next block (`advance_ok`).
-/

@[expose] public section

namespace VG.Proof.Blake2.X86.CompressB

open VG VG.X86 VG.X86.Qwords VG.Impl.Blake2.X86.CompressB
open VG.Impl.Sha512.X86 (at_ sc)
open VG.Spec.Blake2 (HashValue Work Block stateAt blockAt)
open VG.Proof.Sha512.X86 (Acc rd64 write64 mem_rd readSrc_mem ea_of rd64_write64_self rd64_write64_ne)
open VG.Proof.Sha512.Word64 (readW64)
open VG.Proof.Sha256.X86.Stream (contains_addr sub_offset Upd Mupd wp_movm wp_store wp_movi wp_subi
  readW_writeW_addr)

/-! ## `G`, twice -/

/-- `Proof.Blake2.mix` for BLAKE2b, with its rotations written out. -/
def mixB (a b c d x y : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let a := a + b + x
  let d := (d ^^^ a).rotateRight 32
  let c := c + d
  let b := (b ^^^ c).rotateRight 24
  let a := a + b + y
  let d := (d ^^^ a).rotateRight 16
  let c := c + d
  let b := (b ^^^ c).rotateRight 63
  (a, b, c, d)

theorem mix_b (a b c d x y : BitVec 64) : Proof.Blake2.mix Spec.Blake2.b a b c d x y = mixB a b c d x y := rfl

/-- `G` on both words of four registers, with a pair of message words for each half. -/
def mix2 (a b c d x y : Two) : Two × Two × Two × Two :=
  let l := mixB a.1 b.1 c.1 d.1 x.1 y.1
  let h := mixB a.2 b.2 c.2 d.2 x.2 y.2
  ((l.1, h.1), (l.2.1, h.2.1), (l.2.2.1, h.2.2.1), (l.2.2.2, h.2.2.2))

/-- The block `M` is at `q`, which the code may read. -/
structure Msg (q : BitVec 32) (M : Block 64) (s : State) : Prop where
  word : ∀ j : Fin 16, s.mem.readW (addr q (8 * j)) 64 = M j
  acc : ∀ j : Fin 16, InRegions (s.rd ++ s.wr) (addr q (8 * j)) 8

theorem Msg.of_only {q : BitVec 32} {M : Block 64} {s t : State} (h : Msg q M s) (o : XOnly s t) : Msg q M t :=
  ⟨by rw [o.mem]; exact h.word, by rw [o.rd, o.wr]; exact h.acc⟩

theorem zero_append (x : BitVec 64) : (0 : BitVec 64) ++ x = pr (x, 0) := rfl

theorem msg_ok {q : BitVec 32} {M : Block 64} {s : State} (hq : s.gpr .edi = q) (h : Msg q M s) (j k : Fin 16) :
    WP isa (.block (msg j k)) s fun t => Sets s t .xmm4 (M j, M k) := by
  have r : ∀ j : Fin 16, s.load64 (addr q (8 * j)) = some (M j) := fun j => by
    rw [State.load64, ite_eq_left (h.acc j), h.word]
  have r' : ∀ x v (j : Fin 16), (s.setXmm x v).load64 (addr q (8 * j)) = some (M j) := fun _ _ j => r j
  apply WP.of_runBlock
  simp only [msg, at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, ea_mk, hq, r, Option.map_some,
    RegUpd.gpr_setXmm, r', Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r _ h4 h5 => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, reduceCtorEq, zero_append,
      pr_punpcklqdq]
  · simp only [RegUpd.xmm_setXmm_of_ne, h4, h5, not_false_eq_true]

theorem add_ok {a b : XReg} {s : State} {A B : Two} (hA : s.xmm a = pr A) (hB : s.xmm b = pr B) :
    WP isa (.block [xb .paddq a b]) s fun t => Sets s t a (A.1 + B.1, A.2 + B.2) := by
  apply WP.of_runBlock
  simp only [xb, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, hA, hB, pr_paddq]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, not_false_eq_true]

/-- `a := a + b + c`. -/
theorem add2_ok {a b c : XReg} (hac : c ≠ a) {s : State} {A B C : Two} (hA : s.xmm a = pr A)
    (hB : s.xmm b = pr B) (hC : s.xmm c = pr C) :
    WP isa (.block [xb .paddq a b, xb .paddq a c]) s fun t =>
      Sets s t a (A.1 + B.1 + C.1, A.2 + B.2 + C.2) := by
  apply WP.of_runBlock
  simp only [xb, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, hac, not_false_eq_true, hA, hB, hC, pr_paddq]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, not_false_eq_true]

theorem add_swap (a b c : BitVec 64) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b, ← BitVec.add_assoc]

theorem g_ok {a c : XReg} (ha1 : a ≠ .xmm1) (ha3 : a ≠ .xmm3) (ha4 : a ≠ .xmm4) (ha5 : a ≠ .xmm5)
    (hc1 : c ≠ .xmm1) (hc3 : c ≠ .xmm3) (hc4 : c ≠ .xmm4) (hc5 : c ≠ .xmm5) (hac : a ≠ c)
    {q : BitVec 32} {M : Block 64} {s : State} (hq : s.gpr .edi = q) (hM : Msg q M s) (x₀ y₀ x₁ y₁ : Fin 16)
    {A B C D : Two} (hA : s.xmm a = pr A) (hB : s.xmm .xmm1 = pr B) (hC : s.xmm c = pr C)
    (hD : s.xmm .xmm3 = pr D) :
    WP isa (.block (g a c x₀ y₀ x₁ y₁)) s fun t =>
      t.xmm a = pr (mix2 A B C D (M x₀, M x₁) (M y₀, M y₁)).1 ∧
      t.xmm .xmm1 = pr (mix2 A B C D (M x₀, M x₁) (M y₀, M y₁)).2.1 ∧
      t.xmm c = pr (mix2 A B C D (M x₀, M x₁) (M y₀, M y₁)).2.2.1 ∧
      t.xmm .xmm3 = pr (mix2 A B C D (M x₀, M x₁) (M y₀, M y₁)).2.2.2 ∧
      (∀ r, r ≠ a → r ≠ .xmm1 → r ≠ c → r ≠ .xmm3 → r ≠ .xmm4 → r ≠ .xmm5 → t.xmm r = s.xmm r) ∧
      XOnly s t := by
  have h13 : XReg.xmm1 ≠ .xmm3 := by decide
  have h31 := h13.symm; have hca := hac.symm; have h1a := ha1.symm; have h3a := ha3.symm
  have h1c := hc1.symm; have h3c := hc3.symm
  have d14 : XReg.xmm1 ≠ .xmm4 := by decide
  have d15 : XReg.xmm1 ≠ .xmm5 := by decide
  have d34 : XReg.xmm3 ≠ .xmm4 := by decide
  have d35 : XReg.xmm3 ≠ .xmm5 := by decide
  unfold g
  -- a := a + b + x
  refine WP.block_append ((msg_ok hq hM x₀ x₁).mono fun s₀ u₀ => ?_)
  refine WP.block_append ((add2_ok ha4.symm ((u₀.other _ ha4 ha4 ha5).trans hA)
    ((u₀.other _ d14 d14 d15).trans hB) u₀.set).mono fun s₁ u₁ => ?_)
  have D₁ := (u₁.other _ h3a d34 d35).trans ((u₀.other _ d34 d34 d35).trans hD)
  have C₁ := (u₁.other _ hca hc4 hc5).trans ((u₀.other _ hc4 hc4 hc5).trans hC)
  have B₁ := (u₁.other _ h1a d14 d15).trans ((u₀.other _ d14 d14 d15).trans hB)
  -- d := (d ^ a) >>> 32
  refine WP.block_append ((rot32_ok D₁ u₁.set).mono fun s₂ u₂ => ?_)
  have A₂ := (u₂.other _ ha3 ha4 ha5).trans u₁.set
  have B₂ := (u₂.other _ h13 d14 d15).trans B₁
  have C₂ := (u₂.other _ hc3 hc4 hc5).trans C₁
  -- c := c + d
  refine WP.block_append ((add_ok C₂ u₂.set).mono fun s₃ u₃ => ?_)
  have A₃ := (u₃.other _ hac ha4 ha5).trans A₂
  have B₃ := (u₃.other _ h1c d14 d15).trans B₂
  have D₃ := (u₃.other _ h3c d34 d35).trans u₂.set
  -- b := (b ^ c) >>> 24
  refine WP.block_append ((rot24_ok d15 B₃ u₃.set).mono fun s₄ u₄ => ?_)
  have A₄ := (u₄.other _ ha1 ha4 ha5).trans A₃
  have C₄ := (u₄.other _ hc1 hc4 hc5).trans u₃.set
  have D₄ := (u₄.other _ h31 d34 d35).trans D₃
  have o₄ := (((u₀.only.trans u₁.only).trans u₂.only).trans u₃.only).trans u₄.only
  -- a := a + b + y
  refine WP.block_append ((msg_ok ((congrFun o₄.gpr _).trans hq) (hM.of_only o₄) y₀ y₁).mono fun s₅ u₅ => ?_)
  refine WP.block_append ((add2_ok h1a ((u₅.other _ ha4 ha4 ha5).trans A₄) u₅.set
    ((u₅.other _ d14 d14 d15).trans u₄.set)).mono fun s₆ u₆ => ?_)
  have A₆ := u₆.set
  rw [add_swap _ (M y₀), add_swap _ (M y₁)] at A₆
  have B₆ := (u₆.other _ h1a d14 d15).trans ((u₅.other _ d14 d14 d15).trans u₄.set)
  have C₆ := (u₆.other _ hca hc4 hc5).trans ((u₅.other _ hc4 hc4 hc5).trans C₄)
  have D₆ := (u₆.other _ h3a d34 d35).trans ((u₅.other _ d34 d34 d35).trans D₄)
  -- d := (d ^ a) >>> 16
  refine WP.block_append ((rot16_ok D₆ A₆).mono fun s₇ u₇ => ?_)
  have A₇ := (u₇.other _ ha3 ha4 ha5).trans A₆
  have B₇ := (u₇.other _ h13 d14 d15).trans B₆
  have C₇ := (u₇.other _ hc3 hc4 hc5).trans C₆
  -- c := c + d
  refine WP.block_append ((add_ok C₇ u₇.set).mono fun s₈ u₈ => ?_)
  have A₈ := (u₈.other _ hac ha4 ha5).trans A₇
  have B₈ := (u₈.other _ h1c d14 d15).trans B₇
  have D₈ := (u₈.other _ h3c d34 d35).trans u₇.set
  -- b := (b ^ c) >>> 63
  refine (rot63_ok d15 B₈ u₈.set).mono fun s₉ u₉ => ?_
  refine ⟨(u₉.other _ ha1 ha4 ha5).trans A₈, u₉.set, (u₉.other _ hc1 hc4 hc5).trans u₈.set,
    (u₉.other _ h31 d34 d35).trans D₈, fun r ra r1 rc r3 r4 r5 => ?_,
    ((((o₄.trans u₅.only).trans u₆.only).trans u₇.only).trans u₈.only).trans u₉.only⟩
  rw [u₉.other r r1 r4 r5, u₈.other r rc r4 r5, u₇.other r r3 r4 r5, u₆.other r ra r4 r5, u₅.other r r4 r4 r5,
    u₄.other r r1 r4 r5, u₃.other r rc r4 r5, u₂.other r r3 r4 r5, u₁.other r ra r4 r5, u₀.other r r4 r4 r5]

/-! ## The steps -/

/-- Two words in each register, and the pairs in `scratch`. -/
structure Pairs where
  x : XReg → Two
  f : Nat → Two

def upd {α : Type} [DecidableEq α] (g : α → Two) (a : α) (v : Two) : α → Two := fun b => if b = a then v else g b

/-- What a step computes. -/
def sem (M : Block 64) (σ : Nat → Fin 16) (P : Pairs) : Step → Pairs
  | .g a c i =>
    let m := mix2 (P.x a) (P.x .xmm1) (P.x c) (P.x .xmm3) (M (σ (2 * i)), M (σ (2 * i + 2)))
      (M (σ (2 * i + 1)), M (σ (2 * i + 3)))
    { P with x := upd (upd (upd (upd P.x a m.1) .xmm1 m.2.1) c m.2.2.1) .xmm3 m.2.2.2 }
  | .swap r i => ⟨upd P.x r (P.f i), upd P.f i (P.x r)⟩
  | .upLo r i => ⟨upd P.x r ((P.f i).2, (P.x r).1), upd P.f i ((P.x r).2, (P.f i).1)⟩
  | .upHi r i => ⟨upd P.x r ((P.x r).2, (P.f i).1), upd P.f i ((P.f i).2, (P.x r).1)⟩

/-- The registers that hold words between steps: the others are temporaries. -/
def live (r : XReg) : Bool := r != .xmm4 && r != .xmm5

/-- A step uses the two pairs in `scratch` and the registers that hold words. -/
def okStep : Step → Bool
  | .g a c _ => live a && live c && a != .xmm1 && a != .xmm3 && c != .xmm1 && c != .xmm3 && a != c
  | .swap r i | .upLo r i | .upHi r i => live r && decide (i < 2)

/-- `P` holds in `t`, reached from `s` by steps on the pairs at `p`. -/
structure Rep (p : BitVec 32) (s : State) (P : Pairs) (t : State) : Prop where
  xmm : ∀ r, live r = true → t.xmm r = pr (P.x r)
  pairs : ∀ i < 2, t.mem.readW (addr p (16 * i)) 128 = pr (P.f i)
  gpr : t.gpr = s.gpr
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  zf : t.zf = s.zf
  frame : Frame [⟨p.setWidth 64, 32⟩] s.mem t.mem

/-- The pairs that a state holds. -/
def pairsOf (p : BitVec 32) (s : State) : Pairs :=
  ⟨fun r => (qword (s.xmm r) 0, qword (s.xmm r) 1),
    fun i => (qword (s.mem.readW (addr p (16 * i)) 128) 0, qword (s.mem.readW (addr p (16 * i)) 128) 1)⟩

theorem Rep.refl (p : BitVec 32) (s : State) : Rep p s (pairsOf p s) s :=
  ⟨fun _ _ => (pr_qword _).symm, fun _ _ => (pr_qword _).symm, rfl, rfl, rfl, rfl, Frame.refl _ _⟩

section
variable {p q : BitVec 32} {M : Block 64} {s : State} (hesi : s.gpr .esi = p) (hedi : s.gpr .edi = q)
  (hfit : p.toNat + 32 ≤ 2 ^ 32) (hM : Msg q M s) (hqfit : q.toNat + 128 ≤ 2 ^ 32)
  (hdis : Region.Disjoint ⟨q.setWidth 64, 128⟩ ⟨p.setWidth 64, 32⟩)
  (hacc : ∀ i < 2, InRegions s.wr (addr p (16 * i)) 16)

include hM hqfit hdis in
theorem Rep.msg {P : Pairs} {t : State} (h : Rep p s P t) : Msg q M t := by
  refine ⟨fun j => ?_, by rw [h.rd, h.wr]; exact hM.acc⟩
  rw [← hM.word j]
  exact h.frame.readW (contains_addr (len := 128) (by have := j.2; omega_arith) (by decide) hqfit)
    (by simpa using hdis) (by decide)

include hfit in
/-- Pair `i` written, and register `r`. -/
theorem Rep.write {P : Pairs} {t u : State} (h : Rep p s P t) {i : Nat} (hi : i < 2) {r : XReg} {v w : Two}
    (hm : u.mem = t.mem.writeW (addr p (16 * i)) (pr w)) (hx : u.xmm r = pr v)
    (ho : ∀ a, live a = true → a ≠ r → u.xmm a = t.xmm a) (hg : u.gpr = t.gpr) (hrd : u.rd = t.rd)
    (hwr : u.wr = t.wr) (hz : u.zf = t.zf) : Rep p s ⟨upd P.x r v, upd P.f i w⟩ u := by
  refine ⟨fun a ha => ?_, fun j hj => ?_, hg.trans h.gpr, hrd.trans h.rd, hwr.trans h.wr, hz.trans h.zf, ?_⟩
  · simp only [upd]
    split
    · next e => rw [e]; exact hx
    · next e => rw [ho a ha e]; exact h.xmm a ha
  · simp only [upd, hm]
    split
    · next e => rw [e]; exact Mem.readW_writeW_self t.mem _ 16 _ (by decide)
    · next e =>
      rw [Mem.readW_writeW_sep (VG.Proof.Sha256.X86.Stream.addr_sep (n := 16) (k := 16) (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]
      exact h.pairs j hj
  · rw [hm]
    exact h.frame.writeW (List.mem_singleton_self _) _ (contains_addr (by omega_arith) (by decide) hfit)

include hesi hedi hfit hM hqfit hdis hacc

theorem step_ok (σ : Nat → Fin 16) {o : Step} (ho : okStep o = true) {P : Pairs} {t : State} (h : Rep p s P t) :
    WP isa (.block (o.code σ)) t (Rep p s (sem M σ P o)) := by
  have ne4 : ∀ {r}, live r = true → r ≠ .xmm4 := fun {r} h e => by subst e; exact absurd h (by decide)
  have ne5 : ∀ {r}, live r = true → r ≠ .xmm5 := fun {r} h e => by subst e; exact absurd h (by decide)
  have esi : t.gpr .esi = p := by rw [h.gpr, hesi]
  have hout : ∀ i < 2, InRegions t.wr (addr p (16 * i)) 16 := by rw [h.wr]; exact hacc
  have hin : ∀ i < 2, InRegions (t.rd ++ t.wr) (addr p (16 * i)) 16 := fun i hi => mem_rd (hout i hi)
  have d45 : XReg.xmm4 ≠ .xmm5 := by decide
  have d54 := d45.symm
  cases o with
  | g a c i =>
    simp only [okStep, Bool.and_eq_true, bne_iff_ne, ne_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨la, lc⟩, a1⟩, a3⟩, c1⟩, c3⟩, ac⟩ := ho
    refine (g_ok a1 a3 (ne4 la) (ne5 la) c1 c3 (ne4 lc) (ne5 lc) ac ((congrFun h.gpr _).trans hedi)
      (h.msg hM hqfit hdis) _ _ _ _ (h.xmm a la) (h.xmm _ (by decide)) (h.xmm c lc)
      (h.xmm _ (by decide))).mono fun u ⟨ea, e1, ec, e3, eo, k⟩ => ?_
    refine ⟨fun r hr => ?_, by rw [k.mem]; exact h.pairs, k.gpr.trans h.gpr, k.rd.trans h.rd, k.wr.trans h.wr,
      k.zf.trans h.zf, by rw [k.mem]; exact h.frame⟩
    simp only [sem, upd]
    split
    · next e => subst e; exact e3
    split
    · next e => subst e; exact ec
    split
    · next e => subst e; exact e1
    split
    · next e => subst e; exact ea
    · next n3 nc n1 na => rw [eo r na n1 nc n3 (ne4 hr) (ne5 hr)]; exact h.xmm r hr
  | swap r i =>
    simp only [okStep, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨lr, hi⟩ := ho
    have r4 := ne4 lr; have r5 := ne5 lr; have r4' := r4.symm; have r5' := r5.symm
    apply WP.of_runBlock
    simp only [Step.code, xb, at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, State.load128,
      State.store128, ea_mk, esi, hin i hi, hout i hi, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm,
      RegUpd.wr_setXmm, ite_true, Option.map_some, Option.some.injEq, exists_eq_left']
    refine h.write hfit hi (r := r) (congrArg (Mem.writeW _ _) ?_) ?_ (fun a ha e => ?_)
      (by simp only [RegUpd.gpr_setXmm]) (by simp only [RegUpd.rd_setXmm]) (by simp only [RegUpd.wr_setXmm])
      (by simp only [RegUpd.zf_setXmm])
    · simp only [RegUpd.xmm_setXmm_of_ne, not_false_eq_true, r5,
        h.xmm r lr, h.pairs i hi]
    · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, r5,
        eval_movdqa, h.xmm r lr, h.pairs i hi]
    · simp only [RegUpd.xmm_setXmm_of_ne, not_false_eq_true, ne5 ha, e]
  | upLo r i =>
    simp only [okStep, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨lr, hi⟩ := ho
    have r4 := ne4 lr; have r5 := ne5 lr; have r4' := r4.symm; have r5' := r5.symm
    apply WP.of_runBlock
    simp only [Step.code, xb, at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, State.load128,
      State.store128, ea_mk, esi, hin i hi, hout i hi, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm,
      RegUpd.wr_setXmm, ite_true, Option.map_some, Option.some.injEq, exists_eq_left']
    refine h.write hfit hi (r := r) (congrArg (Mem.writeW _ _) ?_) ?_ (fun a ha e => ?_)
      (by simp only [RegUpd.gpr_setXmm]) (by simp only [RegUpd.rd_setXmm]) (by simp only [RegUpd.wr_setXmm])
      (by simp only [RegUpd.zf_setXmm])
    · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, r4, r5, d45, d54,
        eval_movdqa, h.xmm r lr, h.pairs i hi, pr_pshufd_4e, pr_punpcklqdq, pr_punpckhqdq]
    · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, r4, r5, r4', d45, d54,
        eval_movdqa, h.xmm r lr, h.pairs i hi, pr_pshufd_4e, pr_punpcklqdq, pr_punpckhqdq]
    · simp only [RegUpd.xmm_setXmm_of_ne, not_false_eq_true, ne4 ha, ne5 ha, e]
  | upHi r i =>
    simp only [okStep, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨lr, hi⟩ := ho
    have r4 := ne4 lr; have r5 := ne5 lr; have r4' := r4.symm; have r5' := r5.symm
    apply WP.of_runBlock
    simp only [Step.code, xb, at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, State.load128,
      State.store128, ea_mk, esi, hin i hi, hout i hi, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm,
      RegUpd.wr_setXmm, ite_true, Option.map_some, Option.some.injEq, exists_eq_left']
    refine h.write hfit hi (r := r) (congrArg (Mem.writeW _ _) ?_) ?_ (fun a ha e => ?_)
      (by simp only []) (by simp only []) (by simp only [])
      (by simp only [RegUpd.zf_setXmm])
    · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, r4, r5, r4', d45, d54,
        eval_movdqa, h.xmm r lr, h.pairs i hi, pr_pshufd_4e, pr_punpcklqdq, pr_punpckhqdq]
    · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, r4, r5, d45, d54,
        eval_movdqa, h.xmm r lr, h.pairs i hi, pr_pshufd_4e, pr_punpcklqdq, pr_punpckhqdq]
    · simp only [RegUpd.xmm_setXmm_of_ne, not_false_eq_true, ne4 ha, ne5 ha, e]

theorem steps_ok (σ : Nat → Fin 16) (l : List Step) (hl : l.all okStep = true) {P : Pairs} {t : State}
    (h : Rep p s P t) :
    WP isa (.block (l.flatMap (Step.code σ))) t (Rep p s (l.foldl (sem M σ) P)) := by
  induction l generalizing P t with
  | nil => exact WP.block_nil h
  | cons o l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [List.flatMap_cons]
    exact WP.block_append ((step_ok hesi hedi hfit hM hqfit hdis hacc σ hl.1 h).mono fun u hu => ih hl.2 hu)

end

/-! ## The rounds -/

/-- The work vector `v`, in the order in which a round starts and ends. -/
structure Is (P : Pairs) (v : Work 64) : Prop where
  a₀ : P.x .xmm0 = (v[0], v[1])
  a₂ : P.x .xmm6 = (v[2], v[3])
  b₀ : P.x .xmm1 = (v[4], v[5])
  b₂ : P.f 0 = (v[6], v[7])
  c₀ : P.x .xmm2 = (v[8], v[9])
  c₂ : P.x .xmm7 = (v[10], v[11])
  d₀ : P.x .xmm3 = (v[12], v[13])
  d₂ : P.f 1 = (v[14], v[15])

theorem fin16_val (n : Nat) : ((no_index (OfNat.ofNat n) : Fin 16) : Nat) = n % 16 := rfl

/-- The steps compute a round. -/
theorem roundSteps_eq (M : Block 64) (r : Nat) {P : Pairs} {v : Work 64} (h : Is P v) :
    Is (roundSteps.foldl (sem M (Spec.Blake2.sigmaAt r)) P) (Spec.Blake2.round Spec.Blake2.b M v r) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  constructor <;>
  simp (disch := decide) only [roundSteps, List.foldl_cons, List.foldl_nil, sem, upd, reduceCtorEq,
    Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7, mix2,
    Spec.Blake2.round, Proof.Blake2.G_get, mix_b, Fin.isValue, Fin.getElem_fin, fin16_val, Nat.reduceMod, ↓reduceIte]

/-- What holds during the rounds, from the state `s₀` before them, with the work vector `v`. -/
structure RI (p : BitVec 32) (s₀ : State) (v : Work 64) (s : State) : Prop where
  is : Is (pairsOf p s) v
  gpr : ∀ r, r ≠ .edx → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [⟨p.setWidth 64, 32⟩] s₀.mem s.mem

theorem Rep.pairs_eq {p : BitVec 32} {s t : State} {P : Pairs} {v : Work 64} (h : Rep p s P t) (hv : Is P v) :
    Is (pairsOf p t) v := by
  have x : ∀ r, live r = true → (pairsOf p t).x r = P.x r := fun r hr => by
    simp only [pairsOf, h.xmm r hr, qword_pr_0, qword_pr_1]
  have f : ∀ i < 2, (pairsOf p t).f i = P.f i := fun i hi => by
    simp only [pairsOf, h.pairs i hi, qword_pr_0, qword_pr_1]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
  exact ⟨(x _ rfl).trans h0, (x _ rfl).trans h1, (x _ rfl).trans h2, (f _ (by decide)).trans h3, (x _ rfl).trans h4,
    (x _ rfl).trans h5, (x _ rfl).trans h6, (f _ (by decide)).trans h7⟩

section
variable {p q : BitVec 32} {M : Block 64} {s₀ : State} (hesi : s₀.gpr .esi = p) (hedi : s₀.gpr .edi = q)
  (hfit : p.toNat + 32 ≤ 2 ^ 32) (hM : Msg q M s₀) (hqfit : q.toNat + 128 ≤ 2 ^ 32)
  (hdis : Region.Disjoint ⟨q.setWidth 64, 128⟩ ⟨p.setWidth 64, 32⟩)
  (hacc : ∀ i < 2, InRegions s₀.wr (addr p (16 * i)) 16)
include hesi hedi hfit hM hqfit hdis hacc

theorem round_ok {v : Work 64} {s : State} (h : RI p s₀ v s) (r : Nat) :
    WP isa (.block (round r)) s fun t => RI p s₀ (Spec.Blake2.round Spec.Blake2.b M v r) t ∧
      t.gpr .edx = s.gpr .edx ∧ t.zf = s.zf := by
  have hMs : Msg q M s := by
    refine ⟨fun j => ?_, by rw [h.rd, h.wr]; exact hM.acc⟩
    rw [← hM.word j]
    exact h.frame.readW (contains_addr (len := 128) (by have := j.2; omega_arith) (by decide) hqfit)
      (by simpa using hdis) (by decide)
  refine (steps_ok ((h.gpr _ (by decide)).trans hesi) ((h.gpr _ (by decide)).trans hedi) hfit hMs hqfit hdis
    (by rw [h.wr]; exact hacc) _ roundSteps (by decide) (Rep.refl p s)).mono fun t ht => ?_
  exact ⟨⟨ht.pairs_eq (roundSteps_eq M r h.is), fun r hr => by rw [ht.gpr]; exact h.gpr r hr, ht.rd.trans h.rd,
    ht.wr.trans h.wr, h.frame.trans ht.frame⟩, congrFun ht.gpr _, ht.zf⟩

theorem roundsFrom_ok (n : Nat) : ∀ (a : Nat) {v : Work 64} {s : State}, RI p s₀ v s →
    WP isa (roundsFrom a n) s fun t =>
      RI p s₀ ((List.range' a n).foldl (Spec.Blake2.round Spec.Blake2.b M) v) t ∧
      t.gpr .edx = s.gpr .edx ∧ t.zf = s.zf := by
  induction n with
  | zero => exact fun a v s h => WP.block_nil ⟨h, rfl, rfl⟩
  | succ n ih =>
    intro a v s h
    rw [List.range'_succ, List.foldl_cons]
    refine WP.seq ((round_ok hesi hedi hfit hM hqfit hdis hacc h a).mono fun t ⟨ht, e, z⟩ => ?_)
    exact (ih (a + 1) ht).mono fun u ⟨hu, e', z'⟩ => ⟨hu, e'.trans e, z'.trans z⟩

omit hesi hedi hfit hM hqfit hdis hacc in
/-- Rounds 10 and 11 permute the message as rounds 0 and 1 do. -/
theorem rounds12 (v : Work 64) :
    (List.range' 0 2).foldl (Spec.Blake2.round Spec.Blake2.b M)
      ((List.range' 2 8).foldl (Spec.Blake2.round Spec.Blake2.b M)
        ((List.range' 0 2).foldl (Spec.Blake2.round Spec.Blake2.b M) v)) =
      (List.range 12).foldl (Spec.Blake2.round Spec.Blake2.b M) v := by
  have e : ∀ v r, Spec.Blake2.round Spec.Blake2.b M v (r + 10) = Spec.Blake2.round Spec.Blake2.b M v r := fun v r => by
    simp only [Spec.Blake2.round, Spec.Blake2.sigmaAt, Nat.add_mod_right]
  rw [← List.foldl_append, ← List.foldl_append,
    show List.range 12 = (List.range' 0 2 ++ List.range' 2 8) ++ [0 + 10, 1 + 10] from rfl]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, e]
  rfl

theorem rounds_ok {v : Work 64} (hv : RI p s₀ v s₀) (hd : s₀.gpr .edx = 2) :
    WP isa rounds s₀ (RI p s₀ ((List.range 12).foldl (Spec.Blake2.round Spec.Blake2.b M) v)) := by
  rw [← rounds12]
  generalize hw : (List.range' 2 8).foldl (Spec.Blake2.round Spec.Blake2.b M)
    ((List.range' 0 2).foldl (Spec.Blake2.round Spec.Blake2.b M) v) = w
  let Inv : Nat → State → Prop := fun n s =>
    (n = 2 ∧ s.gpr .edx = 2 ∧ RI p s₀ v s) ∨ (n = 1 ∧ s.gpr .edx = 1 ∧ RI p s₀ w s)
  refine WP.loop (M := isa) Inv (fun n s hs => ?_) 2 s₀ (.inl ⟨rfl, hd, hv⟩)
  have sub : ∀ (s : State) {v : Work 64} {c : BitVec 32}, RI p s₀ v s → s.gpr .edx = c →
      WP isa (.block [.alu .sub .edx (.imm 1)]) s fun t => RI p s₀ v t ∧ t.gpr .edx = c - 1 ∧
        t.zf = some (c - 1 == 0) := by
    intro s v c h hc
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, execAlu, readSrc,
      Option.bind_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      RegUpd.zf_setReg, RegUpd.zf_arithFlags, ite_true, hc]
    exact ⟨⟨h.is, fun r hr => by simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false, h.gpr r hr],
      h.rd, h.wr, h.frame⟩, trivial, trivial⟩
  rcases hs with ⟨rfl, hd, h⟩ | ⟨rfl, hd, h⟩
  · refine WP.seq ((roundsFrom_ok hesi hedi hfit hM hqfit hdis hacc 2 0 h).mono fun t ⟨ht, e, _⟩ => ?_)
    refine WP.seq ((sub t ht (e.trans hd)).mono fun u ⟨hu, e, z⟩ => ?_)
    refine WP.ite false (by simp only [eval, z]; rfl) (fun h => absurd h (by decide)) fun _ => ?_
    refine (roundsFrom_ok hesi hedi hfit hM hqfit hdis hacc 8 2 hu).mono fun x ⟨hx, e', z'⟩ => ?_
    exact .inr ⟨(VG.Proof.Sha256.X86.Stream.eval_ne _).trans (by rw [z', z]; rfl), 1, by decide,
      .inr ⟨rfl, e'.trans e, hw ▸ hx⟩⟩
  · refine WP.seq ((roundsFrom_ok hesi hedi hfit hM hqfit hdis hacc 2 0 h).mono fun t ⟨ht, e, _⟩ => ?_)
    refine WP.seq ((sub t ht (e.trans hd)).mono fun u ⟨hu, e, z⟩ => ?_)
    refine WP.ite true (by simp only [eval, z]; rfl) (fun _ => ?_) fun h => absurd h (by decide)
    exact WP.block_nil (.inl ⟨(VG.Proof.Sha256.X86.Stream.eval_ne _).trans (by rw [z]; rfl), hu⟩)

end

/-! ## The precondition -/

section
variable (s₀ : State)

abbrev esp₀ : BitVec 32 := s₀.gpr .esp
abbrev st : BitVec 32 := arg s₀ 0
abbrev bp : BitVec 32 := arg s₀ 1
abbrev nb : Nat := (arg s₀ 2).toNat
/-- The offset counter of the first block. -/
abbrev t₀ : Nat := (arg s₀ 4 ++ arg s₀ 3).toNat
/-- The final block flag. -/
abbrev fl : Bool := arg s₀ 5 != 0
abbrev scr : BitVec 32 := arg s₀ 6
abbrev stR : Region := ⟨(st s₀).setWidth 64, 64⟩
abbrev blR : Region := ⟨(bp s₀).setWidth 64, 128 * nb s₀⟩
abbrev scrR : Region := ⟨(scr s₀).setWidth 64, 512⟩
abbrev argR : Region := ⟨argAddr s₀ 0, 28⟩
abbrev retR : Region := ⟨(esp₀ s₀).setWidth 64, 4⟩
abbrev H₀ : HashValue 64 := stateAt 64 s₀.mem ((st s₀).setWidth 64)

/-- Where block `i` starts. -/
abbrev blkAddr (i : Nat) : BitVec 32 := bp s₀ + BitVec.ofNat 32 (128 * i)

/-- Block `i`, as `compressBlocks` reads it. -/
abbrev blk (i : Nat) : Block 64 :=
  blockAt 64 s₀.mem ((bp s₀).setWidth 64 + BitVec.ofNat 64 (Spec.Blake2.blockBytes 64 * i))

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [blR s₀, argR s₀]
  wr : s₀.wr = [stR s₀, scrR s₀]
  st_scr : (stR s₀).Disjoint (scrR s₀)
  blk_st : (blR s₀).Disjoint (stR s₀)
  blk_scr : (blR s₀).Disjoint (scrR s₀)
  arg_st : (argR s₀).Disjoint (stR s₀)
  arg_scr : (argR s₀).Disjoint (scrR s₀)
  ret_st : (retR s₀).Disjoint (stR s₀)
  ret_scr : (retR s₀).Disjoint (scrR s₀)
  st_fits : (st s₀).toNat + 64 ≤ 2 ^ 32
  blk_fits : (bp s₀).toNat + 128 * nb s₀ ≤ 2 ^ 32
  scr_fits : (scr s₀).toNat + 512 ≤ 2 ^ 32
  esp_fits : (esp₀ s₀).toNat + 32 ≤ 2 ^ 32

theorem pre_of (s₀ : State) (h : (compressX86 Spec.Blake2.b).pre s₀) : Pre s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

namespace Pre
variable {s₀ : State} (hp : Pre s₀)
include hp

theorem acc {s : State} (hw : s.wr = s₀.wr) : Acc s.wr (scr s₀) 512 :=
  VG.Proof.Sha512.X86.Acc.of_mem (by rw [hw, hp.wr]; simp) hp.scr_fits

theorem accS {s : State} (hw : s.wr = s₀.wr) : Acc s.wr (st s₀) 64 :=
  VG.Proof.Sha512.X86.Acc.of_mem (by rw [hw, hp.wr]; simp) hp.st_fits

theorem in_scr {s : State} (hw : s.wr = s₀.wr) {d : Nat} (hd : d + 4 ≤ 512) :
    InRegions (s.rd ++ s.wr) (addr (scr s₀) d) 4 :=
  mem_rd (hp.acc hw d hd)

theorem in_st {s : State} (hw : s.wr = s₀.wr) {d : Nat} (hd : d + 4 ≤ 64) :
    InRegions (s.rd ++ s.wr) (addr (st s₀) d) 4 :=
  mem_rd (hp.accS hw d hd)

theorem argAddr_eq {d : Nat} (hd : d < 32) :
    addr (esp₀ s₀) d = (esp₀ s₀).setWidth 64 + BitVec.ofNat 64 d :=
  addr_eq (by have := hp.esp_fits; omega_arith)

theorem arg_contains {d : Nat} (hd : 4 ≤ d) (hd' : d + 4 ≤ 32) :
    (argR s₀).Contains (addr (esp₀ s₀) d) 4 := by
  show (⟨addr (esp₀ s₀) 4, 28⟩ : Region).Contains _ _
  rw [hp.argAddr_eq (by omega_arith), hp.argAddr_eq (by omega_arith)]
  exact Offset.contains _ hd (by omega_arith) (by omega_arith)

theorem in_arg {s : State} (hrd : s.rd = s₀.rd) {d : Nat} (hd : 4 ≤ d)
    (hd' : d + 4 ≤ 32) : InRegions (s.rd ++ s.wr) (addr (esp₀ s₀) d) 4 :=
  ⟨argR s₀, by simp [hrd, hp.rd], hp.arg_contains hd hd'⟩

/-- An argument slot is inside the argument region. -/
theorem arg_sub {i : Nat} (hi : i < 7) : Region.Sub ⟨argAddr s₀ i, 4⟩ (argR s₀) := by
  show Region.Sub ⟨addr (esp₀ s₀) (4 + 4 * i), 4⟩ ⟨addr (esp₀ s₀) 4, 28⟩
  rw [hp.argAddr_eq (by omega_arith), hp.argAddr_eq (by omega_arith)]
  exact Offset.sub _ (by omega_arith) (by omega_arith)

/-- The arguments are unchanged while only the state and the scratch buffer are written. -/
theorem arg_frame {m : Mem} (hf : Frame [stR s₀, scrR s₀] s₀.mem m) {i : Nat} (hi : i < 7) :
    m.readW (addr (esp₀ s₀) (4 + 4 * i)) 32 = arg s₀ i := by
  refine (hf.readW (r := ⟨argAddr s₀ i, 4⟩) (Region.contains_self _ _) ?_ (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hp.arg_st.sub_left (hp.arg_sub hi), hp.arg_scr.sub_left (hp.arg_sub hi)⟩

theorem blk_toNat {i : Nat} (hi : i < nb s₀) :
    (blkAddr s₀ i).toNat = (bp s₀).toNat + 128 * i := by
  have := hp.blk_fits
  simp only [blkAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 128 * i) (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]

theorem blk_fit {i : Nat} (hi : i < nb s₀) : (blkAddr s₀ i).toNat + 128 ≤ 2 ^ 32 := by
  have := hp.blk_fits; rw [hp.blk_toNat hi]; omega_arith

theorem blk_addr {i : Nat} (hi : i < nb s₀) :
    (blkAddr s₀ i).setWidth 64 = (bp s₀).setWidth 64 + BitVec.ofNat 64 (128 * i) :=
  addr_eq (x := bp s₀) (k := 128 * i) (by have := hp.blk_fits; omega_arith)

theorem blk_sub {i : Nat} (hi : i < nb s₀) :
    Region.Sub ⟨(blkAddr s₀ i).setWidth 64, 128⟩ (blR s₀) := by
  have := hp.blk_fits
  rw [hp.blk_addr hi]; exact sub_offset (by omega_arith) (by omega_arith)

theorem blk_rd {i : Nat} (hi : i < nb s₀) {o : Nat} (ho : o + 4 ≤ 128) :
    InRegions (s₀.rd ++ s₀.wr) (addr (blkAddr s₀ i) o) 4 := by
  refine ⟨blR s₀, by simp [hp.rd], ?_⟩
  rw [show addr (blkAddr s₀ i) o = addr (bp s₀) (128 * i + o) by
    simp only [addr, blkAddr, BitVec.add_assoc, BitVec.ofNat_add]]
  exact contains_addr (by have : i + 1 ≤ nb s₀ := hi; omega_arith) (by omega_arith) hp.blk_fits

theorem blk_disj {i : Nat} (hi : i < nb s₀) :
    ∀ r ∈ [stR s₀, scrR s₀], Region.Disjoint ⟨(blkAddr s₀ i).setWidth 64, 128⟩ r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hp.blk_st.sub_left (hp.blk_sub hi), hp.blk_scr.sub_left (hp.blk_sub hi)⟩

/-- The words of `scratch` from offset 256 on (the parameters and the saved
registers) are unchanged while only `scratch[0, 256)` or the state is written. -/
theorem high_frame {m m' : Mem}
    (hf : Frame [⟨(scr s₀).setWidth 64, 256⟩] m m' ∨ Frame [stR s₀] m m') {d : Nat}
    (hd : 256 ≤ d) (hd' : d + 4 ≤ 512) :
    m'.readW (addr (scr s₀) d) 32 = m.readW (addr (scr s₀) d) 32 := by
  have hc : (⟨addr (scr s₀) d, 4⟩ : Region).Contains (addr (scr s₀) d) (32 / 8) :=
    Region.contains_self _ _
  have := hp.scr_fits
  rcases hf with hf | hf
  · refine hf.readW hc ?_ (by decide)
    simp only [List.mem_singleton, forall_eq]
    rw [addr_eq (by omega_arith)]
    exact Offset.disjoint_base _ hd (by omega_arith)
  · refine hf.readW hc ?_ (by decide)
    simp only [List.mem_singleton, forall_eq]
    refine Region.Disjoint.sub_left hp.st_scr.symm ?_
    rw [addr_eq (by omega_arith)]
    exact Offset.sub_base _ (by omega_arith)

theorem high_frame64 {m m' : Mem}
    (hf : Frame [⟨(scr s₀).setWidth 64, 256⟩] m m' ∨ Frame [stR s₀] m m') {d : Nat}
    (hd : 256 ≤ d) (hd' : d + 8 ≤ 512) :
    rd64 m' (scr s₀) d = rd64 m (scr s₀) d := by
  simp only [rd64]
  rw [hp.high_frame hf hd (by omega_arith), hp.high_frame hf (by omega_arith) hd']

end Pre

/-! ## 64-bit words in `scratch` -/

/-- Two 8-byte words at offsets `o` and `o'` do not overlap. -/
abbrev Sep8 (o o' : Nat) : Prop := o + 8 ≤ o' ∨ o' + 8 ≤ o

section
variable {B : BitVec 32} (hfit : B.toNat + 512 ≤ 2 ^ 32)
include hfit

theorem rw64_ne (m : Mem) (x : BitVec 64) {o o' : Nat} (h : o + 8 ≤ 512) (h' : o' + 8 ≤ 512)
    (hs : Sep8 o o') : rd64 (write64 m B o x) B o' = rd64 m B o' :=
  rd64_write64_ne m x (by omega_arith) (by omega_arith) hs

theorem rw64_self (m : Mem) (x : BitVec 64) {o : Nat} (h : o + 8 ≤ 512) :
    rd64 (write64 m B o x) B o = x :=
  rd64_write64_self m x (by omega_arith)

theorem rw32_ne (m : Mem) (x : BitVec 32) {o o' : Nat} (h : o + 4 ≤ 512) (h' : o' + 4 ≤ 512)
    (hs : o + 4 ≤ o' ∨ o' + 4 ≤ o) : (m.writeW (addr B o) x).readW (addr B o') 32 = m.readW (addr B o') 32 :=
  readW_writeW_addr m x (by omega_arith) (by omega_arith) hs.symm

end

/-- A 64-bit word in memory, as its halves. -/
theorem rd64_eq {m : Mem} {x : BitVec 32} {o : Nat} (h : x.toNat + o + 8 ≤ 2 ^ 32) :
    rd64 m x o = m.readW (x.setWidth 64 + BitVec.ofNat 64 o) 64 := by
  rw [readW64, show x.setWidth 64 + BitVec.ofNat 64 o + 4 = x.setWidth 64 + BitVec.ofNat 64 (o + 4) from
      Offset.add_ofNat_add_ofNat _ _ 4, ← addr_eq (by omega_arith), ← addr_eq (by omega_arith)]
  rfl

theorem stateAt_rd64 {x : BitVec 32} (hfit : x.toNat + 64 ≤ 2 ^ 32) (m : Mem) {k : Nat} (hk : k < 8) :
    (stateAt 64 m (x.setWidth 64))[k] = rd64 m x (8 * k) := by
  simp only [stateAt, Vector.getElem_ofFn]
  rw [rd64_eq (by omega_arith)]

/-! ## The IV -/

section
variable {rest : List Instr} {Q : State → Prop} {B : BitVec 32} {s : State}

theorem ivWord_ok (hD : s.gpr .esi = B) (hA : Acc s.wr B 512) {k : Nat} (hk : ivOff k + 8 ≤ 512)
    (v : BitVec 64)
    (K : ∀ s', (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      s'.mem = write64 s.mem B (ivOff k) v → WP isa (.block rest) s' Q) :
    WP isa (.block (ivWord k v ++ rest)) s Q := by
  simp only [ivWord, List.cons_append, List.nil_append]
  refine wp_movi fun s₁ u₁ => wp_store (ea_of (by rw [u₁.other _ (by decide), hD]) _)
    (by rw [u₁.wr]; exact hA _ (by omega_arith)) fun s₂ u₂ => wp_movi fun s₃ u₃ =>
    wp_store (ea_of (by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hD]) _)
    (by rw [u₃.wr, u₂.wr, u₁.wr]; exact hA _ (by omega_arith)) fun s₄ u₄ => K s₄ ?_ ?_ ?_ ?_
  · intro r hr; rw [u₄.gpr, u₃.other r hr, u₂.gpr, u₁.other r hr]
  · rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  · rw [u₄.mem, u₃.gpr, u₃.mem, u₂.mem, u₁.gpr, u₁.mem]; rfl

end

/-! ## Advancing to the next block -/

section
variable {rest : List Instr} {Q : State → Prop} {s : State}

theorem wp_movC {d : Reg} {src : Src} {v : BitVec 32} (h : readSrc s src = some v)
    (k : ∀ s', Upd s s' d v → s'.cf = s.cf → WP isa (.block rest) s' Q) :
    WP isa (.block (.mov d src :: rest)) s Q :=
  Proof.Sha256.X86.Stream.WP.cons (s' := s.setReg d v) (by simp [exec, h])
    (k _ (Upd.setReg _ _ _) rfl)

theorem wp_storeC {m : MemOp} {r : Reg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 4)
    (k : ∀ s', Mupd s s' (s.mem.writeW a (s.gpr r)) → s'.cf = s.cf → s'.zf = s.zf →
      WP isa (.block rest) s' Q) :
    WP isa (.block (.store m r :: rest)) s Q := by
  refine Proof.Sha256.X86.Stream.WP.cons (s' := { s with mem := s.mem.writeW a (s.gpr r) }) ?_
    (k _ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl)
  simp [exec, State.store32, ha, hout]

theorem wp_adcC {d : Reg} {v : BitVec 32} {c : Bool} (hc : s.cf = some c)
    (k : ∀ s', Upd s s' d (s.gpr d + v + (BitVec.ofBool c).setWidth 32) →
      s'.cf = some (decide (2 ^ 32 ≤ (s.gpr d).toNat + v.toNat + c.toNat)) →
      WP isa (.block rest) s' Q) :
    WP isa (.block (.alu .adc d (.imm v) :: rest)) s Q :=
  Proof.Sha256.X86.Stream.WP.cons (by simp [exec, execAlu, readSrc, hc]; rfl)
    (k _ (Upd.flags _ _ _ _ _ _) rfl)

theorem wp_addC {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d + v) → s'.cf = some (decide (2 ^ 32 ≤ (s.gpr d).toNat + v.toNat)) →
      WP isa (.block rest) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: rest)) s Q :=
  Proof.Sha256.X86.Stream.WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) rfl)

end

/-- The parameters after `advance`: the block's address and the 128-bit
counter advanced by 128 bytes, and the count of blocks decremented. -/
def advMem (B : BitVec 32) (m : Mem) : Mem :=
  let T0 := m.readW (addr B tOff) 32
  let T1 := m.readW (addr B (tOff + 4)) 32
  let T2 := m.readW (addr B (tOff + 8)) 32
  let T3 := m.readW (addr B (tOff + 12)) 32
  let c0 := decide (2 ^ 32 ≤ T0.toNat + (128 : BitVec 32).toNat)
  let c1 := decide (2 ^ 32 ≤ T1.toNat + (0 : BitVec 32).toNat + c0.toNat)
  let c2 := decide (2 ^ 32 ≤ T2.toNat + (0 : BitVec 32).toNat + c1.toNat)
  ((((((m.writeW (addr B blOff) (m.readW (addr B blOff) 32 + 128)).writeW (addr B tOff)
    (T0 + 128)).writeW (addr B (tOff + 4)) (T1 + 0 + (BitVec.ofBool c0).setWidth 32)).writeW
    (addr B (tOff + 8)) (T2 + 0 + (BitVec.ofBool c1).setWidth 32)).writeW (addr B (tOff + 12))
    (T3 + 0 + (BitVec.ofBool c2).setWidth 32)).writeW (addr B nOff) (m.readW (addr B nOff) 32 - 1))

theorem advance_ok {B : BitVec 32} (hfit : B.toNat + 512 ≤ 2 ^ 32) {s : State}
    (hD : s.gpr .esi = B) (hA : Acc s.wr B 512) :
    WP isa (.block advance) s fun s' =>
      s'.mem = advMem B s.mem ∧ s'.zf = some (s.mem.readW (addr B nOff) 32 - 1 == 0) ∧
      (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have r32 := rw32_ne hfit
  have inr : ∀ (rs : List Region) (o : Nat), o + 4 ≤ 512 → InRegions (rs ++ s.wr) (addr B o) 4 :=
    fun rs o ho => let ⟨r, hr, hc⟩ := hA o ho; ⟨r, List.mem_append_right _ hr, hc⟩
  unfold advance
  -- The block's address.
  refine wp_movm (ea_of hD _) (mem_rd (hA blOff (by decide))) fun s₁ u₁ => ?_
  refine wp_addC fun s₂ u₂ _ => ?_
  have e₂ : s₂.gpr .esi = B := by rw [u₂.other _ (by decide), u₁.other _ (by decide), hD]
  have w₂ : s₂.wr = s.wr := by rw [u₂.wr, u₁.wr]
  refine wp_storeC (ea_of e₂ _) (by rw [w₂]; exact hA blOff (by decide)) fun s₃ u₃ _ _ => ?_
  -- The counter.
  refine wp_movm (ea_of (by rw [u₃.gpr, e₂]) _) (by rw [u₃.wr, w₂]; exact inr _ tOff (by decide))
    fun s₄ u₄ => ?_
  refine wp_addC fun s₅ u₅ c₅ => ?_
  have e₅ : s₅.gpr .esi = B := by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, e₂]
  have w₅ : s₅.wr = s.wr := by rw [u₅.wr, u₄.wr, u₃.wr, w₂]
  refine wp_storeC (ea_of e₅ _) (by rw [w₅]; exact hA tOff (by decide)) fun s₆ u₆ f₆ _ => ?_
  refine wp_movC (readSrc_mem (by rw [u₆.gpr, e₅]) (by rw [u₆.wr, w₅]; exact inr _ (tOff + 4) (by decide)))
    fun s₇ u₇ f₇ => ?_
  refine wp_adcC (f₇.trans (f₆.trans c₅)) fun s₈ u₈ c₈ => ?_
  have e₈ : s₈.gpr .esi = B := by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, e₅]
  have w₈ : s₈.wr = s.wr := by rw [u₈.wr, u₇.wr, u₆.wr, w₅]
  refine wp_storeC (ea_of e₈ _) (by rw [w₈]; exact hA (tOff + 4) (by decide)) fun s₉ u₉ f₉ _ => ?_
  refine wp_movC (readSrc_mem (by rw [u₉.gpr, e₈]) (by rw [u₉.wr, w₈]; exact inr _ (tOff + 8) (by decide)))
    fun s₁₀ u₁₀ f₁₀ => ?_
  refine wp_adcC (f₁₀.trans (f₉.trans c₈)) fun s₁₁ u₁₁ c₁₁ => ?_
  have e₁₁ : s₁₁.gpr .esi = B := by rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, e₈]
  have w₁₁ : s₁₁.wr = s.wr := by rw [u₁₁.wr, u₁₀.wr, u₉.wr, w₈]
  refine wp_storeC (ea_of e₁₁ _) (by rw [w₁₁]; exact hA (tOff + 8) (by decide)) fun s₁₂ u₁₂ f₁₂ _ => ?_
  refine wp_movC (readSrc_mem (by rw [u₁₂.gpr, e₁₁]) (by rw [u₁₂.wr, w₁₁]; exact inr _ (tOff + 12) (by decide)))
    fun s₁₃ u₁₃ f₁₃ => ?_
  refine wp_adcC (f₁₃.trans (f₁₂.trans c₁₁)) fun s₁₄ u₁₄ _ => ?_
  have e₁₄ : s₁₄.gpr .esi = B := by rw [u₁₄.other _ (by decide), u₁₃.other _ (by decide), u₁₂.gpr, e₁₁]
  have w₁₄ : s₁₄.wr = s.wr := by rw [u₁₄.wr, u₁₃.wr, u₁₂.wr, w₁₁]
  refine wp_storeC (ea_of e₁₄ _) (by rw [w₁₄]; exact hA (tOff + 12) (by decide)) fun s₁₅ u₁₅ _ _ => ?_
  -- The count.
  refine wp_movm (ea_of (by rw [u₁₅.gpr, e₁₄]) _)
    (by rw [u₁₅.wr, w₁₄]; exact inr _ nOff (by decide)) fun s₁₆ u₁₆ => ?_
  refine wp_subi fun s₁₇ u₁₇ z₁₇ => ?_
  have e₁₇ : s₁₇.gpr .esi = B := by rw [u₁₇.other _ (by decide), u₁₆.other _ (by decide), u₁₅.gpr, e₁₄]
  have w₁₇ : s₁₇.wr = s.wr := by rw [u₁₇.wr, u₁₆.wr, u₁₅.wr, w₁₄]
  refine wp_storeC (ea_of e₁₇ _) (by rw [w₁₇]; exact hA nOff (by decide)) fun s₁₈ u₁₈ _ z₁₈ =>
    WP.block_nil ⟨?_, ?_, fun r hr => ?_, ?_, ?_⟩
  · simp (disch := decide) only [advMem, u₁₈.mem, u₁₇.gpr, u₁₇.mem, u₁₆.gpr, u₁₆.mem,
      u₁₅.mem, u₁₄.gpr, u₁₄.mem, u₁₃.gpr, u₁₃.mem, u₁₂.mem, u₁₁.gpr, u₁₁.mem,
      u₁₀.gpr, u₁₀.mem, u₉.mem, u₈.gpr, u₈.mem, u₇.gpr, u₇.mem, u₆.mem, u₅.gpr,
      u₅.mem, u₄.gpr, u₄.mem, u₃.mem, u₂.gpr, u₂.mem, u₁.gpr, u₁.mem, r32]
  · rw [z₁₈, z₁₇]
    simp (disch := decide) only [u₁₆.gpr, u₁₅.mem, u₁₄.mem, u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem,
      u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, r32]
  · rw [u₁₈.gpr, u₁₇.other r hr, u₁₆.other r hr, u₁₅.gpr, u₁₄.other r hr, u₁₃.other r hr, u₁₂.gpr,
      u₁₁.other r hr, u₁₀.other r hr, u₉.gpr, u₈.other r hr, u₇.other r hr, u₆.gpr, u₅.other r hr,
      u₄.other r hr, u₃.gpr, u₂.other r hr, u₁.other r hr]
  · rw [u₁₈.rd, u₁₇.rd, u₁₆.rd, u₁₅.rd, u₁₄.rd, u₁₃.rd, u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd,
      u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₁₈.wr, w₁₇]

end VG.Proof.Blake2.X86.CompressB
