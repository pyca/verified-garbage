module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group2
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Boundary
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# The P-384 IFMA inversion on x86-64: a pass

A pass is the first group, the hand-over, the second group and the
boundary. From the words a pass starts from (`PIn`, `PassPre`), it ends
where the next pass starts (`pass_ok`): the next pass's words (`PIn.next`)
are functions of this one's.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Divstep52 (Regs Word)

/-- What a pass starts from: the lanes' update, `f_0`, `g_0`, `f_h`, `g_h` and the steps' registers. -/
structure PIn where
  U : UIn
  f : BitVec 64
  g0 : BitVec 64
  fh : BitVec 64
  gh : BitVec 64
  w : Regs Word

namespace PIn
variable (P : PIn)
/-- The registers after the first group's steps. -/
def w1 : Regs Word := Nat.repeat doitStep 26 P.w
def gam : BitVec 64 := gamW P.f P.g0 P.fh P.gh
def v1 : BitVec 64 := v1W P.w1.a
def r1 : BitVec 64 := r1W P.w1.g
def a2 : BitVec 64 := a2W P.w1.a P.v1 (P.gam <<< 6)
def b2 : BitVec 64 := b2W P.w1.g P.r1 ((P.gam <<< 6) + (P.gam <<< 6))
/-- The registers at the second group's start, and after its steps. -/
def w2 : Regs Word := ⟨P.a2, P.b2 ||| (1 : BitVec 64) <<< (60 : Nat), P.w1.c⟩
def w3 : Regs Word := Nat.repeat doitStep 25 P.w2
/-- What the boundary starts from. -/
def I : BIn :=
  ⟨P.w3.a, P.w3.g, P.w3.c, P.b2 >>> 7, fiW (P.a2 >>> 6),
    uW (pW P.v1 P.g0 P.w1.a 0xffffffffffffffc0 20) (fiW P.f),
    uW (pW P.r1 P.g0 P.w1.g 0xffffffffffffff80 19) (fiW P.f), nd2 P.v1, nd2 P.r1,
    P.U.outW 0 0, P.U.outW 0 1, P.U.outW 1 0, P.U.outW 1 1, P.U.outW 2 0, P.U.outW 2 1⟩
/-- The next update's inputs. -/
def U' : UIn :=
  { P.U.next with
    nd := fun k => if k % 2 = 0 then P.I.a1 else P.I.a4
    nc := fun k => if k % 2 = 0 then P.I.a2 else P.I.a3
    b1 := fun k => (kmovw (smW P.I.a1 P.I.a4)).getLsbD k
    b2 := fun k => (kmovw (smW P.I.a2 P.I.a3)).getLsbD k }
/-- The next pass's words. -/
def next : PIn :=
  ⟨P.U', P.I.fl &&& 0x3ffffff, P.I.gl &&& 0x3ffffff, P.I.fl >>> 26, P.I.gl >>> 26,
    ⟨(P.I.fl <<< 38) >>> 32, ((P.I.gl <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat), P.I.c⟩⟩
end PIn

/-- Where a pass starts. -/
def PassPre (P : PIn) (s : State) : Prop :=
  Sc1 P.f P.g0 P.fh P.gh (s.gpr .rdi) 0 s ∧ Base P.U s ∧ Chain P.w 0 Rot.init s ∧
    sl s.mem (s.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat)

/-- The slots a pass keeps: below `CSAVE`, `BIASC`'s, from `MV` on. -/
def PSlots (s s' : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CSAVE ∨ (BIASC ≤ o ∧ o + n / 8 ≤ ND) ∨ MV ≤ o) →
    sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n

theorem pass_eq : pass = (group 26 26 Rot.init side1).1 ++ (handover rot1).1 ++ (group 25 25 rot2 side2).1 ++
    boundary rot3 := by
  have e1 : group 26 26 Rot.init side1 = ((group 26 26 Rot.init side1).1, rot1) := Prod.ext rfl group1_rot
  have e2 : handover rot1 = ((handover rot1).1, rot2) := Prod.ext rfl handover_rot
  have e3 : group 25 25 rot2 side2 = ((group 25 25 rot2 side2).1, rot3) := Prod.ext rfl group2_rot
  unfold pass
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  rw [e3]

theorem rotOk2 : RotOk rot2 := by unfold RotOk; decide
theorem rotIn2 : RotIn rot2 := by
  intro x hx
  simp only [rot2, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem rotOkI : RotOk Rot.init := by unfold RotOk; decide

theorem BOut.vy {s s' : State} (h : BOut s s') (r : VReg) : s'.vy r = s.vy r := by
  obtain ⟨h1, h2, h3, -⟩ := h
  cases r <;> simp only [State.vy, State.ymm, h1, h2, h3]

theorem dump_quad {U : UIn} {s : State} (hP : Prog U 8 s) {j k : Nat} (hj : j < 3) (hk : k < 4) :
    sl s.mem (s.gpr .rdi) (X0 + 32 * j + 8 * k) 64 = U.outW j k := by
  rw [← sl_quad _ _ _ hk]; exact (hP k hk).2.2.2 j (by omega) hj

theorem notB : ∀ y, y ∉ PRegs → y ∉ BRegs := by intro y; cases y <;> decide
theorem notH : ∀ y, y ∉ PRegs → y ∉ [Reg.r9, .rcx, .r12, .r13, .r14, .r15] := by intro y; cases y <;> decide

theorem quad_cases {k : Nat} (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

/-- A pass, from where it starts to where the next starts. -/
theorem pass_ok (P : PIn) {s : State} (h : PassPre P s) :
    WP isa (.block pass) s fun s' => PassPre P.next s' ∧ GKeep PRegs s s' ∧ PSlots s s' := by
  obtain ⟨hSc, hB, hC, h11⟩ := h
  rw [pass_eq, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine (group1_ok P.U P.f P.g0 P.fh P.gh P.w hSc hB hC).mono fun s1 ⟨c1, b1, p1, ch1, _, k1, m1⟩ => ?_
  rw [group1_rot] at ch1
  obtain ⟨hF1, sp1, -, g01, -, -, fi1, gm64, gm128⟩ := c1
  have e1 : (⟨s1.gpr .r9, s1.gpr .r11, s1.gpr .rdx⟩ : Regs Word) = P.w1 := ch1.2.2
  have a1 : s1.gpr .r9 = P.w1.a := congrArg Regs.a e1
  have bp1 : s1.gpr .r11 = P.w1.g := congrArg Regs.g e1
  have dx1 : s1.gpr .rdx = P.w1.c := congrArg Regs.c e1
  have h11' : sl s1.mem (s1.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat) := by
    rw [sp1, m1 _ _ (by decide) (by decide) (by decide) (by decide)]; exact h11
  refine (handover_ok hF1 h11').mono fun s2 hh => ?_
  obtain ⟨h13, h14, h9, h15, hcx, -, hk2, hv2, hF2, ao, bo, g0b, sf2⟩ := hh
  have rsp2 : s2.gpr .rdi = s1.gpr .rdi := hk2 .rdi (by decide)
  have q9 : s2.gpr .r9 = P.a2 := by rw [h9, a1, sp1, gm64]; rfl
  have q15 : s2.gpr .r15 = P.a2 >>> 6 := by rw [h15, a1, sp1, gm64]; rfl
  have qcx : s2.gpr .rcx = P.b2 ||| (1 : BitVec 64) <<< (60 : Nat) := by rw [hcx, bp1, sp1, gm128]; rfl
  have q13 : s2.gpr .r13 = P.v1 := by rw [h13, a1]; rfl
  have q14 : s2.gpr .r14 = P.r1 := by rw [h14, bp1]; rfl
  have sl2 : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ G0B ∨ BOLD + 8 ≤ o) →
      sl s2.mem (s2.gpr .rdi) o n = sl s1.mem (s1.gpr .rdi) o n := by
    intro o n a b c; rw [rsp2]; exact sf2 o n a b c
  have hm2 : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s2.mem (s2.gpr .rdi) o 256 = sl s1.mem (s1.gpr .rdi) o 256 :=
    fun o a b => sl2 o 256 (by decide) (by omega) (Or.inr (by simp only [BOLD]; omega))
  have sc2 : Sc2 (P.a2 >>> 6) P.g0 (fiW P.f) P.w1.a P.w1.g P.v1 P.r1 (s2.gpr .rdi) 0 s2 :=
    ⟨hF2, rfl, q15, by rw [sl2 _ _ (by decide) (by decide) (by decide), sp1]; exact g01,
      by rw [sl2 _ _ (by decide) (by decide) (by decide), sp1]; exact fi1,
      by rw [rsp2, ao, a1], by rw [rsp2, bo, bp1], q13, q14⟩
  have ch2 : Chain P.w2 0 rot2 s2 := by
    refine ⟨rotOk2, by rw [hk2 .r10 (by decide)]; exact ch1.2.1, ?_⟩
    show (⟨s2.gpr .r9, s2.gpr .rcx, s2.gpr .rdx⟩ : Regs Word) = P.w2
    rw [q9, qcx, hk2 .rdx (by decide), dx1]; rfl
  refine (group2_ok P.U (P.a2 >>> 6) P.g0 (fiW P.f) P.w1.a P.w1.g P.v1 P.r1 P.w2 sc2 (p1.of hv2.vy hm2)
    (b1.of hv2.vy hv2.2.2.2.1 hm2) ch2 rotIn2).mono fun s3 ⟨c3, p3, b3, sk3, ch3, _, k3⟩ => ?_
  have rsp3 : s3.gpr .rdi = s2.gpr .rdi := k3 .rdi (by decide)
  have e3 : (⟨s3.gpr .r9, s3.gpr .rbx, s3.gpr .r8⟩ : Regs Word) = P.w3 := ch3.2.2
  obtain ⟨hF3, -, -, -, -, -, -, hv1, hr1, hu1, hq1, hfib⟩ := c3
  have sk3' : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ FIB ∨ R1 + 8 ≤ o) →
      sl s3.mem (s3.gpr .rdi) o n = sl s2.mem (s2.gpr .rdi) o n := by
    intro o n a b c; rw [rsp3]; exact sk3 o n a b c
  have bd0 : Bd P.I (s3.gpr .rdi) 0 s3 := by
    refine ⟨hF3, rfl, by rw [sk3' _ _ (by decide) (by decide) (by decide), sl2 _ _ (by decide) (by decide) (by decide)]; exact h11', congrArg Regs.c e3,
      ?_, by rw [rsp3]; exact hfib, by rw [rsp3]; exact hu1, by rw [rsp3]; exact hq1, by rw [rsp3]; exact hv1,
      by rw [rsp3]; exact hr1, dump_quad p3 (j := 0) (k := 0) (by decide) (by decide),
      dump_quad p3 (j := 0) (k := 1) (by decide) (by decide), dump_quad p3 (j := 1) (k := 0) (by decide) (by decide),
      dump_quad p3 (j := 1) (k := 1) (by decide) (by decide), dump_quad p3 (j := 2) (k := 0) (by decide) (by decide),
      dump_quad p3 (j := 2) (k := 1) (by decide) (by decide), congrArg Regs.a e3, congrArg Regs.g e3⟩
    rw [sk3' _ _ (by decide) (by decide) (by decide), rsp2, g0b, bp1, sp1, gm128]; rfl
  refine (boundary_ok bd0).mono fun s4 ⟨bd, bo⟩ => ?_
  obtain ⟨hF4, hsp4, h114, -, -, -, -, -, -, -, -, -, -, -, -, -, n9, n12, nbx, nbp, n10, nfh, ng0, ngh, nnd,
    nk1, nk2⟩ := bd
  have qv4 : ∀ r k, qv s4 r k = qv s3 r k := fun r k => by
    show VG.X86_64.qword256 (s4.vy r) k = VG.X86_64.qword256 (s3.vy r) k
    rw [bo.vy r]
  have sl4 : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ CSAVE ∨ GH + 8 ≤ o) →
      (o + n / 8 ≤ ND ∨ NC + 32 ≤ o) → sl s4.mem (s4.gpr .rdi) o n = sl s3.mem (s3.gpr .rdi) o n := by
    intro o n a b c d; rw [hsp4]; exact bo.2.2.2.2.2.2.2 o n a b c d
  refine ⟨⟨⟨hF4, rfl, n12, by rw [hsp4]; exact ng0, by rw [hsp4]; exact nfh, by rw [hsp4]; exact ngh, trivial⟩,
    fun k hk => ?_, ⟨rotOkI, n10, ?_⟩, by rw [hsp4]; exact h114⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨bM, bZ, bMi, bD, bB, -, -, -, -, bx⟩ := b3 k hk
    refine ⟨by rw [qv4]; exact bM, by rw [qv4]; exact bZ, by rw [qv4]; exact bMi, by rw [qv4]; exact bD,
      by rw [qv4]; exact bB, by rw [nk1]; rfl, by rw [nk2]; rfl, ?_, ?_, fun j hj => ⟨by rw [qv4]; exact (bx j hj).1,
      ?_⟩⟩
    · unfold qword256
      rw [sl_quad _ _ _ hk, hsp4]
      rcases quad_cases hk with rfl | rfl | rfl | rfl
      · exact nnd.1
      · exact nnd.2.1
      · exact nnd.2.2.1
      · exact nnd.2.2.2.1
    · unfold qword256
      rw [sl_quad _ _ _ hk, hsp4]
      rcases quad_cases hk with rfl | rfl | rfl | rfl
      · exact nnd.2.2.2.2.1
      · exact nnd.2.2.2.2.2.1
      · exact nnd.2.2.2.2.2.2.1
      · exact nnd.2.2.2.2.2.2.2
    · rw [sl4 _ _ (by decide) (by simp only [MV]; omega) (Or.inr (by simp only [MV, GH]; omega))
        (Or.inr (by simp only [MV, NC]; omega))]
      exact (bx j hj).2
  · show (⟨s4.gpr .r9, s4.gpr .rbx, s4.gpr .r11⟩ : Regs Word) = _
    rw [n9, nbx, nbp]; rfl
  · rw [bo.2.2.2.2.2.2.1 y (notB y hy), k3 y hy, hk2 y (notH y hy), k1 y hy]
  · intro o n a b c
    have sp4 : s4.gpr .rdi = s.gpr .rdi := by rw [hsp4, rsp3, rsp2, sp1]
    simp only [CSAVE, BIASC, ND, MV] at c
    conv_lhs => rw [← sp4]
    set_option linter.unusedSimpArgs false in
    rw [sl4 o n a (by omega) (by simp only [CSAVE, GH]; omega) (by simp only [ND, NC, MV]; omega),
      sk3' o n a (by omega) (by simp only [FIB, R1]; omega), sl2 o n a (by omega) (by simp only [G0B, BOLD]; omega),
      sp1]
    exact m1 o n a b (by simp only [FI, GAM128]; omega) (by simp only [X0]; omega)

/-! ## The loop of passes -/

theorem PassPre.ofF {P : PIn} {s s' : State} (h : PassPre P s) (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r)
    (hv : ∀ r, s'.vy r = s.vy r)
    (hk : s'.kreg = s.kreg) (hF : FrameOk s')
    (hm : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CNT ∨ CSAVE ≤ o) →
      sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) : PassPre P s' := by
  obtain ⟨hSc, hB, hC, h11⟩ := h
  have hsp : s.gpr .rdi = s'.gpr .rdi := (hg .rdi (by decide)).symm
  refine ⟨?_, hB.of hv hk fun o a b => ?_, hC.of (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))
      (hg _ (by decide)),
    by rw [← hsp, hm _ _ (by decide) (by decide) (Or.inl (by decide))]; exact h11⟩
  · rw [← hsp]
    exact hSc.of hF (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))
      (hg _ (by decide)) (hg _ (by decide)) fun o a b => by
        rw [← hSc.2.1]
        exact hm o 64 (by decide) (by simp only [GAM128] at b; omega) (Or.inr (by simp only [G0, CSAVE] at a ⊢; omega))
  · rw [← hsp]; exact hm o 256 (by decide) (by omega) (Or.inr (by simp only [CSAVE]; omega))

theorem PassPre.of {P : PIn} {s s' : State} (h : PassPre P s) (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r)
    (hv : ∀ r, s'.vy r = s.vy r)
    (hk : s'.kreg = s.kreg) (hw : s'.wr = s.wr)
    (hm : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CNT ∨ CSAVE ≤ o) →
      sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) : PassPre P s' :=
  h.ofF hg hv hk (by unfold FrameOk; rw [hw, hg .rdi (by decide)]; exact h.1.1) hm

theorem zf_setFlags (t : State) (a b c d : Option Bool) : (t.setFlags a b c d).zf = c := rfl
theorem zf_setMem' (t : State) (m : Mem) : (setMem t m).zf = t.zf := rfl
theorem zf_setReg' (t : State) (r : Reg) (v : BitVec 64) : (t.setReg r v).zf = t.zf := rfl
theorem zf_arithFlags' (t : State) (x : BitVec 64) (c o : Bool) : (arithFlags t x c o).zf = some (x == 0) := rfl

theorem ofNat_sub_one {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 64) :
    BitVec.ofNat 64 m - 1 = BitVec.ofNat 64 (m - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
  omega

/-- The counter's decrement. -/
theorem dec_ok {s : State} (hF : FrameOk s) {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 64)
    (hc : sl s.mem (s.gpr .rdi) CNT 64 = BitVec.ofNat 64 m) :
    WP isa (.block cntDec) s fun s' =>
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ (∀ r, s'.vy r = s.vy r) ∧ s'.kreg = s.kreg ∧ s'.wr = s.wr ∧
        isa.eval .ne s' = some (decide (m ≠ 1)) ∧
        s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 CNT) (BitVec.ofNat 64 (m - 1)) := by
  unfold FrameOk at hF
  have r1 := fr_rw hF (o := CNT) (k := 8) (by decide)
  have w1 := fr_wr hF (o := CNT) (k := 8) (by decide)
  irun [cntDec, State.load64, ea_fr, r1, store64_setMem, w1, RegUpd.wr_setReg, RegUpd.wr_arithFlags,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags]
  refine ⟨fun r hr => ?_, fun r => by cases r <;> rfl, rfl, rfl, ?_, ?_⟩
  · simp only [gpr_setMem, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ↓reduceIte]
  · simp only [eval]
    rw [zf_setMem', zf_setReg', zf_arithFlags', readW_sl, hc, ofNat_sub_one h1 h2]
    simp only [Option.map_some, Option.some.injEq]
    by_cases hm : m = 1
    · subst hm; decide
    · have : BitVec.ofNat 64 (m - 1) ≠ 0 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this
        omega
      have hb : (BitVec.ofNat 64 (m - 1) == 0) = false := by
        cases hb : (BitVec.ofNat 64 (m - 1) == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) this
      simp only [hb, Bool.not_false, ne_eq, hm, not_false_eq_true, decide_true]
  · show (setMem _ _).mem = _
    simp only [mem_setMem, readW_sl, hc, ofNat_sub_one h1 h2]

/-- The slots the loop keeps: `RBP`'s, `BIASC`'s, from `MV` on. -/
def LSlots (s s' : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CNT ∨ (BIASC ≤ o ∧ o + n / 8 ≤ ND) ∨ MV ≤ o) →
    sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n

theorem pregs_rdi : Reg.rdi ∉ PRegs := by decide

/-- The loop: `n0` passes, the counter from `n0` down. -/
theorem loop_ok (P0 : PIn) {n0 : Nat} (h1 : 1 ≤ n0) (h2 : n0 < 2 ^ 63) {s : State} (h : PassPre P0 s)
    (hc : sl s.mem (s.gpr .rdi) CNT 64 = BitVec.ofNat 64 n0) :
    WP isa (.loop (.block (pass ++ cntDec)) .ne) s fun s' =>
      PassPre (Nat.repeat PIn.next n0 P0) s' ∧ GKeep PRegs s s' ∧ LSlots s s' := by
  refine WP.loop (M := isa) (fun m (t : State) => 1 ≤ m ∧ m ≤ n0 ∧ PassPre (Nat.repeat PIn.next (n0 - m) P0) t ∧
    sl t.mem (t.gpr .rdi) CNT 64 = BitVec.ofNat 64 m ∧ GKeep PRegs s t ∧ LSlots s t) ?_ n0 s
    ⟨h1, Nat.le_refl _, by rw [Nat.sub_self]; exact h, hc, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  intro m t ⟨m1, m2, hP, hcnt, hk, hl⟩
  rw [WP.block_append_iff]
  refine (pass_ok _ hP).mono fun t1 ⟨hP1, k1, sl1⟩ => ?_
  have sp1 : t1.gpr .rdi = t.gpr .rdi := k1 .rdi pregs_rdi
  have c1 : sl t1.mem (t1.gpr .rdi) CNT 64 = BitVec.ofNat 64 m := by
    rw [sp1, sl1 _ _ (by decide) (by decide) (Or.inl (by decide))]; exact hcnt
  refine (dec_ok hP1.1.1 m1 (by omega) c1).mono fun t2 ⟨g2, v2, kr2, w2, e2, me2⟩ => ?_
  have hP2 : PassPre (PIn.next (Nat.repeat PIn.next (n0 - m) P0)) t2 :=
    hP1.of g2 v2 kr2 w2 fun o n a b c => by
      rw [me2]
      exact sl_write _ _ _ a (by omega) (by decide) (by simp only [CNT, CSAVE] at c ⊢; omega)
  have k2 : GKeep PRegs s t2 := fun y hy => by
    rw [g2 y (fun e => hy (e ▸ by decide)), k1 y hy, hk y hy]
  have sp2 : t.gpr .rdi = s.gpr .rdi := hk .rdi pregs_rdi
  have l2 : LSlots s t2 := fun o n a b c => by
    rw [me2, sp1, sp2, sl_write _ _ _ a (by omega) (by decide) (by simp only [CNT, BIASC, ND, MV] at c ⊢; omega), ← sp2,
      sl1 o n a b (by simp only [CNT, CSAVE] at c ⊢; omega), sp2]
    exact hl o n a b c
  have e : PIn.next (Nat.repeat PIn.next (n0 - m) P0) = Nat.repeat PIn.next (n0 - (m - 1)) P0 := by
    rw [show n0 - (m - 1) = (n0 - m) + 1 by omega]; rfl
  rw [e] at hP2
  by_cases hm : m = 1
  · subst hm
    left
    refine ⟨by rw [e2]; rfl, by rw [show n0 = n0 - (1 - 1) by omega]; exact hP2, k2, l2⟩
  · right
    refine ⟨by rw [e2]; simp [hm], m - 1, by omega, by omega, by omega, hP2, ?_, k2, l2⟩
    rw [me2, g2 .rdi (by decide), sl_write_self]

/-- The working area at `rdi`. -/
def area (s : State) : Region := ⟨s.gpr .rdi, FRAME⟩

theorem FrameOk.covers {s : State} (h : FrameOk s) : Covers [area s] s.wr := by
  obtain ⟨r, hr, hc, -⟩ := h
  exact Covers.one ⟨r, hr, hc⟩

/-- The passes, which write only the working area. -/
theorem loop_frame (P0 : PIn) {n0 : Nat} (h1 : 1 ≤ n0) (h2 : n0 < 2 ^ 63) {s : State} (h : PassPre P0 s)
    (hc : sl s.mem (s.gpr .rdi) CNT 64 = BitVec.ofNat 64 n0) :
    WP isa (.loop (.block (pass ++ cntDec)) .ne) s fun s' =>
      PassPre (Nat.repeat PIn.next n0 P0) s' ∧ GKeep PRegs s s' ∧ LSlots s s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
        Frame [area s] s.mem s'.mem := by
  have hF : FrameOk s := h.1.1
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area s]) :=
    ⟨area s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area, FRAME]; omega⟩
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area s])
    (loop_ok P0 h1 h2 (h.ofF (fun _ _ => rfl) (fun _ => rfl) rfl hF' fun _ _ _ _ _ => rfl) hc)
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hP, hk, hl⟩ => ⟨?_, hk, hl, hr, hw, hf⟩
  have e : s'.gpr .rdi = s.gpr .rdi := hk .rdi pregs_rdi
  have hw' : s'.wr = s.wr := hw
  exact hP.ofF (fun _ _ => rfl) (fun _ => rfl) rfl (by unfold FrameOk; rw [hw', e]; exact hF) fun _ _ _ _ _ => rfl

end VG.Proof.Weierstrass.X86_64.Inv52
