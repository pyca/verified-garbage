module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521CombAvx2
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
public import VerifiedGarbage.Proof.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HCombAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical

-- separate module: the signed comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX2: `[k]G` by Hamburg's signed comb

`comb_ok`: the (44,6,2) signed comb of `VG_P521_HCOMB6` in AVX2 vectors
(`Impl/Fe48/X86_64/P521HCombAvx2.lean`) leaves `[k]G` in `R` for every
`0 < k < n`. Its two rounds are the loops over the second round's digits and
then the first's, a doubling between them; no addition fails
(`Proof.P521.hcomb6Safe`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.Avx2.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Comb (t1 cX words_eq sub_in put_ok)
open VG.Proof.Fe48.X86_64.P521.Avx2.Comb (yp mo outX_mo cK cS CK CR cW cK_un cS_un index_ok wv_zero wv_off save_ok Mk cK_cS eK s0_chk s0_le lpR set_ok conv_ok)
open VG.Proof.Fe48.X86_64.P521.HComb (HTab HEnt hpt table_ok digit_ok)
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb (dw0 dw1 dw2 dw3 dw4 mvS)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.P521.Avx2 (sqrSplit sqrTiles mulSplit mulTiles)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The doubling -/

def dBA : List Blk :=
  [.lin (mo (Wide.d0O 9 136)) (dw0 9 SLOTS), .mul, .lin (mo (Wide.d1O 9 136)) (dw1 9 SLOTS), .mul, .lin (mo (Wide.d2O 9 136)) (dw2 9 SLOTS), .mul,
    .lin (mo (Wide.d3O 9 136)) (dw3 9 SLOTS), .mul, .lin (mo (Wide.d4O 9 136)) (dw4 9 SLOTS)]
def dKA : List Ent := Wide.uK 9 136 ++ [⟨yp, 0, 1⟩, ⟨yp, 1, 1⟩, ⟨yp, 2, 1⟩, ⟨yp, 3, 1⟩]

theorem dbl_run : Run par0 9 yp [(4480, 1408)] dKA dBA (Wide.uK 9 136) := by decide +kernel


theorem seqX_dBA {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x dBA = seqX x (Wide.dB 9 136 SLOTS) := by
  simp only [dBA, Wide.dB, seqX, Blk.val, outX_mo]

theorem dblB_eq : Impl.Fe48.X86_64.P521.Avx2.HComb.dblB.inline = seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) dBA := rfl

/-- Slot `SA` to slot `SB`. -/
def m1O : List Out := [⟨145, 0, t1 0⟩, ⟨145, 1, t1 1⟩, ⟨145, 2, t1 2⟩, ⟨145, 3, t1 3⟩, ⟨154, 0, t1 0⟩, ⟨154, 1, t1 1⟩, ⟨154, 2, t1 2⟩, ⟨154, 3, t1 3⟩]
theorem m1_chk : linChk par0 9 cS m1O (mvS 9 SLOTS SA SB) = some () := by decide +kernel
theorem m1_le : LeK (outK cS m1O 1) (Wide.uK 9 136) := by decide +kernel

/-- Slot `SB` to slot `SA`. -/
def m2O : List Out := [⟨145, 0, t1 4⟩, ⟨145, 1, t1 5⟩, ⟨145, 2, t1 6⟩, ⟨145, 3, t1 7⟩, ⟨154, 2, t1 6⟩, ⟨154, 3, t1 7⟩]
theorem m2_chk : linChk par0 9 (Wide.uK 9 136) m2O (mvS 9 SLOTS SB SA) = some () := by decide +kernel
theorem m2_le : LeK (outK (Wide.uK 9 136) m2O 1) cS := by decide +kernel

section
variable {base : Addr}

/-- Stores of `rax` to the words from `o`. -/
theorem st_ok {s : State} (hs : Scr s base 8192) {v : BitVec 64} (hax : s.gpr .rax = v) (o : Nat) : ∀ n, o + 8 * n ≤ 8192 →
    WP isa (.block ((List.range n).map fun j => .store (at_ .rdi (o + 8 * j)) .rax)) s fun t =>
      (∀ j < n, word t.mem base (o + 8 * j) = v) ∧ Unch base [(o, 8 * n)] s.mem t.mem ∧ KeepRegs [] s t
  | 0, _ => WP.block_nil ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl, ⟨fun _ _ => rfl, rfl, rfl⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (st_ok hs hax o n (by omega)) fun t ⟨z, U, k⟩ => ?_
    have hw := hs.nowrap
    have st := hs.of_keepRegs k (by simp)
    have e : t.ea (at_ .rdi (o + 8 * n)) = base + BitVec.ofNat 64 (o + 8 * n) := by
      rw [ea_at, st.rdi]
    have w := in_wr st (d := o + 8 * n) (n := 8) (by omega) (by decide)
    refine WP.block_cons_iff.2 ⟨{ t with mem := t.mem.writeW (base + BitVec.ofNat 64 (o + 8 * n)) (t.gpr .rax) }, by
      simp only [exec, e, State.store64, w, ite_true], WP.block_nil ?_⟩
    have U' : Unch base [(o + 8 * n, 8)] t.mem (t.mem.writeW (base + BitVec.ofNat 64 (o + 8 * n)) (t.gpr .rax)) :=
      (writeW_outside t.mem base _ (by omega)).unch
    refine ⟨fun j hj => ?_, (U.trans U').cover fun w hw => ⟨(o, 8 * (n + 1)), List.mem_singleton_self _, ?_⟩, k.trans ⟨fun _ _ => rfl, rfl, rfl⟩⟩
    · by_cases h : j = n
      · subst h
        rw [word_writeW_self, k.gpr _ (by simp), hax]
      · rw [U'.word (by simp; omega) (by omega), z j (by omega)]
    · simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega

theorem yp_eq : 32 * (yp - 32) = 5056 := by decide

/-- One, `σ`, as the second factors. -/
theorem sg1_ok {s : State} (hc : CR base s) {f : Nat → Fin p} (h : Holds 0 9 s (Wide.uK 9 136) f) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.sg1) s fun t => KeepRegs [.rax] s t ∧ Unch base [(5056, 288)] s.mem t.mem ∧
      Holds 0 9 t (Wide.uK 9 136) f ∧ ∀ k < 4, Hd 0 9 t ⟨yp, k, 1⟩ (1 : Fin p) := by
  have hs := hc.scr
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.sg1
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  have e32 : ∀ j, YS 9 + 32 + 8 * j = 5088 + 8 * j := fun j => by unfold YS; simp
  have e0 : ∀ k, YS 9 + 8 * k = 5056 + 8 * k := fun k => by unfold YS; simp
  simp only [e32, e0]
  refine WP.mono (st_ok sa ax 5088 32 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by simp)
  rw [WP.block_append_iff]
  have h1 : WP isa (.block [.mov32 .rax (.imm 1)]) b fun t => (t.gpr .rax = 1 ∧ t.mem = b.mem) ∧ KeepRegs [.rax] b t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono h1 fun c ⟨⟨cx, cm⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  refine WP.mono (st_ok sc' cx 5056 4 (by decide)) fun t ⟨ot, Ut, kt⟩ => ?_
  have K : KeepRegs [.rax] s t := ((ka.trans (kb.mono (by simp))).trans kc).trans (kt.mono (by simp))
  have st := hs.of_keepRegs K (by decide)
  have U : Unch base [(5056, 288)] s.mem t.mem := by
    rw [← am]; refine (Ub.trans (cm ▸ Ut)).cover fun w hw => ⟨(5056, 288), List.mem_singleton_self _, ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega
  refine ⟨K, U, ?_, fun k hk => ?_⟩
  · exact holds_un 3328 4192 hs.rdi st.rdi U (by decide) (by decide) h
  · rw [ment_hd st.rdi (by decide), yp_eq]
    refine ment_one (ot k hk) fun i hi => ?_
    rw [Ut.word (by simp; omega) (by omega), cm, show 5056 + 8 * k + 32 * (i + 1) = 5088 + 8 * (4 * i + k) by omega]
    exact zb _ (by omega)

/-- The accumulator doubled: what is in slot `SB` after it is the doubling too. -/
theorem dbl_ok {s : State} (hc : CR base s) {A : J3 p} {R P x y : Fin p} (hA : Holds 0 9 s cS (cX 1 A R P x y)) :
    WP isa Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inline s fun t => KeepRegs [.rax] s t ∧ Unch base cW s.mem t.mem ∧ CR base t ∧
      Holds 0 9 t cS (cX 1 A.dbl A.dbl.Y A.dbl.X x y) := by
  have e0 : Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inline = .seq (.block (mvS 9 SLOTS SA SB ++ Impl.Fe48.X86_64.P521.Avx2.HComb.sg1))
      (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.dblB.inline (.block (mvS 9 SLOTS SB SA))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (P := par0) (by decide) hc.ctx hA m1_chk) fun a ⟨⟨_, r⟩, ha⟩ => ?_
  have la : CK base [] s a := .vs hc.scr.rdi (r.vs hc.ctx.small)
  have ra := hc.ck la (by decide)
  have Ha : Holds 0 9 a (Wide.uK 9 136) (Wide.uX 1 A A) := holds_le ha m1_le fun i hi => by
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (one_term _ _).trans (by simp [Wide.uX, cX])
  refine WP.mono (sg1_ok ra Ha) fun b ⟨kb, Ub, Hb, Yb⟩ => ?_
  have lb : CK base [.rax] a b := ⟨kb, Ub.cover (by decide)⟩
  have rb := ra.ck lb (by decide)
  have H : Holds 0 9 b dKA fun i => if i < 8 then Wide.uX 1 A A i else 1 := by
    refine (Holds.mk Hb (K' := [⟨yp, 0, 1⟩, ⟨yp, 1, 1⟩, ⟨yp, 2, 1⟩, ⟨yp, 3, 1⟩]) (y := fun _ => 1) fun i hi => ?_)
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact Yb 0 (by decide)
    · exact Yb 1 (by decide)
    · exact Yb 2 (by decide)
    · exact Yb 3 (by decide)
  rw [dblB_eq]
  refine WP.seq (WP.mono (run_ok pts.fld0 (by decide) dbl_run rb.ctx H (y := Wide.uX 1 A A.dbl) fun i hi => by
    rw [seqX_dBA]; exact Wide.dblX 9 136 SLOTS (Fin.mul_one 1) A A i hi) fun d ⟨vd, _, Hd'⟩ => ?_)
  have ld : CK base [] b d := .vs rb.scr.rdi vd
  have rd := rb.ck ld (by decide)
  refine WP.mono (lin_ok (P := par0) (by decide) rd.ctx Hd' m2_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  have lt : CK base [] d t := .vs rd.scr.rdi (r.vs rd.ctx.small)
  have L := ((la.mono (rs' := [.rax]) (by simp)).trans lb).trans ((ld.trans lt).mono (by simp))
  refine ⟨L.keep, L.unch, rd.ck lt (by decide), holds_le ht m2_le fun i hi => ?_⟩
  have hi : i < 6 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (one_term _ _).trans (by simp [Wide.uX, cX])
end

/-! ## The entries -/

section
variable {base T : Addr}

def ptR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12]

theorem rev_ok (s : State) {i : Nat} (hi : i < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.rev) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (87 - i) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rbx] s t := by
  refine wpk _ ?_ rfl
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.rev
  have e : ∀ i < 88, BitVec.setWidth 64 (87 : BitVec 32) - BitVec.ofNat 64 i = BitVec.ofNat 64 (87 - i) := by decide +kernel
  xrun [hb, e i hi]

/-- The words of the entry that `selPassY` selects, of `32`. -/
theorem sel_wordsH {s t : State} {X : Addr} {m : Nat} (h1 : 1 ≤ m) (hm : m ≤ 32)
    (hv : ∀ c < 9, t.mem.readW (off base (2880 + 16 * c)) 128 = VG.Proof.Weierstrass.X86_64.accVal s.mem X 144 (16 * ·) m 32 c) :
    ∀ i < 18, Mont.word t.mem base (2880 + 8 * i) = s.mem.readW (X + BitVec.ofNat 64 (144 * (m - 1) + 8 * i)) 64 := by
  intro i hi
  have h := congrArg (BitVec.extractLsb' (8 * (8 * (i % 2))) (8 * 8)) (hv (i / 2) (by omega))
  rw [readW_extract _ _ (by omega)] at h
  unfold off at h
  rw [Offset.add_add, show 2880 + 16 * (i / 2) + 8 * (i % 2) = 2880 + 8 * i by omega] at h
  show t.mem.readW (off base (2880 + 8 * i)) 64 = _
  unfold off
  rw [h, VG.Proof.Weierstrass.X86_64.accVal, ite_eq_left ⟨h1, hm⟩, readW_extract _ _ (by omega), Offset.add_add]
  congr 3
  omega

/-- What the code of `point` has done when it stores the entry, for digit `j`. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (B j : Nat) (s g : State) : Prop where
  ck : CK base (.rbx :: ptR) s g
  rbx : g.gpr .rbx = BitVec.ofNat 64 j
  r9 : g.gpr .r9 = sg (!hTop B 6 2 (j % 44) (j / 44))
  r12 : g.gpr .r12 = sg false
  ent : VG.Proof.Fe48.X86_64.P521.Avx2.EntR (xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44))).1 (xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44))).2 g
  ue : Unch base [(2880, 144)] s.mem g.mem

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {i : Nat} (hi : i < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {Q : State → Prop}
    (hQ : ∀ g, PG base xy B (87 - i) s g → WP isa (.block (VG.Impl.Fe48.X86_64.P521.Avx2.saveE ++ Impl.Fe48.X86_64.P521.Avx2.HComb.rev)) g Q) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have hT := hI.tab
  have hj : 87 - i < 88 := by omega
  have he : hIdx B 6 2 ((87 - i) % 44) ((87 - i) / 44) < 32 := hIdx_lt B 6 2 _ _
  have hc44 : (87 - i) % 44 < 44 := Nat.mod_lt _ (by decide)
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (rev_ok s hi hb) fun a0 ⟨⟨a0b, a0m⟩, ka0⟩ sa0 => ?_
  have ha0 := hs.of_keepRegs ka0 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P521.HComb.digit_ok ha0 hj a0b (B := B) (by rw [a0m]; exact hI.dg)) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P521.Avx2.Comb.index_ok (m := hIdx B 6 2 ((87 - i) % 44) ((87 - i) / 44) + 1) (by omega) a1) fun d ⟨⟨d8, d12, dm⟩, kd⟩ sd => ?_
  rw [decide_eq_false (by omega)] at d12
  rw [WP.block_append_iff]
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P521.HComb.table_ok hj (by rw [kd.gpr _ (by decide), ka.gpr _ (by decide), a0b])) fun f ⟨⟨fd, fm⟩, kf⟩ sf => ?_
  have k0 : KeepRegs (.rbx :: ptR) s f := (((ka0.mono (by decide)).trans (ka.mono (by decide))).trans (kd.mono (by decide))).trans (kf.mono (by decide))
  have m0 : f.mem = s.mem := fm.trans (dm.trans (am.trans a0m))
  have hc' := hs.of_keepRegs k0 (by decide)
  rw [sd, sa, sa0, hT.sym] at fd
  have o44 : 4608 * ((87 - i) % 44) + 4608 ≤ 202752 := by omega
  rw [WP.block_append_iff]
  refine WP.mono (selPassYSt_ok hc' (X := T + BitVec.ofNat 64 (4608 * ((87 - i) % 44))) (a := hIdx B 6 2 ((87 - i) % 44) ((87 - i) / 44) + 1) (o := 2880) (n := 9) (st := 144) (H := 32)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by rw [kf.gpr _ (by decide)]; exact d8) fd
    (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) o44) (by decide)) fun g ⟨hv, O, kg⟩ => ?_
  rw [m0] at hv
  have hw := sel_wordsH (by omega) (by omega) hv
  have hg := hc'.of_keepRegs kg (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.EN))]) g fun u =>
      (u.gpr .rdx = g.gpr .rdi + BitVec.ofNat 64 2880 ∧ u.mem = g.mem) ∧ KeepRegs [.rdx] g u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.EN).signExtend 64 = BitVec.ofNat 64 2880 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f' ⟨⟨fd', fm'⟩, kf'⟩ => ?_
  have k1 : CK base (.rbx :: ptR) s f' :=
    ⟨(k0.trans (kg.mono (by decide))).trans (kf'.mono (by decide)), by rw [fm', ← m0]; exact O.unch.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd'' : f'.gpr .rdx = base + BitVec.ofNat 64 2880 := by rw [fd', hg.rdi]
  have tv := hT.val ((87 - i) % 44) hc44 _ he
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal f'.mem (f'.gpr .rdx) (8 * o) 9 =
      wordsVal s.mem T (4608 * ((87 - i) % 44) + 144 * hIdx B 6 2 ((87 - i) % 44) ((87 - i) / 44) + 8 * o) 9 := by
    rw [fd'', wv_off, fm']
    refine words_eq 9 _ _ fun k hk => ?_
    rw [Nat.add_assoc, ← Nat.mul_add, hw _ (by omega), Nat.add_sub_cancel]
    show _ = s.mem.readW (off T _) 64
    unfold off
    rw [Offset.add_add, show 4608 * ((87 - i) % 44) + (144 * hIdx B 6 2 ((87 - i) % 44) ((87 - i) / 44) + 8 * (o + k)) =
      4608 * ((87 - i) % 44) + 144 * hIdx B 6 2 ((87 - i) % 44) ((87 - i) / 44) + 8 * o + 8 * k by omega]
  have w0 := (wv 0 (Or.inl rfl)).trans (by rw [Nat.mul_zero, Nat.add_zero])
  have w1 := (wv 9 (Or.inr rfl)).trans (by rw [show 8 * 9 = 72 from rfl])
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Fe48.X86_64.P521.Avx2.gEnt_ok (by rw [w0]; exact Nat.lt_trans tv.1.1 p_lt) (by rw [w1]; exact Nat.lt_trans tv.1.2 p_lt)
    fun o ho => by rw [fd'', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g' ⟨⟨gg, gm, gr, gw⟩, He⟩ => ?_
  have lg : CK base [] f' g' := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  have k2 := k1.trans (lg.mono (by simp))
  refine hQ g' ⟨k2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), ka.gpr _ (by decide), a0b]
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide)]; exact a9
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide)]; exact d12
  · rw [w0, w1] at He; rw [tv.2]; exact He
  · rw [gm, fm', ← m0]; exact O.unch.mono (by decide)

/-- The point of digit `87 - i` into slot `SE`. -/
theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {i : Nat} (hi : i < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 9 s cS (cX 1 A R P x₀ y₀)) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧
      t.gpr .r12 = sg false ∧ Holds 0 9 t cK (cX 1 A R P (hpt xy B (87 - i)).1 (hpt xy B (87 - i)).2) :=
  pointG_ok hc hI hi hb fun g h => by
    have hg := hc.ck h.ck (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.Fe48.X86_64.P521.Avx2.Comb.save_ok hg h.r9 h.ent (cS_un hc.scr.rdi hg.scr.rdi h.ue (by decide) hA)) fun u ⟨lu, Hu⟩ => ?_
    have k3 := h.ck.trans (lu.mono (by simp))
    refine WP.mono (rev_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans h.rbx)) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb]; congr 1; omega, ?_,
        cK_un (hc.ck k3 (by decide)).scr.rdi ((kt.gpr _ (by decide)).trans ((hc.ck k3 (by decide)).scr.rdi)) (W := []) (by rw [tm]; exact Unch.refl _ _ _) (by simp) Hu⟩
    rw [kt.gpr _ (by decide), lu.keep.gpr _ (by decide)]; exact h.r12

/-- The first point, into slot `SE` alone. -/
theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {i : Nat} (hi : i < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧
      Holds 0 9 t eK (VG.Proof.Fe48.X86_64.P521.eX (hpt xy B (87 - i)).1 (hpt xy B (87 - i)).2) :=
  pointG_ok hc hI hi hb fun g h => by
    have hg := hc.ck h.ck (by decide)
    rw [WP.block_append_iff]
    unfold VG.Impl.Fe48.X86_64.P521.Avx2.saveE
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.Fe48.X86_64.P521.Avx2.sign_ok h.r9 h.ent) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
    have la : CK base [] g a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
    have ra := hg.ck la (by decide)
    refine WP.mono (lin_ok (P := par0) (by decide) ra.ctx Ea s0_chk) fun u ⟨⟨_, r⟩, hu⟩ => ?_
    have lu : CK base [] a u := .vs ra.scr.rdi (r.vs ra.ctx.small)
    have k3 := (h.ck.trans (la.mono (by simp))).trans (lu.mono (by simp))
    have Hu : Holds 0 9 u eK (VG.Proof.Fe48.X86_64.P521.eX (hpt xy B (87 - i)).1 (hpt xy B (87 - i)).2) := holds_le hu s0_le fun i hi => by
      have hi : i < 2 := hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact one_term _ _
    refine WP.mono (rev_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans ((la.keep.gpr _ (by decide)).trans h.rbx))) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb]; congr 1; omega, fun j hj => ?_⟩
    have e := Hu j hj
    have hj2 : j < 2 := hj
    have hb2 : (eK.getD j .zero).b = 136 ∧ (eK.getD j .zero).k < 4 := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    exact hd_unch (hc.ck k3 (by decide)).scr.rdi ((kt.gpr _ (by decide)).trans ((hc.ck k3 (by decide)).scr.rdi)) (W := []) (by rw [tm]; exact Unch.refl _ _ _)
      ⟨by omega, by omega, hb2.2⟩ (by simp) e
end

/-! ## The additions -/

section
variable {C : Curve}

/-- A mixed addition of `[d]P` to `[z]P`, where neither `z` nor `z - d` is a multiple of `n`. -/
theorem madd_z (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {z d : Int} (hz : ¬ (C.n : Int) ∣ z) (hzd : ¬ (C.n : Int) ∣ z - d) {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul z P)) {x y : Fe C}
    (he : Rep C x y 1 (zmul d P)) :
    InvJ C (A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X)).X (A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X)).Z (zmul (z + d) P) := by
  have r := rep1 hC he
  have ne : zmul z P ≠ .affine x y := fun e => by
    rw [← r] at e
    exact hzd (Window5.zmul_dvd hC hO hP hP0 e)
  have on : onCurve C (Point.affine x y) = true := by rw [← r]; exact hC.onCurve_zmul hP _
  have := InvJ.madd hC ha (hC.onCurve_zmul hP _) on hA (hz_ne hC hO hP hP0 hz hA) ne
  have e' := J3.next_eq A x y
  rw [← e', ← r, hC.add_zmul hP] at this
  exact this

/-- A doubling of `[z]P`. -/
theorem dbl_z (hC : Law C) (ha : AM3 C) {P : Point C} (hP : onCurve C P = true) {z : Int} {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul z P)) :
    InvJ C A.dbl.X A.dbl.Y A.dbl.Z (zmul (2 * z) P) := by
  have := InvJ.dbl hC ha (hC.onCurve_zmul hP z) hA
  rw [hC.add_zmul hP, ← Int.two_mul] at this
  exact this
end

/-! ## The loop -/

section
variable {base T : Addr}

/-- What the loops write. -/
def uW : List (Nat × Nat) := (2720, 32) :: cW

/-- A sum of the loop: the point of `[S i]Q`, and with the next point added, `[S (i + 1)]Q`, until `D`. -/
def Acc (V : Prop) (S : Nat → Int) (D : Nat) (Q : Point Cv) (i : Nat) (t : State) : Prop :=
  ∃ (z : Bool) (A : J3 p) (R P x y : Fin p), (Holds 0 9 t cS (cX 1 A R P x y) ∧ (D ≤ i + 1 → Holds 0 9 t cK (cX 1 A R P x y))) ∧
    (i < D → t.gpr .r12 = sg z) ∧
    (V → InvJ Cv A.X A.Y A.Z (zmul (S i) Q) ∧
      (i < D → InvJ Cv (if z then A else A.next R P).X (if z then A else A.next R P).Y (if z then A else A.next R P).Z (zmul (S (i + 1)) Q)))

/-- The loop's invariant before step `i`. -/
structure LI (V : Prop) (S : Nat → Int) (D : Nat) (Q : Point Cv) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (B : Nat) (s : State) (i : Nat) (t : State) : Prop where
  rdy : CR base t
  ent : HEnt base T xy B t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  keep : KeepRegs lpR s t
  unch : Unch base uW s.mem t.mem
  acc : Acc V S D Q i t

theorem hent_next {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s t : State} (h : HEnt base T xy B s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192 ∧ (3104 ≤ w.1 ∨ w.1 + w.2 ≤ 3024)) (hs : t.syms = s.syms) : HEnt base T xy B t :=
  ⟨h.tab.next k hU (fun w hw => (hW w hw).1) hs, (hU.wordsVal (fun w hw => (hW w hw).2) (by omega)).trans h.dg⟩

theorem cmpD_ok (s : State) {i D : Nat} (hi : i + 1 ≤ D) (hD : D < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1)) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 D))]) s fun t =>
      (t.zf = some (decide (i + 1 = D)) ∧ t.gpr .rbx = BitVec.ofNat 64 (i + 1) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun [hb, cmp_eq hi hD]

/-- The next digit's entry, if there is one. -/
theorem next_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {i D : Nat} (hD : D ≤ 88) (hi : i + 1 ≤ D)
    (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1)) (hz : s.zf = some (decide (i + 1 = D))) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 9 s cS (cX 1 A R P x₀ y₀)) (hK : i + 1 = D → Holds 0 9 s cK (cX 1 A R P x₀ y₀)) :
    WP isa (.ite .e (.block []) (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode)) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = s.gpr .rbx ∧
      ∃ x y, Holds 0 9 t cK (cX 1 A R P x y) ∧ (i + 1 < D → t.gpr .r12 = sg false ∧
        x = (hpt xy B (87 - (i + 1))).1 ∧ y = (hpt xy B (87 - (i + 1))).2) := by
  refine WP.ite (decide (i + 1 = D)) hz (fun h => ?_) fun h => ?_
  · exact WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, rfl, _, _, hK (of_decide_eq_true h), fun h' => absurd (of_decide_eq_true h) (by omega)⟩
  · have h := of_decide_eq_false h
    exact WP.mono (point_ok hc hI (by omega) hb hA) fun t ⟨kt, tb, t12, Ht⟩ => ⟨kt, by rw [tb, hb], _, _, Ht, fun _ => ⟨t12, rfl, rfl⟩⟩

/-- One step: the pending point added, and the next one's. -/
theorem step_ok {V : Prop} {S : Nat → Int} {D : Nat} {Q : Point Cv} {xy : Nat → Nat → Fin p × Fin p} {B : Nat} (hD : D ≤ 88)
    {s t : State} {i : Nat} (hi : i < D) (I : LI V S D Q base T xy B s i t)
    (hN : i + 1 < D → V → ∀ A : J3 p, InvJ Cv A.X A.Y A.Z (zmul (S (i + 1)) Q) →
      InvJ Cv (A.next (A.Z * A.Z * A.Z * (hpt xy B (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy B (87 - (i + 1))).1 - A.X)).X
        (A.next (A.Z * A.Z * A.Z * (hpt xy B (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy B (87 - (i + 1))).1 - A.X)).Y
        (A.next (A.Z * A.Z * A.Z * (hpt xy B (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy B (87 - (i + 1))).1 - A.X)).Z (zmul (S (i + 2)) Q)) :
    WP isa (Impl.Fe48.X86_64.P521.Avx2.HComb.step D).inline t fun u => LI V S D Q base T xy B s (i + 1) u ∧ u.zf = some (decide (i + 1 = D)) := by
  have e0 : (Impl.Fe48.X86_64.P521.Avx2.HComb.step D).inline = .seq (.block (CombAvx2.putKeep 160 ++
      ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 D))] : List Instr)))
    (.seq (.ite .e (.block []) (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode)) (.seq Impl.Fe48.X86_64.P521.Avx2.Comb.madd.inline
      (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 D))]))) := rfl
  obtain ⟨z, A, R, P, x, y, ⟨HA, HK⟩, h12, hS⟩ := I.acc
  have hs := I.rdy.scr
  have nw := hs.nowrap
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (put_ok hs (o := 160) (by decide) (by decide) I.rdy.r10 4 (Nat.le_refl _)) fun a ⟨ka, ua, wa⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := D) hi (by omega) (by rw [ka.gpr _ (by decide)]; exact I.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kb : KeepRegs [.rbx] a b := ⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩
  have kab : KeepRegs [.rbx] t b := (ka.mono (by decide)).trans kb
  have ub : Unch base [(2720, 32)] t.mem b.mem := by rw [bm]; exact ua
  have hb : CR base b := ⟨hs.of_keepRegs kab (by decide), I.rdy.kok.unch ub (by decide), (kab.gpr _ (by decide)).trans I.rdy.r10⟩
  have Eb := hent_next I.ent kab ub (by decide) (sb.trans sa)
  have mb : Mk base z b.mem := fun i hi' => by rw [bm, wa i hi', h12 hi]
  have Hb := cS_un hs.rdi hb.scr.rdi ub (by decide) HA
  refine WP.seq (WP.mono_syms (next_ok hb Eb hD hi bb bz Hb fun h => cK_un hs.rdi hb.scr.rdi ub (by decide) (HK (by omega))) fun c ⟨kc, cb, x', y', Hc, hc⟩ sc => ?_)
  have rc := hb.ck kc (by decide)
  have mc : Mk base z c.mem := fun i hi => by rw [kc.unch.word (by simp [cW]; omega) (by omega)]; exact mb i hi
  refine WP.seq (WP.mono_syms (VG.Proof.Fe48.X86_64.P521.Avx2.Comb.madd_ok (mc.ctx rc) Hc rfl) fun d ⟨vd, x'', y'', Hd⟩ sd => ?_)
  have kd : CK base [] c d := .vs rc.scr.rdi vd
  have rd := rc.ck kd (by decide)
  have kbd := kc.trans (kd.mono (by simp))
  have db' : d.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [kd.keep.gpr _ (by decide), cb, bb]
  refine WP.mono_syms (cmpD_ok d hi (by omega) db') fun e ⟨⟨ez, eb, em⟩, ke⟩ se sy => ?_
  have kbe : CK base (.rbx :: ptR) b e := (kbd.mono (by decide)).trans (.regs (ke.mono (by decide)) em)
  have re := hb.ck kbe (by decide)
  have HE := cK_un rd.scr.rdi re.scr.rdi (W := []) (by rw [em]; exact Unch.refl _ _ _) (by simp) Hd
  refine ⟨⟨re, hent_next Eb kbe.keep kbe.unch (by decide) (se.trans (sd.trans sc)), eb, (I.keep.trans (kab.mono (by decide))).trans (kbe.keep.mono (by decide)), ?_,
    false, _, _, _, x'', y'', ⟨cK_cS HE, fun _ => HE⟩, fun h => ?_, fun v => ⟨(hS v).2 hi, fun h => ?_⟩⟩, ez⟩
  · exact ((I.unch.trans ub).trans (kbe.unch.cover (W' := uW) (by decide))).cover (by decide)
  · obtain ⟨c12, _⟩ := hc h
    rw [ke.gpr _ (by decide), kd.keep.gpr _ (by decide)]; exact c12
  · obtain ⟨_, ex, ey⟩ := hc h
    rw [ex, ey]
    exact hN h v _ ((hS v).2 hi)

theorem loop_ok {V : Prop} {S : Nat → Int} {D : Nat} {Q : Point Cv} {xy : Nat → Nat → Fin p × Fin p} {B : Nat} (hD : D ≤ 88) {i0 : Nat} (h0 : i0 < D)
    (hN : ∀ i, i0 ≤ i → i + 1 < D → V → ∀ A : J3 p, InvJ Cv A.X A.Y A.Z (zmul (S (i + 1)) Q) →
      InvJ Cv (A.next (A.Z * A.Z * A.Z * (hpt xy B (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy B (87 - (i + 1))).1 - A.X)).X
        (A.next (A.Z * A.Z * A.Z * (hpt xy B (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy B (87 - (i + 1))).1 - A.X)).Y
        (A.next (A.Z * A.Z * A.Z * (hpt xy B (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy B (87 - (i + 1))).1 - A.X)).Z (zmul (S (i + 2)) Q))
    {s t : State} (I : LI V S D Q base T xy B s i0 t) :
    WP isa (.loop (Impl.Fe48.X86_64.P521.Avx2.HComb.step D).inline .ne) t fun u => LI V S D Q base T xy B s D u :=
  countLoop_ok (Q := fun u => LI V S D Q base T xy B s D u) (Inv := fun r u => LI V S D Q base T xy B s (D - r) u) (n := D - i0)
    (fun r u h1 h2 hi => WP.mono (step_ok hD (i := D - r) (by omega) hi (hN (D - r) (by omega))) fun v ⟨hv, zv⟩ =>
      ⟨by rw [show D - (r - 1) = D - r + 1 by omega]; exact hv, by rw [zv]; exact congrArg some (decide_eq_decide.2 (by omega))⟩)
    (fun _ h => by rw [Nat.sub_zero] at h; exact h) (by omega) (by rw [show D - (D - i0) = i0 by omega]; exact I)
end

/-! ## The sums -/

/-- Round `1`'s sum before step `i`. -/
def Sa (B i : Nat) : Int := hPartT B 6 2 44 1 (min 43 (44 - i))
/-- Round `0`'s, after the doubling. -/
def Sb (B i : Nat) : Int := 2 * hHi B 6 2 44 1 + hPartT B 6 2 44 0 (min 44 (88 - i))

section
variable {xy : Nat → Nat → Fin p × Fin p} {Q : Point Cv}
open VG.Proof.Fe48.X86_64.P521.HComb (hpt_hi hpt_lo dig_rep)
open VG.Impl.Fe48.X86_64.P521.HComb (c0)

theorem hHi2 (B : Nat) : hHi B 6 2 44 2 = 0 := by simp [hHi, isum]

/-- Round `1`'s additions. -/
theorem nA_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity)
    (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) {k : Nat} (hk : k < Cv.n) {i : Nat} (hi : i + 1 < 44) (A : J3 p)
    (hA : InvJ Cv A.X A.Y A.Z (zmul (Sa (k + c0) (i + 1)) Q)) :
    InvJ Cv (A.next (A.Z * A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).1 - A.X)).X
      (A.next (A.Z * A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).1 - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).1 - A.X)).Z (zmul (Sa (k + c0) (i + 2)) Q) := by
  have r : Rep Cv (hpt xy (k + c0) (87 - (i + 1))).1 (hpt xy (k + c0) (87 - (i + 1))).2 1 (zmul (hDig (k + c0) 6 2 (42 - i) 1) Q) := by
    rw [show 87 - (i + 1) = (42 - i) + 44 by omega, hpt_hi xy (by omega)]
    exact dig_rep hent (B := k + c0) 1 (c := 42 - i) (by omega)
  obtain ⟨h1, h2⟩ := Proof.P521.hcomb6Safe hk 1 (by decide) (43 - i) (by omega) (by omega) (Or.inl (by omega))
  rw [show (k + Proof.P521.hc0) % 2 ^ 528 = k + c0 from Proof.P521.hB_eq hk, hHi2, Int.mul_zero, Int.zero_add] at h1 h2
  rw [show 43 - i - 1 = 42 - i by omega] at h2
  have e1 : Sa (k + c0) (i + 1) = hPartT (k + c0) 6 2 44 1 (43 - i) := by unfold Sa; congr 1; omega
  have e2 : Sa (k + c0) (i + 2) = hPartT (k + c0) 6 2 44 1 (43 - i) + hDig (k + c0) 6 2 (42 - i) 1 := by
    unfold Sa
    rw [show min 43 (44 - (i + 2)) = 43 - i - 1 by omega, hPartT_step (by omega) (by omega), show 43 - i - 1 = 42 - i by omega, Int.add_comm]
  rw [e1] at hA
  rw [e2]
  exact madd_z hC ha hO hP hP0 h1 h2 hA r

/-- Round `0`'s additions. -/
theorem nB_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity)
    (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) {k : Nat} (hk : k < Cv.n) {i : Nat} (hi0 : 43 ≤ i) (hi : i + 1 < 88)
    (A : J3 p) (hA : InvJ Cv A.X A.Y A.Z (zmul (Sb (k + c0) (i + 1)) Q)) :
    InvJ Cv (A.next (A.Z * A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).1 - A.X)).X
      (A.next (A.Z * A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).1 - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).2 - A.Y) (A.Z * A.Z * (hpt xy (k + c0) (87 - (i + 1))).1 - A.X)).Z (zmul (Sb (k + c0) (i + 2)) Q) := by
  have r : Rep Cv (hpt xy (k + c0) (87 - (i + 1))).1 (hpt xy (k + c0) (87 - (i + 1))).2 1 (zmul (hDig (k + c0) 6 2 (86 - i) 0) Q) := by
    rw [show 87 - (i + 1) = 86 - i by omega, hpt_lo xy (c := 86 - i) (by omega)]
    exact dig_rep hent (B := k + c0) 0 (c := 86 - i) (by omega)
  obtain ⟨h1, h2⟩ := Proof.P521.hcomb6Safe hk 0 (by decide) (87 - i) (by omega) (by omega) (Or.inr (by decide))
  rw [show (k + Proof.P521.hc0) % 2 ^ 528 = k + c0 from Proof.P521.hB_eq hk] at h1 h2
  rw [show 87 - i - 1 = 86 - i by omega] at h2
  have e1 : Sb (k + c0) (i + 1) = 2 * hHi (k + c0) 6 2 44 1 + hPartT (k + c0) 6 2 44 0 (87 - i) := by unfold Sb; congr 2; omega
  have e2 : Sb (k + c0) (i + 2) = 2 * hHi (k + c0) 6 2 44 1 + hPartT (k + c0) 6 2 44 0 (87 - i) + hDig (k + c0) 6 2 (86 - i) 0 := by
    unfold Sb
    rw [show min 44 (88 - (i + 2)) = 87 - i - 1 by omega, hPartT_step (by omega) (by omega), show 87 - i - 1 = 86 - i by omega]
    omega
  rw [e1] at hA
  rw [e2]
  exact madd_z hC ha hO hP hP0 h1 h2 hA r
end

/-! ## The set-up -/

section
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P521.HComb (c0_lt k_c0)
open VG.Impl.Fe48.X86_64.P521.HComb (c0)

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.KC)),
    .alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2560 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.KC).signExtend 64 = BitVec.ofNat 64 2560 := by decide
  xrun [i1]

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(2560, 192), (3024, 80)]

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P521.Avx2.HComb.init) s fun t => CR base t ∧
    t.gpr .rbx = 0 ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    wordsVal t.mem base 3024 10 = wordsVal s.mem base 2296 9 + c0 := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (addConst_ok hs (n := 9) (src := 2296) (dst := 3024) (c := c0) (by decide) (by decide) (by decide) (Or.inl (by decide))
    c0_lt (k_c0 (wordsVal_lt s.mem base 2296 9))) fun a ⟨av, ka, Oa⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok ha (n := 24) (o := 2560) (x := Impl.Fe48.X86_64.P521.Avx2.knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := ha.of_keepRegs kd (by decide)
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := ((ka.mono (by decide)).trans (kd.mono (by decide))).trans (ke.mono (by decide))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kat_of dv, by rw [e10, hd.rdi]⟩, eb, K, ?_, ?_⟩
  · rw [em]; exact (Oa.unch.trans Od'.unch).cover (by decide)
  · rw [em, Od'.unch.wordsVal (by decide) (by omega)]; exact av
end

/-! ## The comb -/

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {Q : Point Cv}
open VG.Proof.Fe48.X86_64.P521.HComb (cn n_odd sum_eq hpt_hi dig_rep)
open VG.Impl.Fe48.X86_64.P521.HComb (c0)

theorem ndvd_2k {n k : Nat} (hodd : n % 2 = 1) (h0 : 0 < k) (h1 : k < n) : ¬ (n : Int) ∣ 2 * k - n := fun d => by
  have d' : (n : Int) ∣ 2 * k := by
    have := Int.dvd_add d (Int.dvd_refl (n : Int)); rwa [Int.sub_add_cancel] at this
  obtain ⟨m, hm⟩ := hdvd_two hodd d'
  have : (0 : Int) < m := by
    rcases Int.lt_or_le 0 m with h | h
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n); omega
  have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ m by omega) (Int.natCast_nonneg n)
  omega

theorem subOnes_ok (s : State) (hb : s.gpr .rbx = BitVec.ofNat 64 44) :
    WP isa (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ Impl.Fe48.X86_64.P521.Avx2.HComb.ones)) s fun t =>
      (t.gpr .rbx = BitVec.ofNat 64 43 ∧ t.gpr .r12 = sg true ∧ t.mem = s.mem) ∧ KeepRegs [.rbx, .r12] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 44 - BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 43 := by decide
  unfold Impl.Fe48.X86_64.P521.Avx2.HComb.ones
  simp only [List.cons_append, List.nil_append]
  xrun [hb, e]

theorem sa0 (B : Nat) : Sa B 0 = hDig B 6 2 43 1 := by
  unfold Sa
  rw [show min 43 (44 - 0) = 44 - 1 from rfl, hPartT_step (by decide) (by decide), hPartT_top, Int.add_zero]

theorem sa44 (B : Nat) : Sa B 44 = hHi B 6 2 44 1 := by
  unfold Sa
  rw [show min 43 (44 - 44) = 0 from rfl, hPartT_zero, hHi_one]

theorem sb43 (B : Nat) : Sb B 43 = 2 * Sa B 44 ∧ Sb B 44 = 2 * Sa B 44 := by
  unfold Sb
  rw [show min 44 (88 - 43) = 44 from rfl, show min 44 (88 - 44) = 44 from rfl, hPartT_top, sa44, Int.add_zero]
  exact ⟨rfl, rfl⟩

theorem sb88 (B : Nat) : Sb B 88 = hHi B 6 2 44 0 := by
  unfold Sb
  rw [show min 44 (88 - 88) = 0 from rfl, hPartT_zero, hHi_step (r := 0) (by decide), Int.add_comm]

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity) (h2 : Spec.Weierstrass.add Q Q = G Cv)
    (hn : mul Cv.n Q = .infinity) (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) {k : Nat}
    (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (Impl.Fe48.X86_64.P521.Avx2.HComb.comb M).inline s fun t => KeepRegs (powClob 9) s t ∧ Unch base Avx2.Comb.fW s.mem t.mem ∧
      ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have e0 : (Impl.Fe48.X86_64.P521.Avx2.HComb.comb M).inline = .seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.init)
      (.seq (.block Impl.Fe48.X86_64.P521.Avx2.HComb.pointCode) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.set)
      (.seq (.loop (Impl.Fe48.X86_64.P521.Avx2.HComb.step 44).inline .ne) (.seq Impl.Fe48.X86_64.P521.Avx2.HComb.dbl.inline
      (.seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ Impl.Fe48.X86_64.P521.Avx2.HComb.ones))
      (.seq (.loop (Impl.Fe48.X86_64.P521.Avx2.HComb.step 88).inline .ne)
      (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.out) (.seq (.block (mulSplit ++ mulTiles)) (Impl.Fe48.X86_64.P521.Avx2.toW M).inline)))))))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, ab, ka, Ua, dk⟩ sa => ?_)
  rw [hk] at dk
  have Ea : HEnt base T xy (k + c0) a := ⟨hT.next ka Ua (by decide) sa, dk⟩
  refine WP.seq (WP.mono_syms (point0_ok ra Ea (i := 0) (by decide) (by rw [ab]; rfl)) fun b ⟨kb, bb, Hb⟩ sb => ?_)
  have rb := ra.ck kb (by decide)
  refine WP.seq (WP.mono_syms (set_ok rb Hb) fun c ⟨kc, c12, Hc⟩ sc => ?_)
  have rc := rb.ck kc (by decide)
  have kac : CK base (.rbx :: ptR) a c := kb.trans (kc.mono (by decide))
  have Ec := hent_next Ea kac.keep kac.unch (by decide) (sc.trans sb)
  have h0' : InvJ Cv (hpt xy (k + c0) (87 - 0)).1 (hpt xy (k + c0) (87 - 0)).2 1 (zmul (Sa (k + c0) 0) Q) := by
    have r : Rep Cv (hpt xy (k + c0) (87 - 0)).1 (hpt xy (k + c0) (87 - 0)).2 1 (zmul (hDig (k + c0) 6 2 43 1) Q) := by
      rw [show (87 - 0 : Nat) = 43 + 44 from rfl, hpt_hi xy (by decide)]
      exact dig_rep hent 1 (by decide)
    rw [sa0, rep1 hC r]
    exact InvJ.affine hC _ _
  have I1 : LI (k < Cv.n) (Sa (k + c0)) 44 Q base T xy (k + c0) a 0 c :=
    ⟨rc, Ec, by rw [kc.keep.gpr _ (by decide)]; exact bb, kac.keep.mono (by decide), kac.unch.cover (by decide), true, _, _, _, _, _,
      ⟨cK_cS Hc, fun _ => Hc⟩, fun _ => c12, fun _ => ⟨h0', fun _ => h0'⟩⟩
  refine WP.seq (WP.mono (loop_ok (D := 44) (by decide) (i0 := 0) (by decide) (fun i _ hi v => nA_ok hC ha hO hP hP0 hent v hi) I1) fun d Id => ?_)
  obtain ⟨_, A, R, P, x1, y1, ⟨HA, _⟩, _, hS⟩ := Id.acc
  refine WP.seq (WP.mono_syms (dbl_ok Id.rdy HA) fun e ⟨ke, Ue, re, He⟩ se => ?_)
  have eb : e.gpr .rbx = BitVec.ofNat 64 44 := (ke.gpr _ (by decide)).trans Id.rbx
  refine WP.seq (WP.mono_syms (subOnes_ok e eb) fun f ⟨⟨fb, f12, fm⟩, kf⟩ sf => ?_)
  have lf : CK base [.rbx, .r12] e f := .regs kf fm
  have rf := re.ck lf (by decide)
  have Ef := hent_next (hent_next Id.ent ke Ue (by decide) se) kf (W := []) (by rw [fm]; exact Unch.refl _ _ _) (by simp) sf
  have hd (v : k < Cv.n) : InvJ Cv A.dbl.X A.dbl.Y A.dbl.Z (zmul (Sb (k + c0) 43) Q) := by
    have hA1 := (hS v).1
    rw [sa44] at hA1
    have := dbl_z hC ha hP hA1
    rw [← sa44, ← (sb43 (k + c0)).1] at this
    exact this
  have hd' (v : k < Cv.n) : InvJ Cv A.dbl.X A.dbl.Y A.dbl.Z (zmul (Sb (k + c0) (43 + 1)) Q) := by
    rw [(sb43 (k + c0)).2, ← (sb43 (k + c0)).1]; exact hd v
  have I2 : LI (k < Cv.n) (Sb (k + c0)) 88 Q base T xy (k + c0) a 43 f :=
    ⟨rf, Ef, fb, (Id.keep.trans (ke.mono (by decide))).trans (kf.mono (by decide)),
      (Id.unch.trans ((Ue.trans (lf.unch.cover (W' := cW) (by decide))).cover (W' := uW) (by decide))).cover (by decide),
      true, A.dbl, A.dbl.Y, A.dbl.X, x1, y1, ⟨cS_un re.scr.rdi rf.scr.rdi (W := []) (by rw [fm]; exact Unch.refl _ _ _) (by simp) He, fun h => absurd h (by decide)⟩,
      fun _ => f12, fun v => ⟨hd v, fun _ => hd' v⟩⟩
  refine WP.seq (WP.mono (loop_ok (D := 88) (by decide) (i0 := 43) (by decide) (fun i hi0 hi v => nB_ok hC ha hO hP hP0 hent v hi0 hi) I2) fun u Iu => ?_)
  obtain ⟨_, A2, R2, P2, x2, y2, ⟨_, HK2⟩, _, hS2⟩ := Iu.acc
  have Uau : Unch base Avx2.Comb.fW s.mem u.mem := (Ua.trans Iu.unch).cover (by decide)
  have kau : KeepRegs (powClob 9) s u := (ka.mono (by decide)).trans (Iu.keep.mono (by decide))
  refine WP.mono (conv_ok h Iu.rdy (hM.unch Uau (by rw [h.n, h.mo]; decide) nw) (HK2 (by decide))) fun t ⟨Ft, Mt, lt, tx, ty, tz⟩ => ?_
  refine ⟨kau.trans (Ft.keep.mono (by decide)), (Uau.trans Ft.unch).cover (by decide), Mt, lt, fun h0 h1 => ?_⟩
  have e2 : hHi (k + c0) 6 2 44 0 = 2 * k - Cv.n := by
    rw [hHi_zero]
    have c := cn; generalize 44 * 6 * 2 = M at c ⊢; exact sum_eq c h1
  have hJ := (hS2 h1).1
  rw [sb88] at hJ
  have hf : zmul (hHi (k + c0) 6 2 44 0) Q = mul k (G Cv) := by
    rw [hHi_zero]
    have c := cn
    generalize 44 * 6 * 2 = M at c ⊢
    have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h => by subst h; have := n_odd; rw [Nat.pow_zero] at c; omega
    rw [show c0 = (2 ^ M - 1 - Cv.n) / 2 by omega]
    exact hamb_final hC hP h2 hn h1 (by omega) hM n_odd
  have h4 : ¬ (Cv.n : Int) ∣ hHi (k + c0) 6 2 44 0 := by rw [e2]; exact ndvd_2k n_odd h0 h1
  have hne : mul k (G Cv) ≠ .infinity := fun e => h4 (by
    have := Window5.zmul_dvd hC hO hP hP0 ((hf.trans e).trans (zmul_zero' Q).symm)
    rwa [Int.sub_zero] at this)
  rw [hf] at hJ
  exact out_rep hC (c := 2) (by decide +kernel) hJ hne tx ty tz
end

end VG.Proof.Fe48.X86_64.P521.Avx2.HComb
