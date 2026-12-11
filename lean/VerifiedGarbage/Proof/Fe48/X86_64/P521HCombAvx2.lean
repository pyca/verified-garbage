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

end VG.Proof.Fe48.X86_64.P521.Avx2.HComb
