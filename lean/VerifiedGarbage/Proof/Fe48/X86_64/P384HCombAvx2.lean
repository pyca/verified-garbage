module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombAvx2
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HCombAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical

-- separate module: the signed comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX2: `[k]G` by Hamburg's signed comb

`comb_ok`: the (32,6,2) signed comb of `VG_P384_HCOMB6` in AVX2 vectors
(`Impl/Fe48/X86_64/P384HCombAvx2.lean`) leaves `[k]G` in `R` for every
`0 < k < n` whose last addition is of distinct points. Its two rounds are
the loops over the second round's digits and then the first's, a doubling between them.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Avx2.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Comb (t1 cX)
open VG.Proof.Fe48.X86_64.P384.Comb (rho)
open VG.Proof.Fe48.X86_64.P384.Avx2.Comb (mo outX_mo cK cS CK CR cW holds_un cS_un kok_unch index_ok wv_zero wv_off save_ok ptR)
open VG.Proof.Fe48.X86_64.P384.HComb (HTab HEnt hpt bm_sg mov9_ok table_ok)
open VG.Proof.Fe48.X86_64.Comb (words_eq sub_in put_ok)
open VG.Proof.Fe48.X86_64.P384.HComb (sigma rho_sigma sg_lt)
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb (dw0 dw1 dw2 dw3 dw4 mvS sgY dbl)
open VG.Impl.Fe48.X86_64.P384.HComb (sgV K6)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The doubling -/

def dBA : List Blk :=
  [.lin (mo (Wide.d0O 8 102)) (dw0 8 SLOTS), .mul, .lin (mo (Wide.d1O 8 102)) (dw1 8 SLOTS), .mul, .lin (mo (Wide.d2O 8 102)) (dw2 8 SLOTS), .mul,
    .lin (mo (Wide.d3O 8 102)) (dw3 8 SLOTS), .mul, .lin (mo (Wide.d4O 8 102)) (dw4 8 SLOTS)]
def dKA : List Ent := Wide.uK 8 102 ++ [⟨Avx2.Comb.yp, 0, 1⟩, ⟨Avx2.Comb.yp, 1, 1⟩, ⟨Avx2.Comb.yp, 2, 1⟩, ⟨Avx2.Comb.yp, 3, 1⟩]

theorem dbl_run : Run (par0 .avx2) 8 Avx2.Comb.yp (pz .avx2) dKA dBA (Wide.uK 8 102) := by decide +kernel

theorem seqX_dBA {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x dBA = seqX x (Wide.dB 8 102 SLOTS) := by
  simp only [dBA, Wide.dB, seqX, Blk.val, outX_mo]

theorem dblB_eq : (Impl.Fe48.X86_64.P384.Avx2.HComb.dblB (mul4 .avx2)).inline = seqC (sqC .avx2) (mlC .avx2) dBA := rfl

/-- Slot `SA` to slot `SB`. -/
def m1O : List Out := [⟨110, 0, t1 0⟩, ⟨110, 1, t1 1⟩, ⟨110, 2, t1 2⟩, ⟨110, 3, t1 3⟩, ⟨118, 0, t1 0⟩, ⟨118, 1, t1 1⟩, ⟨118, 2, t1 2⟩, ⟨118, 3, t1 3⟩]
theorem m1_chk : linChk (par0 .avx2) 8 cS m1O (mvS 8 SLOTS SA SB) = some () := by decide +kernel
theorem m1_le : LeK (outK cS m1O (nn 8)) (Wide.uK 8 102) := by decide +kernel

/-- Slot `SB` to slot `SA`. -/
def m2O : List Out := [⟨110, 0, t1 4⟩, ⟨110, 1, t1 5⟩, ⟨110, 2, t1 6⟩, ⟨110, 3, t1 7⟩, ⟨118, 2, t1 6⟩, ⟨118, 3, t1 7⟩]
theorem m2_chk : linChk (par0 .avx2) 8 (Wide.uK 8 102) m2O (mvS 8 SLOTS SB SA) = some () := by decide +kernel
theorem m2_le : LeK (outK (Wide.uK 8 102) m2O (nn 8)) cS := by decide +kernel

theorem cK_un' {base : Addr} {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hm : t.mem = s.mem) {x : Nat → Fin p}
    (h : Holds 0 8 s cK x) : Holds 0 8 t cK x :=
  Avx2.Comb.cK_un hs ht (W := []) (by rw [hm]; exact Unch.refl _ _ _) (by simp) h

theorem sgV_lt : sgV < p := by unfold VG.Spec.P384.p; decide +kernel

section
variable {base : Addr}

/-- What the doubling writes. -/
def dW : List (Nat × Nat) := (6016, 64) :: cW

theorem dW_tb : ∀ w ∈ dW, 7040 ≤ w.1 ∨ w.1 + w.2 ≤ 6272 := by decide

/-- `σ` as the second factors. -/
theorem sgY_ok {s : State} (hc : CR base s) {f : Nat → Fin p} (h : Holds 0 8 s (Wide.uK 8 102) f) :
    WP isa (.block sgY) s fun t => KeepRegs [.rax] s t ∧ Unch base dW s.mem t.mem ∧ Holds 0 8 t (Wide.uK 8 102) f ∧
      ∀ k < 4, Hd 0 8 t ⟨Avx2.Comb.yp, k, 1⟩ sigma := by
  have hs := hc.scr
  have hn := hs.nowrap
  unfold sgY
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs (n := 8) (o := RI) (x := limbWords sgV) (by unfold RI; decide) sg_lt) fun a ⟨av, ka, Oa⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  have Ra : RiOk base sgV a.mem := fun i hi => by
    apply BitVec.eq_of_toNat_eq
    rw [← wordsVal_word (o := RI) hi, av, BitVec.toNat_ofNat]
    exact (by decide +kernel : ∀ i < 8, limbWords sgV / 2 ^ (64 * i) % 2 ^ 64 = sgV / 2 ^ (48 * i) % 2 ^ 48 % 2 ^ 64) i hi
  refine WP.mono (riY2_ok ha (by decide) Ra 8 (by decide)) fun t ⟨⟨tg, td, tw, tU⟩, hr, _⟩ => ⟨ka.trans ⟨fun r _ => by rw [tg], td, tw⟩, ?_, ?_, fun k hk => ?_⟩
  · exact (Oa.unch.trans tU).cover (by decide)
  · have hdi : t.gpr .rdi = base := by rw [tg]; exact ha.rdi
    exact holds_un 2496 3008 hs.rdi hdi (Oa.unch.trans tU) (by decide) (by decide) h
  · have hdi : t.gpr .rdi = base := by rw [tg]; exact ha.rdi
    have hv : ∀ j < 8, pl 0 t (63 + j) k = (sgV / 2 ^ (48 * j) % 2 ^ 48 : Nat) := fun j hj => by
      have hlt : sgV / 2 ^ (48 * j) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
      have e : (BitVec.ofNat 64 (sgV / 2 ^ (48 * j) % 2 ^ 48)).toNat = sgV / 2 ^ (48 * j) % 2 ^ 48 := by rw [BitVec.toNat_ofNat]; omega
      rw [pl_slot hdi (by omega), show 32 * (63 + j - 32) + 8 * k = 992 + 32 * j + 8 * k by omega, hr j hj k hk, toInt48 (by rw [e]; exact hlt), e]
    refine ⟨fun j hj => ?_, ?_⟩
    · show -(1 * (3 * 2 ^ 55) : Nat) ≤ pl 0 t (63 + j) k ∧ pl 0 t (63 + j) k ≤ (1 * (3 * 2 ^ 55) : Nat)
      rw [hv j hj]; have := Nat.mod_lt (sgV / 2 ^ (48 * j)) (show 0 < 2 ^ 48 by decide); omega
    · have hs' : numL (fun j => pl 0 t (63 + j) k) 8 = (sgV : Nat) := sum_limbs (Nat.lt_trans sgV_lt p_lt') _ hv
      show ofI p (numL (fun j => pl 0 t (63 + j) k) 8) = _
      rw [hs', ofI_natCast]; rfl

/-- The accumulator doubled: what is in slot `SB` after it is the doubling too. -/
theorem dbl_ok {s : State} (hc : CR base s) {A : J3 p} {R P x y : Fin p} (hA : Holds 0 8 s cS (cX rho A R P x y)) :
    WP isa (dbl (mul4 .avx2)).inline s fun t => KeepRegs [.rax] s t ∧ Unch base dW s.mem t.mem ∧ CR base t ∧
      Holds 0 8 t cS (cX rho A.dbl A.dbl.Y A.dbl.X x y) := by
  have e0 : (dbl (mul4 .avx2)).inline = .seq (.block (mvS 8 SLOTS SA SB ++ sgY))
      (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb.dblB (mul4 .avx2)).inline (.block (mvS 8 SLOTS SB SA))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (P := par0 .avx2) (by decide) hc.ctx hA m1_chk) fun a ⟨⟨_, r⟩, ha⟩ => ?_
  have la : CK base [] s a := .vs0 hc.scr.rdi (r.vs hc.ctx.small)
  have ra := hc.ck la (by decide)
  have Ha : Holds 0 8 a (Wide.uK 8 102) (Wide.uX rho A A) := holds_le ha m1_le fun i hi => by
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (one_term _ _).trans (by simp [Wide.uX, cX])
  refine WP.mono (sgY_ok ra Ha) fun b ⟨kb, Ub, Hb, Yb⟩ => ?_
  have rb : CR base b := ⟨ra.scr.of_keepRegs kb (by decide), kok_unch ra.kok Ub (by decide), (kb.gpr _ (by decide)).trans ra.r10⟩
  have H : Holds 0 8 b dKA fun i => if i < 8 then Wide.uX rho A A i else sigma := by
    refine (Holds.mk Hb (K' := [⟨Avx2.Comb.yp, 0, 1⟩, ⟨Avx2.Comb.yp, 1, 1⟩, ⟨Avx2.Comb.yp, 2, 1⟩, ⟨Avx2.Comb.yp, 3, 1⟩]) (y := fun _ => sigma) fun i hi => ?_)
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact Yb 0 (by decide)
    · exact Yb 1 (by decide)
    · exact Yb 2 (by decide)
    · exact Yb 3 (by decide)
  rw [dblB_eq]
  refine WP.seq (WP.mono (run_ok prods0 (by decide) dbl_run rb.ctx H (y := Wide.uX rho A A.dbl) fun i hi => by
    rw [seqX_dBA]; exact Wide.dblX 8 102 SLOTS rho_sigma A A i hi) fun d ⟨vd, _, Hd'⟩ => ?_)
  have ld : CK base [] b d := .vs0 rb.scr.rdi vd
  have rd := rb.ck ld (by decide)
  refine WP.mono (lin_ok (P := par0 .avx2) (by decide) rd.ctx Hd' m2_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  have lt : CK base [] d t := .vs0 rd.scr.rdi (r.vs rd.ctx.small)
  have U : Unch base dW s.mem t.mem := (((la.unch.cover (W' := dW) (by decide)).trans Ub).trans ((ld.trans lt).unch.cover (W' := dW) (by decide))).cover (by decide)
  refine ⟨(la.keep.mono (by simp)).trans (kb.trans ((ld.trans lt).keep.mono (by simp))), U, rd.ck lt (by decide), holds_le ht m2_le fun i hi => ?_⟩
  have hi : i < 6 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (one_term _ _).trans (by simp [Wide.uX, cX])
end

/-! ## The entries -/

section
variable {base T : Addr}

theorem xor63_ok (s : State) {i : Nat} (hi : i < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .xor .rbx (.imm 63)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (63 - i) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (63 : BitVec 32) = BitVec.ofNat 64 63 := by decide
  have e : ∀ i < 64, BitVec.ofNat 64 i ^^^ BitVec.ofNat 64 63 = BitVec.ofNat 64 (63 - i) := by decide
  xrun [hb, e6, e i hi]

/-- The words of the entry that `selPassY` selects, of `H`. -/
theorem sel_wordsH {s t : State} {X : Addr} {m H : Nat} (h1 : 1 ≤ m) (hm : m ≤ H)
    (hv : ∀ c < 6, t.mem.readW (off base (3648 + 16 * c)) 128 = VG.Proof.Weierstrass.X86_64.accVal s.mem X 96 (16 * ·) m H c) :
    ∀ i < 12, Mont.word t.mem base (3648 + 8 * i) = s.mem.readW (X + BitVec.ofNat 64 (96 * (m - 1) + 8 * i)) 64 := by
  intro i hi
  have h := congrArg (BitVec.extractLsb' (8 * (8 * (i % 2))) (8 * 8)) (hv (i / 2) (by omega))
  rw [readW_extract _ _ (by omega)] at h
  unfold off at h
  rw [Offset.add_add, show 3648 + 16 * (i / 2) + 8 * (i % 2) = 3648 + 8 * i by omega] at h
  show t.mem.readW (off base (3648 + 8 * i)) 64 = _
  unfold off
  rw [h, VG.Proof.Weierstrass.X86_64.accVal, ite_eq_left ⟨h1, hm⟩, readW_extract _ _ (by omega), Offset.add_add]
  congr 3
  omega

/-- What the code of `point` has done when it stores the entry. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (X i : Nat) (s g : State) : Prop where
  ck : CK base (.rbx :: ptR) s g
  rbx : g.gpr .rbx = BitVec.ofNat 64 (63 - i)
  r12 : g.gpr .r12 = sg false
  ent : ∃ x y, Holds 0 8 g one4 (e4 x y) ∧ x * rho = (hpt xy X (63 - i)).1 ∧ y * rho = (hpt xy X (63 - i)).2
  ue : Unch base [(3648, 96)] s.mem g.mem

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy X s) {i : Nat} (hi : i < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {Q : State → Prop}
    (hQ : ∀ g, PG base xy X i s g → WP isa (.block (saveE .avx2 ++ ([.alu .xor .rbx (.imm 63)] : List Instr))) g Q) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have hT := hI.tab
  have hj : 63 - i < 64 := by omega
  have he : hIdx X 6 2 (63 - i) 0 < 32 := hIdx_lt X 6 2 _ 0
  unfold Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (xor63_ok s hi hb) fun a0 ⟨⟨a0b, a0m⟩, ka0⟩ sa0 => ?_
  have ha0 := hs.of_keepRegs ka0 (by decide)
  have bits0 : ∀ q < 768, a0.mem (off base (6272 + q)) = if X.testBit q then 1 else 0 := by rw [a0m]; exact hI.bits
  rw [WP.block_append_iff]
  refine WP.mono_syms (hsignMask_ok K6 ha0 (B := X) (st := 2) (i := 0) (c := 63 - i) (N := 768) (by decide) (by decide) (by decide) (by rw [HComb.kw]; omega) (by decide) a0b bits0)
    fun a ⟨a1, ka⟩ sa => ?_
  have ha := ha0.of_keepRegs (VG.Proof.Mont.X86_64.Keeps.regs ka) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (mov9_ok a) fun b ⟨⟨b9, bm⟩, kb⟩ sb => ?_
  have hb' := ha.of_keepRegs kb (by decide)
  have bbx : b.gpr .rbx = BitVec.ofNat 64 (63 - i) := by rw [kb.gpr _ (by decide), ka.1 _ (by decide), a0b]
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigit_ok K6 hb' (B := X) (st := 2) (i := 0) (c := 63 - i) (N := 768) (by decide) (by decide) (by decide) (by decide) (by rw [HComb.kw]; omega)
    (by decide) bbx (by rw [bm, ka.2.1]; exact bits0)) fun c ⟨c1, c8, kc⟩ sc => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (index_ok (m := hIdx X 6 2 (63 - i) 0 + 1) (by omega) c1) fun d ⟨⟨d8, d12, dm⟩, kd⟩ sd => ?_
  rw [decide_eq_false (by omega)] at d12
  rw [WP.block_append_iff]
  refine WP.mono_syms (table_ok hj (by rw [kd.gpr _ (by decide), kc.1 _ (by decide), bbx])) fun f ⟨⟨fd, fm⟩, kf⟩ sf => ?_
  have k0 : KeepRegs (.rbx :: ptR) s f := ((((ka0.mono (by decide)).trans ((VG.Proof.Mont.X86_64.Keeps.regs ka).mono (by decide))).trans (kb.mono (by decide))).trans
    (((VG.Proof.Mont.X86_64.Keeps.regs kc).mono (by decide)).trans (kd.mono (by decide)))).trans (kf.mono (by decide))
  have m0 : f.mem = s.mem := fm.trans (dm.trans (kc.2.1.trans (bm.trans (ka.2.1.trans a0m))))
  have hc' := hs.of_keepRegs k0 (by decide)
  rw [sd, sc, sb, sa, sa0, hT.sym] at fd
  have o32 : 3072 * ((63 - i) % 32) + 3072 ≤ 98304 := by have := Nat.mod_lt (63 - i) (show 32 > 0 by decide); omega
  rw [WP.block_append_iff]
  refine WP.mono (selPassYSt_ok hc' (X := T + BitVec.ofNat 64 (3072 * ((63 - i) % 32))) (a := hIdx X 6 2 (63 - i) 0 + 1) (o := 3648) (n := 6) (st := 96) (H := 32)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by rw [kf.gpr _ (by decide)]; exact d8) fd
    (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) o32) (by decide)) fun g ⟨hv, O, kg⟩ => ?_
  rw [m0] at hv
  have hw := sel_wordsH (by omega) (by omega) hv
  have hg := hc'.of_keepRegs kg (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.HComb.EN))]) g fun u =>
      (u.gpr .rdx = g.gpr .rdi + BitVec.ofNat 64 3648 ∧ u.mem = g.mem) ∧ KeepRegs [.rdx] g u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.HComb.EN).signExtend 64 = BitVec.ofNat 64 3648 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f' ⟨⟨fd', fm'⟩, kf'⟩ => ?_
  have k1 : CK base (.rbx :: ptR) s f' :=
    ⟨(k0.trans (kg.mono (by decide))).trans (kf'.mono (by decide)), by rw [fm', ← m0]; exact O.unch.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd'' : f'.gpr .rdx = base + BitVec.ofNat 64 3648 := by rw [fd', hg.rdi]
  have tv := hT.val ((63 - i) % 32) (Nat.mod_lt _ (by decide)) _ he
  have wv (o : Nat) (ho : o = 0 ∨ o = 6) : wordsVal f'.mem (f'.gpr .rdx) (8 * o) 6 =
      wordsVal s.mem T (3072 * ((63 - i) % 32) + 96 * hIdx X 6 2 (63 - i) 0 + 8 * o) 6 := by
    rw [fd'', wv_off, fm']
    refine words_eq 6 _ _ fun k hk => ?_
    rw [Nat.add_assoc, ← Nat.mul_add, hw _ (by omega), Nat.add_sub_cancel]
    show _ = s.mem.readW (off T _) 64
    unfold off
    rw [Offset.add_add, show 3072 * ((63 - i) % 32) + (96 * hIdx X 6 2 (63 - i) 0 + 8 * (o + k)) =
      3072 * ((63 - i) % 32) + 96 * hIdx X 6 2 (63 - i) 0 + 8 * o + 8 * k by omega]
  have w0 := (wv 0 (Or.inl rfl)).trans (by rw [Nat.mul_zero, Nat.add_zero])
  have w1 := (wv 6 (Or.inr rfl)).trans (by rw [show 8 * 6 = 48 from rfl])
  rw [WP.block_append_iff]
  refine WP.mono (limbsV_ok (A := .avx2) hf.scr (by decide) hf.r10 hf.kok (b := !hTop X 6 2 (63 - i) 0) ?_ fun o n hon => ?_)
    fun g' ⟨⟨gg, gm, gr, gw⟩, hl⟩ => ?_
  · rw [kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), b9, a1, bm_sg, HComb.kw]
  · rw [fd'', Offset.add_add]
    exact ⟨_, List.mem_append_right _ hf.scr.wr, Offset.contains_base base (by omega) (by omega)⟩
  have lg : CK base [] f' g' := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  have k2 := k1.trans (lg.mono (by simp))
  have hg' := hc.ck k2 (by decide)
  refine hQ g' ⟨k2, ?_, ?_, ⟨_, _, limbs_hold hl, ?_, ?_⟩, ?_⟩
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), kb.gpr _ (by decide),
      ka.1 _ (by decide), a0b]
  · rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide)]; exact d12
  · rw [w0]; unfold hpt; rw [tv]
  · rw [w1, sgn_mul]; unfold hpt; rw [tv]
  · rw [gm, fm', ← m0]; exact O.unch.mono (by decide)

/-- The point of digit `63 - i` into slot `SE`. -/
theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy X s) {i : Nat} (hi : i < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 8 s cS (cX rho A R P x₀ y₀)) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧
      t.gpr .r12 = sg false ∧ ∃ x y, Holds 0 8 t cK (cX rho A R P x y) ∧ x * rho = (hpt xy X (63 - i)).1 ∧ y * rho = (hpt xy X (63 - i)).2 :=
  pointG_ok hc hI hi hb fun g h => by
    have hg := hc.ck h.ck (by decide)
    obtain ⟨x, y, hE, ex, ey⟩ := h.ent
    rw [WP.block_append_iff]
    refine WP.mono (Avx2.Comb.save_ok hg hE (cS_un hc.scr.rdi hg.scr.rdi h.ue (by decide) hA)) fun u ⟨lu, Hu⟩ => ?_
    have k3 := h.ck.trans (lu.mono (by simp))
    refine WP.mono (xor63_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans h.rbx)) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb]; congr 1; omega, ?_, x, y,
        cK_un' (hc.ck k3 (by decide)).scr.rdi ((kt.gpr _ (by decide)).trans ((hc.ck k3 (by decide)).scr.rdi)) tm Hu, ex, ey⟩
    rw [kt.gpr _ (by decide), lu.keep.gpr _ (by decide)]; exact h.r12

/-- The first point, into slot `SE` alone. -/
theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy X s) {i : Nat} (hi : i < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧
      ∃ x y, Holds 0 8 t Avx2.Comb.eK (e4 x y) ∧ x * rho = (hpt xy X (63 - i)).1 ∧ y * rho = (hpt xy X (63 - i)).2 :=
  pointG_ok hc hI hi hb fun g h => by
    have hg := hc.ck h.ck (by decide)
    obtain ⟨x, y, hE, ex, ey⟩ := h.ent
    rw [WP.block_append_iff]
    refine WP.mono (lin_ok (P := par0 .avx2) (by decide) hg.ctx hE Avx2.Comb.s0_chk) fun u ⟨⟨_, r⟩, hu⟩ => ?_
    have lu : CK base [] g u := .vs0 hg.scr.rdi (r.vs hg.ctx.small)
    have k3 := h.ck.trans (lu.mono (by simp))
    have Hu : Holds 0 8 u Avx2.Comb.eK (e4 x y) := holds_le hu Avx2.Comb.s0_le fun i hi => by
      have hi : i < 2 := hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact one_term _ _
    refine WP.mono (xor63_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans h.rbx)) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb]; congr 1; omega, x, y, fun j hj => ?_, ex, ey⟩
    have e := Hu j hj
    have hj2 : j < 2 := hj
    have hb2 : (Avx2.Comb.eK.getD j .zero).b = 102 ∧ (Avx2.Comb.eK.getD j .zero).k < 4 := by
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
def uW : List (Nat × Nat) := (3520, 32) :: dW

def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- A sum of the loop: the point of `[S i]Q`, and with the next point added, `[S (i + 1)]Q`, until `D`. -/
def Acc (V : Prop) (S : Nat → Int) (D : Nat) (Q : Point Cv) (i : Nat) (t : State) : Prop :=
  ∃ (z : Bool) (A : J3 p) (R P x y : Fin p), (Holds 0 8 t cS (cX rho A R P x y) ∧ (D ≤ i + 1 → Holds 0 8 t cK (cX rho A R P x y))) ∧
    (i < D → t.gpr .r12 = sg z) ∧
    (V → InvJ Cv A.X A.Y A.Z (zmul (S i) Q) ∧
      (i < D → InvJ Cv (if z then A else A.next R P).X (if z then A else A.next R P).Y (if z then A else A.next R P).Z (zmul (S (i + 1)) Q)))

/-- The loop's invariant before step `i`. -/
structure LI (V : Prop) (S : Nat → Int) (D : Nat) (Q : Point Cv) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (X : Nat) (s : State) (i : Nat) (t : State) : Prop where
  rdy : CR base t
  ent : HEnt base T xy X t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  keep : KeepRegs lpR s t
  unch : Unch base uW s.mem t.mem
  acc : Acc V S D Q i t

theorem hent_next {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s t : State} (h : HEnt base T xy X s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192 ∧ (7040 ≤ w.1 ∨ w.1 + w.2 ≤ 6272)) (hs : t.syms = s.syms) : HEnt base T xy X t :=
  ⟨h.tab.next k hU (fun w hw => (hW w hw).1) hs, fun q hq => by
    rw [P384.HComb.ub hU (by omega) fun w hw => by have := (hW w hw).2; omega]
    exact h.bits q hq⟩

theorem cmpD_ok (s : State) {i D : Nat} (hi : i + 1 ≤ D) (hD : D < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1)) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 D))]) s fun t =>
      (t.zf = some (decide (i + 1 = D)) ∧ t.gpr .rbx = BitVec.ofNat 64 (i + 1) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun [hb, cmp_eq hi hD]

/-- The next digit's entry, if there is one. -/
theorem next_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy X s) {i D : Nat} (hD : D ≤ 64) (hi : i + 1 ≤ D)
    (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1)) (hz : s.zf = some (decide (i + 1 = D))) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 8 s cS (cX rho A R P x₀ y₀)) (hK : i + 1 = D → Holds 0 8 s cK (cX rho A R P x₀ y₀)) :
    WP isa (.ite .e (.block []) (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode)) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = s.gpr .rbx ∧
      ∃ x y, Holds 0 8 t cK (cX rho A R P x y) ∧ (i + 1 < D → t.gpr .r12 = sg false ∧
        x * rho = (hpt xy X (63 - (i + 1))).1 ∧ y * rho = (hpt xy X (63 - (i + 1))).2) := by
  refine WP.ite (decide (i + 1 = D)) hz (fun h => ?_) fun h => ?_
  · exact WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, rfl, _, _, hK (of_decide_eq_true h), fun h' => absurd (of_decide_eq_true h) (by omega)⟩
  · have h := of_decide_eq_false h
    exact WP.mono (point_ok hc hI (by omega) hb hA) fun t ⟨kt, tb, t12, x, y, Ht, ex, ey⟩ => ⟨kt, by rw [tb, hb], x, y, Ht, fun _ => ⟨t12, ex, ey⟩⟩

/-- One step: the pending point added, and the next one's. -/
theorem step_ok {V : Prop} {S : Nat → Int} {D : Nat} {Q : Point Cv} {xy : Nat → Nat → Fin p × Fin p} {X : Nat} (hD : D ≤ 64)
    {s t : State} {i : Nat} (hi : i < D) (I : LI V S D Q base T xy X s i t)
    (hN : i + 1 < D → V → ∀ B : J3 p, InvJ Cv B.X B.Y B.Z (zmul (S (i + 1)) Q) → ∀ x y : Fin p, x * rho = (hpt xy X (63 - (i + 1))).1 →
      y * rho = (hpt xy X (63 - (i + 1))).2 →
      InvJ Cv (B.next (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X)).X (B.next (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X)).Y
        (B.next (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X)).Z (zmul (S (i + 2)) Q)) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.HComb.step D).inline t fun u => LI V S D Q base T xy X s (i + 1) u ∧ u.zf = some (decide (i + 1 = D)) := by
  have e0 : (Impl.Fe48.X86_64.P384.Avx2.HComb.step D).inline = .seq (.block (CombAvx2.putKeep 224 ++
      ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 D))] : List Instr)))
    (.seq (.ite .e (.block []) (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode)) (.seq (CombAvx2.madd 8 SLOTS 224 (mul4 .avx2)).inline
      (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 D))]))) := rfl
  obtain ⟨z, A, R, P, x, y, ⟨HA, HK⟩, h12, hS⟩ := I.acc
  have hs := I.rdy.scr
  have nw := hs.nowrap
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (put_ok hs (o := 224) (by decide) (by decide) I.rdy.r10 4 (Nat.le_refl _)) fun a ⟨ka, ua, wa⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := D) hi (by omega) (by rw [ka.gpr _ (by decide)]; exact I.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kb : KeepRegs [.rbx] a b := ⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩
  have kab : KeepRegs [.rbx] t b := (ka.mono (by decide)).trans kb
  have ub : Unch base [(3520, 32)] t.mem b.mem := by rw [bm]; exact ua
  have hb : CR base b := ⟨hs.of_keepRegs kab (by decide), kok_unch I.rdy.kok ub (by decide), (kab.gpr _ (by decide)).trans I.rdy.r10⟩
  have Eb := hent_next I.ent kab ub (by decide) (sb.trans sa)
  have mb : Avx2.Comb.Mk base z b.mem := fun i hi' => by rw [bm, wa i hi', h12 hi]
  have Hb := cS_un hs.rdi hb.scr.rdi ub (by decide) HA
  refine WP.seq (WP.mono_syms (next_ok hb Eb hD hi bb bz Hb fun h => Avx2.Comb.cK_un hs.rdi hb.scr.rdi ub (by decide) (HK (by omega))) fun c ⟨kc, cb, x', y', Hc, hc⟩ sc => ?_)
  have rc := hb.ck kc (by decide)
  have mc : Avx2.Comb.Mk base z c.mem := fun i hi => by
    rw [kc.unch.word (fun w hw => by have := (by decide : ∀ w ∈ cW, 3552 ≤ w.1 ∨ w.1 + w.2 ≤ 3520) w hw; omega) (by omega)]; exact mb i hi
  refine WP.seq (WP.mono_syms (Avx2.Comb.madd_ok (mc.ctx rc) Hc rfl) fun d ⟨vd, x'', y'', Hd⟩ sd => ?_)
  have kd : CK base [] c d := .vs0 rc.scr.rdi vd
  have rd := rc.ck kd (by decide)
  have kbd := kc.trans (kd.mono (by simp))
  have db' : d.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [kd.keep.gpr _ (by decide), cb, bb]
  refine WP.mono_syms (cmpD_ok d hi (by omega) db') fun e ⟨⟨ez, eb, em⟩, ke⟩ se sy => ?_
  have kbe : CK base (.rbx :: ptR) b e := (kbd.mono (by decide)).trans (.regs (ke.mono (by decide)) em)
  have re := hb.ck kbe (by decide)
  have HE := Avx2.Comb.cK_un rd.scr.rdi re.scr.rdi (W := []) (by rw [em]; exact Unch.refl _ _ _) (by simp) Hd
  refine ⟨⟨re, hent_next Eb kbe.keep kbe.unch (by decide) (se.trans (sd.trans sc)), eb, (I.keep.trans (kab.mono (by decide))).trans (kbe.keep.mono (by decide)), ?_,
    false, _, _, _, x'', y'', ⟨Avx2.Comb.cK_cS HE, fun _ => HE⟩, fun h => ?_, fun v => ⟨(hS v).2 hi, fun h => ?_⟩⟩, ez⟩
  · exact ((I.unch.trans ub).trans (kbe.unch.cover (W' := uW) (by decide))).cover (by decide)
  · obtain ⟨c12, _⟩ := hc h
    rw [ke.gpr _ (by decide), kd.keep.gpr _ (by decide)]; exact c12
  · obtain ⟨_, ex, ey⟩ := hc h
    exact hN h v _ ((hS v).2 hi) x' y' ex ey
end

section
variable {base T : Addr}

theorem loop_ok {V : Prop} {S : Nat → Int} {D : Nat} {Q : Point Cv} {xy : Nat → Nat → Fin p × Fin p} {X : Nat} (hD : D ≤ 64) {i0 : Nat} (h0 : i0 < D)
    (hN : ∀ i, i0 ≤ i → i + 1 < D → V → ∀ B : J3 p, InvJ Cv B.X B.Y B.Z (zmul (S (i + 1)) Q) → ∀ x y : Fin p, x * rho = (hpt xy X (63 - (i + 1))).1 →
      y * rho = (hpt xy X (63 - (i + 1))).2 →
      InvJ Cv (B.next (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X)).X (B.next (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X)).Y
        (B.next (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X)).Z (zmul (S (i + 2)) Q))
    {s t : State} (I : LI V S D Q base T xy X s i0 t) :
    WP isa (.loop (Impl.Fe48.X86_64.P384.Avx2.HComb.step D).inline .ne) t fun u => LI V S D Q base T xy X s D u :=
  countLoop_ok (Q := fun u => LI V S D Q base T xy X s D u) (Inv := fun r u => LI V S D Q base T xy X s (D - r) u) (n := D - i0)
    (fun r u h1 h2 hi => WP.mono (step_ok hD (i := D - r) (by omega) hi (hN (D - r) (by omega))) fun v ⟨hv, zv⟩ =>
      ⟨by rw [show D - (r - 1) = D - r + 1 by omega]; exact hv, by rw [zv]; exact congrArg some (decide_eq_decide.2 (by omega))⟩)
    (fun _ h => by rw [Nat.sub_zero] at h; exact h) (by omega) (by rw [show D - (D - i0) = i0 by omega]; exact I)
end

/-! ## The sums -/

/-- Round `1`'s sum before step `i`. -/
def Sa (B i : Nat) : Int := hPartT B 6 2 32 1 (min 31 (32 - i))
/-- Round `0`'s, after the doubling. -/
def Sb (B i : Nat) : Int := 2 * hHi B 6 2 32 1 + hPartT B 6 2 32 0 (min 32 (64 - i))

section
variable {xy : Nat → Nat → Fin p × Fin p} {Q : Point Cv}

/-- Round `1`'s additions. -/
theorem nA_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity)
    (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) (B : Nat) {i : Nat} (hi : i + 1 < 32) (A : J3 p)
    (hA : InvJ Cv A.X A.Y A.Z (zmul (Sa B (i + 1)) Q)) (x y : Fin p) (ex : x * rho = (hpt xy (P384.HComb.hX B) (63 - (i + 1))).1)
    (ey : y * rho = (hpt xy (P384.HComb.hX B) (63 - (i + 1))).2) :
    InvJ Cv (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).X (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Z (zmul (Sa B (i + 2)) Q) := by
  rw [show 63 - (i + 1) = 32 + (30 - i) by omega, P384.HComb.hpt_hi xy (by omega)] at ex ey
  dsimp only at ex ey
  have r : Rep Cv (x * rho) (y * rho) 1 (zmul (hDig B 6 2 (30 - i) 1) Q) := by
    rw [ex, ey]; exact P384.HComb.dig_rep hent (B := B) 1 (c := 30 - i) (by omega)
  obtain ⟨h1, h2⟩ := hamb2_r1 (B := B) (n := Cv.n) (by decide) P384.HComb.n2 (j := 31 - i) (by omega) (by omega)
  rw [show 31 - i - 1 = 30 - i by omega] at h2
  have e1 : Sa B (i + 1) = hPartT B 6 2 32 1 (31 - i) := by unfold Sa; congr 1; omega
  have e2 : Sa B (i + 2) = hPartT B 6 2 32 1 (31 - i) + hDig B 6 2 (30 - i) 1 := by
    unfold Sa
    rw [show min 31 (32 - (i + 2)) = 31 - i - 1 by omega, hPartT_step (by omega) (by omega), show 31 - i - 1 = 30 - i by omega, Int.add_comm]
  rw [e1] at hA
  rw [e2]
  exact madd_z hC ha hO hP hP0 h1 h2 hA r

/-- Round `0`'s additions, but the last where `g`. -/
theorem nB_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity)
    (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) (B : Nat)
    (g : ¬ (Cv.n : Int) ∣ (hHi B 6 2 32 0 - 2 * hDig B 6 2 0 0)) {i : Nat} (hi0 : 31 ≤ i) (hi : i + 1 < 64) (A : J3 p)
    (hA : InvJ Cv A.X A.Y A.Z (zmul (Sb B (i + 1)) Q)) (x y : Fin p) (ex : x * rho = (hpt xy (P384.HComb.hX B) (63 - (i + 1))).1)
    (ey : y * rho = (hpt xy (P384.HComb.hX B) (63 - (i + 1))).2) :
    InvJ Cv (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).X (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Z (zmul (Sb B (i + 2)) Q) := by
  rw [show 63 - (i + 1) = 62 - i by omega, P384.HComb.hpt_lo xy (c := 62 - i) (by omega)] at ex ey
  dsimp only at ex ey
  have r : Rep Cv (x * rho) (y * rho) 1 (zmul (hDig B 6 2 (62 - i) 0) Q) := by
    rw [ex, ey]; exact P384.HComb.dig_rep hent (B := B) 0 (c := 62 - i) (by omega)
  obtain ⟨h1, h2⟩ := hamb2_r0 (B := B) (n := Cv.n) (by decide) P384.HComb.n2 P384.HComb.n_odd (j := 63 - i) (by omega) (by omega)
  have h2' : ¬ (Cv.n : Int) ∣ (2 * hHi B 6 2 32 1 + hPartT B 6 2 32 0 (63 - i) - hDig B 6 2 (62 - i) 0) := by
    by_cases hj : 2 ≤ 63 - i
    · have := h2 hj; rwa [show 63 - i - 1 = 62 - i by omega] at this
    · obtain rfl : i = 62 := by omega
      rw [hamb2_last (by decide)]; exact g
  have e1 : Sb B (i + 1) = 2 * hHi B 6 2 32 1 + hPartT B 6 2 32 0 (63 - i) := by unfold Sb; congr 2; omega
  have e2 : Sb B (i + 2) = 2 * hHi B 6 2 32 1 + hPartT B 6 2 32 0 (63 - i) + hDig B 6 2 (62 - i) 0 := by
    unfold Sb
    rw [show min 32 (64 - (i + 2)) = 63 - i - 1 by omega, hPartT_step (by omega) (by omega), show 63 - i - 1 = 62 - i by omega]
    omega
  rw [e1] at hA
  rw [e2]
  exact madd_z hC ha hO hP hP0 h1 h2' hA r
end

/-! ## The set-up -/

section
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P384.HComb (hX hX_bit copy_byte ub c0_lt7 k_c0)
open VG.Impl.Fe48.X86_64.P384.HComb (c0)

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.HComb.KC)),
    .alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.HComb.KC).signExtend 64 = BitVec.ofNat 64 3296 := by decide
  xrun [i1]

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(3296, 224), (3776, 56), (6016, 64), (6272, 768)]

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa Impl.Fe48.X86_64.P384.Avx2.HComb.init s fun t => CR base t ∧ RiOk base rInv t.mem ∧
    t.gpr .rbx = 0 ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∀ q < 768, t.mem (off base (6272 + q)) = if (hX (wordsVal s.mem base 1552 6 + c0)).testBit q then 1 else 0 := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P384.Avx2.HComb.init
  refine WP.seq (WP.mono (addConst_ok hs (n := 6) (src := 1552) (dst := 3776) (c := c0) (by decide) (by decide) (by decide) (by decide)
    c0_lt7 (k_c0 (wordsVal_lt s.mem base 1552 6)))
    fun a ⟨av, ka, Oa⟩ => ?_)
  have ha := hs.of_keepRegs ka (by decide)
  refine WP.seq (WP.mono (bits_ok ha (n := 7) (src := 3776) (dst := 6272) (by decide) (by decide) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_)
  rw [av] at bv
  have hb := ha.of_keepRegs kb (by decide)
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 1 hb (o := 7032) (a := 6649) (by decide) (by decide) (Or.inr (by decide))) fun c ⟨cv, kc, Oc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 47 hc (o := 6656) (a := 6273) (by decide) (by decide) (Or.inr (by decide))) fun d ⟨dv, kd, Od⟩ => ?_
  have hd := hc.of_keepRegs kd (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hd (n := 8) (o := RI) (x := limbWords rInv) (by unfold RI; decide) (by decide +kernel)) fun e ⟨ev, ke, Oe⟩ => ?_
  have he := hd.of_keepRegs ke (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok he (n := 28) (o := 3296) (x := knum .avx2) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := he.of_keepRegs kg (by decide)
  refine WP.mono (ptr_ok g) fun t ⟨⟨t10, tb, tm⟩, kt⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t := ((((ka.mono (by decide)).trans (kb.mono (by decide))).trans ((kc.mono (by decide)).trans (kd.mono (by decide)))).trans
    ((ke.mono (by decide)).trans (kg.mono (by decide)))).trans (kt.mono (by decide))
  have Ueg := Oe.unch.trans Og.unch
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [tm]; exact kok_of gv, by rw [t10, hg.rdi]⟩, ?_, tb, K, ?_, fun q hq => ?_⟩
  · intro i hi
    have Ra : Mont.word e.mem base (RI + 8 * i) = BitVec.ofNat 64 (rInv / 2 ^ (48 * i) % 2 ^ 48) := by
      apply BitVec.eq_of_toNat_eq
      rw [← wordsVal_word (o := RI) hi, ev, BitVec.toNat_ofNat]
      exact (by decide +kernel : ∀ i < 8, limbWords rInv / 2 ^ (64 * i) % 2 ^ 64 = rInv / 2 ^ (48 * i) % 2 ^ 48 % 2 ^ 64) i hi
    rw [tm, Og.unch.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; unfold RI; dsimp only; omega) (by unfold RI; omega)]; exact Ra
  · rw [tm]; exact (((Oa.unch.trans Ob.unch).trans (Oc.unch.trans Od.unch)).trans Ueg).cover (by decide)
  · have tq : t.mem (off base (6272 + q)) = d.mem (off base (6272 + q)) := by
      rw [tm]; exact (ub Ueg (by omega) fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp only [RI] <;> omega)
    rw [tq, hX_bit _ hq]
    by_cases h1 : q < 384
    · rw [ite_eq_left h1, ub Od.unch (by omega) fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega,
        ub Oc.unch (by omega) fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega]
      exact bv q (by omega)
    · rw [ite_eq_right h1]
      by_cases h2 : q < 760
      · have := copy_byte (base := base) dv (i := q - 384) (by omega)
        rw [show 6656 + (q - 384) = 6272 + q by omega] at this
        rw [this, ub Oc.unch (by omega) fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega,
          show 6273 + (q - 384) = 6272 + (q - 384 + 1) by omega]
        exact bv _ (by omega)
      · rw [ub Od.unch (by omega) fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega]
        have := copy_byte (base := base) cv (i := q - 760) (by omega)
        rw [show 7032 + (q - 760) = 6272 + q by omega] at this
        rw [this, show 6649 + (q - 760) = 6272 + (q - 384 + 1) by omega]
        exact bv _ (by omega)
end

/-! ## The comb -/

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {Q : Point Cv}
open VG.Proof.Fe48.X86_64.P384.HComb (hX cn n_odd sum_eq)
open VG.Impl.Fe48.X86_64.P384.HComb (c0)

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

theorem subOnes_ok (s : State) (hb : s.gpr .rbx = BitVec.ofNat 64 32) :
    WP isa (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ Impl.Fe48.X86_64.P384.Avx2.HComb.ones)) s fun t =>
      (t.gpr .rbx = BitVec.ofNat 64 31 ∧ t.gpr .r12 = sg true ∧ t.mem = s.mem) ∧ KeepRegs [.rbx, .r12] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 32 - BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 31 := by decide
  unfold Impl.Fe48.X86_64.P384.Avx2.HComb.ones
  simp only [List.cons_append, List.nil_append]
  xrun [hb, e]

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(640, 896), (1792, 96), (1952, 32), (2048, 64), (2240, 1312), (3648, 96), (3776, 64), (3968, 64), (4048, 48), (6016, 64),
  (6272, 768), (7936, 256)]

theorem sa0 (B : Nat) : Sa B 0 = hDig B 6 2 31 1 := by
  unfold Sa
  rw [show min 31 (32 - 0) = 32 - 1 from rfl, hPartT_step (by decide) (by decide), hPartT_top, Int.add_zero]

theorem sa32 (B : Nat) : Sa B 32 = hHi B 6 2 32 1 := by
  unfold Sa
  rw [show min 31 (32 - 32) = 0 from rfl, hPartT_zero, hHi_one]

theorem sb31 (B : Nat) : Sb B 31 = 2 * Sa B 32 ∧ Sb B 32 = 2 * Sa B 32 := by
  unfold Sb
  rw [show min 32 (64 - 31) = 32 from rfl, show min 32 (64 - 32) = 32 from rfl, hPartT_top, sa32, Int.add_zero]
  exact ⟨rfl, rfl⟩

theorem sb64 (B : Nat) : Sb B 64 = hHi B 6 2 32 0 := by
  unfold Sb
  rw [show min 32 (64 - 64) = 0 from rfl, hPartT_zero, hHi_step (r := 0) (by decide), Int.add_comm]

theorem comb_ok {M : Impl.Mont.Mod} (h : P384.Comb.MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity) (h2 : Spec.Weierstrass.add Q Q = G Cv)
    (hn : mul Cv.n Q = .infinity) (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) {k : Nat}
    (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.HComb.comb M).inline s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → ¬ (Cv.n : Int) ∣ ((k : Int) - hDig (k + c0) 6 2 0 0) →
        Rep Cv (P384.Comb.tm base t.mem 736) (P384.Comb.tm base t.mem 784) (P384.Comb.tm base t.mem 832) (mul k (G Cv))) := by
  have e0 : (Impl.Fe48.X86_64.P384.Avx2.HComb.comb M).inline = .seq Impl.Fe48.X86_64.P384.Avx2.HComb.init
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) (.seq Impl.Fe48.X86_64.P384.Avx2.Comb.set.inline
      (.seq (.loop (Impl.Fe48.X86_64.P384.Avx2.HComb.step 32).inline .ne) (.seq (dbl (mul4 .avx2)).inline
      (.seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ Impl.Fe48.X86_64.P384.Avx2.HComb.ones))
      (.seq (.loop (Impl.Fe48.X86_64.P384.Avx2.HComb.step 64).inline .ne)
      (.seq (.block (CombAvx2.out 8 SLOTS)) (.seq (.block (mlC .avx2)) (Impl.Fe48.X86_64.P384.Avx2.Comb.toR M).inline)))))))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, ab, ka, Ua, bits⟩ sa => ?_)
  rw [hk] at bits
  have Ea : HEnt base T xy (hX (k + c0)) a := ⟨hT.next ka Ua (by decide) sa, bits⟩
  refine WP.seq (WP.mono_syms (point0_ok ra Ea (i := 0) (by decide) (by rw [ab]; rfl)) fun b ⟨kb, bb, x, y, Hb, ex, ey⟩ sb => ?_)
  have rb := ra.ck kb (by decide)
  refine WP.seq (WP.mono_syms (Avx2.Comb.set_ok rb (Avx2.Comb.ri_unch Ra kb.unch) Hb) fun c ⟨kc, c12, Hc⟩ sc => ?_)
  have rc := rb.ck kc (by decide)
  have kac : CK base (.rbx :: ptR) a c := kb.trans (kc.mono (by decide))
  have Ec := hent_next Ea kac.keep kac.unch (by decide) (sc.trans sb)
  have h0' : InvJ Cv (x * rho) (y * rho) 1 (zmul (Sa (k + c0) 0) Q) := by
    have r : Rep Cv (x * rho) (y * rho) 1 (zmul (hDig (k + c0) 6 2 31 1) Q) := by
      rw [ex, ey, show (63 - 0 : Nat) = 32 + 31 from rfl, P384.HComb.hpt_hi xy (by decide)]
      exact P384.HComb.dig_rep hent 1 (by decide)
    rw [sa0, rep1 hC r]
    exact InvJ.affine hC _ _
  have I1 : LI True (Sa (k + c0)) 32 Q base T xy (hX (k + c0)) a 0 c :=
    ⟨rc, Ec, by rw [kc.keep.gpr _ (by decide)]; exact bb, kac.keep.mono (by decide), kac.unch.cover (by decide), true, _, _, _, _, _,
      ⟨Avx2.Comb.cK_cS Hc, fun _ => Hc⟩, fun _ => c12, fun _ => ⟨h0', fun _ => h0'⟩⟩
  refine WP.seq (WP.mono (loop_ok (D := 32) (by decide) (i0 := 0) (by decide) (fun i _ hi _ => nA_ok hC ha hO hP hP0 hent (k + c0) hi) I1) fun d Id => ?_)
  obtain ⟨_, A, R, P, x1, y1, ⟨HA, _⟩, _, hS⟩ := Id.acc
  have hA1 := (hS trivial).1
  rw [sa32] at hA1
  refine WP.seq (WP.mono_syms (dbl_ok Id.rdy HA) fun e ⟨ke, Ue, re, He⟩ se => ?_)
  have eb : e.gpr .rbx = BitVec.ofNat 64 32 := (ke.gpr _ (by decide)).trans Id.rbx
  refine WP.seq (WP.mono_syms (subOnes_ok e eb) fun f ⟨⟨fb, f12, fm⟩, kf⟩ sf => ?_)
  have lf : CK base [.rbx, .r12] e f := .regs kf fm
  have rf := re.ck lf (by decide)
  have Ef := hent_next (hent_next Id.ent ke Ue (by decide) se) kf (W := []) (by rw [fm]; exact Unch.refl _ _ _) (by simp) sf
  have hd := dbl_z hC ha hP hA1
  rw [← sa32, ← (sb31 (k + c0)).1] at hd
  have hd' : InvJ Cv A.dbl.X A.dbl.Y A.dbl.Z (zmul (Sb (k + c0) (31 + 1)) Q) := by rw [(sb31 (k + c0)).2, ← (sb31 (k + c0)).1]; exact hd
  have I2 : LI (¬ (Cv.n : Int) ∣ (hHi (k + c0) 6 2 32 0 - 2 * hDig (k + c0) 6 2 0 0)) (Sb (k + c0)) 64 Q base T xy (hX (k + c0)) a 31 f :=
    ⟨rf, Ef, fb, (Id.keep.trans (ke.mono (by decide))).trans (kf.mono (by decide)), (Id.unch.trans ((Ue.trans (lf.unch.cover (W' := dW) (by decide))).cover (W' := uW) (by decide))).cover (by decide),
      true, A.dbl, A.dbl.Y, A.dbl.X, x1, y1, ⟨cS_un re.scr.rdi rf.scr.rdi (W := []) (by rw [fm]; exact Unch.refl _ _ _) (by simp) He, fun h => absurd h (by decide)⟩,
      fun _ => f12, fun _ => ⟨hd, fun _ => hd'⟩⟩
  refine WP.seq (WP.mono (loop_ok (D := 64) (by decide) (i0 := 31) (by decide) (fun i hi0 hi g => nB_ok hC ha hO hP hP0 hent (k + c0) g hi0 hi) I2) fun u Iu => ?_)
  obtain ⟨_, A2, R2, P2, x2, y2, ⟨_, HK2⟩, _, hS2⟩ := Iu.acc
  have Uau : Unch base fW s.mem u.mem := (Ua.trans Iu.unch).cover (by decide)
  have kau : KeepRegs (powClob 6) s u := (ka.mono (by decide)).trans (Iu.keep.mono (by decide))
  refine WP.mono (Avx2.Comb.conv_ok h Iu.rdy (hM.unch Uau (by rw [h.n, h.mo]; decide) nw) (HK2 (by decide))) fun t ⟨Ft, Mt, lt, tx, ty, tz⟩ => ?_
  refine ⟨kau.trans (Ft.keep.mono (by decide)), (Uau.trans Ft.unch).cover (by decide), Mt, lt, fun h0 h1 hsafe => ?_⟩
  have e2 : hHi (k + c0) 6 2 32 0 = 2 * k - Cv.n := by
    rw [hHi_zero]
    have c := cn; generalize 32 * 6 * 2 = M at c ⊢; exact sum_eq c h1
  have g : ¬ (Cv.n : Int) ∣ (hHi (k + c0) 6 2 32 0 - 2 * hDig (k + c0) 6 2 0 0) := fun d => hsafe (by
    rw [e2] at d
    have d' := Int.dvd_add d (Int.dvd_refl (Cv.n : Int))
    generalize hDig (k + c0) 6 2 0 0 = x at d' ⊢
    have e : 2 * (k : Int) - Cv.n - 2 * x + Cv.n = 2 * ((k : Int) - x) := by generalize (Cv.n : Int) = N; omega
    rw [e] at d'
    exact hdvd_two n_odd d')
  have hJ := (hS2 g).1
  rw [sb64] at hJ
  have hf : zmul (hHi (k + c0) 6 2 32 0) Q = mul k (G Cv) := by
    rw [hHi_zero]
    have c := cn
    generalize 32 * 6 * 2 = M at c ⊢
    have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h => by subst h; have := n_odd; rw [Nat.pow_zero] at c; omega
    rw [show c0 = (2 ^ M - 1 - Cv.n) / 2 by omega]
    exact hamb_final hC hP h2 hn h1 (by omega) hM n_odd
  have h4 : ¬ (Cv.n : Int) ∣ hHi (k + c0) 6 2 32 0 := by rw [e2]; exact ndvd_2k n_odd h0 h1
  have hne : mul k (G Cv) ≠ .infinity := fun e => h4 (by
    have := Window5.zmul_dvd hC hO hP hP0 ((hf.trans e).trans (zmul_zero' Q).symm)
    rwa [Int.sub_zero] at this)
  rw [hf] at hJ
  exact out_rep hC Avx2.Comb.rho2 hJ hne tx ty tz
end

end VG.Proof.Fe48.X86_64.P384.Avx2.HComb
