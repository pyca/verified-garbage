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
`0 < k < n` but `k₁` and `n - k₁`. Its two accumulators, one for each round's
sum, take each comb's two entries in one step of the loop (`step_ok`), and the
sum is the first plus twice the second (`tail_ok`).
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
open VG.Impl.Fe48.X86_64.P384.Avx2.HComb (dw0 dw1 dw2 dw3 dw4 sgY l0a l0b l1 l2 l3a l3b l4 c1 c2 c3 c4 l0f one1 rhoU)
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

theorem dblB_eq : (Impl.Fe48.X86_64.P384.Avx2.HComb.dblB (mul4 .avx2)).inlineAll = seqCP (sqP .avx2) (mlP .avx2) dBA := rfl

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


/-! ## The working space of the loop -/

section
variable {base : Addr}

/-- The blocks' parameters, with the slots from `UB` too. -/
def par2 : Par := { par0 .avx2 with zs := (4096, 768) :: (par0 .avx2).zs }

theorem prods2 : Prods par2 p 8 Avx2.Comb.yp (pz .avx2) (sqC .avx2) (mlC .avx2) :=
  (⟨by decide, by decide, by decide, by decide, by decide, by decide, P384.half.sqr, P384.half.mul⟩ :
    HalfOk par2 p 8 992 Avx2.zones P384.xp P384.xp P384.yp Avx2.sqrSplit Avx2.sqrTiles Avx2.mulSplit Avx2.mulTiles).prods

theorem _root_.VG.Proof.Fe48.X86_64.P384.Avx2.Comb.CR.ctx2 {s : State} (hc : CR base s) : Ctx par2 s := by
  have c0 := hc.ctx
  have hs := hc.scr
  have hn := hs.nowrap
  refine ⟨c0.win, c0.small, c0.rd, fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), c0.crd, fun d hd z hz => ?_, c0.cst, c0.cb⟩
  rcases List.mem_cons.1 hz with rfl | h
  · have hd' : d + 32 ≤ 8 * 28 := hd
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + BitVec.ofNat 64 4096) 768
    rw [hc.r10, hs.rdi, Offset.add_add]
    exact Offset.sep base (Or.inl (by omega)) (by omega) (by omega)
  · exact c0.csep d hd z h

/-- What the loop's code writes: that of the comb's blocks, and the slots from `UB`. -/
def cW2 : List (Nat × Nat) := (4096, 768) :: cW

/-- What it keeps. -/
structure CK2 (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base cW2 s.mem t.mem

theorem CK2.trans {rs : List Reg} {s t u : State} (h : CK2 base rs s t) (h' : CK2 base rs t u) : CK2 base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem CK2.mono {rs rs' : List Reg} {s t : State} (h : CK2 base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : CK2 base rs' s t := ⟨h.keep.mono hr, h.unch⟩

theorem CK2.regs {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : CK2 base rs s t := ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem CK2.of {rs : List Reg} {s t : State} (h : CK base rs s t) : CK2 base rs s t := ⟨h.keep, h.unch.cover (by decide)⟩

theorem CK2.vs {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par2 s t) : CK2 base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

theorem _root_.VG.Proof.Fe48.X86_64.P384.Avx2.Comb.CR.ck2 {rs : List Reg} {s t : State} (h : CR base s) (k : CK2 base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem ri_unch2 {m m' : Mem} (h : RiOk base rInv m) (hU : Unch base cW2 m m') : RiOk base rInv m' := fun i hi => by
  rw [hU.word (d := RI + 8 * i) (fun w hw => by
    simp only [cW2, cW, lW, xz, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold RI <;> omega) (by unfold RI; omega)]
  exact h i hi
end

/-! ## The blocks of a step

Its elements at its start (`hK`): the products `[ZZ₀ x, ZZZ₀ y, w, w + Y₀]` of chain 0's entry `(x, y)`, `[ZZ₀, ZZZ₀, X₀]` in slot `SA`,
and chain 1's `[ZZ₁, ZZZ₁, Y₁, X₁]` in slot `SB`. -/

def hK : List Ent := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩, ⟨110, 0, 1⟩, ⟨110, 1, 1⟩, ⟨110, 3, 4⟩, ⟨118, 0, 1⟩, ⟨118, 1, 1⟩, ⟨118, 2, 2⟩, ⟨118, 3, 4⟩]

/-- Their values. -/
def hV (ρ : Fin p) (A0 A1 : J3 p) (w x y : Fin p) (i : Nat) : Fin p :=
  match i with
  | 0 => A0.Z * A0.Z * ρ * x
  | 1 => A0.Z * A0.Z * A0.Z * ρ * y
  | 2 => w
  | 3 => w + A0.Y
  | 4 => A0.Z * A0.Z * ρ
  | 5 => A0.Z * A0.Z * A0.Z * ρ
  | 6 => A0.X
  | 7 => A1.Z * A1.Z * ρ
  | 8 => A1.Z * A1.Z * A1.Z * ρ
  | 9 => A1.Y
  | _ => A1.X

def l0aO : List Out := [⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨110, 3, [⟨6, 1, false⟩]⟩, ⟨118, 0, [⟨7, 1, false⟩]⟩, ⟨118, 1, [⟨8, 1, false⟩]⟩, ⟨118, 2, [⟨9, 1, false⟩]⟩, ⟨118, 3, [⟨10, 1, false⟩]⟩, ⟨126, 2, [⟨0, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨126, 3, [⟨1, 1, false⟩, ⟨2, 1, false⟩, ⟨3, 1, true⟩]⟩]
def aK : List Ent := [⟨110, 0, 1⟩, ⟨110, 1, 1⟩, ⟨110, 2, 2⟩, ⟨110, 3, 4⟩, ⟨118, 0, 1⟩, ⟨118, 1, 1⟩, ⟨118, 2, 2⟩, ⟨118, 3, 4⟩, ⟨126, 2, 5⟩, ⟨126, 3, 3⟩]
def l0bO : List Out := [⟨0, 0, [⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨11, 1, false⟩]⟩, ⟨63, 0, [⟨0, 1, false⟩]⟩, ⟨63, 1, [⟨1, 1, false⟩]⟩, ⟨63, 2, [⟨10, 1, false⟩]⟩, ⟨63, 3, [⟨11, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨110, 0, [⟨2, 1, false⟩]⟩, ⟨110, 1, [⟨3, 1, false⟩]⟩, ⟨110, 2, [⟨4, 1, false⟩]⟩, ⟨110, 3, [⟨5, 1, false⟩]⟩, ⟨118, 0, [⟨6, 1, false⟩]⟩, ⟨118, 1, [⟨7, 1, false⟩]⟩, ⟨118, 2, [⟨8, 1, false⟩]⟩, ⟨118, 3, [⟨9, 1, false⟩]⟩, ⟨126, 2, [⟨10, 1, false⟩]⟩, ⟨126, 3, [⟨11, 1, false⟩]⟩]
def l1O : List Out := [⟨0, 0, [⟨0, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨12, 1, true⟩]⟩, ⟨0, 2, [⟨14, 1, false⟩]⟩, ⟨0, 3, [⟨9, 1, false⟩]⟩, ⟨63, 0, [⟨0, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨63, 1, [⟨1, 1, false⟩, ⟨12, 1, true⟩]⟩, ⟨63, 2, [⟨2, 1, false⟩]⟩, ⟨63, 3, [⟨2, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨110, 0, [⟨6, 1, false⟩]⟩, ⟨110, 1, [⟨7, 1, false⟩]⟩, ⟨110, 2, [⟨8, 1, false⟩]⟩, ⟨118, 0, [⟨10, 1, false⟩]⟩, ⟨118, 1, [⟨11, 1, false⟩]⟩, ⟨118, 2, [⟨12, 1, false⟩]⟩, ⟨118, 3, [⟨13, 1, false⟩]⟩, ⟨126, 3, [⟨15, 1, false⟩]⟩, ⟨160, 0, [⟨0, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨160, 1, [⟨1, 1, false⟩, ⟨12, 1, true⟩]⟩, ⟨168, 2, [⟨2, 1, false⟩]⟩, ⟨168, 3, [⟨3, 1, false⟩]⟩]
def l2O : List Out := [⟨0, 0, [⟨9, 1, false⟩]⟩, ⟨0, 1, [⟨12, 1, false⟩]⟩, ⟨0, 2, [⟨14, 1, false⟩]⟩, ⟨0, 3, [⟨6, 1, false⟩]⟩, ⟨63, 0, [⟨0, 1, false⟩]⟩, ⟨63, 1, [⟨0, 1, false⟩]⟩, ⟨63, 2, [⟨0, 1, false⟩]⟩, ⟨63, 3, [⟨16, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨110, 1, [⟨7, 1, false⟩]⟩, ⟨110, 2, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨10, 1, false⟩]⟩, ⟨118, 2, [⟨11, 1, false⟩]⟩, ⟨126, 3, [⟨13, 1, false⟩]⟩, ⟨160, 1, [⟨15, 1, false⟩]⟩, ⟨168, 3, [⟨17, 1, false⟩]⟩, ⟨176, 1, [⟨1, 1, false⟩]⟩, ⟨176, 2, [⟨2, 1, false⟩]⟩, ⟨176, 3, [⟨3, 1, false⟩]⟩]
def l3aO : List Out := [⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨63, 0, [⟨1, 3, false⟩, ⟨2, 1, false⟩, ⟨13, 1, true⟩]⟩, ⟨63, 1, [⟨2, 1, false⟩]⟩, ⟨63, 2, [⟨2, 1, false⟩]⟩, ⟨63, 3, [⟨14, 1, false⟩]⟩, ⟨110, 0, [⟨3, 1, false⟩]⟩, ⟨110, 1, [⟨6, 1, false⟩]⟩, ⟨110, 2, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨8, 1, false⟩]⟩, ⟨118, 2, [⟨9, 1, false⟩]⟩, ⟨118, 3, [⟨1, 2, true⟩, ⟨2, 1, true⟩, ⟨13, 1, false⟩]⟩, ⟨126, 3, [⟨10, 1, false⟩]⟩, ⟨160, 1, [⟨11, 1, false⟩]⟩, ⟨168, 3, [⟨12, 1, false⟩]⟩, ⟨176, 2, [⟨14, 1, false⟩]⟩, ⟨176, 3, [⟨15, 1, false⟩]⟩]
def bKt : List Ent := [⟨63, 0, 5⟩, ⟨63, 1, 1⟩, ⟨63, 2, 1⟩, ⟨63, 3, 1⟩, ⟨110, 0, 1⟩, ⟨110, 1, 1⟩, ⟨110, 2, 2⟩, ⟨118, 0, 1⟩, ⟨118, 1, 1⟩, ⟨118, 2, 2⟩, ⟨118, 3, 4⟩, ⟨126, 3, 3⟩, ⟨160, 1, 3⟩, ⟨168, 3, 1⟩, ⟨176, 2, 1⟩, ⟨176, 3, 1⟩]
def bK : List Ent := Avx2.Comb.eK ++ bKt
def l3bO : List Out := [⟨0, 0, [⟨14, 1, false⟩]⟩, ⟨0, 1, [⟨10, 1, false⟩]⟩, ⟨0, 2, [⟨11, 1, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨63, 0, [⟨2, 1, false⟩]⟩, ⟨63, 1, [⟨3, 1, false⟩]⟩, ⟨63, 2, [⟨4, 1, false⟩]⟩, ⟨63, 3, [⟨5, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨110, 0, [⟨6, 1, false⟩]⟩, ⟨110, 2, [⟨8, 1, false⟩]⟩, ⟨118, 0, [⟨9, 1, false⟩]⟩, ⟨118, 3, [⟨12, 1, false⟩]⟩, ⟨126, 3, [⟨13, 1, false⟩]⟩, ⟨168, 3, [⟨15, 1, false⟩]⟩, ⟨176, 2, [⟨16, 1, false⟩]⟩, ⟨176, 3, [⟨17, 1, false⟩]⟩]
def l4O : List Out := [⟨0, 0, [⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨7, 1, false⟩]⟩, ⟨0, 3, [⟨10, 1, false⟩]⟩, ⟨63, 0, [⟨4, 1, false⟩]⟩, ⟨63, 1, [⟨5, 1, false⟩]⟩, ⟨63, 2, [⟨12, 1, false⟩]⟩, ⟨63, 3, [⟨11, 1, true⟩, ⟨12, 1, false⟩, ⟨13, 3, false⟩]⟩, ⟨110, 0, [⟨6, 1, false⟩]⟩, ⟨110, 1, [⟨3, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩, ⟨12, 1, true⟩, ⟨13, 2, true⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨0, 1, false⟩, ⟨2, 1, true⟩]⟩, ⟨118, 3, [⟨9, 1, false⟩]⟩]

def s1B : List Blk := [.lin l0aO l0a]
def s2B : List Blk := [.lin l0bO l0b, .mul, .lin l1O l1, .mul, .lin l2O l2, .mul, .lin l3aO l3a]
def s3B : List Blk := [.lin l3bO l3b, .mul, .lin l4O l4, .mul]

theorem s1_run : Run par2 8 Avx2.Comb.yp (pz .avx2) hK s1B aK := by decide +kernel
theorem s2_run : Run par2 8 Avx2.Comb.yp (pz .avx2) (Avx2.Comb.eK ++ aK) s2B bK := by decide +kernel
theorem s3_run : Run par2 8 Avx2.Comb.yp (pz .avx2) bK s3B hK := by decide +kernel

/-- An entry of chain 0 in slot `SE`, before the others. -/
def selX (x y : Fin p) (f : Nat → Fin p) (i : Nat) : Fin p := if i < 2 then e4 x y i else f i

/-- A step's values: both chains' additions, the first of chain 1's entry `(x₁, y₁)`, and the next entry `(x', y')` of chain 0's. -/
theorem stepX (ρ : Fin p) (A0 A1 : J3 p) (w x y x₁ y₁ x' y' : Fin p) : ∀ i < 11,
    seqX (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV ρ A0 A1 w x y) l0aO (i - 2)) s2B)) s3B i =
      hV ρ (A0.next (A0.Z * A0.Z * A0.Z * (y * ρ) - A0.Y) (A0.Z * A0.Z * (x * ρ) - A0.X))
        (A1.next (A1.Z * A1.Z * A1.Z * (y₁ * ρ) - A1.Y) (A1.Z * A1.Z * (x₁ * ρ) - A1.X))
        (seqX (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV ρ A0 A1 w x y) l0aO (i - 2)) s2B)) s3B 2) x' y' i := by
  intro i hi
  obtain ⟨X, Y, Z⟩ := A0
  obtain ⟨X1, Y1, Z1⟩ := A1
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [selX, s2B, s3B, seqX, Blk.val, outX, l0aO, l0bO, l1O, l2O, l3aO, l3bO, l4O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, hV, e4,
      J3.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-! ## `rbx` -/

theorem se_ofNat {k : Nat} (hk : k < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [BitVec.toNat_ofNat]; omega)),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem addRbx_ok (s : State) {i k : Nat} (hk : k < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 k))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i + k) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 i + BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 (i + k) := by rw [se_ofNat hk, BitVec.ofNat_add]
  xrun [hb, e]

theorem subRbx_ok (s : State) {i k : Nat} (hk : k < 2 ^ 31) (hi : k ≤ i) (hi' : i < 2 ^ 64) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 k))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i - k) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 i - BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 (i - k) := by
    rw [se_ofNat hk]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  xrun [hb, e]

theorem cmpE {i N : Nat} (hi : i < 2 ^ 31) (hN : N < 2 ^ 31) : (BitVec.ofNat 64 i - BitVec.signExtend 64 (BitVec.ofNat 32 N) == 0) = decide (i = N) := by
  rw [se_ofNat hN]
  by_cases h : i = N
  · rw [h, BitVec.sub_self, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at this
    omega

theorem cmpRbx_ok (s : State) {i N : Nat} (hi : i < 2 ^ 31) (hN : N < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 N))]) s fun t =>
      (t.zf = some (decide (i = N)) ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun [hb, cmpE hi hN, RegUpd.xmm_setFlags, RegUpd.ymmHi_setFlags]

theorem subCmp_ok (s : State) {i : Nat} (h1 : 1 ≤ i) (hi : i < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .rbx (.imm 1), .alu .cmp .rbx (.imm 31)]) s fun t =>
      (t.zf = some (decide (i - 1 = 31)) ∧ t.gpr .rbx = BitVec.ofNat 64 (i - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  rw [show ([.alu .sub .rbx (.imm 1), .alu .cmp .rbx (.imm 31)] : List Instr) = [.alu .sub .rbx (.imm (BitVec.ofNat 32 1))] ++
    [.alu .cmp .rbx (.imm (BitVec.ofNat 32 31))] from rfl, WP.block_append_iff]
  refine WP.mono (subRbx_ok s (by decide) h1 (by omega) hb) fun a ⟨⟨ab, am⟩, ka⟩ => ?_
  exact WP.mono (cmpRbx_ok a (by omega) (by decide) ab) fun t ⟨⟨tz, tb, tm, _⟩, kt⟩ => ⟨⟨tz, tb, tm.trans am⟩, ka.trans kt⟩

/-! ## The entries of a step -/

section
variable {base T : Addr}

/-- The outputs of `saveE` that put an entry in slot `SE` and keep elements `K` elsewhere. -/
def selO (K : List Ent) : List Out :=
  [⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩] ++ (List.range K.length).map fun j => ⟨(K.getD j .zero).b, (K.getD j .zero).k, t1 (4 + j)⟩

theorem selO_x (K : List Ent) (x : Nat → Fin p) {j : Nat} (hj : j < K.length + 2) : outX x (selO K) j = if j < 2 then x j else x (j + 2) := by
  unfold outX selO
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < 2
  · rw [ite_eq_left h]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact one_term _ _
  · rw [ite_eq_right h, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega), List.getElem?_map,
      List.getElem?_range (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Option.map_some, Option.getD_some]
    show evF x [⟨4 + (j - 2), 1, false⟩] = _
    rw [one_term]; congr 1; omega

/-- The entry of digit `63 - i` into slot `SE`, before elements `K` in slots that it keeps. -/
theorem sel_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy X s) {i : Nat} (hi : i < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {K : List Ent}
    (hK : ∀ a ∈ K, 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧ a.k < 4 ∧ (32 * (a.b - 32) + 256 ≤ 3648 ∨ 3744 ≤ 32 * (a.b - 32)))
    (hl : linChk (par0 .avx2) 8 (one4 ++ K) (selO K) (saveE .avx2) = some ()) (hle : LeK (outK (one4 ++ K) (selO K) (nn 8)) (Avx2.Comb.eK ++ K))
    {f : Nat → Fin p} (hH : Holds 0 8 s K f) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) s fun t => CK base (.rbx :: ptR) s t ∧ t.gpr .rbx = s.gpr .rbx ∧
      ∃ x y, Holds 0 8 t (Avx2.Comb.eK ++ K) (selX x y fun j => f (j - 2)) ∧ x * rho = (hpt xy X (63 - i)).1 ∧ y * rho = (hpt xy X (63 - i)).2 :=
  pointG_ok hc hI hi hb fun g h => by
    have hg := hc.ck h.ck (by decide)
    obtain ⟨x, y, hE, ex, ey⟩ := h.ent
    have mem {j : Nat} (hj : j < K.length) : K.getD j .zero ∈ K := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem _
    have Hg : Holds 0 8 g K f := fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := hK _ (mem hj)
      exact hd_unch hc.scr.rdi hg.scr.rdi h.ue ⟨h1, h2, h3⟩ (fun w hw l hl => by
        simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (hH j hj)
    rw [WP.block_append_iff]
    refine WP.mono (lin_ok (P := par0 .avx2) (by decide) hg.ctx (Holds.mk hE Hg) hl) fun u ⟨⟨_, r⟩, hu⟩ => ?_
    have lu : CK base [] g u := .vs0 hg.scr.rdi (r.vs hg.ctx.small)
    have k3 := h.ck.trans (lu.mono (by simp))
    have Hu : Holds 0 8 u (Avx2.Comb.eK ++ K) (selX x y fun j => f (j - 2)) := holds_le hu hle fun j hj => by
      have hj' : j < K.length + 2 := by simp only [List.length_append] at hj; exact (Nat.add_comm _ _) ▸ hj
      rw [selO_x _ _ hj']
      unfold selX
      by_cases h2 : j < 2
      · rw [ite_eq_left h2, ite_eq_left h2]; exact ite_eq_left (show j < one4.length by simp only [one4, List.length_cons, List.length_nil]; omega)
      · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (show ¬ j + 2 < one4.length by simp only [one4, List.length_cons, List.length_nil]; omega)]
        congr 1
    have hu := (hc.ck k3 (by decide)).scr.rdi
    refine WP.mono (xor63_ok u (by omega) ((lu.keep.gpr _ (by decide)).trans h.rbx)) fun t ⟨⟨tb, tm⟩, kt⟩ =>
      ⟨k3.trans (.regs (kt.mono (by decide)) tm), by rw [tb, hb]; congr 1; omega, x, y, fun j hj => ?_, ex, ey⟩
    have ha : 32 ≤ ((Avx2.Comb.eK ++ K).getD j .zero).b ∧ ((Avx2.Comb.eK ++ K).getD j .zero).b + 8 ≤ 2 ^ 20 ∧ ((Avx2.Comb.eK ++ K).getD j .zero).k < 4 := by
      by_cases h2 : j < 2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [Avx2.Comb.eK, List.length_cons, List.length_nil]; omega)]
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [Avx2.Comb.eK, List.length_cons, List.length_nil]; omega),
          ← List.getD_eq_getElem?_getD]
        have := hK _ (mem (j := j - Avx2.Comb.eK.length) (by simp only [List.length_append, Avx2.Comb.eK, List.length_cons, List.length_nil] at hj ⊢; omega))
        exact ⟨this.1, this.2.1, this.2.2.1⟩
    exact hd_unch hu ((kt.gpr _ (by decide)).trans hu) (W := []) (by rw [tm]; exact Unch.refl _ _ _) ha (by simp) (Hu j hj)

/-- An entry before elements `K`, without it. -/
theorem holds_tl {s : State} {K : List Ent} {f : Nat → Fin p} (h : Holds 0 8 s (Avx2.Comb.eK ++ K) f) : Holds 0 8 s K fun j => f (j + 2) := fun j hj => by
  have := h (j + 2) (by simp only [List.length_append, Avx2.Comb.eK, List.length_cons, List.length_nil]; omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [Avx2.Comb.eK, List.length_cons, List.length_nil]; omega),
    ← List.getD_eq_getElem?_getD, show j + 2 - Avx2.Comb.eK.length = j by simp only [Avx2.Comb.eK, List.length_cons, List.length_nil]; omega] at this

theorem qv_eq {s t : State} (hx : t.xmm = s.xmm) (hy : t.ymmHi = s.ymmHi) {k : Nat} (hk : k < 8) (j : Nat) : qv t (vreg k) j = qv s (vreg k) j := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [qv, vreg, State.vy, State.ymm, hx, hy]

/-- Elements in registers or slots, where neither has changed. -/
theorem holds_same {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hm : t.mem = s.mem) (hx : t.xmm = s.xmm) (hy : t.ymmHi = s.ymmHi)
    {K : List Ent} (hK : ∀ a ∈ K, (a.b + 8 ≤ 8 ∨ 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20) ∧ a.k < 4) {f : Nat → Fin p} (h : Holds 0 8 s K f) : Holds 0 8 t K f := fun i hi => by
  have h' := h i hi
  have e : ∀ q k, k < 4 → (q < 8 ∨ 32 ≤ q ∧ q < 2 ^ 20) → pl 0 t q k = pl 0 s q k := fun q k hk hq => by
    rcases hq with hq | hq
    · rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (qv_eq hx hy hq k)
    · rw [pl_slot ht (by omega), pl_slot hs (by omega), hm]
  have ha : K.getD i .zero ∈ K := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  have hb' := hK _ ha
  generalize K.getD i .zero = q at *
  have e' : ∀ j < 8, pl 0 t (q.b + j) q.k = pl 0 s (q.b + j) q.k := fun j hj => e _ _ hb'.2 (by omega)
  exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))⟩

/-- Elements in registers, or in slots from `SE`, after `ρ` as the second factors. -/
theorem riyK_ok {s : State} (hc : CR base s) (hR : RiOk base rInv s.mem) {K : List Ent}
    (hK : ∀ a ∈ K, (a.b + 8 ≤ 8 ∨ 102 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20) ∧ a.k < 4) {f : Nat → Fin p} (h : Holds 0 8 s K f) :
    WP isa (.block (riY .avx2)) s fun t => CK2 base [] s t ∧ Holds 0 8 t K f ∧ ∀ k < 4, Hd 0 8 t ⟨Avx2.Comb.yp, k, 1⟩ rho := by
  have hs := hc.scr
  refine WP.mono (riY2_ok hs (by decide) hR 8 (by decide)) fun t ⟨⟨tg, td, tw, hU⟩, hr, ho⟩ =>
    ⟨⟨⟨fun r _ => by rw [tg], td, tw⟩, hU.cover (by decide)⟩, fun i hi => ?_, fun k hk => ?_⟩
  rotate_left
  · have hdi : t.gpr .rdi = base := by rw [tg]; exact hs.rdi
    have hv : ∀ j < 8, pl 0 t (63 + j) k = (rInv / 2 ^ (48 * j) % 2 ^ 48 : Nat) := fun j hj => by
      have hlt : rInv / 2 ^ (48 * j) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
      have e : (BitVec.ofNat 64 (rInv / 2 ^ (48 * j) % 2 ^ 48)).toNat = rInv / 2 ^ (48 * j) % 2 ^ 48 := by rw [BitVec.toNat_ofNat]; omega
      rw [pl_slot hdi (by omega), show 32 * (63 + j - 32) + 8 * k = 992 + 32 * j + 8 * k by omega, hr j hj k hk, toInt48 (by rw [e]; exact hlt), e]
    refine ⟨fun j hj => ?_, ?_⟩
    · show -(1 * (3 * 2 ^ 55) : Nat) ≤ pl 0 t (63 + j) k ∧ pl 0 t (63 + j) k ≤ (1 * (3 * 2 ^ 55) : Nat)
      rw [hv j hj]; have := Nat.mod_lt (rInv / 2 ^ (48 * j)) (show 0 < 2 ^ 48 by decide); omega
    · have hs' : numL (fun j => pl 0 t (63 + j) k) 8 = (rInv : Nat) := sum_limbs (Nat.lt_trans Avx2.Comb.rInv_lt p_lt') _ hv
      show ofI p (numL (fun j => pl 0 t (63 + j) k) 8) = _
      rw [hs', ofI_natCast]; rfl
  have h' := h i hi
  have hdi : t.gpr .rdi = base := by rw [tg]; exact hs.rdi
  have e : ∀ q k, k < 4 → (q < 8 ∨ 102 ≤ q ∧ q < 2 ^ 20) → pl 0 t q k = pl 0 s q k := fun q k hk hq => by
    rcases hq with hq | hq
    · rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (ho q hq k)
    · rw [pl_slot hdi (by omega), pl_slot hs.rdi (by omega), hU.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
  have ha : K.getD i .zero ∈ K := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  have hb' := hK _ ha
  generalize K.getD i .zero = q at *
  have e' : ∀ j < 8, pl 0 t (q.b + j) q.k = pl 0 s (q.b + j) q.k := fun j hj => e _ _ hb'.2 (by omega)
  exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))⟩
end

/-! ## The additions of a step -/

section
variable {xy : Nat → Nat → Fin p × Fin p} {Q : Point Cv}
open VG.Proof.Fe48.X86_64.P384.HComb (hX)

/-- Chain `r`'s addition of comb `j`'s entry of round `r`. -/
theorem nx_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity)
    (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) (B : Nat) {r : Nat} (hr : r < 2) {j : Nat} (hj1 : 1 ≤ j) (hj : j < 32)
    {A : J3 p} (hA : InvJ Cv A.X A.Y A.Z (zmul (hLo B 6 r j) Q)) {x y : Fin p} (ex : x * rho = (hpt xy (hX B) (32 * r + j)).1)
    (ey : y * rho = (hpt xy (hX B) (32 * r + j)).2) :
    InvJ Cv (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).X (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Z (zmul (hLo B 6 r (j + 1)) Q) := by
  have e : Rep Cv (x * rho) (y * rho) 1 (zmul (hDig B 6 2 j r) Q) := by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [ex, ey, show 32 * 0 + j = j by omega, P384.HComb.hpt_lo xy hj]; exact P384.HComb.dig_rep hent 0 hj
    · rw [ex, ey, show 32 * 1 + j = 32 + j by omega, P384.HComb.hpt_hi xy hj]; exact P384.HComb.dig_rep hent 1 hj
  exact hamb2_next hC ha hO hP hP0 (by decide) P384.HComb.n2 r hj1 hj hA e
end

/-! ## The loop -/

section
variable {base T : Addr}

theorem hent_next {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s t : State} (h : HEnt base T xy X s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192 ∧ (7040 ≤ w.1 ∨ w.1 + w.2 ≤ 6272)) (hs : t.syms = s.syms) : HEnt base T xy X t :=
  ⟨h.tab.next k hU (fun w hw => (hW w hw).1) hs, fun q hq => by
    rw [P384.HComb.ub hU (by omega) fun w hw => by have := (hW w hw).2; omega]
    exact h.bits q hq⟩

/-- The registers that the loop changes. -/
def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- Chain `r`'s additions: `hLo B 6 r j` to `hLo B 6 r (j + 1)`, for comb `j`'s entry of round `r`. -/
def Nx (Q : Point Cv) (B : Nat) (xy : Nat → Nat → Fin p × Fin p) (X : Nat) : Prop :=
  ∀ r < 2, ∀ j, 1 ≤ j → j < 32 → ∀ A : J3 p, InvJ Cv A.X A.Y A.Z (zmul (hLo B 6 r j) Q) → ∀ x y : Fin p, x * rho = (hpt xy X (32 * r + j)).1 →
    y * rho = (hpt xy X (32 * r + j)).2 →
    InvJ Cv (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).X (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Y
      (A.next (A.Z * A.Z * A.Z * (y * rho) - A.Y) (A.Z * A.Z * (x * rho) - A.X)).Z (zmul (hLo B 6 r (j + 1)) Q)

/-- The loop's invariant before step `j`: chain `r`'s sum of round `r`'s combs below `j`, and chain 0's entry of comb `j`. -/
structure LI (Q : Point Cv) (B : Nat) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (X : Nat) (s : State) (j : Nat) (t : State) : Prop where
  rdy : CR base t
  ent : HEnt base T xy X t
  ri : RiOk base rInv t.mem
  rbx : t.gpr .rbx = BitVec.ofNat 64 (63 - j)
  keep : KeepRegs lpR s t
  unch : Unch base cW2 s.mem t.mem
  acc : ∃ (A0 A1 : J3 p) (w x y : Fin p), Holds 0 8 t hK (hV rho A0 A1 w x y) ∧ InvJ Cv A0.X A0.Y A0.Z (zmul (hLo B 6 0 j) Q) ∧
    InvJ Cv A1.X A1.Y A1.Z (zmul (hLo B 6 1 j) Q) ∧ (j < 32 → x * rho = (hpt xy X j).1 ∧ y * rho = (hpt xy X j).2)

theorem cW2_hent : ∀ w ∈ cW2, w.1 + w.2 ≤ 8192 ∧ (7040 ≤ w.1 ∨ w.1 + w.2 ≤ 6272) := by decide

theorem ck2_lpR {s t : State} (h : CK base (.rbx :: ptR) s t) : CK2 base lpR s t := (CK2.of h).mono (by decide)

theorem step_ok {Q : Point Cv} {B : Nat} {xy : Nat → Nat → Fin p × Fin p} {X : Nat} (hN : Nx Q B xy X) {s t : State} {j : Nat} (hj1 : 1 ≤ j) (hj : j < 32)
    (I : LI Q B base T xy X s j t) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb.step.inlineAll t fun u => LI Q B base T xy X s (j + 1) u ∧ u.zf = some (decide (j + 1 = 32)) := by
  have e0 : Impl.Fe48.X86_64.P384.Avx2.HComb.step.inlineAll = .seq (.block l0a) (.seq (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 32))])
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) (.seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 32))])
      (.seq (seqCP (sqP .avx2) (mlP .avx2) s2B) (.seq (.block [.alu .sub .rbx (.imm 1), .alu .cmp .rbx (.imm 31)])
      (.seq (.ite .e (.block []) (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode)) (.seq (seqCP (sqP .avx2) (mlP .avx2) s3B)
      (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 31))])))))))) := rfl
  obtain ⟨A0, A1, w, x, y, H, hA0, hA1, hxy⟩ := I.acc
  have hs := I.rdy.scr
  refine WP.of_syms ?_
  rw [e0]
  -- chain 0's `Y`, and chain 1's entry
  refine WP.seq (WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) s1_run I.rdy.ctx2 H (y := outX (hV rho A0 A1 w x y) l0aO) fun _ _ => rfl) fun a ⟨va, _, Ha⟩ sa => ?_)
  have la0 : CK2 base [] t a := .vs hs.rdi va
  have la : CK2 base lpR t a := la0.mono (by simp)
  have ra := I.rdy.ck2 la (by decide)
  refine WP.seq (WP.mono_syms (subRbx_ok a (k := 32) (by decide) (by omega : 32 ≤ 63 - j) (by omega)
    (by rw [la0.keep.gpr _ (by decide)]; exact I.rbx)) fun b ⟨⟨bb, bm⟩, kb⟩ sb => ?_)
  have lb : CK2 base lpR a b := .regs (kb.mono (by decide)) bm
  have rb := ra.ck2 lb (by decide)
  have Eb := hent_next I.ent (la.trans lb).keep (la.trans lb).unch cW2_hent (sb.trans sa)
  have Hb : Holds 0 8 b aK (outX (hV rho A0 A1 w x y) l0aO) := holds_un 0 8192 ra.scr.rdi rb.scr.rdi (W := []) (by rw [bm]; exact Unch.refl _ _ _) (by simp) (by decide) Ha
  refine WP.seq (WP.mono_syms (sel_ok rb Eb (i := 63 - j - 32) (by omega) bb (K := aK) (by decide) (by decide +kernel) (by decide +kernel) Hb)
    fun c ⟨kc, cb, x₁, y₁, Hc, ex₁, ey₁⟩ sc => ?_)
  have lc := ck2_lpR kc
  have rc := rb.ck2 lc (by decide)
  refine WP.seq (WP.mono_syms (addRbx_ok c (i := 63 - j - 32) (k := 32) (by decide) (by rw [cb]; exact bb)) fun d ⟨⟨db, dm⟩, kd⟩ sd => ?_)
  have ld : CK2 base lpR c d := .regs (kd.mono (by decide)) dm
  have rd := rc.ck2 ld (by decide)
  have Hd' : Holds 0 8 d (Avx2.Comb.eK ++ aK) (selX x₁ y₁ fun i => outX (hV rho A0 A1 w x y) l0aO (i - 2)) :=
    holds_un 0 8192 rc.scr.rdi rd.scr.rdi (W := []) (by rw [dm]; exact Unch.refl _ _ _) (by simp) (by decide) Hc
  -- chain 1's addition, and chain 0's from its second product
  refine WP.seq (WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) s2_run rd.ctx2 Hd' fun _ _ => rfl) fun e ⟨ve, _, He⟩ se => ?_)
  have le0 : CK2 base [] d e := .vs rd.scr.rdi ve
  have le : CK2 base lpR d e := le0.mono (by simp)
  have re := rd.ck2 le (by decide)
  have eb : e.gpr .rbx = BitVec.ofNat 64 (63 - j) := by rw [le0.keep.gpr _ (by decide), db]; congr 1; omega
  refine WP.seq (WP.mono_syms (subCmp_ok e (i := 63 - j) (by omega) (by omega) eb) fun f ⟨⟨fz, fb, fm⟩, kf⟩ sf => ?_)
  have lf : CK2 base lpR e f := .regs (kf.mono (by decide)) fm
  have rf := re.ck2 lf (by decide)
  have Hf : Holds 0 8 f bK (seqX (selX x₁ y₁ fun i => outX (hV rho A0 A1 w x y) l0aO (i - 2)) s2B) :=
    holds_un 0 8192 re.scr.rdi rf.scr.rdi (W := []) (by rw [fm]; exact Unch.refl _ _ _) (by simp) (by decide) He
  have Ef := hent_next Eb ((lc.trans ld).trans (le.trans lf)).keep ((lc.trans ld).trans (le.trans lf)).unch cW2_hent (sf.trans (se.trans (sd.trans sc)))
  -- chain 0's next entry, but after the last step
  have hG : WP isa (.ite .e (.block []) (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode)) f fun g => CK2 base lpR f g ∧ g.gpr .rbx = f.gpr .rbx ∧
      ∃ x' y', Holds 0 8 g bK (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV rho A0 A1 w x y) l0aO (i - 2)) s2B)) ∧
        (j + 1 < 32 → x' * rho = (hpt xy X (j + 1)).1 ∧ y' * rho = (hpt xy X (j + 1)).2) := by
    refine WP.ite (decide (63 - j - 1 = 31)) fz (fun h => WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, rfl,
      seqX (selX x₁ y₁ fun i => outX (hV rho A0 A1 w x y) l0aO (i - 2)) s2B 0, seqX (selX x₁ y₁ fun i => outX (hV rho A0 A1 w x y) l0aO (i - 2)) s2B 1,
      holds_le Hf (by decide) fun i hi => ?_,
      fun h' => absurd (of_decide_eq_true h) (by omega)⟩) fun h => ?_
    · have hi : i < 18 := hi
      unfold selX
      split
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      · rfl
    · have h := of_decide_eq_false h
      refine WP.mono (sel_ok rf Ef (i := 63 - j - 1) (by omega) fb (K := bKt) (by decide) (by decide +kernel) (by decide +kernel) (holds_tl Hf))
        fun g ⟨kg, gb, x', y', Hg, ex', ey'⟩ => ⟨ck2_lpR kg, gb, x', y', holds_le Hg (by decide) fun i hi => ?_, fun _ => ?_⟩
      · unfold selX
        split
        · rfl
        · exact congrArg _ (by omega)
      · rw [show 63 - (63 - j - 1) = j + 1 by omega] at ex' ey'; exact ⟨ex', ey'⟩
  refine WP.seq (WP.mono_syms hG fun g ⟨lg, gb, x', y', Hg, hxy'⟩ sg => ?_)
  have rg := rf.ck2 lg (by decide)
  -- the rest of chain 0's addition, and the next entry's products
  refine WP.seq (WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) s3_run rg.ctx2 Hg fun _ _ => rfl) fun u ⟨vu, _, Hu⟩ su => ?_)
  have lu0 : CK2 base [] g u := .vs rg.scr.rdi vu
  have lu : CK2 base lpR g u := lu0.mono (by simp)
  have ru := rg.ck2 lu (by decide)
  have ub : u.gpr .rbx = BitVec.ofNat 64 (63 - j - 1) := by rw [lu0.keep.gpr _ (by decide), gb, fb]
  refine WP.mono_syms (cmpRbx_ok u (N := 31) (by omega) (by decide) ub) fun v ⟨⟨vz, vb, vm, vx, vy⟩, kv⟩ sv sy => ?_
  have lv : CK2 base lpR u v := .regs (kv.mono (by decide)) vm
  have rv := ru.ck2 lv (by decide)
  have L : CK2 base lpR t v := (((la.trans lb).trans (lc.trans ld)).trans ((le.trans lf).trans lg)).trans (lu.trans lv)
  have Hv : Holds 0 8 v hK (seqX (selX x' y' (seqX (selX x₁ y₁ fun i => outX (hV rho A0 A1 w x y) l0aO (i - 2)) s2B)) s3B) :=
    holds_same ru.scr.rdi rv.scr.rdi vm vx vy (by decide) Hu
  obtain ⟨ex, ey⟩ := hxy hj
  rw [show 63 - (63 - j - 32) = 32 * 1 + j by omega] at ex₁ ey₁
  rw [show j = 32 * 0 + j by omega] at ex ey
  refine ⟨⟨rv, hent_next Ef (lg.trans (lu.trans lv)).keep (lg.trans (lu.trans lv)).unch cW2_hent (sv.trans (su.trans sg)), ri_unch2 I.ri L.unch,
    by rw [vb]; congr 1, I.keep.trans L.keep, (I.unch.trans L.unch).mono (by simp), _, _, _, x', y',
    holds_le Hv (by decide) (stepX rho A0 A1 w x y x₁ y₁ x' y'), hN 0 (by decide) j hj1 hj A0 hA0 x y ex ey, hN 1 (by decide) j hj1 hj A1 hA1 x₁ y₁ ex₁ ey₁, hxy'⟩,
    by rw [vz]; exact congrArg some (decide_eq_decide.2 (by omega))⟩

theorem loop_ok {Q : Point Cv} {B : Nat} {xy : Nat → Nat → Fin p × Fin p} {X : Nat} (hN : Nx Q B xy X) {s t : State} (I : LI Q B base T xy X s 1 t) :
    WP isa (.loop Impl.Fe48.X86_64.P384.Avx2.HComb.step.inlineAll .ne) t fun u => LI Q B base T xy X s 32 u :=
  countLoop_ok (Q := fun u => LI Q B base T xy X s 32 u) (Inv := fun r u => LI Q B base T xy X s (32 - r) u) (n := 31)
    (fun r u h1 h2 hi => WP.mono (step_ok hN (j := 32 - r) (by omega) (by omega) hi) fun v ⟨hv, zv⟩ =>
      ⟨by rw [show 32 - (r - 1) = 32 - r + 1 by omega]; exact hv, by rw [zv]; exact congrArg some (decide_eq_decide.2 (by omega))⟩)
    (fun _ h => by rw [Nat.sub_zero] at h; exact h) (by decide) I
end


/-! ## The first entries -/

def c1O : List Out := [⟨160, 0, t1 0⟩, ⟨160, 1, t1 1⟩]
def c1K : List Ent := [⟨160, 0, 1⟩, ⟨160, 1, 1⟩]
def c2K : List Ent := Avx2.Comb.eK ++ c1K ++ [⟨102, 3, 1⟩]
def c2O : List Out := [⟨0, 0, t1 4⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 3⟩, ⟨0, 3, t1 0⟩, ⟨168, 1, t1 1⟩]
def yK : List Ent := [⟨Avx2.Comb.yp, 0, 1⟩, ⟨Avx2.Comb.yp, 1, 1⟩, ⟨Avx2.Comb.yp, 2, 1⟩, ⟨Avx2.Comb.yp, 3, 1⟩]
def c3O : List Out := [⟨110, 0, t1 0⟩, ⟨110, 1, t1 0⟩, ⟨110, 3, t1 3⟩, ⟨118, 0, t1 0⟩, ⟨118, 1, t1 0⟩, ⟨118, 2, t1 2⟩, ⟨118, 3, t1 1⟩, ⟨168, 1, t1 4⟩]
def c3K : List Ent := [⟨110, 0, 1⟩, ⟨110, 1, 1⟩, ⟨110, 3, 1⟩, ⟨118, 0, 1⟩, ⟨118, 1, 1⟩, ⟨118, 2, 1⟩, ⟨118, 3, 1⟩, ⟨168, 1, 1⟩]
def c4O : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, []⟩, ⟨0, 3, t1 9⟩, ⟨110, 0, t1 2⟩, ⟨110, 1, t1 3⟩, ⟨110, 3, t1 4⟩, ⟨118, 0, t1 5⟩,
  ⟨118, 1, t1 6⟩, ⟨118, 2, t1 7⟩, ⟨118, 3, t1 8⟩]
def c4R : List Ent := [⟨110, 0, 1⟩, ⟨110, 1, 1⟩, ⟨110, 3, 1⟩, ⟨118, 0, 1⟩, ⟨118, 1, 1⟩, ⟨118, 2, 1⟩, ⟨118, 3, 1⟩]

theorem c1_run : Run par2 8 Avx2.Comb.yp (pz .avx2) Avx2.Comb.eK [.lin c1O c1] c1K := by decide +kernel
theorem c2_run : Run par2 8 Avx2.Comb.yp (pz .avx2) c2K [.lin c2O c2] (one4 ++ [⟨168, 1, 1⟩]) := by decide +kernel
theorem c3_run : Run par2 8 Avx2.Comb.yp (pz .avx2) (one4 ++ (yK ++ [⟨168, 1, 1⟩])) [.mul, .lin c3O c3] c3K := by decide +kernel
theorem c4_run : Run par2 8 Avx2.Comb.yp (pz .avx2) (Avx2.Comb.eK ++ c3K) [.lin c4O c4] (one4 ++ c4R) := by decide +kernel
theorem m4_run : Run par2 8 Avx2.Comb.yp (pz .avx2) (one4 ++ (yK ++ c4R)) [.mul] hK := by decide +kernel

/-- `ρ` as the second factors of a product. -/
def ysX (f : Nat → Fin p) (i : Nat) : Fin p := if i < 4 then f i else if i < 8 then rho else f (i - 4)

theorem getD_hi {K K' : List Ent} {i : Nat} (h : K.length ≤ i) : (K ++ K').getD i .zero = K'.getD (i - K.length) .zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

theorem getD_lo {K K' : List Ent} {i : Nat} (h : i < K.length) : (K ++ K').getD i .zero = K.getD i .zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem holds_ys {s : State} {K : List Ent} {f : Nat → Fin p} (h : Holds 0 8 s (one4 ++ K) f) (hy : ∀ k < 4, Hd 0 8 s ⟨Avx2.Comb.yp, k, 1⟩ rho) :
    Holds 0 8 s (one4 ++ (yK ++ K)) (ysX f) := fun i hi => by
  simp only [List.length_append, one4, yK, List.length_cons, List.length_nil] at hi
  unfold ysX
  by_cases h1 : i < 4
  · rw [ite_eq_left h1]
    have := h i (by simp only [List.length_append, one4, List.length_cons, List.length_nil]; omega)
    rw [getD_lo (K := one4) (by simp only [one4, List.length_cons, List.length_nil]; omega)] at this ⊢
    exact this
  · rw [ite_eq_right h1]
    by_cases h2 : i < 8
    · rw [ite_eq_left h2]
      rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl <;> exact hy _ (by decide)
    · rw [ite_eq_right h2]
      have := h (i - 4) (by simp only [List.length_append, one4, List.length_cons, List.length_nil]; omega)
      rw [getD_hi (K := one4) (by simp only [one4, List.length_cons, List.length_nil]; omega)] at this
      rw [getD_hi (K := one4) (by simp only [one4, List.length_cons, List.length_nil]; omega),
        getD_hi (K := yK) (by simp only [one4, yK, List.length_cons, List.length_nil]; omega)]
      simp only [one4, yK, List.length_cons, List.length_nil] at this ⊢
      rwa [show i - 4 - 4 = i - 4 - 4 from rfl] at this

/-- The prologue's values. -/
theorem startX (x₀ y₀ x₁ y₁ x y : Fin p) : ∀ i < 11,
    seqX (ysX (seqX (selX x y fun j => seqX (ysX (seqX (fun i => if i < (Avx2.Comb.eK ++ c1K).length then
      selX x₀ y₀ (fun j => seqX (e4 x₁ y₁) [.lin c1O c1] (j - 2)) i else (fun _ => (1 : Fin p)) (i - (Avx2.Comb.eK ++ c1K).length)) [.lin c2O c2]))
      [.mul, .lin c3O c3] (j - 2)) [.lin c4O c4])) [.mul] i = hV rho ⟨x₀ * rho, y₀ * rho, 1⟩ ⟨x₁ * rho, y₁ * rho, 1⟩ 0 x y i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [selX, ysX, seqX, Blk.val, outX, c1O, c2O, c3O, c4O, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, hV, e4,
      Avx2.Comb.eK, c1K, List.length_append, List.length_cons, List.length_nil,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

section
variable {base T : Addr}

/-- `1` in lane `3` of slot `SE`, which elements `K` are not in. -/
theorem one1_ok {s : State} (hc : CR base s) {K : List Ent}
    (hK : ∀ a ∈ K, 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧ a.k < 4 ∧ (a.b = 102 ∧ a.k < 3 ∨ 110 ≤ a.b)) {f : Nat → Fin p} (h : Holds 0 8 s K f) :
    WP isa (.block one1) s fun t => CK base [.rax] s t ∧ Holds 0 8 t (K ++ [⟨102, 3, 1⟩]) fun i => if i < K.length then f i else (fun _ => 1) (i - K.length) := by
  unfold one1
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hc.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa (by decide) ax 7 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  refine WP.mono (st3_ok sb (by decide) (Or.inl ⟨rfl, rfl⟩)) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have L3 : Lane base 3 (BitVec.ofNat 64 1) c.mem := ⟨c3, fun i hi h1 => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Uc.word (by simp; omega) (by omega)]; exact zb j (by omega)⟩
  have hW : ∀ w ∈ ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 2496 := by decide
  have lc : CK base [.rax] s c := ⟨(ka.trans (kb.mono (by simp))).trans kc, U.cover fun w hw => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
    have := hW w hw; dsimp only; omega⟩⟩
  refine ⟨lc, Holds.mk (K' := [⟨102, 3, 1⟩]) (y := fun _ => (1 : Fin p)) (fun i hi => ?_) (fun i hi => ?_)⟩
  · have ha : K.getD i .zero ∈ K := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    obtain ⟨h1, h2, h3, h4⟩ := hK _ ha
    exact hd_unch hc.scr.rdi sc'.rdi U ⟨h1, h2, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)
  · have hi : i = 0 := by simpa using hi
    subst hi
    exact L3.hd sc'.rdi (by decide) (by decide)

/-- The first entries: chain 0's of digit `0`, chain 1's of digit `32`, and chain 0's next of digit `1`. -/
theorem start_ok {Q : Point Cv} {B : Nat} {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hR : RiOk base rInv s.mem)
    (hE : HEnt base T xy X s) (hb : s.gpr .rbx = 0)
    (hf0 : InvJ Cv (hpt xy X 0).1 (hpt xy X 0).2 1 (zmul (hLo B 6 0 1) Q)) (hf1 : InvJ Cv (hpt xy X 32).1 (hpt xy X 32).2 1 (zmul (hLo B 6 1 1) Q)) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.HComb.start.inlineAll s (LI Q B base T xy X s 1) := by
  have e0 : Impl.Fe48.X86_64.P384.Avx2.HComb.start.inlineAll = .seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 31))])
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) (.seq (seqCP (sqP .avx2) (mlP .avx2) [.lin c1O c1])
      (.seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 32))]) (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode)
      (.seq (.block one1) (.seq (seqCP (sqP .avx2) (mlP .avx2) [.lin c2O c2]) (.seq (.block (riY .avx2))
      (.seq (seqCP (sqP .avx2) (mlP .avx2) [.mul, .lin c3O c3]) (.seq (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 1))])
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.HComb.pointCode) (.seq (seqCP (sqP .avx2) (mlP .avx2) [.lin c4O c4])
      (.seq (.block (riY .avx2)) (seqCP (sqP .avx2) (mlP .avx2) [.mul]))))))))))))) := rfl
  have hs := hc.scr
  refine WP.of_syms ?_
  rw [e0]
  -- chain 1's first entry
  refine WP.seq (WP.mono_syms (addRbx_ok s (i := 0) (k := 31) (by decide) (by rw [hb]; rfl)) fun a ⟨⟨ab, am⟩, ka⟩ sa => ?_)
  have la : CK2 base lpR s a := .regs (ka.mono (by decide)) am
  have ra := hc.ck2 la (by decide)
  have Ea := hent_next hE la.keep la.unch cW2_hent sa
  refine WP.seq (WP.mono_syms (point0_ok ra Ea (i := 31) (by decide) ab) fun b ⟨kb, bb, x₁, y₁, Hb, ex₁, ey₁⟩ sb => ?_)
  have lb := ck2_lpR kb
  have rb := ra.ck2 lb (by decide)
  refine WP.seq (WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) c1_run rb.ctx2 Hb fun _ _ => rfl) fun c ⟨vc, _, Hc⟩ sc => ?_)
  have lc0 : CK2 base [] b c := .vs rb.scr.rdi vc
  have lc : CK2 base lpR b c := lc0.mono (by simp)
  have rc := rb.ck2 lc (by decide)
  refine WP.seq (WP.mono_syms (addRbx_ok c (i := 31) (k := 32) (by decide) (by rw [lc0.keep.gpr _ (by decide), bb])) fun d ⟨⟨db, dm⟩, kd⟩ sd => ?_)
  have ld : CK2 base lpR c d := .regs (kd.mono (by decide)) dm
  have rd := rc.ck2 ld (by decide)
  have Hd' := holds_un 0 8192 rc.scr.rdi rd.scr.rdi (W := []) (by rw [dm]; exact Unch.refl _ _ _) (by simp) (by decide) Hc
  have Ed := hent_next Ea ((lb.trans lc).trans ld).keep ((lb.trans lc).trans ld).unch cW2_hent (sd.trans (sc.trans sb))
  -- chain 0's first entry
  refine WP.seq (WP.mono_syms (sel_ok rd Ed (i := 63) (by decide) db (K := c1K) (by decide) (by decide +kernel) (by decide +kernel) Hd')
    fun e ⟨ke, eb, x₀, y₀, He, ex₀, ey₀⟩ se => ?_)
  have le := ck2_lpR ke
  have re := rd.ck2 le (by decide)
  refine WP.seq (WP.mono_syms (one1_ok re (K := Avx2.Comb.eK ++ c1K) (by decide) He) fun f ⟨kf, Hf⟩ sf => ?_)
  have lf : CK2 base lpR e f := (CK2.of kf).mono (by decide)
  have rf := re.ck2 lf (by decide)
  refine WP.seq (WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) c2_run rf.ctx2 Hf fun _ _ => rfl) fun g ⟨vg, _, Hg⟩ sg => ?_)
  have lg0 : CK2 base [] f g := .vs rf.scr.rdi vg
  have lg : CK2 base lpR f g := lg0.mono (by simp)
  have rg := rf.ck2 lg (by decide)
  have Lg : CK2 base lpR s g := ((la.trans (lb.trans lc)).trans (ld.trans le)).trans (lf.trans lg)
  refine WP.seq (WP.mono_syms (riyK_ok rg (ri_unch2 hR Lg.unch) (by decide) Hg) fun h ⟨lh0, Hh, hy⟩ sh => ?_)
  have lh : CK2 base lpR g h := lh0.mono (by simp)
  have rh := rg.ck2 lh (by decide)
  refine WP.seq (WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) c3_run rh.ctx2 (holds_ys Hh hy) fun _ _ => rfl) fun i ⟨vi, _, Hi⟩ si => ?_)
  have li0 : CK2 base [] h i := .vs rh.scr.rdi vi
  have li : CK2 base lpR h i := li0.mono (by simp)
  have ri := rh.ck2 li (by decide)
  have ib : i.gpr .rbx = BitVec.ofNat 64 63 := by
    rw [li0.keep.gpr _ (by decide), lh0.keep.gpr _ (by decide), lg0.keep.gpr _ (by decide), kf.keep.gpr _ (by decide), eb, db]
  -- chain 0's second entry
  refine WP.seq (WP.mono_syms (subRbx_ok i (i := 63) (k := 1) (by decide) (by decide) (by decide) ib) fun j ⟨⟨jb, jm⟩, kj⟩ sj => ?_)
  have lj : CK2 base lpR i j := .regs (kj.mono (by decide)) jm
  have rj := ri.ck2 lj (by decide)
  have Hj := holds_un 0 8192 ri.scr.rdi rj.scr.rdi (W := []) (by rw [jm]; exact Unch.refl _ _ _) (by simp) (by decide) Hi
  have Ej := hent_next Ed ((((le.trans lf).trans lg).trans (lh.trans li)).trans lj).keep ((((le.trans lf).trans lg).trans (lh.trans li)).trans lj).unch cW2_hent
    (sj.trans (si.trans (sh.trans (sg.trans (sf.trans se)))))
  refine WP.seq (WP.mono_syms (sel_ok rj Ej (i := 62) (by decide) jb (K := c3K) (by decide) (by decide +kernel) (by decide +kernel) Hj)
    fun k ⟨kk, kb', x, y, Hk, ex, ey⟩ sk => ?_)
  have lk := ck2_lpR kk
  have rk := rj.ck2 lk (by decide)
  refine WP.seq (WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) c4_run rk.ctx2 Hk fun _ _ => rfl) fun l ⟨vl, _, Hl⟩ sl => ?_)
  have ll0 : CK2 base [] k l := .vs rk.scr.rdi vl
  have ll : CK2 base lpR k l := ll0.mono (by simp)
  have rl := rk.ck2 ll (by decide)
  have Ll : CK2 base lpR s l := ((Lg.trans (lh.trans li)).trans (lj.trans lk)).trans ll
  refine WP.seq (WP.mono_syms (riyK_ok rl (ri_unch2 hR Ll.unch) (by decide) Hl) fun m ⟨lm0, Hm, hym⟩ sm => ?_)
  have lm : CK2 base lpR l m := lm0.mono (by simp)
  have rm := rl.ck2 lm (by decide)
  refine WP.mono_syms (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) m4_run rm.ctx2 (holds_ys Hm hym) fun _ _ => rfl) fun t ⟨vt, _, Ht⟩ st _ => ?_
  have lt0 : CK2 base [] m t := .vs rm.scr.rdi vt
  have lt : CK2 base lpR m t := lt0.mono (by simp)
  have L : CK2 base lpR s t := (Ll.trans lm).trans lt
  rw [show (63 - 31 : Nat) = 32 from rfl] at ex₁ ey₁
  rw [show (63 - 63 : Nat) = 0 from rfl] at ex₀ ey₀
  rw [show (63 - 62 : Nat) = 1 from rfl] at ex ey
  refine ⟨rm.ck2 lt (by decide), hent_next Ej (lk.trans (ll.trans (lm.trans lt))).keep
      (lk.trans (ll.trans (lm.trans lt))).unch cW2_hent (st.trans (sm.trans (sl.trans sk))),
    ri_unch2 hR L.unch, ?_, L.keep, L.unch, ⟨x₀ * rho, y₀ * rho, 1⟩, ⟨x₁ * rho, y₁ * rho, 1⟩, 0, x, y,
    holds_le Ht (by decide) (startX x₀ y₀ x₁ y₁ x y), by rw [ex₀, ey₀]; exact hf0, by rw [ex₁, ey₁]; exact hf1, fun _ => ⟨ex, ey⟩⟩
  rw [lt0.keep.gpr _ (by decide), lm0.keep.gpr _ (by decide), ll0.keep.gpr _ (by decide), kb', jb]
end


/-! ## The sum -/

def l0fO : List Out := [⟨110, 0, t1 4⟩, ⟨110, 1, t1 5⟩, ⟨110, 2, [⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨110, 3, t1 6⟩, ⟨118, 0, t1 7⟩, ⟨118, 1, t1 8⟩,
  ⟨118, 2, t1 9⟩, ⟨118, 3, t1 10⟩]
theorem l0f_run : Run par2 8 Avx2.Comb.yp (pz .avx2) hK [.lin l0fO l0f] (Wide.uK 8 102) := by decide +kernel

def uA' : List Blk := [.lin (mo (Wide.u0O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum0 8 SLOTS), .mul,
  .lin (mo (Wide.u1O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum1 8 SLOTS), .mul]
def uB' : List Blk := [.lin (mo (Wide.u2O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum2 8 SLOTS), .mul,
  .lin (mo (Wide.u3O 8 102)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum3 8 SLOTS), .mul, .lin (mo (Wide.u4O 8)) (Impl.Fe48.X86_64.P384.Avx2.HComb.sum4 8 SLOTS), .mul]
theorem uA_run : Run par2 8 Avx2.Comb.yp (pz .avx2) (Wide.uK 8 102) uA' (Wide.uM 8 102) := by decide +kernel
theorem uB_run : Run par2 8 Avx2.Comb.yp (pz .avx2) (Wide.uM 8 102 ++ [⟨Avx2.Comb.yp, 1, 1⟩]) uB' one4 := by decide +kernel

theorem seqX_uA {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uA' = seqX x (Wide.uA 8 102 SLOTS) := by
  simp only [uA', Wide.uA, seqX, Blk.val, outX_mo]
theorem seqX_uB {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x uB' = seqX x (Wide.uB 8 102 SLOTS) := by
  simp only [uB', Wide.uB, seqX, Blk.val, outX_mo]

theorem sum_eq' : (Impl.Fe48.X86_64.P384.Avx2.HComb.sum (mul4 .avx2)).inlineAll =
    .seq (seqCP (sqP .avx2) (mlP .avx2) uA') (.seq (.block (riY .avx2)) (seqCP (sqP .avx2) (mlP .avx2) uB')) := rfl

theorem l0fX (A0 A1 : J3 p) (w x y : Fin p) : ∀ i < 8, seqX (hV rho A0 A1 w x y) [.lin l0fO l0f] i = Wide.uX rho A0 A1 i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [seqX, Blk.val, outX, l0fO, t1, evF, List.getD_cons_zero, List.getD_cons_succ, hV, Wide.uX, cX, Bool.cond_true, Bool.cond_false,
    Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

section
variable {base : Addr}

/-- What the code after the loop writes, before the conversion. -/
def tW : List (Nat × Nat) := (6016, 64) :: cW2

/-- From the loop's last elements: the sum of the first accumulator and twice the second, to `R`. -/
theorem tail_ok {M : Impl.Mont.Mod} (h : P384.Comb.MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A0 A1 : J3 p} {w x y : Fin p}
    (H : Holds 0 8 s hK (hV rho A0 A1 w x y)) :
    WP isa (.seq (.block (l0f ++ sgY)) (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb.dblB (mul4 .avx2)).inlineAll (.seq (.block rhoU)
      (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb.sum (mul4 .avx2)).inlineAll (Avx2.Comb.toR M).inline)))) s fun t =>
      KeepRegs (powClob 6) s t ∧ Unch base (tW ++ Avx2.Comb.oW) s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      P384.Comb.tm base t.mem 736 = Wide.sX rho (A0.add A1.dbl) 0 * rho ∧ P384.Comb.tm base t.mem 784 = Wide.sX rho (A0.add A1.dbl) 1 * rho ∧
      P384.Comb.tm base t.mem 832 = Wide.sX rho (A0.add A1.dbl) 2 := by
  have hs := hc.scr
  have nw := hs.nowrap
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) l0f_run hc.ctx2 H (y := Wide.uX rho A0 A1) (l0fX A0 A1 w x y)) fun a ⟨va, _, Ha⟩ => ?_
  have la : CK2 base [] s a := .vs hs.rdi va
  have ra := hc.ck2 la (by decide)
  refine WP.mono (sgY_ok ra Ha) fun b ⟨kb, Ub, Hb, Yb⟩ => ?_
  have rb : CR base b := ⟨ra.scr.of_keepRegs kb (by decide), kok_unch ra.kok Ub (by decide), (kb.gpr _ (by decide)).trans ra.r10⟩
  have Hdk : Holds 0 8 b dKA fun i => if i < 8 then Wide.uX rho A0 A1 i else sigma := by
    refine (Holds.mk Hb (K' := [⟨Avx2.Comb.yp, 0, 1⟩, ⟨Avx2.Comb.yp, 1, 1⟩, ⟨Avx2.Comb.yp, 2, 1⟩, ⟨Avx2.Comb.yp, 3, 1⟩]) (y := fun _ => sigma) fun i hi => ?_)
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact Yb 0 (by decide)
    · exact Yb 1 (by decide)
    · exact Yb 2 (by decide)
    · exact Yb 3 (by decide)
  rw [dblB_eq]
  refine WP.seq (WP.mono (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods0 (by decide) dbl_run rb.ctx Hdk (y := Wide.uX rho A0 A1.dbl) fun i hi => by
    rw [seqX_dBA]; exact Wide.dblX 8 102 SLOTS rho_sigma A0 A1 i hi) fun d ⟨vd, _, Hd'⟩ => ?_)
  have ld : CK base [] b d := .vs0 rb.scr.rdi vd
  have rd := rb.ck ld (by decide)
  -- `1 / R` again
  refine WP.seq (WP.mono (setConst_ok rd.scr (n := 8) (o := RI) (x := limbWords rInv) (by unfold RI; decide) (by decide +kernel)) fun e ⟨ev, ke, Oe⟩ => ?_)
  have Re : RiOk base rInv e.mem := fun i hi => by
    apply BitVec.eq_of_toNat_eq
    rw [← wordsVal_word (o := RI) hi, ev, BitVec.toNat_ofNat]
    exact (by decide +kernel : ∀ i < 8, limbWords rInv / 2 ^ (64 * i) % 2 ^ 64 = rInv / 2 ^ (48 * i) % 2 ^ 48 % 2 ^ 64) i hi
  have re : CR base e := ⟨rd.scr.of_keepRegs ke (by decide), kok_unch rd.kok Oe.unch (by unfold RI; decide),
    (ke.gpr _ (by decide)).trans rd.r10⟩
  have He := holds_un 2496 3008 rd.scr.rdi re.scr.rdi Oe.unch (by unfold RI; decide) (by decide) Hd'
  -- the sum
  rw [sum_eq']
  refine WP.seq (WP.seq (WP.mono (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) uA_run re.ctx2 He fun _ _ => rfl) fun f ⟨vf, _, Hf⟩ => ?_))
  have lf : CK2 base [] e f := .vs re.scr.rdi vf
  have rf := re.ck2 lf (by decide)
  have Rf : RiOk base rInv f.mem := ri_unch2 Re lf.unch
  refine WP.seq (WP.mono (riyK_ok rf Rf (by decide) Hf) fun g ⟨lg, Hg, Yg⟩ => ?_)
  have rg := rf.ck2 lg (by decide)
  have Hg' := Holds.mk Hg (K' := [⟨Avx2.Comb.yp, 1, 1⟩]) (y := fun _ => rho) fun i hi => by
    have hi : i = 0 := by simpa using hi
    subst hi; exact Yg 1 (by decide)
  refine WP.mono (seqCP_of sqP_of mlP_of _ _ _ <| run_ok prods2 (by decide) uB_run rg.ctx2 Hg' (y := Wide.sX rho (A0.add A1.dbl)) fun i hi => by
    rw [seqX_uB]
    refine Wide.sumX 8 102 SLOTS rho A0 A1.dbl (fun j hj => ?_) rfl i hi
    rw [ite_eq_left (show j < (Wide.uM 8 102).length by simp only [Wide.uM, one4, List.length_append, List.length_cons, List.length_nil]; omega), ← seqX_uA]) fun u ⟨vu, _, Hu⟩ => ?_
  have lu : CK2 base [] g u := .vs rg.scr.rdi vu
  have ru := rg.ck2 lu (by decide)
  have Ksu : KeepRegs (powClob 6) s u := ((la.keep.mono (by simp)).trans (kb.mono (by decide))).trans ((ld.keep.mono (by simp)).trans
    ((ke.mono (by decide)).trans ((lf.trans (lg.trans lu)).keep.mono (by simp))))
  have tr {m₁ m₂ m₃ : Mem} (a : Unch base tW m₁ m₂) (b : Unch base tW m₂ m₃) : Unch base tW m₁ m₃ := (a.trans b).cover (by decide)
  have U1 : Unch base tW s.mem a.mem := la.unch.cover (by decide)
  have U2 : Unch base tW a.mem b.mem := Ub.cover (by decide)
  have U3 : Unch base tW b.mem d.mem := ld.unch.cover (by decide)
  have U4 : Unch base tW d.mem e.mem := Oe.unch.cover (by unfold RI; decide)
  have U5 : Unch base tW e.mem u.mem := (lf.trans (lg.trans lu)).unch.cover (by decide)
  have Usu : Unch base tW s.mem u.mem := tr (tr (tr U1 U2) (tr U3 U4)) U5
  refine WP.mono (Avx2.Comb.toR_ok h ru (hM.unch Usu (by rw [h.n, h.mo]; decide) nw) Hu) fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ =>
    ⟨Ksu.trans (Ft.keep.mono (by decide)), (Usu.trans Ft.unch).cover (by decide), Mt, lt, ex, ey, ez⟩
end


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
open VG.Proof.Fe48.X86_64.P384.HComb (hX)
open VG.Impl.Fe48.X86_64.P384.HComb (c0 k1)

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(640, 896), (1792, 96), (1952, 32), (2048, 64), (2240, 1312), (3648, 96), (3776, 64), (3968, 64), (4048, 48), (4096, 768),
  (6016, 64), (6272, 768), (7936, 256)]

theorem comb_ok {M : Impl.Mont.Mod} (h : P384.Comb.MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv Q = true) (hP0 : Q ≠ .infinity) (h2 : Spec.Weierstrass.add Q Q = G Cv)
    (hn : mul Cv.n Q = .infinity) (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) Q)) {k : Nat}
    (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.HComb.comb M).inlineAll s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → k ≠ k1 → k ≠ Cv.n - k1 →
        Rep Cv (P384.Comb.tm base t.mem 736) (P384.Comb.tm base t.mem 784) (P384.Comb.tm base t.mem 832) (mul k (G Cv))) := by
  have e0 : (Impl.Fe48.X86_64.P384.Avx2.HComb.comb M).inlineAll = .seq Impl.Fe48.X86_64.P384.Avx2.HComb.init
      (.seq Impl.Fe48.X86_64.P384.Avx2.HComb.start.inlineAll (.seq (.loop Impl.Fe48.X86_64.P384.Avx2.HComb.step.inlineAll .ne)
      (.seq (.block (l0f ++ sgY)) (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb.dblB (mul4 .avx2)).inlineAll (.seq (.block rhoU)
      (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb.sum (mul4 .avx2)).inlineAll (Avx2.Comb.toR M).inline)))))) := by
    have eT : (Avx2.Comb.toR M).inlineAll = (Avx2.Comb.toR M).inline :=
      congrArg (Code.seq (.block _)) (fprogB_inlineAll M _)
    rw [← eT]; rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, ab, ka, Ua, bits⟩ sa => ?_)
  rw [hk] at bits
  have Ea : HEnt base T xy (hX (k + c0)) a := ⟨hT.next ka Ua (by decide) sa, bits⟩
  refine WP.seq (WP.mono (start_ok (Q := Q) (B := k + c0) ra Ra Ea ab (P384.HComb.f0_ok hC hent _) (P384.HComb.f1_ok hC hent _)) fun b Ib => ?_)
  refine WP.seq (WP.mono (loop_ok (fun r hr j hj1 hj A hA x y ex ey => nx_ok hC ha hO hP hP0 hent (k + c0) hr hj1 hj hA ex ey) Ib) fun d Id => ?_)
  obtain ⟨A0, A1, w, x, y, Hd, hA0, hA1, _⟩ := Id.acc
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Id.unch).cover (by decide)
  refine WP.mono (tail_ok h Id.rdy (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) Hd) fun t ⟨kt, Ut, Mt, lt, ex, ey, ez⟩ => ?_
  refine ⟨(ka.mono (by decide)).trans ((Id.keep.mono (by decide)).trans kt), (Uad.trans Ut).cover (by decide), Mt, lt, fun h0 h1 hk1 hk2 => ?_⟩
  obtain ⟨hJ, hne⟩ := P384.HComb.sum_ok hC ha hO hP hP0 h2 hn h0 h1 hk1 hk2 hA0 hA1
  exact OddComb.out_rep hC P384.Comb.rho9 hJ hne (ex.trans (P384.Comb.mulr9 _ _)) (ey.trans (P384.Comb.mulr9 _ _)) ez
end

end VG.Proof.Fe48.X86_64.P384.Avx2.HComb
