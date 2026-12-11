module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Proof.Weierstrass.HambTwo
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

-- separate module: the signed comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by Hamburg's signed comb

The comb of `Impl/Fe48/X86_64/P384HComb.lean`: `32` combs of `6` teeth in `2`
rounds, one round in each half of the vectors (`Wide.allH_ok`), from the
table of the bits of `X = B + 2^384 ⌊B / 2⌋`, whose digit `c` is round `0`'s of
comb `c` and digit `32 + c` round `1`'s (`hIdx_hi`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.HComb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (Rd EntOk Sep RhoL RhoM pX eR En sX SumOk WideOk)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P384.Comb (rho geo CR cr_iff)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Impl.Fe48.X86_64.P384.Comb (EN E2 KD KC RI KS WIDE mul8 toR)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The entries -/

section
variable {base : Addr}

/-- A part of the entry that the low bit chooses. -/
theorem sel1_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 32) (hd : s.gpr .rdx = base + BitVec.ofNat 64 3776) (hM : Msk 10 5 e s) :
    WP isa (.block (tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(3648 + c, 64)] s.mem t.mem ∧ Msk 10 5 e t) ∧
      ∀ k < 8, word t.mem base (3648 + c + 8 * k) = word s.mem base (3776 + (e % 2 * 96 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 3648 + c) (e := e) (A := base + BitVec.ofNat 64 3776) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 1) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 2) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 32) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 3072) (hT : Far base T 3072) :
    WP isa select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(3648, 96), (3776, 192)] s.mem t.mem ∧
      ∀ i < 12, word t.mem base (3648 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
  unfold select
  refine WP.seq (WP.mono (rowsN_ok (nb := 5) (a := 1) (c := 3) (d := 3776) (by decide) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
  have ht := hs.of_keepRegs kt (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 3776 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E2).signExtend 64 = BitVec.ofNat 64 3776 := by decide
    xrun [i1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl h3) fun u ⟨⟨⟨ud, um⟩, ku⟩, zu⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have mu : Msk 10 5 e u := mt.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel1_ok hu (c := 32) (by decide) (by rw [ud, ht.rdi]) mu) fun v ⟨⟨kv, uv, mv⟩, wv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel1_ok hv (c := 0) (by decide) (by rw [kv.gpr _ (by decide), ud, ht.rdi]) mv) fun x ⟨⟨kx, ux, _⟩, wx⟩ => ?_
  refine WP.mono (vz_ok x) fun y ⟨ym, ky⟩ => ?_
  have nw := hs.nowrap
  refine ⟨(((kt.trans (ku.mono (by decide))).trans (kv.mono (by decide))).trans (kx.mono (by decide))).trans (ky.mono (by decide)), ?_, fun i hi => ?_⟩
  · rw [ym]
    refine (((um ▸ ut).trans uv).trans ux).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by decide, by decide⟩
    all_goals exact ⟨_, List.mem_cons_self, by decide, by decide⟩
  · have key (i : Nat) (hi : i < 12) : word u.mem base (3776 + (e % 2 * 96 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
      rw [um, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, vt _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 24) : word v.mem base (3776 + 8 * m) = word u.mem base (3776 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega]
    by_cases h : i < 8
    · have := wx i h
      rw [Nat.add_zero, Nat.add_zero, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, kv _ (by omega)] at this
      exact this
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      have := wv (i - 4) (by omega)
      rw [show 3648 + 32 + 8 * (i - 4) = 3648 + 8 * i by omega, show e % 2 * 96 + 32 + 8 * (i - 4) = 8 * (e % 2 * 12 + i) by omega] at this
      exact this

/-- The digit's comb's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table) s fun t => (t.gpr .rdx = s.syms "VG_P384_HCOMB6" + BitVec.ofNat 64 (3072 * (j % 32)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table
  xrun [hb]
  have s31 : BitVec.signExtend 64 (31 : BitVec 32) = BitVec.ofNat 64 (2 ^ 5 - 1) := by decide
  have w : (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 := by decide
  have e : (BitVec.ofNat 64 j &&& BitVec.signExtend 64 (31 : BitVec 32)).toNat * (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 * (j % 32) := by
    rw [BitVec.toNat_and, s31, w, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 ^ 5 - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
  rw [e]
  rfl
end

section
variable {base T : Addr}

/-- The tables: entry `e` of comb `c` is `xy c e`. -/
structure HTab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P384_HCOMB6" = T
  rd : InRegions (s.rd ++ s.wr) T 98304
  far : Far base T 98304
  val : ∀ c < 32, ∀ e < 32, xy c e = (Fin.ofNat p (wordsVal s.mem T (3072 * c + 96 * e) 6) * rho, Fin.ofNat p (wordsVal s.mem T (3072 * c + 96 * e + 48) 6) * rho)

theorem HTab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : HTab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 98304) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem HTab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : HTab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hs : t.syms = s.syms) : HTab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- Digit `j`'s point: comb `j mod 32`'s entry, negated where its top tooth is clear. -/
def hpt (xy : Nat → Nat → Fin p × Fin p) (X j : Nat) : Fin p × Fin p :=
  ((xy (j % 32) (hIdx X 6 2 j 0)).1, sgn (!hTop X 6 2 j 0) (xy (j % 32) (hIdx X 6 2 j 0)).2)

/-- What making an entry needs: the tables, and the bits of `X` at `TB`. -/
structure HEnt (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (X : Nat) (s : State) : Prop where
  tab : HTab base T xy s
  bits : ∀ q < 768, s.mem (off base (6272 + q)) = if X.testBit q then 1 else 0

theorem kw : K6.w = 6 := rfl

theorem bm_sg (b : Bool) : bmask b = sg b := by cases b <;> rfl

theorem mov9_ok (s : State) : WP isa (.block [.mov .r9 (.reg .rcx)]) s fun t => (t.gpr .r9 = s.gpr .rcx ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy X s) {j : Nat} (hj : j < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa point.inline s fun t => KeepRegs eR s t ∧ Unch base Comb.eW s.mem t.mem ∧ t.gpr .r12 = sg false ∧
      ∃ x y, Holds 0 8 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ En (C := Cv) (hpt xy X) rho j x y := by
  have hs := hc.scr
  have hT := hI.tab
  have nw := hs.nowrap
  have he : hIdx X 6 2 j 0 < 32 := hIdx_lt X 6 2 j 0
  have e0 : point.inline = .seq (.block (K6.hsignMask 2 0 ++ ([.mov .r9 (.reg .rcx)] : List Instr) ++ K6.hdigit 2 0 ++ index ++ table)) (.seq select
      (.block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (hsignMask_ok K6 hs (B := X) (st := 2) (i := 0) (c := j) (N := 768) (by decide) (by decide) (by decide) (by rw [kw]; omega) (by decide) hb hI.bits)
    fun a ⟨a1, ka⟩ sa => ?_
  have ha := hs.of_keepRegs (Keeps.regs ka) (by decide)
  refine WP.mono_syms (mov9_ok a) fun b ⟨⟨b9, bm⟩, kb⟩ sb => ?_
  have hb' := ha.of_keepRegs kb (by decide)
  have bbx : b.gpr .rbx = BitVec.ofNat 64 j := by rw [kb.gpr _ (by decide), ka.1 _ (by decide), hb]
  refine WP.mono_syms (hdigit_ok K6 hb' (B := X) (st := 2) (i := 0) (c := j) (N := 768) (by decide) (by decide) (by decide) (by decide) (by rw [kw]; omega) (by decide) bbx
    (by rw [bm, ka.2.1]; exact hI.bits)) fun c ⟨c1, c8, kc⟩ sc => ?_
  refine WP.mono_syms (index_ok (m := hIdx X 6 2 j 0 + 1) (by omega) c1) fun d ⟨⟨d8, d12, dm⟩, kd⟩ sd => ?_
  rw [ite_eq_right (by omega : ¬ hIdx X 6 2 j 0 + 1 = 0), Nat.add_sub_cancel] at d8
  rw [decide_eq_false (by omega)] at d12
  refine WP.mono_syms (table_ok hj (by rw [kd.gpr _ (by decide), kc.1 _ (by decide), bbx])) fun f ⟨⟨fd, fm⟩, kf⟩ sf => ?_
  have k0 : KeepRegs eR s f := ((((Keeps.regs ka).mono (by decide)).trans (kb.mono (by decide))).trans (((Keeps.regs kc).mono (by decide)).trans (kd.mono (by decide)))).trans (kf.mono (by decide))
  have m0 : f.mem = s.mem := fm.trans (dm.trans (kc.2.1.trans (bm.trans ka.2.1)))
  have hc' := hs.of_keepRegs k0 (by decide)
  have o32 : 3072 * (j % 32) + 3072 ≤ 98304 := by have := Nat.mod_lt j (show 32 > 0 by decide); omega
  refine WP.seq (WP.mono (select_ok hc' he (by rw [kf.gpr _ (by decide)]; exact d8) fd (sub_in (by rw [k0.rd, k0.wr, sd, sc, sb, sa, hT.sym]; exact hT.rd) o32)
    fun i hi => by rw [sd, sc, sb, sa, hT.sym, Offset.add_add]; exact hT.far _ (by omega)) fun g ⟨kg, ug, wg⟩ => ?_)
  rw [sd, sc, sb, sa, hT.sym, m0] at wg
  have hd := hc'.of_keepRegs kg (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))]) g fun u =>
      (u.gpr .rdx = g.gpr .rdi + BitVec.ofNat 64 3648 ∧ u.mem = g.mem) ∧ KeepRegs [.rdx] g u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 3648 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f' ⟨⟨fd', fm'⟩, kf'⟩ => ?_
  have k1 : KeepRegs eR s f' := (k0.trans (kg.mono (by decide))).trans (kf'.mono (by decide))
  have u1 : Unch base Comb.eW s.mem f'.mem := by rw [fm', ← m0]; exact ug
  have hf := hc.next k1 (by decide) u1 (by decide)
  have fd'' : f'.gpr .rdx = base + BitVec.ofNat 64 3648 := by rw [fd', hd.rdi]
  refine WP.mono (Comb.entry_ok hf (hT.val (j % 32) (Nat.mod_lt _ (by decide)) _ he) (fun i hi => ?_) (b := !hTop X 6 2 j 0) ?_ fun o ho => by
    rw [fd'', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g' ⟨⟨gg, gm, gr, gw⟩, x, y, H, hx, hy⟩ => ?_
  · have := wg i hi
    rw [← fm', Offset.add_add, ← Nat.add_assoc] at this
    rw [fd'', Mont.word, off, Offset.add_add]
    exact this
  · rw [kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), b9, a1, bm_sg, kw]
  · exact ⟨⟨fun r hr => by rw [gg]; exact k1.gpr r hr, gr.trans k1.rd, gw.trans k1.wr⟩, by rw [gm]; exact u1,
      by rw [gg, kf'.gpr _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide)]; exact d12, x, y, H, ⟨hx, hy⟩⟩

theorem lw_le : ∀ w ∈ Wide.lW geo Comb.eW, w.1 + w.2 ≤ 6272 := by decide

theorem ent_ok {xy : Nat → Nat → Fin p × Fin p} {X : Nat} :
    EntOk (C := Cv) par0 8 geo base point.inline Comb.eW (HEnt base T xy X) 64 rho (hpt xy X) (fun _ => false) where
  run _ _ hj r hI hb := point_ok (cr_iff.2 r) hI hj hb
  keep s t h k hU hs := ⟨h.tab.next k hU (by decide) hs, fun q hq => by
    rw [hU _ fun w hw => Or.inr (by rw [Wide.ofs_off' base (by omega)]; have := lw_le w hw; omega)]
    exact h.bits q hq⟩
  sep := by unfold Wide.Sep; decide
end

end VG.Proof.Fe48.X86_64.P384.HComb
