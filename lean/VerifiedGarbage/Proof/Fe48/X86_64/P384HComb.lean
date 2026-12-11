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

/-! ## The set-up -/

/-- `B mod 2^384` and `⌊B / 2⌋ mod 2^384` above it: digit `c` of round `0` of
`B` is digit `c` of `X`, digit `c` of round `1` digit `32 + c` (`hIdx_hi`). -/
def hX (B : Nat) : Nat := 2 ^ 384 * (B / 2 % 2 ^ 384) + B % 2 ^ 384

theorem hX_bitG (B w : Nat) {q : Nat} (hq : q < 2 * w) :
    (2 ^ w * (B / 2 % 2 ^ w) + B % 2 ^ w).testBit q = if q < w then B.testBit q else B.testBit (q - w + 1) := by
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by assumption : q < w), Bool.true_and]
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : q - w < w), Bool.true_and, Nat.testBit_div_two_pow (n := 1)]

theorem hX_bit (B : Nat) {q : Nat} (hq : q < 768) : (hX B).testBit q = if q < 384 then B.testBit q else B.testBit (q - 384 + 1) := by
  unfold hX; exact hX_bitG B 384 hq

section
variable {base : Addr}

/-- Byte `b` of a word. -/
theorem byte_word (m : Mem) (base : Addr) (d : Nat) {b : Nat} (hb : b < 8) : m (off base (d + b)) = (word m base d).extractLsb' (8 * b) 8 := by
  show m (base + BitVec.ofNat 64 (d + b)) = (m.readW (base + BitVec.ofNat 64 d) 64).extractLsb' (8 * b) 8
  rw [← Offset.add_add, ← Mem.extractLsb'_read m _ (n := 8) hb]
  rfl

/-- Byte `i` of words that a copy made. -/
theorem copy_byte {m m' : Mem} {o a n : Nat} (h : wordsVal m' base o n = wordsVal m base a n) {i : Nat} (hi : i < 8 * n) :
    m' (off base (o + i)) = m (off base (a + i)) := by
  have hw : word m' base (o + 8 * (i / 8)) = word m base (a + 8 * (i / 8)) :=
    BitVec.eq_of_toNat_eq (by rw [← wordsVal_word (j := i / 8) (n := n) (by omega), ← wordsVal_word (j := i / 8) (n := n) (by omega), h])
  have e (x : Nat) : x + i = x + 8 * (i / 8) + i % 8 := by omega
  rw [e o, e a, byte_word m' base _ (Nat.mod_lt i (by decide)), byte_word m base _ (Nat.mod_lt i (by decide)), hw]

theorem ub {m m' : Mem} {W : List (Nat × Nat)} (h : Unch base W m m') {x : Nat} (hx : x < 8192) (hW : ∀ w ∈ W, x < w.1 ∨ w.1 + w.2 ≤ x) :
    m' (off base x) = m (off base x) :=
  h _ (by rw [Wide.ofs_off' base (by omega)]; exact hW)

/-- `σ` in limbs. -/
def sgL (i : Nat) : Nat := sgV / 2 ^ (48 * i) % 2 ^ 48

/-- `σ`. -/
def sigma : Fin p := Fin.ofNat p sgV

theorem sg_l : RhoL p 8 sigma sgL := ⟨fun _ _ => Nat.mod_lt _ (by decide), by
  exact (congrArg (ofI p) (sum_limbs (V := sgV) (by decide +kernel) _ fun i _ => rfl)).trans (ofI_natCast _)⟩

theorem sg_of {m : Mem} (h : wordsVal m base 7040 8 = limbWords sgV) : RhoM 8 7040 sgL base m := fun i hi => by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := 7040) hi, BitVec.toNat_ofNat]
  refine (congrArg (· / 2 ^ (64 * i) % 2 ^ 64) h).trans ?_
  exact (by decide +kernel : ∀ i < 8, limbWords sgV / 2 ^ (64 * i) % 2 ^ 64 = sgV / 2 ^ (48 * i) % 2 ^ 48 % 2 ^ 64) i hi

theorem rho_sigma : rho * sigma = 1 := by decide +kernel

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 KC).signExtend 64 = BitVec.ofNat 64 3296 := by decide
  xrun [i1]

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(3296, 240), (3968, 64), (4096, 64), (6272, 832)]

theorem c0_lt : c0 < 2 ^ (64 * 6) := by decide +kernel

theorem c0_lt7 : c0 < 2 ^ (64 * (6 + 1)) := by decide +kernel

theorem pow_c : 2 * 2 ^ (64 * 6) ≤ 2 ^ (64 * (6 + 1)) := by decide +kernel

theorem add_lt_of {w c P Q : Nat} (hw : w < P) (hc : c < P) (hPQ : 2 * P ≤ Q) : w + c < Q := by omega

theorem k_c0 {w : Nat} (hw : w < 2 ^ (64 * 6)) : w + c0 < 2 ^ (64 * (6 + 1)) := add_lt_of hw c0_lt pow_c

theorem sg_lt : limbWords sgV < 2 ^ (64 * 8) := by decide +kernel

end

section
variable {base : Addr}

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa init s fun t => CR base t ∧ RhoM 8 4096 Comb.riL base t.mem ∧ RhoM 8 7040 sgL base t.mem ∧
    t.gpr .rbx = 0 ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∀ q < 768, t.mem (off base (6272 + q)) = if (hX (wordsVal s.mem base 1552 6 + c0)).testBit q then 1 else 0 := by
  have hn := hs.nowrap
  unfold init
  refine WP.seq (WP.mono (addConst_ok hs (n := 6) (src := 1552) (dst := 3968) (c := c0) (by decide) (by decide) (by decide) (Or.inl (by decide))
    c0_lt7 (k_c0 (wordsVal_lt s.mem base 1552 6)))
    fun a ⟨av, ka, Oa⟩ => ?_)
  have ha := hs.of_keepRegs ka (by decide)
  refine WP.seq (WP.mono (bits_ok ha (n := 7) (src := 3968) (dst := 6272) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))) fun b ⟨bv, kb, Ob⟩ => ?_)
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
  refine WP.mono (setConst_ok hd (n := 8) (o := Comb.RI) (x := limbWords rInv) (by decide) (by decide +kernel)) fun e ⟨ev, ke, Oe⟩ => ?_
  have he := hd.of_keepRegs ke (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok he (n := 8) (o := SG) (x := limbWords sgV) (by decide) sg_lt) fun f ⟨fv, kf, Of⟩ => ?_
  have hf := he.of_keepRegs kf (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hf (n := 30) (o := KC) (x := knum) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hf.of_keepRegs kg (by decide)
  refine WP.mono (ptr_ok g) fun t ⟨⟨t10, tb, tm⟩, kt⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t := ((((ka.mono (by decide)).trans (kb.mono (by decide))).trans ((kc.mono (by decide)).trans (kd.mono (by decide)))).trans
    (((ke.mono (by decide)).trans (kf.mono (by decide))).trans (kg.mono (by decide)))).trans (kt.mono (by decide))
  have Ufg := Of.unch.trans Og.unch
  have Ueg := Oe.unch.trans Ufg
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [tm]; exact kok_of gv, by rw [t10, hg.rdi]⟩, ?_, ?_, tb, K, ?_, fun q hq => ?_⟩
  · rw [tm]; exact Comb.ri_of ((Ufg.wordsVal (by decide) (by omega)).trans ev)
  · rw [tm]; exact sg_of ((Og.unch.wordsVal (by decide) (by omega)).trans fv)
  · rw [tm]; exact (((Oa.unch.trans Ob.unch).trans (Oc.unch.trans Od.unch)).trans Ueg).cover (by decide)
  · -- The bits.
    have tq : t.mem (off base (6272 + q)) = d.mem (off base (6272 + q)) := by
      rw [tm]; exact (ub Ueg (by omega) fun w hw => by simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> simp only [Comb.RI, SG, KC] <;> omega)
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

/-! ## The digits -/

theorem lo_bits {B c : Nat} (hc : c < 32) : hLow (hX B) 6 2 c 0 = hLow B 6 2 c 0 ∧ hTop (hX B) 6 2 c 0 = hTop B 6 2 c 0 := by
  refine ⟨hornerS_congr fun j hj => ?_, ?_⟩
  · have hj : j < 5 := hj
    unfold hBitN; rw [hX_bit _ (by omega), ite_eq_left (by omega)]
  · unfold hTop; rw [hX_bit _ (by omega), ite_eq_left (by omega)]

theorem hi_bits {B c : Nat} (hc : c < 32) : hLow (hX B) 6 2 (32 + c) 0 = hLow B 6 2 c 1 ∧ hTop (hX B) 6 2 (32 + c) 0 = hTop B 6 2 c 1 := by
  refine ⟨hornerS_congr fun j hj => ?_, ?_⟩
  · have hj : j < 5 := hj
    unfold hBitN; rw [hX_bit _ (by omega), ite_eq_right (by omega), show (32 + c) * 6 * 2 + 0 + j * 2 - 384 + 1 = c * 6 * 2 + 1 + j * 2 by omega]
  · unfold hTop; rw [hX_bit _ (by omega), ite_eq_right (by omega), show (32 + c) * 6 * 2 + 0 + (6 - 1) * 2 - 384 + 1 = c * 6 * 2 + 1 + (6 - 1) * 2 by omega]

theorem hpt_lo (xy : Nat → Nat → Fin p × Fin p) {B c : Nat} (hc : c < 32) :
    hpt xy (hX B) c = ((xy c (hIdx B 6 2 c 0)).1, sgn (!hTop B 6 2 c 0) (xy c (hIdx B 6 2 c 0)).2) := by
  obtain ⟨l, t⟩ := lo_bits (B := B) hc
  unfold hpt hIdx; rw [l, t, Nat.mod_eq_of_lt hc]

theorem hpt_hi (xy : Nat → Nat → Fin p × Fin p) {B c : Nat} (hc : c < 32) :
    hpt xy (hX B) (32 + c) = ((xy c (hIdx B 6 2 c 1)).1, sgn (!hTop B 6 2 c 1) (xy c (hIdx B 6 2 c 1)).2) := by
  obtain ⟨l, t⟩ := hi_bits (B := B) hc
  unfold hpt hIdx; rw [l, t, show (32 + c) % 32 = c by omega]

section
variable {P : Point Cv} {xy : Nat → Nat → Fin p × Fin p}

/-- A digit's point, from its comb's entry. -/
theorem dig_rep (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) {B c : Nat} (i : Nat) (hc : c < 32) :
    Rep Cv (xy c (hIdx B 6 2 c i)).1 (sgn (!hTop B 6 2 c i) (xy c (hIdx B 6 2 c i)).2) 1 (zmul (hDig B 6 2 c i) P) := by
  have r := hent c hc _ (hIdx_lt B 6 2 c i)
  rw [hDig_eq (by decide)]
  cases hTop B 6 2 c i
  · simp only [sgn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]
    rw [zmul_neg]
    exact r.negY
  · simp only [sgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact r

theorem n2 : 2 ^ (32 * 6 * 2) < 2 * Cv.n := by decide +kernel

/-- The digits as the loop's. -/
theorem dm_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) (B : Nat) :
    Wide.Dm Cv 32 32 (hpt xy (hX B)) (fun _ => false) P (fun i => hLo B 6 0 (i + 1)) (fun i => hLo B 6 1 (i + 1)) := by
  refine ⟨fun i hi A hA => ?_, fun i hi A hA => ?_⟩
  · show InvJ Cv _ _ _ _
    rw [hpt_lo xy (by omega)]
    exact hamb2_next hC ha hO hP hP0 (by decide) n2 0 (j := i + 1) (by omega) (by omega) hA (dig_rep hent 0 (by omega))
  · show InvJ Cv _ _ _ _
    rw [show i + 1 + 32 = 32 + (i + 1) by omega, hpt_hi xy (by omega)]
    exact hamb2_next hC ha hO hP hP0 (by decide) n2 1 (j := i + 1) (by omega) (by omega) hA (dig_rep hent 1 (by omega))

theorem f0_ok (hC : Law Cv) (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) (B : Nat) :
    InvJ Cv (hpt xy (hX B) 0).1 (hpt xy (hX B) 0).2 1 (zmul (hLo B 6 0 (0 + 1)) P) := by
  rw [hpt_lo xy (by decide)]
  exact hamb2_first hC (dig_rep hent 0 (by decide))

theorem f1_ok (hC : Law Cv) (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) (B : Nat) :
    InvJ Cv (hpt xy (hX B) 32).1 (hpt xy (hX B) 32).2 1 (zmul (hLo B 6 1 (0 + 1)) P) := by
  rw [show (32 : Nat) = 32 + 0 from rfl, hpt_hi xy (by decide)]
  exact hamb2_first hC (dig_rep hent 1 (by decide))
end


/-! ## The last addition -/

theorem cn : 2 * c0 + 1 + Cv.n = 2 ^ (32 * 6 * 2) := by decide +kernel
theorem n_odd : Cv.n % 2 = 1 := by decide +kernel
theorem k1_lt : k1 < Cv.n := by decide +kernel
theorem k1_pos : 0 < k1 := by decide
theorem bad1 : 2 * hW (k1 + c0) (32 * 6) = Cv.n - hS (32 * 6) := by decide +kernel
theorem bad2 : 2 * hW (Cv.n - k1 + c0) (32 * 6) = -Cv.n - hS (32 * 6) := by decide +kernel

theorem sum_eq {n c k M : Nat} (hc : 2 * c + 1 + n = 2 ^ M) (hk : k < n) :
    2 * (((k + c) % 2 ^ M : Nat) : Int) + 1 - 2 ^ M = 2 * k - n := by
  rw [Nat.mod_eq_of_lt (by omega)]
  have := congrArg (fun x : Nat => (x : Int)) hc
  push_cast at this
  omega

theorem inj_eq {n c k k' M : Nat} (hc : 2 * c + 1 + n = 2 ^ M) (hk : k < n) (hk' : k' < n) (h : (k + c) % 2 ^ M = (k' + c) % 2 ^ M) : k = k' := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem inj384 {k k' : Nat} (hk : k < Cv.n) (hk' : k' < Cv.n) (h : hW (k + c0) (32 * 6) = hW (k' + c0) (32 * 6)) : k = k' := by
  have e := hW_inj _ _ _ h
  have c := cn
  generalize 32 * 6 * 2 = M at c e
  exact inj_eq c hk hk' e

section
variable {P : Point Cv}

/-- The comb's sum, for `k` but `k₁` and `n - k₁`. -/
theorem sum_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (h2 : Spec.Weierstrass.add P P = G Cv) (hn : mul Cv.n P = .infinity) {k : Nat} (h0 : 0 < k) (h1 : k < Cv.n) (hk1 : k ≠ k1) (hk2 : k ≠ Cv.n - k1)
    {A0 A1 : J3 Cv.p} (hA : InvJ Cv A0.X A0.Y A0.Z (zmul (hLo (k + c0) 6 0 32) P)) (hB : InvJ Cv A1.X A1.Y A1.Z (zmul (hLo (k + c0) 6 1 32) P)) :
    InvJ Cv (A0.add A1.dbl).X (A0.add A1.dbl).Y (A0.add A1.dbl).Z (mul k (G Cv)) ∧ mul k (G Cv) ≠ .infinity := by
  have e2 : hLo (k + c0) 6 0 32 + 2 * hLo (k + c0) 6 1 32 = 2 * k - Cv.n := by
    rw [hLo_round, hLo_round, hamb2_two, hHi_zero]
    have c := cn; generalize 32 * 6 * 2 = M at c ⊢; exact sum_eq c h1
  have h4 : ¬ (Cv.n : Int) ∣ hLo (k + c0) 6 0 32 + 2 * hLo (k + c0) 6 1 32 := fun d => by
    rw [e2] at d
    have d' : (Cv.n : Int) ∣ 2 * k := by
      have := Int.dvd_add d (Int.dvd_refl (Cv.n : Int)); rwa [Int.sub_add_cancel] at this
    obtain ⟨m, hm⟩ := hdvd_two n_odd d'
    have : (0 : Int) < m := by
      rcases Int.lt_or_le 0 m with h | h
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg Cv.n); omega
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ m by omega) (Int.natCast_nonneg Cv.n)
    omega
  have h3 : ¬ (Cv.n : Int) ∣ hLo (k + c0) 6 0 32 - 2 * hLo (k + c0) 6 1 32 := fun d => by
    rw [hLo_round, hLo_round] at d
    rcases hamb2_bad (by decide) (Nat.le_of_lt n2) n_odd d with b | b
    · exact hk1 (inj384 h1 k1_lt (by have := bad1; omega))
    · exact hk2 (inj384 h1 (Nat.sub_lt (by omega) k1_pos) (by have := bad2; omega))
  have hs := hamb2_sum hC ha hO hP hP0 n_odd (hamb2_up (B := k + c0) (by decide) n2 0 (by decide) (by decide)).1
    (hamb2_up (B := k + c0) (by decide) n2 1 (by decide) (by decide)).1 h3 h4 hA hB
  have hf : zmul (hLo (k + c0) 6 0 32 + 2 * hLo (k + c0) 6 1 32) P = mul k (G Cv) := by
    rw [hLo_round, hLo_round, hamb2_two, hHi_zero]
    have c := cn
    generalize 32 * 6 * 2 = M at c ⊢
    have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h => by subst h; have := n_odd; rw [Nat.pow_zero] at c; omega
    rw [show c0 = (2 ^ M - 1 - Cv.n) / 2 by omega]
    exact hamb_final hC hP h2 hn h1 (by omega) hM n_odd
  refine ⟨hf ▸ hs, fun e => h4 ?_⟩
  have := Window5.zmul_dvd hC hO hP hP0 ((hf.trans e).trans (zmul_zero' P).symm)
  rwa [Int.sub_zero] at this
end


/-! ## The comb -/

theorem dok : Wide.DblOk par0 8 102 [(3264, 32)] geo where
  run := by decide +kernel

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(736, 192), (2240, 1056), (3296, 304), (3648, 96), (3776, 192), (3968, 64), (4048, 48), (4096, 64), (4160, 2112), (6272, 832)]

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv}

theorem comb_ok {M : Impl.Mont.Mod} (h : Comb.MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) (h2 : Spec.Weierstrass.add P P = G Cv)
    (hn : mul Cv.n P = .infinity) (hent : ∀ c < 32, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (comb M).inline s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → k ≠ k1 → k ≠ Cv.n - k1 → Rep Cv (Comb.tm base t.mem 736) (Comb.tm base t.mem 784) (Comb.tm base t.mem 832) (mul k (G Cv))) := by
  have e0 : (comb M).inline = .seq init (.seq (.seq (pairF 8 WIDE 32 Impl.Fe48.X86_64.ST point.inline) (.block [.alu .add .rbx (.imm 1)]))
      (.seq (.seq (pair 8 WIDE 32 point.inline) (.seq (.block (start1 8 WIDE ++ rhoZ 8 4096)) (.seq (.block (car2Z ++ mulZ)) (.block (rhoZ 8 4096 ++ start2 8 WIDE)))))
      (.seq (.loop (stepE 8 WIDE 32 32 point mul8).inline .ne) (.seq (hsum 8 SLOTS mul4 WIDE 4096 7040).inline (toR M).inline)))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, Sa, ab, ka, Ua, bits⟩ sa => ?_)
  rw [hk] at bits
  have Ta := hT.next ka Ua (by decide) sa
  have hd : Wide.Dr 8 4096 geo := by constructor <;> decide
  have hd' : Wide.Dr 8 7040 geo := by constructor <;> decide
  refine Wide.allH_ok Comb.wok Comb.sok dok (by decide) (mul8 := mul8) (mul4 := mul4) rfl rfl Comb.ri_l sg_l rho_sigma hd hd' (by decide)
    (ent_ok (T := T) (xy := xy) (X := hX (k + c0))) (by decide) (V := True) (fun _ => dm_ok hC ha hO hP hP0 hent (k + c0))
    (fun _ => f0_ok hC hent _) (fun _ => f1_ok hC hent _)
    (fun s x y x' y' r hr h1 h2 => Wide.startM_ok Comb.wok Comb.stok rfl (by decide) hd Comb.ri_l r hr h1 h2) (cr_iff.1 ra) ⟨Ta, bits⟩ Ra Sa ab fun d A0 A1 kd Ud HA hA => ?_
  obtain ⟨hA0, hA1⟩ := hA trivial
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Ud).cover (by decide)
  have kad : KeepRegs (powClob 6) s d := (ka.mono (by decide)).trans (kd.mono (by decide))
  refine WP.mono (Comb.toR_ok h (ra.next kd (by decide) Ud (by decide)) (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) HA) fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ => ?_
  have Ut : Unch base fW s.mem t.mem := (Uad.trans Ft.unch).cover (by decide)
  refine ⟨kad.trans (Ft.keep.mono (by decide)), Ut, Mt, lt, fun h0 h1 hk1 hk2 => ?_⟩
  obtain ⟨hJ, hne⟩ := sum_ok hC ha hO hP hP0 h2 hn h0 h1 hk1 hk2 hA0 hA1
  exact OddComb.out_rep hC Comb.rho9 hJ hne (ex.trans (Comb.mulr9 _ _)) (ey.trans (Comb.mulr9 _ _)) ez
end

end VG.Proof.Fe48.X86_64.P384.HComb
