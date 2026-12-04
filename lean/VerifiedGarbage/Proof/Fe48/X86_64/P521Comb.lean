module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX512_IFMA: `[k]G` by the comb
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.Comb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-- The accumulator's elements `[ZZ, ZZZ, Y, X]`, `R` and `P`, and an entry (`Comb.lean`). -/
abbrev cK : List Ent := Fe48.X86_64.Comb.cK 11 136
abbrev cX (A : J3 p) : Fin p → Fin p → Fin p → Fin p → Nat → Fin p := Fe48.X86_64.Comb.cX 1 A

theorem mok : MaddOk par0 p 11 [(4736, 544)] 136 SLOTS (carI ++ sqrI) (car2I ++ mulI) where
  fld := pts.fld0
  len := rfl
  al := rfl
  run := by decide +kernel
  a4 k := by cases k <;> decide +kernel
  le k := by cases k <;> decide +kernel

section
variable {base : Addr}

/-- A column of the entry that the low bits choose. -/
theorem sel2_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 80) (hd : s.gpr .rdx = base + BitVec.ofNat 64 5952) (hM : Msk 10 6 e s) :
    WP isa (.block (tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(5632 + c, 64)] s.mem t.mem ∧ Msk 10 6 e t) ∧
      ∀ k < 8, word t.mem base (5632 + c + 8 * k) = word s.mem base (5952 + (e % 4 * 144 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 5632 + c) (e := e) (A := base + BitVec.ofNat 64 5952) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 2) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 3) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 64) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 9216) (hT : Far base T 9216) :
    WP isa select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(5632, 144), (5952, 576)] s.mem t.mem ∧
      ∀ i < 18, word t.mem base (5632 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
  unfold select
  refine WP.seq (WP.mono (rows_ok (a := 2) (c := 9) (d := 5952) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
  have ht := hs.of_keepRegs kt (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 5952 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E4).signExtend 64 = BitVec.ofNat 64 5952 := by decide
    xrun [i1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl h3) fun u ⟨⟨⟨ud, um⟩, ku⟩, zu⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have mu : Msk 10 6 e u := mt.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hu (c := 0) (by decide) (by rw [ud, ht.rdi]) mu) fun v ⟨⟨kv, uv, mv⟩, wv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hv (c := 64) (by decide) (by rw [kv.gpr _ (by decide), ud, ht.rdi]) mv) fun w ⟨⟨kw, uw, mw⟩, ww⟩ => ?_
  have hw := hv.of_keepRegs kw (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hw (c := 80) (by decide) (by rw [kw.gpr _ (by decide), kv.gpr _ (by decide), ud, ht.rdi]) mw) fun x ⟨⟨kx, ux, _⟩, wx⟩ => ?_
  refine WP.mono (vz_ok x) fun y ⟨ym, ky⟩ => ?_
  have nw := hs.nowrap
  refine ⟨((((kt.trans (ku.mono (by decide))).trans (kv.mono (by decide))).trans (kw.mono (by decide))).trans (kx.mono (by decide))).trans (ky.mono (by decide)), ?_, fun i hi => ?_⟩
  · rw [ym]
    refine ((((um ▸ ut).trans uv).trans uw).trans ux).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by decide, by decide⟩
    all_goals exact ⟨_, List.mem_cons_self, by decide, by decide⟩
  · have key (i : Nat) (hi : i < 18) : word u.mem base (5952 + (e % 4 * 144 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
      rw [um, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega, vt _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 72) : word v.mem base (5952 + 8 * m) = word u.mem base (5952 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    have kw (m : Nat) (hm : m < 72) : word w.mem base (5952 + 8 * m) = word v.mem base (5952 + 8 * m) :=
      uw.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega]
    by_cases h : 10 ≤ i
    · have := wx (i - 10) (by omega)
      rw [show 5632 + 80 + 8 * (i - 10) = 5632 + 8 * i by omega, show e % 4 * 144 + 80 + 8 * (i - 10) = 8 * (e % 4 * 18 + i) by omega] at this
      rw [this, kw _ (by omega), kv _ (by omega)]
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      by_cases h8 : 8 ≤ i
      · have := ww (i - 8) (by omega)
        rw [show 5632 + 64 + 8 * (i - 8) = 5632 + 8 * i by omega, show e % 4 * 144 + 64 + 8 * (i - 8) = 8 * (e % 4 * 18 + i) by omega] at this
        rw [this, kv _ (by omega)]
      · rw [uw.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
        have := wv i (by omega)
        rw [Nat.add_zero, Nat.add_zero, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega] at this
        exact this
end

section
variable {base : Addr}

/-- The digit's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table) s fun t => (t.gpr .rdx = s.syms "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table
  xrun [hb]
  have e : (BitVec.ofNat 64 j).toNat * (BitVec.setWidth 64 (9216 : BitVec 32)).toNat = 9216 * j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]; rfl
  rw [e]
  rfl
end

section
variable {base T : Addr}

/-- The tables: entry `e` of table `j` is `xy j e`. -/
structure Tab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P521_COMB" = T
  rd : InRegions (s.rd ++ s.wr) T 691200
  far : Far base T 691200
  val : ∀ j < 75, ∀ e < 64, (wordsVal s.mem T (9216 * j + 144 * e) 9 < p ∧ wordsVal s.mem T (9216 * j + 144 * e + 72) 9 < p) ∧
    xy j e = (toM p (2 ^ (64 * 9)) (wordsVal s.mem T (9216 * j + 144 * e) 9), toM p (2 ^ (64 * 9)) (wordsVal s.mem T (9216 * j + 144 * e + 72) 9))

theorem Tab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : Tab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 691200) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem Tab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : Tab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    (hs : t.syms = s.syms) : Tab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- The accumulator's elements. -/
def cS : List Ent := [⟨147, 0, 1⟩, ⟨147, 1, 1⟩, ⟨147, 2, 2⟩, ⟨147, 3, 4⟩, ⟨158, 2, 3⟩, ⟨158, 3, 5⟩]

def svO : List Out := ((List.range 6).map fun i => ⟨(cS.getD i .zero).b, (cS.getD i .zero).k, t1 (4 + i)⟩) ++ [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem sv_chk : linChk par0 11 (one4 ++ cS) svO ((List.range 11).map fun i => sts 11 SLOTS Impl.Fe48.X86_64.SE i i) = some () := by decide +kernel
theorem sv_le : LeK (outK (one4 ++ cS) svO) cK := by decide +kernel

/-- What the loop writes. -/
def cW : List (Nat × Nat) := [(3328, 1952), (5632, 144), (5952, 576)]

/-- What the loop's code keeps. -/
structure CK (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base cW s.mem t.mem

theorem CK.trans {rs : List Reg} {s t u : State} (h : CK base rs s t) (h' : CK base rs t u) : CK base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem CK.mono {rs rs' : List Reg} {s t : State} (h : CK base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : CK base rs' s t := ⟨h.keep.mono hr, h.unch⟩

theorem CK.regs {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : CK base rs s t := ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem CK.vs {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par0 s t) : CK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

/-- What the blocks need. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KAt base 5312 s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 5312

theorem CR.ck {rs : List Reg} {s t : State} (h : CR base s) (k : CK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide) (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctxG_ok h.scr h.r10 (cst := kwLit) (by decide) h.kok

theorem cS_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 5280 ≤ w.1) {x : Nat → Fin p} (h : Holds 0 11 s cS x) : Holds 0 11 t cS x :=
  holds_un 3328 5280 hs ht hU (fun w hw => Or.inl (hW w hw)) (by decide) h

theorem save_ok {s : State} (hc : CR base s) {b : Bool} (h9 : s.gpr .r9 = sg b) {x y : Fin p} (hE : EntR x y s) {A : J3 p} {R P : Fin p} {x₀ y₀ : Fin p}
    (hA : Holds 0 11 s cS (cX A R P x₀ y₀)) : WP isa (.block saveE) s fun t => CK base [] s t ∧ Holds 0 11 t cK (cX A R P x (sgn b y)) := by
  unfold saveE
  rw [WP.block_append_iff]
  refine WP.mono (sign_ok h9 hE) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
  have la : CK base [] s a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
  have ra := hc.ck la (by decide)
  have Aa : Holds 0 11 a cS (cX A R P x₀ y₀) := cS_un hc.scr.rdi ra.scr.rdi (W := []) (by rw [am]; exact Unch.refl _ _ _) (by simp) hA
  refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) ra.ctx (holds_app Ea Aa) sv_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  refine ⟨la.trans (.vs ra.scr.rdi (r.vs ra.ctx.small)), holds_le ht sv_le fun i hi => ?_⟩
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact one_term _ _

/-- What `point` has done when it stores the entry. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (s g : State) : Prop where
  ck : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s g
  unch : Unch base [(5632, 144), (5952, 576)] s.mem g.mem
  r9 : g.gpr .r9 = sg (decide (bcar 7 k (j + 1) = 1))
  r12 : g.gpr .r12 = sg (decide (bmag 7 k j = 0))
  ent : EntR (xy j (ei k j)).1 (xy j (ei k j)).2 g

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) {Q : State → Prop} (hQ : ∀ g, PG base xy k j s g → WP isa (.block saveE) g Q) :
    WP isa Impl.Fe48.X86_64.P521.Comb.point s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have he := ei_lt k j
  unfold Impl.Fe48.X86_64.P521.Comb.point
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (booth_ok hs (N := 10) (by decide) (by omega) hj hb hN) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  refine WP.mono_syms (index_ok (bmag_le (by decide) k j) a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  refine WP.mono (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ => ?_
  have k0 : KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  refine WP.seq (WP.mono (select_ok hc' he (by rw [kc.gpr _ (by decide)]; exact b8) cd (sub_in (by rw [k0.rd, k0.wr]; rw [sb, sa, hT.sym]; exact hT.rd) (by omega))
    fun i hi => by rw [sb, sa, hT.sym, Offset.add_add]; exact hT.far _ (by omega)) fun d ⟨kd, ud, wd⟩ => ?_)
  rw [sb, sa, hT.sym, m0] at wd
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 5632 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 5632 := by decide
    xrun [i1]
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s f :=
    ⟨(k0.trans (kd.mono (by decide))).trans (kf.mono (by decide)), by rw [fm, ← m0]; exact ud.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 5632 := by rw [fd, hd.rdi]
  have wd' : ∀ i < 18, word f.mem (f.gpr .rdx) (8 * i) = word s.mem T (9216 * j + 144 * ei k j + 8 * i) := fun i hi => by
    have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal f.mem (f.gpr .rdx) (8 * o) 9 = wordsVal s.mem T (9216 * j + 144 * ei k j + 8 * o) 9 :=
    words_eq 9 _ _ fun i hi => by
      have := wd' (o + i) (by omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
  have tv := hT.val j hj _ he
  rw [WP.block_append_iff]
  have w0 : wordsVal f.mem (f.gpr .rdx) 0 9 = _ := wv 0 (Or.inl rfl)
  have w1 : wordsVal f.mem (f.gpr .rdx) 72 9 = _ := wv 9 (Or.inr rfl)
  refine WP.mono (gEnt_ok (by decide) hf.scr hf.r10 hf.kok (by rw [w0]; exact Nat.lt_trans tv.1.1 p_lt) (by rw [w1]; exact Nat.lt_trans tv.1.2 p_lt) fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, He⟩ => ?_
  rw [w0, w1] at He
  have lg : CK base [] f g := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  have hg := hf.ck lg (by decide)
  have k9 : g.gpr .r9 = sg (decide (bcar 7 k (j + 1) = 1)) := by
    rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  refine hQ g ⟨k1.trans (lg.mono (by simp)), by rw [gm, fm, ← m0]; exact ud, k9, ?_, ?_⟩
  · rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12
  · rw [tv.2]; exact He

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 11 s cS (cX A R P x₀ y₀)) :
    WP isa Impl.Fe48.X86_64.P521.Comb.point s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧ t.gpr .r12 = sg (decide (bmag 7 k j = 0)) ∧
      Holds 0 11 t cK (cX A R P (xy j (ei k j)).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2)) :=
  pointG_ok hc hT hj hb hN fun _ h => by
    have hg := hc.ck h.ck (by decide)
    exact WP.mono (save_ok hg h.r9 h.ent (cS_un hc.scr.rdi hg.scr.rdi h.unch (by decide) hA)) fun t ⟨lt, Ht⟩ =>
      ⟨h.ck.trans (lt.mono (by simp)), (lt.keep.gpr _ (by decide)).trans h.r12, Ht⟩

/-- The entry's elements. -/
def eK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 1⟩, ⟨136, 2, 1⟩]
def s0O : List Out := [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩, ⟨136, 2, t1 2⟩]
theorem s0_chk : linChk par0 11 one4 s0O ((List.range 11).map fun i => sts 11 SLOTS Impl.Fe48.X86_64.SE i i) = some () := by decide +kernel
theorem s0_le : LeK (outK one4 s0O) eK := by decide +kernel

theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) :
    WP isa Impl.Fe48.X86_64.P521.Comb.point s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧
      Holds 0 11 t eK (eX (xy j (ei k j)).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2)) :=
  pointG_ok hc hT hj hb hN fun g h => by
    have hg := hc.ck h.ck (by decide)
    unfold saveE
    rw [WP.block_append_iff]
    refine WP.mono (sign_ok h.r9 h.ent) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
    have la : CK base [] g a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
    have ra := hg.ck la (by decide)
    refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) ra.ctx Ea s0_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
    refine ⟨(h.ck.trans (la.mono (by simp))).trans ((CK.vs (rs := []) ra.scr.rdi (r.vs ra.ctx.small)).mono (by simp)), holds_le ht s0_le fun i hi => ?_⟩
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> exact one_term _ _
end

section
variable {base T : Addr}

/-- The mask that keeps the accumulator. -/
def Mk (base : Addr) (z : Bool) (m : Mem) : Prop := ∀ i < 4, Mont.word m base (5552 + 8 * i) = sg z

theorem Mk.ctx {s : State} (hc : CR base s) {z : Bool} (h : Mk base z s.mem) : Ctx (kPar par0 z) s :=
  ctxG_ok hc.scr hc.r10 (cst := kwLit ++ List.replicate 4 (if z then 2 ^ 64 - 1 else 0)) (by cases z <;> decide) fun i hi => by
    have hi : i < 34 := by cases z <;> exact hi
    by_cases h3 : i < 30
    · rw [hc.kok i h3]
      exact congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h3])
    · have e := h (i - 30) (by omega)
      rw [show 5552 + 8 * (i - 30) = 5312 + 8 * i by omega] at e
      rw [e]
      clear e h
      rcases (by omega : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33) with rfl | rfl | rfl | rfl <;> cases z <;> decide

/-- What the loop writes. -/
def lpW : List (Nat × Nat) := (5552, 32) :: cW

def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- The loop's invariant before digit `i + 1`, for a scalar that is valid if `V`. -/
structure LI (V : Prop) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k : Nat) (s : State) (i : Nat) (t : State) : Prop where
  rdy : CR base t
  tab : Tab base T xy t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  dg : wordsVal t.mem base 5824 10 = 2 ^ 64 * k
  keep : KeepRegs lpR s t
  unch : Unch base lpW s.mem t.mem
  acc : ∃ (z : Bool) (A : J3 p) (R P x y : Fin p), Holds 0 11 t cK (cX A R P x y) ∧ (i < 75 → t.gpr .r12 = sg z ∧ (V → Sum Cv k (i + 1) z A R P)) ∧
    (i = 75 → V → InvJ Cv A.X A.Y A.Z (zmul (bpart 7 k 75) (G Cv)))
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {k : Nat}

theorem cK_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 5280 ≤ w.1) {x : Nat → Fin p} (h : Holds 0 11 s cK x) : Holds 0 11 t cK x :=
  holds_un 3328 5280 hs ht hU (fun w hw => Or.inl (hW w hw)) (by decide) h

theorem cK_cS {t : State} {A : J3 p} {R P x y : Fin p} (h : Holds 0 11 t cK (cX A R P x y)) : Holds 0 11 t cS (cX A R P x y) :=
  holds_le h (by decide) fun i _ => rfl

/-- The next digit's entry, if there is one. -/
theorem next_ok {s : State} (hc : CR base s) (hT : Tab base T xy s) {i : Nat} (hi : i + 1 ≤ 75) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1))
    (hz : s.zf = some (decide (i + 1 = 75))) (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 11 s cK (cX A R P x₀ y₀)) :
    WP isa (.ite .e (.block []) Impl.Fe48.X86_64.P521.Comb.point) s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧
      ∃ x y, Holds 0 11 t cK (cX A R P x y) ∧ (i + 1 < 75 → t.gpr .r12 = sg (decide (bmag 7 k (i + 1) = 0)) ∧
        x = (xy (i + 1) (ei k (i + 1))).1 ∧ y = sgn (decide (bcar 7 k (i + 1 + 1) = 1)) (xy (i + 1) (ei k (i + 1))).2) := by
  refine WP.ite (decide (i + 1 = 75)) hz (fun h => ?_) fun h => ?_
  · exact WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, _, _, hA, fun h' => absurd (of_decide_eq_true h) (by omega)⟩
  · have h := of_decide_eq_false h
    exact WP.mono (point_ok hc hT (by omega) hb hN (cK_cS hA)) fun t ⟨kt, t12, Ht⟩ => ⟨kt, _, _, Ht, fun _ => ⟨t12, rfl, rfl⟩⟩

theorem cmp_ok (s : State) {i : Nat} (hi : i ≤ 75) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm 75)]) s fun t => (t.zf = some (decide (i = 75)) ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (75 : BitVec 32) = BitVec.ofNat 64 75 := by decide
  have e : ∀ i < 76, (BitVec.ofNat 64 i - BitVec.ofNat 64 75 == 0) = decide (i = 75) := by decide
  xrun [hb, e6, e i (by omega)]

theorem step_ok {V : Prop} (H : V → Hyp Cv 75 (2 ^ 521) xy k) {s t : State} {i : Nat} (hi : i < 75) (I : LI V base T xy k s i t) :
    WP isa Impl.Fe48.X86_64.P521.Comb.step.inline t fun u => LI V base T xy k s (i + 1) u ∧ u.zf = some (decide (i + 1 = 75)) := by
  have e0 : Impl.Fe48.X86_64.P521.Comb.step.inline = .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 75)] : List Instr)))
    (.seq (.ite .e (.block []) Impl.Fe48.X86_64.P521.Comb.point) (.seq (madd 11 SLOTS mul4).inline (.block [.alu .cmp .rbx (.imm 75)]))) := rfl
  obtain ⟨z, A, R, P, x, y, HA, hz, _⟩ := I.acc
  obtain ⟨h12, hS⟩ := hz hi
  have hs := I.rdy.scr
  have nw := hs.nowrap
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (put_ok hs (by decide) I.rdy.r10 4 (Nat.le_refl _)) fun a ⟨ka, ua, wa⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := 75) hi (by decide) (by rw [ka.gpr _ (by decide)]; exact I.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kb : KeepRegs [.rbx] a b := ⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩
  have kab : KeepRegs [.rbx] t b := (ka.mono (by decide)).trans kb
  have ub : Unch base [(5552, 32)] t.mem b.mem := by rw [bm]; exact ua
  have hb : CR base b := ⟨hs.of_keepRegs kab (by decide), I.rdy.kok.unch ub (by decide) (by decide), (kab.gpr _ (by decide)).trans I.rdy.r10⟩
  have Tb := I.tab.next kab ub (by decide) (sb.trans sa)
  have mb : Mk base z b.mem := fun i hi => by rw [bm, wa i hi, h12]
  have db : wordsVal b.mem base 5824 10 = 2 ^ 64 * k := by rw [ub.wordsVal (by decide) (by omega)]; exact I.dg
  have Hb := cK_un hs.rdi hb.scr.rdi ub (by decide) HA
  refine WP.seq (WP.mono_syms (next_ok hb Tb hi bb bz db Hb) fun c ⟨kc, x', y', Hc, hc⟩ sc => ?_)
  have rc := hb.ck kc (by decide)
  have mc : Mk base z c.mem := fun i hi => by rw [kc.unch.word (by simp [cW]; omega) (by omega)]; exact mb i hi
  refine WP.seq (WP.mono_syms (madd_ok mok rfl (mc.ctx rc) Hc rfl) fun d ⟨vd, x'', y'', Hd⟩ sd => ?_)
  rw [Fin.mul_one, Fin.mul_one] at Hd
  have kd : CK base [] c d := .vs rc.scr.rdi vd
  have rd := rc.ck kd (by decide)
  have kbd := kc.trans (kd.mono (by simp))
  have db' : d.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [kbd.keep.gpr _ (by decide)]; exact bb
  refine WP.mono_syms (cmp_ok d hi db') fun e ⟨⟨ez, eb, em⟩, ke⟩ se sy => ?_
  have kbe : CK base lpR b e := (kbd.mono (by decide)).trans (.regs (ke.mono (by decide)) em)
  have re := hb.ck kbe (by decide)
  refine ⟨⟨re, Tb.next kbe.keep kbe.unch (by decide) (se.trans (sd.trans sc)), eb, ?_, (I.keep.trans (kab.mono (by decide))).trans kbe.keep, ?_, decide (bmag 7 k (i + 1) = 0), _, _, _, x'', y'',
    cK_un rd.scr.rdi re.scr.rdi (W := []) (by rw [em]; exact Unch.refl _ _ _) (by simp) Hd, fun h => ?_, fun h => ?_⟩, ez⟩
  · rw [kbe.unch.wordsVal (by decide) (by omega)]; exact db
  · exact ((I.unch.trans ub).trans kbe.unch).mono (by decide)
  · obtain ⟨c12, hx, hy⟩ := hc h
    refine ⟨by rw [ke.gpr _ (by decide), kd.keep.gpr _ (by decide)]; exact c12, fun v => ?_⟩
    rw [hx, hy]
    exact (H v).next h (hS v)
  · rw [← h]; exact hS
end

section
variable {base T : Addr}

def seK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 1⟩, ⟨136, 3, 1⟩]
def seX (x y : Fin p) (i : Nat) : Fin p := match i with | 0 => x | 1 => y | _ => 1
def seO : List Out := [⟨147, 0, t1 2⟩, ⟨147, 1, t1 2⟩, ⟨147, 2, t1 1⟩, ⟨147, 3, t1 0⟩, ⟨158, 2, t1 1⟩, ⟨158, 3, t1 0⟩, ⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem se_chk : linChk par0 11 seK seO (limbs 11 [] fun i => [ldc i SE i, prm i i 3 3 1 0, stc SA i i, stc SB i i]) = some () := by decide +kernel
theorem se_le : LeK (outK seK seO) cK := by decide +kernel

theorem set_ok {s : State} (hc : CR base s) {x y : Fin p} (hE : Holds 0 11 s eK (eX x y)) :
    WP isa (.block Impl.Fe48.X86_64.P521.Comb.set) s fun t => CK base [.rax, .r12] s t ∧ t.gpr .r12 = sg true ∧ Holds 0 11 t cK (cX ⟨x, y, 1⟩ y x x y) := by
  have hn := hc.scr.nowrap
  unfold Impl.Fe48.X86_64.P521.Comb.set
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hc.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa ax 10 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (one_ok sb) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((3352, 8) :: (List.range 10).map fun i => (3352 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have hW : ∀ w ∈ ((3352, 8) :: (List.range 10).map fun i => (3352 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 3328 ≤ w.1 ∧ w.1 + w.2 ≤ 3680 := by decide
  have kl (l : Nat) (hl : l < 3) {z : Fin p} (h' : Hd 0 11 s ⟨136, l, 1⟩ z) : Hd 0 11 c ⟨136, l, 1⟩ z :=
    hd_unch hc.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 136), (by decide : 136 + 11 ≤ 2 ^ 20), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 11 c seK (seX x y) := by
    intro i hi
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact kl 0 (by decide) (hE 0 (by decide))
    · exact kl 1 (by decide) (hE 1 (by decide))
    · exact (ment_hd sc'.rdi (by decide)).2 (ment_one c3 fun i hi => by rw [Uc.word (by simp; omega) (by omega)]; exact zb i hi)
  have lc : CK base [.rax, .r12] s c := ⟨((ka.trans (kb.mono (by simp))).trans kc).mono (by decide), U.cover fun w hw => ⟨_, List.mem_cons_self, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := hc.ck lc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) rc.ctx Hc se_chk) fun f ⟨⟨_, r⟩, hf⟩ => ?_
  have lf : CK base [] c f := .vs rc.scr.rdi (r.vs rc.ctx.small)
  refine WP.mono (ones_ok f) fun t ⟨⟨t12, tm⟩, kt⟩ => ⟨(lc.trans (lf.mono (by simp))).trans (.regs (kt.mono (by decide)) tm), t12, ?_⟩
  have rf := rc.ck lf (by decide)
  refine cK_un rf.scr.rdi ((kt.gpr _ (by decide)).trans rf.scr.rdi) (W := []) (by rw [tm]; exact Unch.refl _ _ _) (by simp) (holds_le hf se_le fun i hi => ?_)
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine (one_term _ _).trans ?_ <;> simp [Fe48.X86_64.Comb.cX, seX, Fin.one_mul]
end

section
variable {base T : Addr}

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1704, 72), (5312, 272), (5824, 80)]

theorem zero_ok {s : State} (hs : Scr s base 8192) : WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax]) s fun t =>
    (Mont.word t.mem base 5824 = 0 ∧ Unch base [(5824, 8)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc KD) = t.gpr .rdi + BitVec.ofNat 64 5824 := ea_sc t _
  have w := in_wr hs (d := 5824) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, hdi, w]
  exact ⟨word_writeW_self .., (writeW_outside s.mem base _ (by omega)).unch⟩

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 5312 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 KC).signExtend 64 = BitVec.ofNat 64 5312 := by decide
  xrun [i1]

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P521.Comb.init) s fun t => CR base t ∧ t.gpr .rbx = 0 ∧
    KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∃ k', wordsVal t.mem base 5824 10 = 2 ^ 64 * k' ∧ (0 < wordsVal s.mem base 2296 9 → wordsVal s.mem base 2296 9 < Spec.P521.curve.n → Od Spec.P521.curve.n (wordsVal s.mem base 2296 9) k') := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P521.Comb.init
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 9 ha (o := 5832) (a := 2296) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.X86_64.oddScalar_ok hb (n := 9) (nv := Spec.P521.curve.n) (k := 5832) (t := 1704) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) fun c ⟨⟨tv, ht, he, cv⟩, kc, Uc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [bv] at he cv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 34) (o := 5312) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hc.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans ((kd.mono (by decide)).trans (ke.mono (by decide)))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kat_of dv, by rw [e10, hd.rdi]⟩, eb, K, ?_, if wordsVal s.mem base 2296 9 % 2 = 1 then wordsVal s.mem base 2296 9 else tv, ?_, fun h0 h1 => ?_⟩
  · rw [em]; exact ((Ua.trans Ob.unch).trans (Uc.trans Ud)).cover (by decide)
  · have z : Mont.word e.mem base 5824 = 0 := by rw [em, Ud.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    rw [wordsVal, z, em, Ud.wordsVal (by decide) (by omega), cv]
    exact Nat.zero_add _
  · unfold Od
    split
    · rfl
    · rcases he with he | he <;> omega
end

section
variable {base T : Addr}

theorem ou_run : Run par0 11 11 [(4736, 544)] cK (ouB 11 SLOTS) one4 := by decide +kernel

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(1072, 288), (1992, 144), (2224, 72), (3328, 1952)]

theorem conv_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A : J3 p} {R P x y : Fin p} (hA : Holds 0 11 s cK (cX A R P x y)) :
    WP isa (.seq (.block (out 11 SLOTS)) (.seq (.block (car2I ++ mulI)) (toW M).inline)) s fun t => Fr base oW s t ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      tm base t.mem 1072 = 2 * (A.X * (A.Z * A.Z * A.Z)) ∧ tm base t.mem 1144 = 2 * (A.Y * (A.Z * A.Z)) ∧ tm base t.mem 1216 = 2 * (A.Z * A.Z * (A.Z * A.Z * A.Z)) := by
  obtain ⟨o0, o1, o2⟩ := ouX 11 SLOTS 1 A R P x y
  rw [Fin.mul_one] at o0 o1 o2
  rw [Fin.mul_one] at o2
  have h1 : WP isa (seqC (carI ++ sqrI) (car2I ++ mulI) (ouB 11 SLOTS)) s _ := run_ok pts.fld0 (by decide) ou_run hc.ctx hA (fun _ _ => rfl)
  refine WP.seq (WP.mono (WP.seq_iff.1 h1) fun a ha => WP.seq (WP.mono ha fun b ⟨vb, _, Hb⟩ => ?_))
  have lb : CK base [] s b := .vs hc.scr.rdi vb
  have rb := hc.ck lb (by decide)
  have Fb : Fr base oW s b := (Fr.refl hc.scr).next (rs := []) lb.keep (by decide) (by have := vb.mem; rw [hc.scr.rdi] at this; exact this) (W' := [(3328, 1952)]) (by simp [oW])
  refine WP.mono (toW_ok h rb.scr (hM.unch Fb.unch (by rw [h.n, h.mo]; decide) hc.scr.nowrap) (rb.ctx.zs (by decide) (by decide)) (by decide) Hb) fun t ⟨Ft, Mt, lt, x0, x1, x2⟩ => ?_
  exact ⟨Fb.fr Ft (by decide), Mt, lt, by rw [x0, o0], by rw [x1, o1], by rw [x2, o2]⟩
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (3328, 1952), (5312, 272), (5632, 144), (5824, 80), (5952, 576)]

/-- The sign of `Y`. -/
theorem sign_ok' {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 280 9 = 0)
    (hy : wordsVal s.mem base 1144 9 < p) :
    WP isa (.block (Impl.Mont.X86_64.sub M S1 280 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 9 RY RY S1)) s fun t => Fr base [(1144, 72), (1704, 72), (4024, 72)] s t ∧
      wordsVal t.mem base 1144 9 < p ∧ tm base t.mem 1144 = if wordsVal s.mem base 2296 9 % 2 = 1 then tm base s.mem 1144 else - tm base s.mem 1144 := by
  have hn := hs.nowrap
  have h9 := h.n
  have hp : 0 < p := Nat.zero_lt_of_lt hy
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sub_ok hs hM (o := 1704) (a := 280) (b := 1144) (by rw [h9]; decide) (by rw [h9]; decide) (by rw [h9]; decide) (by rw [h9, h.tmp]; decide) (by rw [h9, h.tmp]; decide)
    (by rw [h9, h.tmp]; decide) (by rw [h9, h.mo]; decide) (by rw [h9, hz]; exact hp) (by rw [h9]; exact hy)) fun a ⟨ka, va⟩ => ?_
  rw [h9, hz] at va
  have Ua : Unch base [(1704, 72), (4024, 72)] s.mem a.mem := fun x hx => ka.mem x (by rw [h9]; exact hx (1704, 72) (by simp)) (by rw [h9, h.tmp]; exact hx (4024, 72) (by simp))
  have Ka : KeepRegs (clob 9) s a := ⟨fun r hr => ka.gpr r (by rw [h9]; exact hr), ka.rd, ka.wr⟩
  have ha := hs.of_keepRegs Ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (parityMask_ok ha (x := 2296) (by decide)) fun b ⟨bx, kb⟩ => ?_
  have hb := ha.of_keeps kb (by decide)
  have bm : b.mem = a.mem := kb.2.1
  rw [Ua.word (by decide) (by omega)] at bx
  rw [show decide ((Mont.word s.mem base 2296).toNat % 2 = 0) = decide (wordsVal s.mem base 2296 9 % 2 = 0) by rw [← wordsVal_mod_two _ _ _ 9 (by decide)]] at bx
  refine WP.mono (VG.Proof.Weierstrass.X86_64.sel_ok (decide (wordsVal s.mem base 2296 9 % 2 = 0)) 9 hb bx (o := 1144) (a := 1144) (b := 1704) (by decide) (by decide) (by decide) (by decide) (by decide)) fun t ⟨tv, kt, Ot⟩ => ?_
  rw [bm, va, Ua.wordsVal (d := 1144) (by decide) (by omega)] at tv
  refine ⟨((((Fr.refl hs).next (Ka.mono (by decide)) (rs := invClob 9 |>.erase .rdi) (by decide) Ua (by simp)).regs (Keeps.regs kb) (by decide) bm).next kt (by decide) Ot.unch (by simp)), ?_, ?_⟩
  · rw [tv]; split
    · exact Nat.mod_lt _ hp
    · exact hy
  · unfold tm
    rw [tv]
    by_cases h1 : wordsVal s.mem base 2296 9 % 2 = 1
    · rw [decide_eq_false (by omega), ite_eq_left h1]; rfl
    · rw [decide_eq_true (by omega), ite_eq_right h1]
      show toM p _ ((0 + p - _) % p) = _
      rw [toM_sub (by omega), toM_zero]
      exact z_sub _

theorem n_lt : Cv.n < 2 ^ 521 := by decide +kernel

/-- What the loop starts with, and then ends with. -/
structure St (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k k' i : Nat) (s t : State) : Prop where
  od : 0 < k → k < Cv.n → Od Cv.n k k'
  inv : ∃ a, KeepRegs (powClob 9) s a ∧ Unch base iW s.mem a.mem ∧ LI (0 < k ∧ k < Cv.n) base T xy k' a i t

theorem start_ok {s : State} (hs : Scr s base 8192) (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp Cv 75 (2 ^ 521) xy k') {k : Nat} (hk : wordsVal s.mem base 2296 9 = k)
    {c : Prog isa} {Q : State → Prop} (hQ : ∀ k' t, St base T xy k k' 0 s t → WP isa c t Q) :
    WP isa (.seq (.block Impl.Fe48.X86_64.P521.Comb.init) (.seq Impl.Fe48.X86_64.P521.Comb.point (.seq (.block Impl.Fe48.X86_64.P521.Comb.set) c))) s Q := by
  have nw := hs.nowrap
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, ab, ka, Ua, k', dk, hk'⟩ sa => ?_)
  rw [hk] at hk'
  have Ta := hT.next ka Ua (by decide) sa
  refine WP.seq (WP.mono_syms (point0_ok ra Ta (j := 0) (by decide) ab dk) fun b ⟨kb, Hb⟩ sb => ?_)
  have rb := ra.ck kb (by decide)
  refine WP.seq (WP.mono_syms (set_ok rb Hb) fun c ⟨kc, c12, Hc⟩ sc => ?_)
  have rc := rb.ck kc (by decide)
  have kac : CK base lpR a c := (kb.mono (by decide)).trans (kc.mono (by decide))
  refine hQ k' c ⟨hk', a, ka.mono (by decide), Ua, rc, Ta.next kac.keep kac.unch (by decide) (sc.trans sb), by rw [kc.keep.gpr _ (by decide), kb.keep.gpr _ (by decide)]; exact ab,
    (kac.unch.wordsVal (by decide) (by omega)).trans dk, kac.keep, kac.unch.mono (by decide), true, _, _, _, _, _, Hc, fun _ => ⟨c12, fun v => ?_⟩, fun h => absurd h (by decide)⟩
  have V := (hk' v.1 v.2).odd (by decide) v
  exact (H k' V.1 (Nat.lt_trans V.2 n_lt)).fst

theorem loop_ok (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp Cv 75 (2 ^ 521) xy k') {k k' : Nat} {s t : State} (h : St base T xy k k' 0 s t) :
    WP isa (.loop Impl.Fe48.X86_64.P521.Comb.step.inline .ne) t fun u => St base T xy k k' 75 s u := by
  obtain ⟨a, ka, Ua, I⟩ := h.inv
  have HV (v : 0 < k ∧ k < Cv.n) : Hyp Cv 75 (2 ^ 521) xy k' := by
    have V := (h.od v.1 v.2).odd (by decide) v
    exact H k' V.1 (Nat.lt_trans V.2 n_lt)
  exact WP.mono (countLoop_ok (Q := fun t => LI (0 < k ∧ k < Cv.n) base T xy k' a 75 t) (Inv := fun r t => LI (0 < k ∧ k < Cv.n) base T xy k' a (75 - r) t) (n := 75)
    (fun r t h1 h2 hi => WP.mono (step_ok HV (by omega) hi) fun u ⟨hu, zu⟩ => ⟨by rw [show 75 - (r - 1) = 75 - r + 1 by omega]; exact hu, by
      rw [zu]; exact congrArg some (decide_eq_decide.2 (by omega))⟩) (fun _ h => h) (by decide) I) fun u hu => ⟨h.od, a, ka, Ua, hu⟩

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 280 9 = 0)
    (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp Cv 75 (2 ^ 521) xy k') (h2 : (2 : Fe Cv) ≠ 0) {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (comb M).inline s fun t => KeepRegs (powClob 9) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have e0 : (comb M).inline = .seq (.block Impl.Fe48.X86_64.P521.Comb.init) (.seq Impl.Fe48.X86_64.P521.Comb.point (.seq (.block Impl.Fe48.X86_64.P521.Comb.set)
    (.seq (.loop Impl.Fe48.X86_64.P521.Comb.step.inline .ne) (.seq (.block (out 11 SLOTS)) (.seq (.block (car2I ++ mulI)) (.seq (toW M).inline
      (.block (Impl.Mont.X86_64.sub M S1 280 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 9 RY RY S1)))))))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine start_ok hs hT H hk fun k' c Sc => WP.seq (WP.mono (loop_ok H Sc) fun d Sd => ?_)
  obtain ⟨a, ka, Ua, Id⟩ := Sd.inv
  obtain ⟨z, A, R, P, x, y, HA, _, hA⟩ := Id.acc
  have hA := hA rfl
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Id.unch).cover (by decide)
  have kad : KeepRegs (powClob 9) s d := ka.trans (Id.keep.mono (by decide))
  have v (o : Nat) (ho : o = 280 ∨ o = 2296) : wordsVal d.mem base o 9 = wordsVal s.mem base o 9 := Uad.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (WP.seq_iff.1 (conv_ok h Id.rdy (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) HA)) fun _ h' => WP.seq (WP.mono (WP.seq_iff.1 h') fun _ h' => WP.seq (WP.mono h'
    fun e ⟨Fe, Me, le, ex, ey, ez⟩ => ?_)))
  have w (o : Nat) (ho : o = 280 ∨ o = 2296) : wordsVal e.mem base o 9 = wordsVal s.mem base o 9 := (Fe.val (by rcases ho with rfl | rfl <;> decide) (by omega)).trans (v o ho)
  refine WP.mono (sign_ok' h Fe.scr Me ((w 280 (by simp)).trans hz) (le _ (by simp))) fun t ⟨Ft, lt, ty⟩ => ?_
  rw [w 2296 (by simp), hk] at ty
  have Ut : Unch base fW s.mem t.mem := ((Uad.trans Fe.unch).trans Ft.unch).cover (by decide)
  have tv (o : Nat) (ho : o = 1072 ∨ o = 1216) : wordsVal t.mem base o 9 = wordsVal e.mem base o 9 := Ft.val (by rcases ho with rfl | rfl <;> decide) (by omega)
  have te (o : Nat) (ho : o = 1072 ∨ o = 1216) : tm base t.mem o = tm base e.mem o := by unfold tm; rw [tv o ho]
  refine ⟨kad.trans ((Fe.keep.trans Ft.keep).mono (by decide)), Ut, hM.unch Ut (by rw [h.n, h.mo]; decide) nw, ?_, fun h0 h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [tv _ (by simp)]; exact le _ (by simp), lt, by rw [tv _ (by simp)]; exact le _ (by simp)⟩
  · have V := (Sd.od h0 h1).odd (by decide) ⟨h0, h1⟩
    exact res_rep (H k' V.1 (Nat.lt_trans V.2 n_lt)) h2 (by decide) h0 h1 (Sd.od h0 h1) (hA ⟨h0, h1⟩) ((te _ (by simp)).trans ex) ey ((te _ (by simp)).trans ez) ty
end

end VG.Proof.Fe48.X86_64.P521.Comb
