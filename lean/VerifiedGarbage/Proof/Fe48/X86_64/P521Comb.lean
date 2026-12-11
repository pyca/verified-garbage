module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Mont.WordsCanonical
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
open VG.Proof.Fe48.X86_64.Wide (Rd EntOk Sep RhoL RhoM pX eR En boothDig sX SumOk WideOk)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-- The layout of the working space (`Wide.lean`), and the checks of the code in it. -/
def geo : Wide.Geo := ⟨3328, 1952, 3328, 2560⟩
theorem mok : MaddOk par0 p 11 [(4736, 544)] 136 SLOTS (carI ++ sqrI) (car2I ++ mulI) where
  fld := pts.fld0
  len := rfl
  al := rfl
  run := by decide +kernel
  a4 k := by cases k <;> decide +kernel
  le k := by cases k <;> decide +kernel

theorem wok : WideOk par0 p 11 [(4736, 544)] geo 136 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) where
  ok := by constructor <;> decide
  madd := mok
  ctx hl hs h10 hk := ctxG_ok hs h10 (by have : geo.k = 2560 := rfl; omega) hk
  m1 := by kernel_rfl
  m2 := by kernel_rfl
  m3 := by kernel_rfl
  m4 := by kernel_rfl
  mz := by kernel_rfl
  q := by decide
  l := by decide

theorem sok : SumOk par0 11 136 [(4736, 544)] geo where
  pz := by rfl
  nar := by kernel_rfl
  ld := by decide +kernel
  le := by decide +kernel
  a := by decide +kernel
  b := by decide +kernel
theorem stok : Wide.StartOk par0 11 136 [(4736, 544)] geo where
  n1 := by kernel_rfl
  n2 := by kernel_rfl
  c1 := by decide +kernel
  l1 := by decide +kernel
  c2 := by decide +kernel
  l2 := by decide +kernel
  mul := by decide +kernel


section
variable {base : Addr}

/-- A column of the entry that the low bits choose. -/
theorem sel2_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 80) (hd : s.gpr .rdx = base + BitVec.ofNat 64 7232) (hM : Msk 10 6 e s) :
    WP isa (.block (tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(2880 + c, 64)] s.mem t.mem ∧ Msk 10 6 e t) ∧
      ∀ k < 8, word t.mem base (2880 + c + 8 * k) = word s.mem base (7232 + (e % 4 * 144 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 2880 + c) (e := e) (A := base + BitVec.ofNat 64 7232) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 2) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 3) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 64) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 9216) (hT : Far base T 9216) :
    WP isa select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(2880, 144), (7232, 576)] s.mem t.mem ∧
      ∀ i < 18, word t.mem base (2880 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
  unfold select
  refine WP.seq (WP.mono (rows_ok (a := 2) (c := 9) (d := 7232) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
  have ht := hs.of_keepRegs kt (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 7232 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E4).signExtend 64 = BitVec.ofNat 64 7232 := by decide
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
  · have key (i : Nat) (hi : i < 18) : word u.mem base (7232 + (e % 4 * 144 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
      rw [um, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega, vt _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 72) : word v.mem base (7232 + 8 * m) = word u.mem base (7232 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    have kw (m : Nat) (hm : m < 72) : word w.mem base (7232 + 8 * m) = word v.mem base (7232 + 8 * m) :=
      uw.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega]
    by_cases h : 10 ≤ i
    · have := wx (i - 10) (by omega)
      rw [show 2880 + 80 + 8 * (i - 10) = 2880 + 8 * i by omega, show e % 4 * 144 + 80 + 8 * (i - 10) = 8 * (e % 4 * 18 + i) by omega] at this
      rw [this, kw _ (by omega), kv _ (by omega)]
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      by_cases h8 : 8 ≤ i
      · have := ww (i - 8) (by omega)
        rw [show 2880 + 64 + 8 * (i - 8) = 2880 + 8 * i by omega, show e % 4 * 144 + 64 + 8 * (i - 8) = 8 * (e % 4 * 18 + i) by omega] at this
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

/-- The tables at the `static` `sym`, `J` of 64 entries: entry `e` of table `j` is `xy j e`. -/
structure TabS (sym : String) (J : Nat) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms sym = T
  rd : InRegions (s.rd ++ s.wr) T (9216 * J)
  far : Far base T (9216 * J)
  val : ∀ j < J, ∀ e < 64, (wordsVal s.mem T (9216 * j + 144 * e) 9 < p ∧ wordsVal s.mem T (9216 * j + 144 * e + 72) 9 < p) ∧
    xy j e = (toM p (2 ^ (64 * 9)) (wordsVal s.mem T (9216 * j + 144 * e) 9), toM p (2 ^ (64 * 9)) (wordsVal s.mem T (9216 * j + 144 * e + 72) 9))

/-- The comb's tables, `VG_P521_COMB`. -/
abbrev Tab := TabS "VG_P521_COMB" 75

theorem TabS.word {sym : String} {J : Nat} {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : TabS sym J base T xy s) {m : Mem} {W : List (Nat × Nat)}
    (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) {a n : Nat} (ha : a + 8 * n ≤ 9216 * J) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem TabS.next {sym : String} {J : Nat} {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : TabS sym J base T xy s) {rs : List Reg} (k : KeepRegs rs s t)
    {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hs : t.syms = s.syms) : TabS sym J base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩
/-- What the blocks need. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KAt base 2560 s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 2560

theorem CR.next {rs : List Reg} {s t : State} (h : CR base s) (k : KeepRegs rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 2800 ≤ w.1 ∨ w.1 + w.2 ≤ 2560) : CR base t :=
  ⟨h.scr.of_keepRegs k hr.1, h.kok.unch hU hW (by decide), (k.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctxG_ok h.scr h.r10 (cst := kwLit) (by decide) h.kok

theorem cr_iff {s : State} : CR base s ↔ Rd par0 geo base s := ⟨fun h => ⟨⟨h.scr, h.r10⟩, fun i hi => h.kok i hi⟩, fun h => ⟨h.scr, fun i hi => h.k i hi, h.r10⟩⟩

/-- What an entry writes. -/
def eW : List (Nat × Nat) := [(2880, 144), (7232, 576)]

/-- What making an entry needs. -/
structure Ent (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (K : Nat) (s : State) : Prop where
  tab : Tab base T xy s
  dg : wordsVal s.mem base 3024 10 = 2 ^ 64 * K

/-- The vector of the entry at `rdx`. -/
theorem entry_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) {j e : Nat} {m : Mem} {T : Addr}
    (tv : (wordsVal m T (9216 * j + 144 * e) 9 < p ∧ wordsVal m T (9216 * j + 144 * e + 72) 9 < p) ∧
      xy j e = (toM p (2 ^ (64 * 9)) (wordsVal m T (9216 * j + 144 * e) 9), toM p (2 ^ (64 * 9)) (wordsVal m T (9216 * j + 144 * e + 72) 9)))
    (hw : ∀ i < 18, word s.mem (s.gpr .rdx) (8 * i) = word m T (9216 * j + 144 * e + 8 * i)) {b : Bool} (h9 : s.gpr .r9 = sg b)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) : WP isa (.block (gEnt ++ signE)) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      ∃ x y, Holds 0 11 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ x * 1 = (xy j e).1 ∧ y * 1 = sgn b (xy j e).2 := by
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal s.mem (s.gpr .rdx) (8 * o) 9 = wordsVal m T (9216 * j + 144 * e + 8 * o) 9 :=
    words_eq 9 _ _ fun i hi => by
      have := hw (o + i) (by omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
  have w0 : wordsVal s.mem (s.gpr .rdx) 0 9 = wordsVal m T (9216 * j + 144 * e) 9 := wv 0 (Or.inl rfl)
  have w1 : wordsVal s.mem (s.gpr .rdx) 72 9 = wordsVal m T (9216 * j + 144 * e + 72) 9 := wv 9 (Or.inr rfl)
  rw [WP.block_append_iff]
  refine WP.mono (gEnt_ok (by decide) hc.scr hc.r10 hc.kok (by rw [w0]; exact Nat.lt_trans tv.1.1 p_lt) (by rw [w1]; exact Nat.lt_trans tv.1.2 p_lt) hr) fun a ⟨⟨ag, am, ar, aw⟩, He⟩ => ?_
  have hx := congrArg Prod.fst tv.2
  have hy := congrArg Prod.snd tv.2
  dsimp only at hx hy
  rw [w0, w1, ← hx, ← hy] at He
  refine WP.mono (sign_ok (b := b) (by rw [ag]; exact h9) He) fun t ⟨⟨tg, tm, tr, tw⟩, H⟩ => ?_
  refine ⟨⟨tg.trans ag, tm.trans am, tr.trans ar, tw.trans aw⟩, (xy j e).1, sgn b (xy j e).2, fun i hi => ?_, Fin.mul_one _, Fin.mul_one _⟩
  have hi : i < 2 := hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact H 0 (by decide)
  · exact H 1 (by decide)

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {K : Nat} {s : State} (hc : CR base s) (hI : Ent base T xy K s) {j : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa Impl.Fe48.X86_64.P521.Comb.point.inline s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧ t.gpr .r12 = sg (decide (bmag 7 K j = 0)) ∧
      ∃ x y, Holds 0 11 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ En (C := Cv) (boothDig K xy) 1 j x y := by
  have hs := hc.scr
  have hT := hI.tab
  have nw := hs.nowrap
  have he := ei_lt K j
  have e0 : Impl.Fe48.X86_64.P521.Comb.point.inline = .seq (.block (booth KD ++ index ++ table)) (.seq select
    (.block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ (gEnt ++ signE)))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (booth_ok hs (N := 10) (by decide) (by omega) hj hb hI.dg) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  refine WP.mono_syms (index_ok (bmag_le (by decide) K j) a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  refine WP.mono (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ => ?_
  have k0 : KeepRegs eR s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  refine WP.seq (WP.mono (select_ok hc' he (by rw [kc.gpr _ (by decide)]; exact b8) cd (sub_in (by rw [k0.rd, k0.wr]; rw [sb, sa, hT.sym]; exact hT.rd) (by omega))
    fun i hi => by rw [sb, sa, hT.sym, Offset.add_add]; exact hT.far _ (by omega)) fun d ⟨kd, ud, wd⟩ => ?_)
  rw [sb, sa, hT.sym, m0] at wd
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 2880 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 2880 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : KeepRegs eR s f := (k0.trans (kd.mono (by decide))).trans (kf.mono (by decide))
  have u1 : Unch base eW s.mem f.mem := by rw [fm, ← m0]; exact ud
  have hf := hc.next k1 (by decide) u1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 2880 := by rw [fd, hd.rdi]
  refine WP.mono (entry_ok hf (hT.val j hj _ he) (fun i hi => ?_) (b := decide (bcar 7 K (j + 1) = 1)) ?_ fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, x, y, H, hx, hy⟩ => ?_
  · have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  · rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  · exact ⟨⟨fun r hr => by rw [gg]; exact k1.gpr r hr, gr.trans k1.rd, gw.trans k1.wr⟩, by rw [gm]; exact u1, by rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12, x, y, H, hx, hy⟩

theorem ent_ok {xy : Nat → Nat → Fin p × Fin p} {K : Nat} : EntOk (C := Cv) par0 11 geo base Impl.Fe48.X86_64.P521.Comb.point.inline eW (Ent base T xy K) (2 * 37 + 1) (boothDig K xy) 1 where
  run _ _ hj r hI hb := point_ok (cr_iff.2 r) hI hj hb
  keep s t h k hU hs := ⟨h.tab.next k hU (by decide) hs, (hU.wordsVal (by decide) (by omega)).trans h.dg⟩
  sep := by unfold Wide.Sep; decide

/-- The first table's second entry, negated. -/
def two : List Instr :=
  ([.leaSym .rdx "VG_P521_COMB", .alu .add .rdx (.imm 144), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)] : List Instr) ++ (gEnt ++ signE)

theorem two_ok {xy : Nat → Nat → Fin p × Fin p} {K : Nat} {s : State} (hc : CR base s) (hI : Ent base T xy K s) : WP isa (.block two) s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧
    ∃ x y, Holds 0 11 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ x * 1 = (xy 0 1).1 ∧ y * 1 = -(xy 0 1).2 := by
  have hT := hI.tab
  have h1 : WP isa (.block [.leaSym .rdx "VG_P521_COMB", .alu .add .rdx (.imm 144), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)]) s fun t =>
      (t.gpr .rdx = s.syms "VG_P521_COMB" + BitVec.ofNat 64 144 ∧ t.gpr .r9 = sg true ∧ t.mem = s.mem) ∧ KeepRegs [.rdx, .r9] s t := by
    refine wpk _ ?_ rfl
    have i1 : (144 : BitVec 32).signExtend 64 = BitVec.ofNat 64 144 := by decide
    xrun [i1]
  unfold two
  rw [WP.block_append_iff]
  refine WP.mono h1 fun a ⟨⟨ad, a9, am⟩, ka⟩ => ?_
  have ha := hc.next ka (by decide) (W := []) (by rw [am]; exact Unch.refl _ _ _) (by simp)
  rw [hT.sym] at ad
  refine WP.mono (entry_ok ha (j := 0) (e := 1) (hT.val 0 (by decide) 1 (by decide)) (fun i hi => ?_) a9 fun o ho => ?_) fun t ⟨⟨tg, tm, tr, tw⟩, x, y, H, hx, hy⟩ =>
      ⟨⟨fun r hr => by rw [tg]; exact (ka.mono (by decide)).gpr r hr, tr.trans ka.rd, tw.trans ka.wr⟩, by rw [tm, am]; exact Unch.refl _ _ _, x, y, H, hx, hy⟩
  · rw [ad, am, Mont.word, off, Offset.add_add]
  · rw [ad, Offset.add_add, ka.rd, ka.wr]; exact sub_in hT.rd (by omega)
end

section
variable {base T : Addr}

/-- `1` in limbs. -/
def oneL (i : Nat) : Nat := if i = 0 then 1 else 0

theorem one_l : RhoL p 11 1 oneL := ⟨fun i _ => by unfold oneL; split <;> decide, by decide +kernel⟩

theorem one_of {m : Mem} (h : wordsVal m base 3104 11 = 1) : RhoM 11 3104 oneL base m := fun i hi => by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := 3104) hi, BitVec.toNat_ofNat]
  refine (congrArg (· / 2 ^ (64 * i) % 2 ^ 64) h).trans ?_
  exact (by decide +kernel : ∀ i < 11, 1 / 2 ^ (64 * i) % 2 ^ 64 = oneL i % 2 ^ 64) i hi

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1704, 72), (2560, 272), (3024, 80), (3104, 88)]

theorem zero_ok {s : State} (hs : Scr s base 8192) : WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax]) s fun t =>
    (Mont.word t.mem base 3024 = 0 ∧ Unch base [(3024, 8)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc KD) = t.gpr .rdi + BitVec.ofNat 64 3024 := ea_sc t _
  have w := in_wr hs (d := 3024) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, hdi, w]
  exact ⟨word_writeW_self .., (writeW_outside s.mem base _ (by omega)).unch⟩

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2560 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 KC).signExtend 64 = BitVec.ofNat 64 2560 := by decide
  xrun [i1]
theorem n_lt : Cv.n + 2 < 2 ^ 521 := by decide +kernel

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P521.Comb.init) s fun t => CR base t ∧ RhoM 11 3104 oneL base t.mem ∧ t.gpr .rbx = 0 ∧
    KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∃ K, wordsVal t.mem base 3024 10 = 2 ^ 64 * K ∧ (0 < wordsVal s.mem base 2296 9 → wordsVal s.mem base 2296 9 < Cv.n → ∃ k', Od Cv.n (wordsVal s.mem base 2296 9) k' ∧ K = k' + 2) := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P521.Comb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 9 ha (o := 3032) (a := 2296) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.X86_64.oddScalar_ok hb (n := 9) (nv := Cv.n) (k := 3032) (t := 1704) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) fun c ⟨⟨tv, ht, he, cv⟩, kc, Uc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [bv] at he cv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 9) (o := 1704) (x := 2) (by decide) (by decide +kernel)) fun h ⟨hv, kh, Oh⟩ => ?_
  have hh := hc.of_keepRegs kh (by decide)
  have Uh := Oh.unch
  rw [WP.block_append_iff]
  refine WP.mono (chainWAdd_ok 9 (op := .add) (c := false) (t := 3032) (a := 3032) (b := 1704) hh (Or.inl ⟨rfl, rfl⟩) (Or.inl (by decide)) (by decide) (by decide) (by decide) (Or.inl rfl)
    (by unfold Near; decide)) fun l ⟨c', _, lv, kl, Ol⟩ => ?_
  have hl := hh.of_keepRegs kl (by decide)
  have Ul := Ol.unch
  rw [hv, Uh.wordsVal (by decide) (by omega), cv, Bool.toNat_false, Nat.add_zero] at lv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hl (n := 11) (o := 3104) (x := 1) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hl.of_keepRegs kg (by decide)
  have Ug := Og.unch
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 34) (o := 2560) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hg.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have Ugd := Ug.trans Ud
  have Uhl := Uh.trans Ul
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := (((ka.mono (by decide)).trans (kb.mono (by decide))).trans ((kc.mono (by decide)).trans ((kh.mono (by decide)).trans (kl.mono (by decide))))).trans
    (((kg.mono (by decide)).trans (kd.mono (by decide))).trans (ke.mono (by decide)))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kat_of dv, by rw [e10, hd.rdi]⟩, ?_, eb, K, ?_, wordsVal l.mem base 3032 9, ?_, fun h0 h1 =>
    ⟨if wordsVal s.mem base 2296 9 % 2 = 1 then wordsVal s.mem base 2296 9 else tv, ?_⟩⟩
  · rw [em]; exact one_of ((Ud.wordsVal (by decide) (by omega)).trans gv)
  · rw [em]; exact ((Ua.trans Ob.unch).trans ((Uc.trans Uhl).trans Ugd)).cover (by decide)
  · have z : Mont.word e.mem base 3024 = 0 := by rw [em, Ugd.word (by decide) (by omega), Uhl.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    rw [wordsVal, z, em, Ugd.wordsVal (by decide) (by omega)]
    exact Nat.zero_add _
  · have O : Od Cv.n (wordsVal s.mem base 2296 9) (if wordsVal s.mem base 2296 9 % 2 = 1 then wordsVal s.mem base 2296 9 else tv) := by
      unfold Od
      split
      · rfl
      · rcases he with he | he <;> omega
    refine ⟨O, ?_⟩
    have V := (O.odd (by decide) ⟨h0, h1⟩).2
    have n2 := n_lt
    have := wordsVal_lt l.mem base 3032 9
    rcases (by cases c' <;> simp : c'.toNat = 0 ∨ c'.toNat = 1) with h | h <;> rw [h] at lv <;> omega
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (2560, 304), (2880, 144), (3024, 80), (3104, 88), (3328, 3904), (7232, 576)]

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
theorem mul1 (a : Fin p) : 2 * ((1 : Fin p) * 1 * 1 * 1 * (1 * 1 * 1 * 1) * a) = 2 * a := by simp only [Fin.one_mul]
theorem mul1' (a : Fin p) : 2 * ((1 : Fin p) * (1 * 1 * 1 * 1 * (1 * 1 * 1 * 1)) * a) = 2 * a := by simp only [Fin.one_mul]

theorem two37 : Two Cv.n 37 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 280 9 = 0)
    (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp Cv 75 (2 ^ 521) xy k') (h2 : (2 : Fe Cv) ≠ 0) {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (comb M).inline s fun t => KeepRegs (powClob 9) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have e0 : (comb M).inline = .seq (.block Impl.Fe48.X86_64.P521.Comb.init) (.seq (.seq point.inline (.block (saveH 11 SLOTS Impl.Fe48.X86_64.ST 0 ++ two ++ saveH 11 SLOTS Impl.Fe48.X86_64.ST 1 ++
      ([.alu .add .rbx (.imm 1)] : List Instr)))) (.seq (.seq (pair 11 SLOTS 37 point.inline) (.block (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS)))
      (.seq (.loop (stepD 11 SLOTS 37 point mul8).inline .ne) (.seq (sum 11 SLOTS mul4 SLOTS RI).inline (.seq (toW M).inline
        (.block (Impl.Mont.X86_64.sub M S1 280 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 9 RY RY S1))))))) := by
    rw [show saveH 11 SLOTS Impl.Fe48.X86_64.ST 0 ++ two = saveH 11 SLOTS Impl.Fe48.X86_64.ST 0 ++
      ([.leaSym .rdx "VG_P521_COMB", .alu .add .rdx (.imm 144), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)] : List Instr) ++ (gEnt ++ signE) from (List.append_assoc ..).symm]
    simp only [← List.append_assoc]
    rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, ab, ka, Ua, K, dk, hk'⟩ sa => ?_)
  rw [hk] at hk'
  have Ta := hT.next ka Ua (by decide) sa
  obtain ⟨k', hk'⟩ : ∃ k', 0 < k ∧ k < Cv.n → Od Cv.n k k' ∧ K = k' + 2 := by
    by_cases v : 0 < k ∧ k < Cv.n
    · obtain ⟨k', h⟩ := hk' v.1 v.2; exact ⟨k', fun _ => h⟩
    · exact ⟨0, fun h => absurd h v⟩
  have HV (v : 0 < k ∧ k < Cv.n) : Hyp2 Cv 37 (2 ^ 521) xy k' := by
    have V := (hk' v).1.odd two37.odd v
    have := n_lt
    exact ⟨H (k' + 2) (by omega) (by omega), two37, V.2⟩
  have hd : Wide.Dr 11 3104 geo := by constructor <;> decide
  refine Wide.all_ok wok sok (by decide) (mul8 := mul8) (mul4 := mul4) rfl rfl one_l hd (by decide) (ent_ok (T := T) (xy := xy) (K := K)) (by decide) HV (fun v => (hk' v).2) (fun v => by
      have := ((hk' v).1.odd two37.odd v).1; omega) (fun s r hI => two_ok (cr_iff.2 r) hI)
    (fun s x y x' y' r hr h1 h2 => Wide.start_ok wok stok rfl (by decide) hd one_l rfl r hr h1 h2) (cr_iff.1 ra) ⟨Ta, dk⟩ Ra ab fun d A kd Ud HA hA => ?_
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Ud).cover (by decide)
  have kad : KeepRegs (powClob 9) s d := (ka.mono (by decide)).trans (kd.mono (by decide))
  have rd := ra.next kd (by decide) Ud (by decide)
  have v (o : Nat) (ho : o = 280 ∨ o = 2296) : wordsVal d.mem base o 9 = wordsVal s.mem base o 9 := Uad.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (toW_ok h rd.scr (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) (rd.ctx.zs (by decide) (by decide)) (by decide) HA) fun e ⟨Fe, Me, le, ex, ey, ez⟩ => ?_)
  have w (o : Nat) (ho : o = 280 ∨ o = 2296) : wordsVal e.mem base o 9 = wordsVal s.mem base o 9 := (Fe.val (by rcases ho with rfl | rfl <;> decide) (by omega)).trans (v o ho)
  refine WP.mono (sign_ok' h Fe.scr Me ((w 280 (by simp)).trans hz) (le _ (by simp))) fun t ⟨Ft, lt, ty⟩ => ?_
  rw [w 2296 (by simp), hk] at ty
  have Ut : Unch base fW s.mem t.mem := ((Uad.trans Fe.unch).trans Ft.unch).cover (by decide)
  have tv (o : Nat) (ho : o = 1072 ∨ o = 1216) : wordsVal t.mem base o 9 = wordsVal e.mem base o 9 := Ft.val (by rcases ho with rfl | rfl <;> decide) (by omega)
  have te (o : Nat) (ho : o = 1072 ∨ o = 1216) : tm base t.mem o = tm base e.mem o := by unfold tm; rw [tv o ho]
  refine ⟨kad.trans ((Fe.keep.trans Ft.keep).mono (by decide)), Ut, hM.unch Ut (by rw [h.n, h.mo]; decide) nw, ?_, fun h0 h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [tv _ (by simp)]; exact le _ (by simp), lt, by rw [tv _ (by simp)]; exact le _ (by simp)⟩
  · exact (HV ⟨h0, h1⟩).res_rep h2 h0 h1 (hk' ⟨h0, h1⟩).1 (hA ⟨h0, h1⟩) ((te _ (by simp)).trans (ex.trans (mul1 _))) (ey.trans (mul1 _))
      ((te _ (by simp)).trans (ez.trans (mul1' _))) ty
end

end VG.Proof.Fe48.X86_64.P521.Comb
