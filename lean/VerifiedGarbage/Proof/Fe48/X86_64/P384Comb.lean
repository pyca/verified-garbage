module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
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
import VerifiedGarbage.Proof.Mont.WordsCanonical
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by the comb
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.Comb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)

attribute [local irreducible] VG.Spec.P384.p

/-- `R⁻¹`. -/
def rho : Fin p := Fin.ofNat p rInv

/-- The accumulator's elements `[ZZ / R, ZZZ / R, Y, X]`, `R` and `P`, and an entry (`Comb.lean`). -/
abbrev cK : List Ent := Fe48.X86_64.Comb.cK 8 102
abbrev cX (A : J3 p) : Fin p → Fin p → Fin p → Fin p → Nat → Fin p := Fe48.X86_64.Comb.cX rho A

theorem mok : MaddOk par0 p 8 [(3264, 32)] 102 SLOTS (carI ++ sqrI) (car2I ++ mulI) where
  fld := pts.fld0
  len := rfl
  al := rfl
  run := by decide +kernel
  a4 k := by cases k <;> decide +kernel
  le k := by cases k <;> decide +kernel

section
variable {base : Addr}

/-- A part of the entry that the low bit chooses. -/
theorem sel1_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 32) (hd : s.gpr .rdx = base + BitVec.ofNat 64 3776) (hM : Msk 10 6 e s) :
    WP isa (.block (tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(3648 + c, 64)] s.mem t.mem ∧ Msk 10 6 e t) ∧
      ∀ k < 8, word t.mem base (3648 + c + 8 * k) = word s.mem base (3776 + (e % 2 * 96 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 3648 + c) (e := e) (A := base + BitVec.ofNat 64 3776) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 1) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 2) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 64) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 6144) (hT : Far base T 6144) :
    WP isa select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(3648, 96), (3776, 192)] s.mem t.mem ∧
      ∀ i < 12, word t.mem base (3648 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
  unfold select
  refine WP.seq (WP.mono (rows_ok (a := 1) (c := 3) (d := 3776) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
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
  have mu : Msk 10 6 e u := mt.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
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
end

section
variable {base : Addr}

/-- The digit's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 55) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table) s fun t => (t.gpr .rdx = s.syms "VG_P384_COMB" + BitVec.ofNat 64 (6144 * j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table
  xrun [hb]
  have e : (BitVec.ofNat 64 j).toNat * (BitVec.setWidth 64 (6144 : BitVec 32)).toNat = 6144 * j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]; rfl
  rw [e]
  rfl
end

section
variable {base T : Addr}

/-- The tables: entry `e` of table `j` is `xy j e`. -/
structure Tab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P384_COMB" = T
  rd : InRegions (s.rd ++ s.wr) T 337920
  far : Far base T 337920
  val : ∀ j < 55, ∀ e < 64, xy j e = (Fin.ofNat p (wordsVal s.mem T (6144 * j + 96 * e) 6) * rho, Fin.ofNat p (wordsVal s.mem T (6144 * j + 96 * e + 48) 6) * rho)

theorem Tab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : Tab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 337920) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem Tab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : Tab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    (hs : t.syms = s.syms) : Tab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- Elements in slots, which are before the constants. -/
theorem holds_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 3296 ≤ w.1)
    {K : List Ent} (hK : ∀ a ∈ K, 102 ≤ a.b ∧ a.b ≤ 126 ∧ a.k < 4) {x : Nat → Fin p} (h : Holds 0 8 s K x) : Holds 0 8 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hK _ ha
  exact hd_unch hs ht hU ⟨by omega, by omega, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

/-- The accumulator's elements. -/
def cS : List Ent := [⟨110, 0, 1⟩, ⟨110, 1, 1⟩, ⟨110, 2, 2⟩, ⟨110, 3, 4⟩, ⟨118, 2, 3⟩, ⟨118, 3, 5⟩]

def svO : List Out := ((List.range 6).map fun i => ⟨(cS.getD i .zero).b, (cS.getD i .zero).k, t1 (4 + i)⟩) ++ [⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩]
theorem sv_chk : linChk par0 8 (one4 ++ cS) svO saveE = some () := by decide +kernel
theorem sv_le : LeK (outK (one4 ++ cS) svO) cK := by decide +kernel

/-- What the loop writes. -/
def cW : List (Nat × Nat) := [(2240, 1056), (3648, 96), (3776, 192)]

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
  kok : KOk base s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 3296

theorem CR.ck {rs : List Reg} {s t : State} (h : CR base s) (k : CK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctx0_ok h.scr (by decide) h.r10 h.kok

theorem cS_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 3296 ≤ w.1) {x : Nat → Fin p} (h : Holds 0 8 s cS x) : Holds 0 8 t cS x :=
  holds_un hs ht hU hW (by decide) h

theorem save_ok {s : State} (hc : CR base s) {x y : Fin p} (hE : Holds 0 8 s one4 (e4 x y)) {A : J3 p} {R P : Fin p} {x₀ y₀ : Fin p}
    (hA : Holds 0 8 s cS (cX A R P x₀ y₀)) : WP isa (.block saveE) s fun t => CK base [] s t ∧ Holds 0 8 t cK (cX A R P x y) := by
  refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) hc.ctx (Holds.mk hE hA) sv_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  refine ⟨.vs hc.scr.rdi (r.vs hc.ctx.small), holds_le ht sv_le fun i hi => ?_⟩
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact one_term _ _

/-- The entry of digit `j`, whose coordinates are those in the table by `R`. -/
structure En (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (x y : Fin p) : Prop where
  x : x * rho = (xy j (ei k j)).1
  y : y * rho = sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2

/-- What `point` has done when it stores the entry. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (s g : State) : Prop where
  ck : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s g
  unch : Unch base [(3648, 96), (3776, 192)] s.mem g.mem
  r12 : g.gpr .r12 = sg (decide (bmag 7 k j = 0))
  ent : ∃ x y, Holds 0 8 g one4 (e4 x y) ∧ En xy k j x y

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 55) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 3584 8 = 2 ^ 64 * k) {Q : State → Prop} (hQ : ∀ g, PG base xy k j s g → WP isa (.block saveE) g Q) :
    WP isa Impl.Fe48.X86_64.P384.Comb.point s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have he := ei_lt k j
  unfold Impl.Fe48.X86_64.P384.Comb.point
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (booth_ok hs (N := 8) (by decide) (by omega) (by omega) hb hN) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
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
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 3648 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 3648 := by decide
    xrun [i1]
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s f :=
    ⟨(k0.trans (kd.mono (by decide))).trans (kf.mono (by decide)), by rw [fm, ← m0]; exact ud.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 3648 := by rw [fd, hd.rdi]
  have wd' : ∀ i < 12, word f.mem (f.gpr .rdx) (8 * i) = word s.mem T (6144 * j + 96 * ei k j + 8 * i) := fun i hi => by
    have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  have wv (o : Nat) (ho : o = 0 ∨ o = 6) : wordsVal f.mem (f.gpr .rdx) (8 * o) 6 = wordsVal s.mem T (6144 * j + 96 * ei k j + 8 * o) 6 :=
    words_eq 6 _ _ fun i hi => by
      have := wd' (o + i) (by omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
  have tv := hT.val j hj _ he
  rw [WP.block_append_iff]
  have w0 : wordsVal f.mem (f.gpr .rdx) 0 6 = _ := wv 0 (Or.inl rfl)
  have w1 : wordsVal f.mem (f.gpr .rdx) 48 6 = _ := wv 6 (Or.inr rfl)
  refine WP.mono (limbsV_ok1 hf.scr (by decide) hf.r10 hf.kok (b := decide (bcar 7 k (j + 1) = 1)) ?_ fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, He⟩ => ?_
  · rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  have He := limbs_hold He
  rw [w0, w1] at He
  have lg : CK base [] f g := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  refine hQ g ⟨k1.trans (lg.mono (by simp)), by rw [gm, fm, ← m0]; exact ud, ?_, _, _, He, ?_, ?_⟩
  · rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12
  · rw [tv]; rfl
  · rw [sgn_mul, tv]

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 55) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 3584 8 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 8 s cS (cX A R P x₀ y₀)) :
    WP isa Impl.Fe48.X86_64.P384.Comb.point s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧ t.gpr .r12 = sg (decide (bmag 7 k j = 0)) ∧
      ∃ x y, Holds 0 8 t cK (cX A R P x y) ∧ En xy k j x y :=
  pointG_ok hc hT hj hb hN fun _ h => by
    have hg := hc.ck h.ck (by decide)
    obtain ⟨x, y, hE, hy⟩ := h.ent
    exact WP.mono (save_ok hg hE (cS_un hc.scr.rdi hg.scr.rdi h.unch (by decide) hA)) fun t ⟨lt, Ht⟩ =>
      ⟨h.ck.trans (lt.mono (by simp)), (lt.keep.gpr _ (by decide)).trans h.r12, x, y, Ht, hy⟩

/-- The entry's elements. -/
def eK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩]
def s0O : List Out := [⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩, ⟨102, 2, t1 2⟩]
theorem s0_chk : linChk par0 8 one4 s0O saveE = some () := by decide +kernel
theorem s0_le : LeK (outK one4 s0O) eK := by decide +kernel

theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 55) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 3584 8 = 2 ^ 64 * k) :
    WP isa Impl.Fe48.X86_64.P384.Comb.point s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧ ∃ x y, Holds 0 8 t eK (e4 x y) ∧ En xy k j x y :=
  pointG_ok hc hT hj hb hN fun g h => by
    have hg := hc.ck h.ck (by decide)
    obtain ⟨x, y, hE, hy⟩ := h.ent
    refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) hg.ctx hE s0_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
    refine ⟨h.ck.trans ((CK.vs (rs := []) hg.scr.rdi (r.vs hg.ctx.small)).mono (by simp)), x, y, holds_le ht s0_le fun i hi => ?_, hy⟩
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> exact one_term _ _
end

section
variable {base T : Addr}

/-- The mask that keeps the accumulator. -/
def Mk (base : Addr) (z : Bool) (m : Mem) : Prop := ∀ i < 4, Mont.word m base (3536 + 8 * i) = sg z

theorem Mk.ctx {s : State} (hc : CR base s) {z : Bool} (h : Mk base z s.mem) : Ctx (kPar par0 z) s :=
  ctxG_ok (A := .ifma) hc.scr (cst := kwLit ++ List.replicate 4 (if z then 2 ^ 64 - 1 else 0)) (by cases z <;> decide) hc.r10 (fun i hi => by
    have hi : i < 34 := by cases z <;> exact hi
    by_cases h3 : i < 30
    · rw [hc.kok i h3]
      refine congrArg _ ?_
      show kwLit.getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h3]
    · have e := h (i - 30) (by omega)
      rw [show 3536 + 8 * (i - 30) = 3296 + 8 * i by omega] at e
      rw [e]
      clear e h
      rcases (by omega : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33) with rfl | rfl | rfl | rfl <;> cases z <;> decide) (by decide) (fun _ h => absurd h List.not_mem_nil)

/-- What the loop writes. -/
def lpW : List (Nat × Nat) := (3536, 32) :: cW

def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- The loop's invariant before digit `i + 1`, for a scalar that is valid if `V`. -/
structure LI (V : Prop) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k : Nat) (s : State) (i : Nat) (t : State) : Prop where
  rdy : CR base t
  tab : Tab base T xy t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  dg : wordsVal t.mem base 3584 8 = 2 ^ 64 * k
  keep : KeepRegs lpR s t
  unch : Unch base lpW s.mem t.mem
  acc : ∃ (z : Bool) (A : J3 p) (R P x y : Fin p), Holds 0 8 t cK (cX A R P x y) ∧ (i < 55 → t.gpr .r12 = sg z ∧ (V → Sum Cv k (i + 1) z A R P)) ∧
    (i = 55 → V → InvJ Cv A.X A.Y A.Z (zmul (bpart 7 k 55) (G Cv)))
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {k : Nat}

theorem cK_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 3296 ≤ w.1) {x : Nat → Fin p} (h : Holds 0 8 s cK x) : Holds 0 8 t cK x :=
  holds_un hs ht hU hW (by decide) h

theorem cK_cS {t : State} {A : J3 p} {R P x y : Fin p} (h : Holds 0 8 t cK (cX A R P x y)) : Holds 0 8 t cS (cX A R P x y) :=
  holds_le h (by decide) fun i _ => rfl

/-- The next digit's entry, if there is one. -/
theorem next_ok {s : State} (hc : CR base s) (hT : Tab base T xy s) {i : Nat} (hi : i + 1 ≤ 55) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1))
    (hz : s.zf = some (decide (i + 1 = 55))) (hN : wordsVal s.mem base 3584 8 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 8 s cK (cX A R P x₀ y₀)) :
    WP isa (.ite .e (.block []) Impl.Fe48.X86_64.P384.Comb.point) s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧
      ∃ x y, Holds 0 8 t cK (cX A R P x y) ∧ (i + 1 < 55 → t.gpr .r12 = sg (decide (bmag 7 k (i + 1) = 0)) ∧ En xy k (i + 1) x y) := by
  refine WP.ite (decide (i + 1 = 55)) hz (fun h => ?_) fun h => ?_
  · exact WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, _, _, hA, fun h' => absurd (of_decide_eq_true h) (by omega)⟩
  · have h := of_decide_eq_false h
    exact WP.mono (point_ok hc hT (by omega) hb hN (cK_cS hA)) fun t ⟨kt, t12, x, y, Ht, hy⟩ => ⟨kt, x, y, Ht, fun _ => ⟨t12, hy⟩⟩

theorem cmp_ok (s : State) {i : Nat} (hi : i ≤ 55) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm 55)]) s fun t => (t.zf = some (decide (i = 55)) ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (55 : BitVec 32) = BitVec.ofNat 64 55 := by decide
  have e : ∀ i < 56, (BitVec.ofNat 64 i - BitVec.ofNat 64 55 == 0) = decide (i = 55) := by decide
  xrun [hb, e6, e i (by omega)]

theorem step_ok {V : Prop} (H : V → Hyp Cv 55 (2 ^ (64 * 6)) xy k) {s t : State} {i : Nat} (hi : i < 55) (I : LI V base T xy k s i t) :
    WP isa Impl.Fe48.X86_64.P384.Comb.step.inline t fun u => LI V base T xy k s (i + 1) u ∧ u.zf = some (decide (i + 1 = 55)) := by
  have e0 : Impl.Fe48.X86_64.P384.Comb.step.inline = .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 55)] : List Instr)))
    (.seq (.ite .e (.block []) Impl.Fe48.X86_64.P384.Comb.point) (.seq (madd 8 SLOTS mul4).inline (.block [.alu .cmp .rbx (.imm 55)]))) := rfl
  obtain ⟨z, A, R, P, x, y, HA, hz, _⟩ := I.acc
  obtain ⟨h12, hS⟩ := hz hi
  have hs := I.rdy.scr
  have nw := hs.nowrap
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (put_ok hs (by decide) I.rdy.r10 4 (Nat.le_refl _)) fun a ⟨ka, ua, wa⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := 55) hi (by decide) (by rw [ka.gpr _ (by decide)]; exact I.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kb : KeepRegs [.rbx] a b := ⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩
  have kab : KeepRegs [.rbx] t b := (ka.mono (by decide)).trans kb
  have ub : Unch base [(3536, 32)] t.mem b.mem := by rw [bm]; exact ua
  have hb : CR base b := ⟨hs.of_keepRegs kab (by decide), I.rdy.kok.unch ub (by decide), (kab.gpr _ (by decide)).trans I.rdy.r10⟩
  have Tb := I.tab.next kab ub (by decide) (sb.trans sa)
  have mb : Mk base z b.mem := fun i hi => by rw [bm, wa i hi, h12]
  have db : wordsVal b.mem base 3584 8 = 2 ^ 64 * k := by rw [ub.wordsVal (by decide) (by omega)]; exact I.dg
  have Hb := cK_un hs.rdi hb.scr.rdi ub (by decide) HA
  refine WP.seq (WP.mono_syms (next_ok hb Tb hi bb bz db Hb) fun c ⟨kc, x', y', Hc, hc⟩ sc => ?_)
  have rc := hb.ck kc (by decide)
  have mc : Mk base z c.mem := fun i hi => by rw [kc.unch.word (by simp [cW]; omega) (by omega)]; exact mb i hi
  refine WP.seq (WP.mono_syms (madd_ok mok rfl (mc.ctx rc) Hc rfl) fun d ⟨vd, x'', y'', Hd⟩ sd => ?_)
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
  · obtain ⟨c12, hy⟩ := hc h
    refine ⟨by rw [ke.gpr _ (by decide), kd.keep.gpr _ (by decide)]; exact c12, fun v => ?_⟩
    rw [hy.x, hy.y]
    exact (H v).next h (hS v)
  · rw [← h]; exact hS
end

section
variable {base T : Addr}

def seK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 3, 1⟩]
/-- The entry's coordinates. -/
def eK2 : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩]
def seX (x y : Fin p) (i : Nat) : Fin p := match i with | 0 => x | 1 => y | _ => 1
def seO : List Out := [⟨0, 0, t1 2⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 1⟩, ⟨0, 3, t1 0⟩, ⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩]
theorem se_chk : linChk par0 8 seK seO (limbs 8 [] fun i => [ldc i SE i, prm i i 3 3 1 0]) = some () := by decide +kernel
def s2O : List Out := [⟨110, 0, t1 0⟩, ⟨110, 1, t1 1⟩, ⟨110, 2, t1 2⟩, ⟨110, 3, t1 3⟩, ⟨118, 2, t1 2⟩, ⟨118, 3, t1 3⟩, ⟨102, 0, t1 4⟩, ⟨102, 1, t1 5⟩]
theorem s2_chk : linChk par0 8 (one4 ++ eK2) s2O (limbs 8 [] fun i => [stc SA i i, stc SB i i]) = some () := by decide +kernel
theorem s2_le : LeK (outK (one4 ++ eK2) s2O) cK := by decide +kernel

/-- What `set1` leaves. -/
def fX (x y : Fin p) (i : Nat) : Fin p := match i with | 2 => y | 3 => x | 4 => x | 5 => y | _ => 1
theorem se_le : LeK (outK seK seO) (one4 ++ eK2) := by decide +kernel

theorem set1_ok {s : State} (hc : CR base s) {x y : Fin p} (hE : Holds 0 8 s eK (e4 x y)) :
    WP isa (.block Impl.Fe48.X86_64.P384.Comb.set1) s fun t => CK base [.rax] s t ∧ Holds 0 8 t (one4 ++ eK2) (fX x y) := by
  have hn := hc.scr.nowrap
  unfold Impl.Fe48.X86_64.P384.Comb.set1
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hc.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa (by decide) ax 7 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (st3_ok sb (by decide) (Or.inl ⟨rfl, rfl⟩)) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have L3 : Lane base 3 (BitVec.ofNat 64 1) c.mem := ⟨c3, fun i hi h1 => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Uc.word (by simp; omega) (by omega)]; exact zb j (by omega)⟩
  have hW : ∀ w ∈ ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 2496 := by decide
  have kl (l : Nat) (hl : l < 3) {z : Fin p} (h' : Hd 0 8 s ⟨102, l, 1⟩ z) : Hd 0 8 c ⟨102, l, 1⟩ z :=
    hd_unch hc.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 102), (by decide : 102 + 8 ≤ 2 ^ 20), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 8 c seK (seX x y) := by
    intro i hi
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact kl 0 (by decide) (hE 0 (by decide))
    · exact kl 1 (by decide) (hE 1 (by decide))
    · exact L3.hd sc'.rdi (by decide) (by decide)
  have lc : CK base [.rax] s c := ⟨((ka.trans (kb.mono (by simp))).trans kc).mono (by decide), U.cover fun w hw => ⟨_, List.mem_cons_self, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := hc.ck lc (by decide)
  refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) rc.ctx Hc se_chk) fun f ⟨⟨_, r⟩, hf⟩ => ?_
  refine ⟨lc.trans ((CK.vs (rs := []) rc.scr.rdi (r.vs rc.ctx.small)).mono (by simp)), holds_le hf se_le fun i hi => ?_⟩
  have hi : i < 6 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact one_term _ _

theorem rho_ok {s : State} (hs : Scr s base 8192) (hR : RiOk base rInv s.mem) {x : Nat → Fin p} (hH : Holds 0 8 s (one4 ++ eK2) x) :
    WP isa (.block ((List.range 8).map fun i => .evBroadcastLoad (vreg (8 + i)) (sc (RI + 8 * i)))) s fun a => CK base [] s a ∧
      Holds 0 8 a (one4 ++ ([⟨8, 0, 1⟩, ⟨8, 1, 1⟩, ⟨8, 2, 1⟩, ⟨8, 3, 1⟩] ++ eK2)) fun i => if i < 4 then x i else if i < 8 then rho else x (i - 4) := by
  refine WP.mono (rib_ok hs (by decide) hR 8 (by decide)) fun a ⟨⟨ag, am, ad, aw⟩, hr, ho⟩ => ⟨.regs ⟨fun r _ => by rw [ag], ad, aw⟩ am, ?_⟩
  have H6 : ∀ i < 6, Hd 0 8 a ((one4 ++ eK2).getD i .zero) (x i) := fun i hi => by
    have h' := hH i hi
    have e : ∀ q k, (q < 8 ∨ 32 ≤ q) → pl 0 a q k = pl 0 s q k := fun q k hq => by
      rcases hq with hq | hq
      · rw [pl_reg 0 a (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (ho q hq k)
      · rw [pl_slot rfl hq, pl_slot rfl hq, am, ag]
    have hb : ∀ i < 6, ((one4 ++ eK2).getD i .zero).b = 0 ∨ 32 ≤ ((one4 ++ eK2).getD i .zero).b := by decide
    have hb' := hb i hi
    generalize (one4 ++ eK2).getD i .zero = q at *
    have e' : ∀ j < 8, pl 0 a (q.b + j) q.k = pl 0 s (q.b + j) q.k := fun j hj => e _ _ (by omega)
    exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))⟩
  have hri : rInv < p := by decide +kernel
  intro i hi
  have hi : i < 10 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H6 0 (by decide)
  · exact H6 1 (by decide)
  · exact H6 2 (by decide)
  · exact H6 3 (by decide)
  · exact rih_ok hri hr (k := 0) (by decide)
  · exact rih_ok hri hr (k := 1) (by decide)
  · exact rih_ok hri hr (k := 2) (by decide)
  · exact rih_ok hri hr (k := 3) (by decide)
  · exact H6 4 (by decide)
  · exact H6 5 (by decide)

theorem set_ok {s : State} (hc : CR base s) (hR : RiOk base rInv s.mem) {x y : Fin p} (hE : Holds 0 8 s eK (e4 x y)) :
    WP isa Impl.Fe48.X86_64.P384.Comb.set.inline s fun t => CK base [.rax, .r12] s t ∧ t.gpr .r12 = sg true ∧ Holds 0 8 t cK (cX ⟨x * rho, y * rho, 1⟩ (y * rho) (x * rho) x y) := by
  have e0 : Impl.Fe48.X86_64.P384.Comb.set.inline = .seq (.block (Impl.Fe48.X86_64.P384.Comb.set1 ++ (List.range 8).map fun i => .evBroadcastLoad (vreg (8 + i)) (sc (RI + 8 * i))))
    (.seq (.block (car2I ++ mulI)) (.block ((limbs 8 [] fun i => [stc SA i i, stc SB i i]) ++ ([.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)] : List Instr)))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (set1_ok hc hE) fun a ⟨la, Ha⟩ => ?_
  have ra := hc.ck la (by decide)
  refine WP.mono (rho_ok ra.scr (fun i hi => by rw [la.unch.word (by simp [cW, RI]; omega) (by unfold RI; omega)]; exact hR i hi) Ha) fun b ⟨lb, Hb⟩ => ?_
  have rb := ra.ck lb (by decide)
  refine WP.seq (WP.mono (pts.fld0.mul_ok rb.ctx (by decide) Hb) fun c ⟨vc, Hc⟩ => ?_)
  have lc : CK base [] b c := .vs rb.scr.rdi vc
  have rc := rb.ck lc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) rc.ctx (K := one4 ++ eK2) Hc s2_chk) fun f ⟨⟨_, r⟩, hf⟩ => ?_
  have lf : CK base [] c f := .vs rc.scr.rdi (r.vs rc.ctx.small)
  have l0 : CK base [.rax, .r12] s f := (la.mono (by decide)).trans (((lb.trans lc).trans lf).mono (by simp))
  refine WP.mono (ones_ok f) fun t ⟨⟨t12, tm⟩, kt⟩ => ⟨l0.trans (.regs (kt.mono (by decide)) tm), t12, ?_⟩
  have rf := rc.ck lf (by decide)
  refine cK_un rf.scr.rdi ((kt.gpr _ (by decide)).trans rf.scr.rdi) (W := []) (by rw [tm]; exact Unch.refl _ _ _) (by simp) (holds_le hf s2_le fun i hi => ?_)
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine (one_term _ _).trans ?_ <;> simp [Fe48.X86_64.Comb.cX, fX, Fin.one_mul]
end

section
variable {base T : Addr}

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1024, 48), (3296, 240), (3584, 64), (6016, 64)]

theorem zero_ok {s : State} (hs : Scr s base 8192) : WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax, .store (sc (KD + 56)) .rax]) s fun t =>
    (Mont.word t.mem base 3584 = 0 ∧ Mont.word t.mem base 3640 = 0 ∧ Unch base [(3584, 64)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc KD) = t.gpr .rdi + BitVec.ofNat 64 3584 := ea_sc t _
  have e' (t : State) : t.ea (sc (KD + 56)) = t.gpr .rdi + BitVec.ofNat 64 3640 := ea_sc t _
  have w := in_wr hs (d := 3584) (n := 8) (by decide) (by decide)
  have w' := in_wr hs (d := 3640) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, e', hdi, w, w']
  have u1 := (writeW_outside s.mem base (d := 3584) (0 : BitVec 64) (by omega)).unch
  have u2 := (writeW_outside (s.mem.writeW (base + BitVec.ofNat 64 3584) (0 : BitVec 64)) base (d := 3640) (0 : BitVec 64) (by omega)).unch
  exact ⟨(u2.word (by decide) (by omega)).trans (word_writeW_self ..), word_writeW_self .., (u1.trans u2).cover (by decide)⟩

theorem rbx0_ok (s : State) : WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem ri_of {m : Mem} (h : wordsVal m base 6016 8 = limbWords rInv) : RiOk base rInv m := fun i hi => by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := RI) hi, BitVec.toNat_ofNat]
  refine (congrArg (· / 2 ^ (64 * i) % 2 ^ 64) h).trans ?_
  exact (by decide +kernel : ∀ i < 8, limbWords rInv / 2 ^ (64 * i) % 2 ^ 64 = rInv / 2 ^ (48 * i) % 2 ^ 48 % 2 ^ 64) i hi

theorem top_zero {m : Mem} {d k : Nat} (h : Mont.word m base (d + 8 * k) = 0) : wordsVal m base d (k + 1) = wordsVal m base d k := by
  rw [wordsVal_succ_top, h]
  exact Nat.add_zero _

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P384.Comb.init) s fun t => CR base t ∧ RiOk base rInv t.mem ∧ t.gpr .rbx = 0 ∧
    KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∃ k', wordsVal t.mem base 3584 8 = 2 ^ 64 * k' ∧ (0 < wordsVal s.mem base 1552 6 → wordsVal s.mem base 1552 6 < Spec.P384.curve.n → Od Spec.P384.curve.n (wordsVal s.mem base 1552 6) k') := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P384.Comb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, az', Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 6 ha (o := 3592) (a := 1552) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.X86_64.oddScalar_ok hb (n := 6) (nv := Spec.P384.curve.n) (k := 3592) (t := 1024) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) fun c ⟨⟨tv, ht, he, cv⟩, kc, Uc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [bv] at he cv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 8) (o := 6016) (x := limbWords rInv) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hc.of_keepRegs kg (by decide)
  have Ug := Og.unch
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 30) (o := 3296) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hg.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine ptr_ok d _ _ fun f f10 fm kf _ => ?_
  refine WP.mono (rbx0_ok f) fun e ⟨⟨eb, em'⟩, ke⟩ => ?_
  have em : e.mem = d.mem := em'.trans fm
  have Ugd := Ug.trans Ud
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans
    (((kg.mono (by decide)).trans (kd.mono (by decide))).trans ((kf.mono (by decide)).trans (ke.mono (by decide))))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kok_of dv, by rw [ke.gpr _ (by decide), f10, hd.rdi]⟩, ?_, eb, K, ?_,
    if wordsVal s.mem base 1552 6 % 2 = 1 then wordsVal s.mem base 1552 6 else tv, ?_, fun h0 h1 => ?_⟩
  · rw [em]; exact ri_of ((Ud.wordsVal (by decide) (by omega)).trans gv)
  · rw [em]; exact ((Ua.trans Ob.unch).trans (Uc.trans Ugd)).cover (by decide)
  · have z : Mont.word e.mem base 3584 = 0 := by rw [em, Ugd.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    have z' : Mont.word e.mem base 3640 = 0 := by rw [em, Ugd.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az'
    rw [top_zero (k := 7) z', wordsVal, z, em, Ugd.wordsVal (by decide) (by omega), cv]
    exact Nat.zero_add _
  · unfold Od
    split
    · rfl
    · rcases he with he | he <;> omega
end

section
variable {base T : Addr}

/-- Where the modulus and its products' own space are. -/
structure MP (M : Impl.Mont.Mod) : Prop where
  n : M.n = 6
  mo : M.mo = 64
  tmp : M.tmp = 4048

/-- The element that the number at `x` is in Montgomery's form. -/
def tm (base : Addr) (m : Mem) (x : Nat) : Fin p := toM p (2 ^ (64 * 6)) (wordsVal m base x 6)

theorem unitP (k : Nat) : UnitMod p (2 ^ k) := unitMod_pow_two (by decide +kernel) k
theorem unitR : UnitMod p (2 ^ (64 * 6)) := by apply unitP

theorem rho_mul {R : Nat} (hR : UnitMod p R) (h : rInv * R % p = 1 % p) (x : Nat) : toM p R x = Fin.ofNat p x * rho := (toM_of (ofNat_rinv hR h) x).symm

theorem tm_rho (m : Mem) (x : Nat) : tm base m x = Fin.ofNat p (wordsVal m base x 6) * rho := by
  have hR := unitR
  have h : rInv * 2 ^ (64 * 6) % p = 1 % p := by decide +kernel
  unfold tm
  generalize 2 ^ (64 * 6) = R at hR h ⊢
  exact rho_mul hR h _

theorem mul_dx {R c : Nat} (hR : UnitMod p R) (hc : c = R * R % p) (v : Nat) : toM p R v * toM p R c = Fin.ofNat p v := by
  subst hc
  have h1 := toM_mont hR (x := R)
  have h2 := mul_rinv hR
  rw [h1]
  unfold toM
  grind

theorem r2 : ∃ c, c = 2 ^ 768 % p ∧ c < p ∧ ∀ v, toM p (2 ^ (64 * 6)) v * toM p (2 ^ (64 * 6)) c = Fin.ofNat p v := by
  have hR := unitR
  have h : 2 ^ 768 % p = 2 ^ (64 * 6) * 2 ^ (64 * 6) % p := by decide +kernel
  have hl : 2 ^ 768 % p < p := by decide +kernel
  revert h hl
  generalize 2 ^ 768 % p = c
  generalize 2 ^ (64 * 6) = R at hR ⊢
  exact fun h hl => ⟨c, rfl, hl, mul_dx hR h⟩

theorem slots6 {M : Impl.Mont.Mod} (h : MP M) : Lay M 8192 (· ∈ [736, 784, 832, 880]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.n]; decide
  · rw [h.n]; exact fun x y hx hy => (by decide : ∀ x ∈ [736, 784, 832, 880], ∀ y ∈ [736, 784, 832, 880], x ≠ y → x + 8 * 6 ≤ y ∨ y + 8 * 6 ≤ x) x hx y hy
  · rw [h.n, h.mo]; decide
  · rw [h.n, h.tmp]; decide

theorem ou_run : Run par0 8 8 [(3264, 32)] cK (ouB 8 SLOTS) one4 := by decide +kernel

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(736, 192), (2240, 1056), (4048, 48)]

/-- A lane of the last product into words. -/
theorem lane_ok {M : Impl.Mont.Mod} (h : MP M) {s t : State} (F : Fr base 8192 oW s t) (hM : ModOkW M 8192 p s.mem base) {l o : Nat} (hl : l < 4) (ho : o = 736 ∨ o = 784 ∨ o = 832)
    (hb : ln base t.mem l < 2 * p) : WP isa (.block (pack M l o)) t fun u => wordsVal u.mem base o 6 = ln base t.mem l % p ∧ Fr base 8192 oW s u ∧
      Unch base [(o, 48), (4048, 48)] t.mem u.mem := by
  have hM' := hM.unch F.unch (by rw [h.n, h.mo]; decide) F.scr.nowrap
  refine WP.mono (pack_ok (m := p) F.scr (by decide) h.n hM' (by rw [h.tmp]; decide) hl (by omega) (by omega) (by rw [h.mo]; omega) hb) fun u ⟨v, k, U⟩ => ?_
  rw [h.tmp] at U
  refine ⟨v, F.next k (by decide) U fun w hw => ?_, U⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(736, 192), by simp [oW], by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(4048, 48), by simp [oW], by decide, by decide⟩

theorem ops1 (E : Nat → Fin p) : runOps [.mul 832 832 880] E 736 = E 736 ∧ runOps [.mul 832 832 880] E 784 = E 784 ∧ runOps [.mul 832 832 880] E 832 = E 832 * E 880 :=
  ⟨rfl, rfl, rfl⟩

theorem toR_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {x : Nat → Fin p} (hH : Holds 0 8 s one4 x) :
    WP isa (toR M).inline s fun t => Fr base 8192 oW s t ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      tm base t.mem 736 = x 0 * rho ∧ tm base t.mem 784 = x 1 * rho ∧ tm base t.mem 832 = x 2 := by
  have e0 : (toR M).inline = .seq (.block ((carI ++ save Impl.Fe48.X86_64.ST) ++ (([.vop .vzeroupper] : List Instr) ++ (pack M 0 736 ++ (pack M 1 784 ++ (pack M 2 832 ++ setConst 6 880 (2 ^ 768 % Spec.P384.p)))))))
      (fprogB M [.mul 832 832 880]).inline := by
    simp only [toR, Code.inline, List.append_assoc]; rfl
  have hn := hc.scr.nowrap
  have hp0 : 0 < p := by decide +kernel
  have Cs : Ctx par s := hc.ctx.zs (by decide) (by decide)
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (ln_ok Cs hc.scr.rdi (by decide) hH) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base 8192 oW s a := (Fr.refl hc.scr).vs va (by simp [oW, xz])
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by decide) bm
  rw [← bm] at ha
  rw [WP.block_append_iff]
  refine WP.mono (lane_ok h Fb hM (l := 0) (o := 736) (by decide) (by decide) (ha 0 (by decide)).1) fun c ⟨c1, Fc, Uc⟩ => ?_
  rw [WP.block_append_iff]
  have lc (l : Nat) (hl : l < 4) : ln base c.mem l = ln base b.mem l := ln_eq Uc (by decide) hl
  refine WP.mono (lane_ok h Fc hM (l := 1) (o := 784) (by decide) (by decide) (by rw [lc 1 (by decide)]; exact (ha 1 (by decide)).1)) fun d ⟨d1, Fd, Ud⟩ => ?_
  rw [lc 1 (by decide)] at d1
  rw [WP.block_append_iff]
  have ld (l : Nat) (hl : l < 4) : ln base d.mem l = ln base b.mem l := (ln_eq Ud (by decide) hl).trans (lc l hl)
  refine WP.mono (lane_ok h Fd hM (l := 2) (o := 832) (by decide) (by decide) (by rw [ld 2 (by decide)]; exact (ha 2 (by decide)).1)) fun e ⟨e1, Fe, Ue⟩ => ?_
  rw [ld 2 (by decide)] at e1
  obtain ⟨c2, hc2, hl2, hm2⟩ := r2
  refine WP.mono (setConst_ok Fe.scr (n := 6) (o := 880) (x := 2 ^ 768 % Spec.P384.p) (by decide) (by decide +kernel)) fun f ⟨f1, kf, Of⟩ => ?_
  rw [← hc2] at f1
  have Uf := Of.unch
  have Ff := Fe.next kf (by decide) Uf (by decide)
  have g0 := ((Ud.trans (Ue.trans Uf)).wordsVal (d := 736) (k := 6) (by decide) (by omega)).trans c1
  have g1 := ((Ue.trans Uf).wordsVal (d := 784) (k := 6) (by decide) (by omega)).trans d1
  have g2 := (Uf.wordsVal (d := 832) (k := 6) (by decide) (by omega)).trans e1
  have hM' := hM.unch Ff.unch (by rw [h.n, h.mo]; decide) hn
  have lt (a : Nat) : a % p < p := Nat.mod_lt _ hp0
  refine WP.mono (fprogB_ok (slots6 h) (by rw [h.n]; exact unitR) [.mul 832 832 880] (V := [736, 784, 832, 880]) (E := tm base f.mem)
    ⟨Ff.scr, hM', fun _ hx => hx, by
      rw [h.n]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [g0, g1, g2, f1]
      exact ⟨lt _, lt _, lt _, hl2⟩, by rw [h.n]; exact fun _ _ => rfl⟩ (by decide) (by decide)) fun t ⟨k, I⟩ => ?_
  have kr : KeepRegs (clob 6) f t := by rw [← h.n]; exact ⟨k.gpr, k.rd, k.wr⟩
  have hU := k.unch
  rw [h.n, h.tmp] at hU
  have Ft := Ff.next kr (by decide) (W' := [(832, 48), (4048, 48)]) hU (by decide)
  have V (a : Nat) (ha : a ∈ [736, 784, 832]) := And.intro (I.lt a (by revert a; decide)) (I.val a (by revert a; decide))
  rw [h.n] at V
  have o (l : Nat) : Fin.ofNat p (l % p) = Fin.ofNat p l := ofNat_mod l
  have q0 : tm base f.mem 736 = x 0 * rho := by rw [tm_rho, g0, o, (ha 0 (by decide)).2]
  have q1 : tm base f.mem 784 = x 1 * rho := by rw [tm_rho, g1, o, (ha 1 (by decide)).2]
  refine ⟨Ft, I.mod, fun a ha => (V a ha).1, (V 736 (by decide)).2.trans ((ops1 _).1.trans q0), (V 784 (by decide)).2.trans ((ops1 _).2.1.trans q1), (V 832 (by decide)).2.trans ((ops1 _).2.2.trans ?_)⟩
  unfold tm
  rw [g2, f1, hm2, o, (ha 2 (by decide)).2]

theorem conv_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A : J3 p} {R P x y : Fin p} (hA : Holds 0 8 s cK (cX A R P x y)) :
    WP isa (.seq (.block (out 8 SLOTS)) (.seq (.block (car2I ++ mulI)) (toR M).inline)) s fun t => Fr base 8192 oW s t ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      tm base t.mem 736 = rho * rho * (A.X * (A.Z * A.Z * A.Z)) ∧ tm base t.mem 784 = rho * rho * (A.Y * (A.Z * A.Z)) ∧
        tm base t.mem 832 = rho * rho * (A.Z * A.Z * (A.Z * A.Z * A.Z)) := by
  obtain ⟨o0, o1, o2⟩ := ouX 8 SLOTS rho A R P x y
  have h1 : WP isa (seqC (carI ++ sqrI) (car2I ++ mulI) (ouB 8 SLOTS)) s _ := run_ok pts.fld0 (by decide) ou_run hc.ctx hA (fun _ _ => rfl)
  refine WP.seq (WP.mono (WP.seq_iff.1 h1) fun a ha => WP.seq (WP.mono ha fun b ⟨vb, _, Hb⟩ => ?_))
  have lb : CK base [] s b := .vs hc.scr.rdi vb
  have rb := hc.ck lb (by decide)
  have Fb : Fr base 8192 oW s b := (Fr.refl hc.scr).next (rs := []) lb.keep (by decide) (by have := vb.mem; rw [hc.scr.rdi] at this; exact this) (W' := [(2240, 1056)]) (by decide)
  refine WP.mono (toR_ok h rb (hM.unch Fb.unch (by rw [h.n, h.mo]; decide) hc.scr.nowrap) Hb) fun t ⟨Ft, Mt, lt, x0, x1, x2⟩ => ?_
  exact ⟨Fb.next Ft.keep (by decide) Ft.unch fun w hw => ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩, Mt, lt, by rw [x0, o0]; grind -lia, by rw [x1, o1]; grind -lia, by rw [x2, o2]; grind -lia⟩
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(736, 192), (1024, 48), (2240, 1056), (3296, 272), (3584, 64), (3648, 96), (3776, 192), (4048, 48), (6016, 64)]

/-- The sign of `Y`. -/
theorem sign_ok' {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 208 6 = 0)
    (hy : wordsVal s.mem base 784 6 < p) :
    WP isa (.block (Impl.Mont.X86_64.sub M S1 208 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 6 RY RY S1)) s fun t => Fr base 8192 [(784, 48), (1024, 48), (4048, 48)] s t ∧
      wordsVal t.mem base 784 6 < p ∧ tm base t.mem 784 = if wordsVal s.mem base 1552 6 % 2 = 1 then tm base s.mem 784 else - tm base s.mem 784 := by
  have hn := hs.nowrap
  have h6 := h.n
  have hp : 0 < p := Nat.zero_lt_of_lt hy
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sub_ok hs hM (o := 1024) (a := 208) (b := 784) (by rw [h6]; decide) (by rw [h6]; decide) (by rw [h6]; decide) (by rw [h6, h.tmp]; decide) (by rw [h6, h.tmp]; decide)
    (by rw [h6, h.tmp]; decide) (by rw [h6, h.mo]; decide) (by rw [h6, hz]; exact hp) (by rw [h6]; exact hy)) fun a ⟨ka, va⟩ => ?_
  rw [h6, hz] at va
  have Ua : Unch base [(1024, 48), (4048, 48)] s.mem a.mem := fun x hx => ka.mem x (by rw [h6]; exact hx (1024, 48) (by simp)) (by rw [h6, h.tmp]; exact hx (4048, 48) (by simp))
  have Ka : KeepRegs (clob 6) s a := ⟨fun r hr => ka.gpr r (by rw [h6]; exact hr), ka.rd, ka.wr⟩
  have ha := hs.of_keepRegs Ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (parityMask_ok ha (x := 1552) (by decide)) fun b ⟨bx, kb⟩ => ?_
  have hb := ha.of_keeps kb (by decide)
  have bm : b.mem = a.mem := kb.2.1
  rw [Ua.word (by decide) (by omega)] at bx
  rw [show decide ((Mont.word s.mem base 1552).toNat % 2 = 0) = decide (wordsVal s.mem base 1552 6 % 2 = 0) by rw [← wordsVal_mod_two _ _ _ 6 (by decide)]] at bx
  refine WP.mono (VG.Proof.Weierstrass.X86_64.sel_ok (decide (wordsVal s.mem base 1552 6 % 2 = 0)) 6 hb bx (o := 784) (a := 784) (b := 1024) (by decide) (by decide) (by decide) (by decide) (by decide)) fun t ⟨tv, kt, Ot⟩ => ?_
  rw [bm, va, Ua.wordsVal (d := 784) (by decide) (by omega)] at tv
  refine ⟨((((Fr.refl hs).next (Ka.mono (by decide)) (rs := invClob 9 |>.erase .rdi) (by decide) Ua (by simp)).regs (Keeps.regs kb) (by decide) bm).next kt (by decide) Ot.unch (by simp)), ?_, ?_⟩
  · rw [tv]; split
    · exact Nat.mod_lt _ hp
    · exact hy
  · unfold tm
    rw [tv]
    by_cases h1 : wordsVal s.mem base 1552 6 % 2 = 1
    · rw [decide_eq_false (by omega), ite_eq_left h1]; rfl
    · rw [decide_eq_true (by omega), ite_eq_right h1]
      show toM p _ ((0 + p - _) % p) = _
      rw [toM_sub (by omega), toM_zero]
      exact z_sub _

theorem rho2 : rho * rho ≠ 0 := by decide +kernel

theorem n_lt : Cv.n < 2 ^ (64 * 6) := by decide +kernel

/-- What the loop starts with, and then ends with. -/
structure St (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k k' i : Nat) (s t : State) : Prop where
  od : 0 < k → k < Cv.n → Od Cv.n k k'
  inv : ∃ a, KeepRegs (powClob 6) s a ∧ Unch base iW s.mem a.mem ∧ LI (0 < k ∧ k < Cv.n) base T xy k' a i t

theorem start_ok {s : State} (hs : Scr s base 8192) (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ (64 * 6) → Hyp Cv 55 (2 ^ (64 * 6)) xy k') {k : Nat} (hk : wordsVal s.mem base 1552 6 = k)
    {c : Prog isa} {Q : State → Prop} (hQ : ∀ k' t, St base T xy k k' 0 s t → WP isa c t Q) :
    WP isa (.seq (.block Impl.Fe48.X86_64.P384.Comb.init) (.seq Impl.Fe48.X86_64.P384.Comb.point (.seq Impl.Fe48.X86_64.P384.Comb.set.inline c))) s Q := by
  have nw := hs.nowrap
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, ab, ka, Ua, k', dk, hk'⟩ sa => ?_)
  rw [hk] at hk'
  have Ta := hT.next ka Ua (by decide) sa
  refine WP.seq (WP.mono_syms (point0_ok ra Ta (j := 0) (by decide) ab dk) fun b ⟨kb, x, y, Hb, hy⟩ sb => ?_)
  have rb := ra.ck kb (by decide)
  refine WP.seq (WP.mono_syms (set_ok rb (fun i hi => by rw [kb.unch.word (by simp [cW, RI]; omega) (by unfold RI; omega)]; exact Ra i hi) Hb) fun c ⟨kc, c12, Hc⟩ sc => ?_)
  have rc := rb.ck kc (by decide)
  have kac : CK base lpR a c := (kb.mono (by decide)).trans (kc.mono (by decide))
  refine hQ k' c ⟨hk', a, ka.mono (by decide), Ua, rc, Ta.next kac.keep kac.unch (by decide) (sc.trans sb), by rw [kc.keep.gpr _ (by decide), kb.keep.gpr _ (by decide)]; exact ab,
    (kac.unch.wordsVal (by decide) (by omega)).trans dk, kac.keep, kac.unch.mono (by decide), true, _, _, _, _, _, Hc, fun _ => ⟨c12, fun v => ?_⟩, fun h => absurd h (by decide)⟩
  have V := (hk' v.1 v.2).odd (by decide) v
  rw [hy.x, hy.y]
  exact (H k' V.1 (Nat.lt_trans V.2 n_lt)).fst

theorem loop_ok (H : ∀ k', k' % 2 = 1 → k' < 2 ^ (64 * 6) → Hyp Cv 55 (2 ^ (64 * 6)) xy k') {k k' : Nat} {s t : State} (h : St base T xy k k' 0 s t) :
    WP isa (.loop Impl.Fe48.X86_64.P384.Comb.step.inline .ne) t fun u => St base T xy k k' 55 s u := by
  obtain ⟨a, ka, Ua, I⟩ := h.inv
  have HV (v : 0 < k ∧ k < Cv.n) : Hyp Cv 55 (2 ^ (64 * 6)) xy k' := by
    have V := (h.od v.1 v.2).odd (by decide) v
    exact H k' V.1 (Nat.lt_trans V.2 n_lt)
  exact WP.mono (countLoop_ok (Q := fun t => LI (0 < k ∧ k < Cv.n) base T xy k' a 55 t) (Inv := fun r t => LI (0 < k ∧ k < Cv.n) base T xy k' a (55 - r) t) (n := 55)
    (fun r t h1 h2 hi => WP.mono (step_ok HV (by omega) hi) fun u ⟨hu, zu⟩ => ⟨by rw [show 55 - (r - 1) = 55 - r + 1 by omega]; exact hu, by
      rw [zu]; exact congrArg some (decide_eq_decide.2 (by omega))⟩) (fun _ h => h) (by decide) I) fun u hu => ⟨h.od, a, ka, Ua, hu⟩

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 208 6 = 0)
    (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ (64 * 6) → Hyp Cv 55 (2 ^ (64 * 6)) xy k') {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (comb M).inline s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 736) (tm base t.mem 784) (tm base t.mem 832) (mul k (G Cv))) := by
  have e0 : (comb M).inline = .seq (.block Impl.Fe48.X86_64.P384.Comb.init) (.seq Impl.Fe48.X86_64.P384.Comb.point (.seq Impl.Fe48.X86_64.P384.Comb.set.inline
    (.seq (.loop Impl.Fe48.X86_64.P384.Comb.step.inline .ne) (.seq (.block (out 8 SLOTS)) (.seq (.block (car2I ++ mulI)) (.seq (toR M).inline
      (.block (Impl.Mont.X86_64.sub M S1 208 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 6 RY RY S1)))))))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine start_ok hs hT H hk fun k' c Sc => WP.seq (WP.mono (loop_ok H Sc) fun d Sd => ?_)
  obtain ⟨a, ka, Ua, Id⟩ := Sd.inv
  obtain ⟨z, A, R, P, x, y, HA, _, hA⟩ := Id.acc
  have hA := hA rfl
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Id.unch).cover (by decide)
  have kad : KeepRegs (powClob 6) s d := ka.trans (Id.keep.mono (by decide))
  have v (o : Nat) (ho : o = 208 ∨ o = 1552) : wordsVal d.mem base o 6 = wordsVal s.mem base o 6 := Uad.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (WP.seq_iff.1 (conv_ok h Id.rdy (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) HA)) fun _ h' => WP.seq (WP.mono (WP.seq_iff.1 h') fun _ h' => WP.seq (WP.mono h'
    fun e ⟨Fe, Me, le, ex, ey, ez⟩ => ?_)))
  have w (o : Nat) (ho : o = 208 ∨ o = 1552) : wordsVal e.mem base o 6 = wordsVal s.mem base o 6 := (Fe.unch.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)).trans (v o ho)
  refine WP.mono (sign_ok' h Fe.scr Me ((w 208 (by simp)).trans hz) (le _ (by simp))) fun t ⟨Ft, lt, ty⟩ => ?_
  rw [w 1552 (by simp), hk] at ty
  have Ut : Unch base fW s.mem t.mem := ((Uad.trans Fe.unch).trans Ft.unch).cover (by decide)
  have tv (o : Nat) (ho : o = 736 ∨ o = 832) : wordsVal t.mem base o 6 = wordsVal e.mem base o 6 := Ft.unch.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  have te (o : Nat) (ho : o = 736 ∨ o = 832) : tm base t.mem o = tm base e.mem o := by unfold tm; rw [tv o ho]
  refine ⟨kad.trans ((Fe.keep.trans Ft.keep).mono (by decide)), Ut, hM.unch Ut (by rw [h.n, h.mo]; decide) nw, ?_, fun h0 h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [tv _ (by simp)]; exact le _ (by simp), lt, by rw [tv _ (by simp)]; exact le _ (by simp)⟩
  · have V := (Sd.od h0 h1).odd (by decide) ⟨h0, h1⟩
    exact res_rep (H k' V.1 (Nat.lt_trans V.2 n_lt)) rho2 (by decide) h0 h1 (Sd.od h0 h1) (hA ⟨h0, h1⟩) ((te _ (by simp)).trans ex) ey ((te _ (by simp)).trans ez) ty
end

end VG.Proof.Fe48.X86_64.P384.Comb
