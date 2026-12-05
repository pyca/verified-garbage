module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521JointAvx2
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521CombAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX2: `[k]G` by the comb

The addition's blocks are those of AVX512_IFMA's comb (`Comb.lean`), with the second factors of products in their slots and
`x + ((y - x) & mask)` for a selection by a mask: the same checks hold of them. An entry is selected by `selPassY`, which gives
zeros for a digit of zero, whose sum the mask then discards.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.Avx2.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521.Avx2
open VG.Impl.Fe48.X86_64.P521 (SLOTS S1 KS RY)
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Comb (t1 a1O a2O a3O a4O mK kPar cX maX words_eq put_ok booth_ok sub_in Far z_sub)
open VG.Proof.Fe48.X86_64.P521.Comb (Tab table_ok)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The addition -/

/-- Where products take their second factors. -/
abbrev yp : Nat := Vec.avx2.yp 9

/-- The places of `Comb.lean`'s outputs, with the second factors in their slots. -/
def mo (l : List Out) : List Out := l.map fun o => if o.b = 9 then { o with b := yp } else o

theorem outX_mo {m : Nat} [NeZero m] (x : Nat → Fin m) (l : List Out) : outX x (mo l) = outX x l := by
  funext i
  unfold outX mo
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some o => simp only [Option.map_some, Option.getD_some]; split <;> rfl

/-- The accumulator's elements `[ZZ, ZZZ, Y, X]`, `R` and `P`, and an entry, whose `y` has a sign. -/
def cK : List Ent := [⟨145, 0, 1⟩, ⟨145, 1, 1⟩, ⟨145, 2, 2⟩, ⟨145, 3, 4⟩, ⟨154, 2, 3⟩, ⟨154, 3, 5⟩, ⟨136, 0, 1⟩, ⟨136, 1, 2⟩]

def maB : List Blk := [.lin (mo (a1O 9 136)) Impl.Fe48.X86_64.P521.Avx2.Comb.madd1, .mul, .lin (mo (a2O 9 136)) Impl.Fe48.X86_64.P521.Avx2.Comb.madd2, .mul, .lin (mo (a3O 9 136)) Impl.Fe48.X86_64.P521.Avx2.Comb.madd3, .mul]

theorem run : Run par0 9 yp [(4480, 1408)] cK maB (mK 9 136) := by decide +kernel
theorem a4 (k : Bool) : linChk (kPar par0 k) 9 (mK 9 136) (a4O 9 136 k) Impl.Fe48.X86_64.P521.Avx2.Comb.madd4 = some () := by cases k <;> decide +kernel
theorem le (k : Bool) : LeK (outK (mK 9 136) (a4O 9 136 k) 1) cK := by cases k <;> decide +kernel

theorem seqX_maB {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x maB = seqX x (Fe48.X86_64.Comb.maB 9 136 SLOTS) := by
  simp only [maB, Fe48.X86_64.Comb.maB, seqX, Blk.val, outX_mo]

theorem kPar_par {s : State} {k : Bool} (hc : Ctx (kPar par0 k) s) : Ctx par0 s :=
  have hk : (kPar par0 k).cst.length = 24 := by cases k <;> rfl
  have hl : par0.cst.length = 20 := rfl
  ⟨hc.win, hc.small, hc.rd, hc.sep, fun d hd => hc.crd d (by omega), fun d hd => hc.csep d (by omega), fun i hi => by
      refine (hc.cst i (by omega)).trans (congrArg _ ?_)
      show (par0.cst ++ _).getD i 0 = par0.cst.getD i 0
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi], hc.cb⟩

theorem a4_ok {s : State} {k : Bool} (hc : Ctx (kPar par0 k) s) {x y : Nat → Fin p} (hH : Holds 0 9 s (mK 9 136) x)
    (hy : ∀ i < 8, outX x (a4O 9 136 k) i = y i) : WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.madd4) s fun t => Vs par0 s t ∧ Holds 0 9 t cK y := by
  refine WP.mono (lin_ok (P := kPar par0 k) (x := x) (by cases k <;> decide) hc hH (a4 k)) fun t ⟨⟨_, r⟩, h'⟩ => ?_
  have v := r.vs hc.small
  exact ⟨⟨v.eq, v.mem⟩, holds_le h' (le k) hy⟩

/-- An addition of the point for which `R` and `P` are, or none; and the next one's `R` and `P`. -/
theorem madd_ok {s : State} {k : Bool} (hc : Ctx (kPar par0 k) s) {A : J3 p} {R P' x y : Fin p} (hH : Holds 0 9 s cK (cX 1 A R P' x y))
    {B : J3 p} (hB : B = if k then A else A.next R P') :
    WP isa Impl.Fe48.X86_64.P521.Avx2.Comb.madd.inline s fun t => Vs par0 s t ∧ ∃ x' y', Holds 0 9 t cK (cX 1 B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) x' y') := by
  have e0 : Impl.Fe48.X86_64.P521.Avx2.Comb.madd.inline = .seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.madd1) (.seq (.block (mulSplit ++ mulTiles)) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.madd2) (.seq (.block (mulSplit ++ mulTiles))
    (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.madd3) (.seq (.block (mulSplit ++ mulTiles)) (.block Impl.Fe48.X86_64.P521.Avx2.Comb.madd4)))))) := rfl
  obtain ⟨x', y', hx⟩ := maX 9 136 SLOTS 1 A R P' x y k B hB
  rw [Fin.mul_one, Fin.mul_one] at hx
  have h1 := run_ok pts.fld0 (by decide) run (kPar_par hc) hH (fun _ _ => rfl)
  rw [e0]
  have h2 : WP isa (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) maB) s fun t => WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.madd4) t fun u =>
      Vs par0 s u ∧ ∃ x' y', Holds 0 9 u cK (cX 1 B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) x' y') :=
    WP.mono h1 fun t ⟨v, _, ht⟩ => WP.mono (a4_ok (hc.vs (by show 4 ≤ (par0.cst ++ _).length; cases k <;> decide) ⟨v.eq, v.mem⟩) ht
      fun i hi => by rw [seqX_maB]; exact hx i hi) fun u ⟨v', hu⟩ => ⟨v.trans v', x', y', hu⟩
  exact WP.seq (WP.mono (WP.seq_iff.1 h2) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h =>
    WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq h)))))

/-! ## The working space -/

section
variable {base : Addr}

/-- What the loop's code writes: the entry selected, and the slots. -/
def cW : List (Nat × Nat) := [(2880, 144), (3328, 2560)]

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

/-- What the blocks need: the constants at `r10`. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KAt base 2560 s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 2560

theorem CR.ck {rs : List Reg} {s t : State} (h : CR base s) (k : CK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctxG_ok h.scr h.r10 (cst := kwLit2) (by decide) h.kok

/-- The mask that keeps the accumulator. -/
def Mk (base : Addr) (z : Bool) (m : Mem) : Prop := ∀ i < 4, Mont.word m base (2560 + 160 + 8 * i) = sg z

theorem Mk.ctx {s : State} (hc : CR base s) {z : Bool} (h : Mk base z s.mem) : Ctx (kPar par0 z) s :=
  ctxG_ok hc.scr hc.r10 (cst := kwLit2 ++ List.replicate 4 (if z then 2 ^ 64 - 1 else 0)) (by cases z <;> decide) fun i hi => by
    have hi : i < 24 := by cases z <;> exact hi
    by_cases h3 : i < 20
    · rw [hc.kok i h3]
      exact congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h3])
    · have e := h (i - 20) (by omega)
      rw [show 2560 + 160 + 8 * (i - 20) = 2560 + 8 * i by omega] at e
      rw [e]
      clear e h
      rcases (by omega : i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23) with rfl | rfl | rfl | rfl <;> cases z <;> decide

/-- Elements in the slots up to `ST` are kept where nothing is written there. -/
theorem cK_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 4192 ≤ w.1 ∨ w.1 + w.2 ≤ 3328) {x : Nat → Fin p} (h : Holds 0 9 s cK x) : Holds 0 9 t cK x :=
  holds_un 3328 4192 hs ht hU hW (by decide) h

end

/-! ## The entries -/

section
variable {base T : Addr}

/-- The magnitude into `r8`, and `r12` all ones for a digit of zero. -/
theorem index_ok {s : State} {m : Nat} (hm : m ≤ 64) (ha : s.gpr .rax = BitVec.ofNat 64 m) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.index) s fun t => (t.gpr .r8 = BitVec.ofNat 64 m ∧ t.gpr .r12 = sg (decide (m = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.r8, .r12] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  unfold Impl.Fe48.X86_64.P521.Avx2.Comb.index Impl.Fe48.X86_64.CombAvx2.index
  xrun [ha, e6]
  have e : ∀ m < 65, 0#64 - BitVec.setWidth 64 (BitVec.ofBool (decide ((BitVec.ofNat 64 m).toNat < BitVec.toNat (1 : BitVec 64)))) = sg (decide (m = 0)) := by
    decide +kernel
  exact e m (by omega)

theorem wv_zero {m : Mem} {A : Addr} : ∀ (n a : Nat), (∀ i < n, Mont.word m A (a + 8 * i) = 0) → wordsVal m A a n = 0
  | 0, _, _ => rfl
  | n + 1, a, h => by
    rw [wordsVal, wv_zero n (a + 8) fun i hi => by rw [Nat.add_assoc, show 8 + 8 * i = 8 * (i + 1) by omega]; exact h (i + 1) (by omega)]
    have h0 := h 0 (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0]
    rfl

theorem wv_off {m : Mem} {A : Addr} {a d n : Nat} : wordsVal m (A + BitVec.ofNat 64 a) d n = wordsVal m A (a + d) n :=
  words_eq n d (a + d) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

/-- The entry of digit `j`: zeros for a digit of zero. -/
def ent (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) : Fin p × Fin p := if bmag 7 k j = 0 then (0, 0) else xy j (ei k j)

/-- The words of the entry that `selPassY` selects. -/
theorem sel_words {s t : State} {X : Addr} {m : Nat} (hm : m ≤ 64)
    (hv : ∀ c < 9, t.mem.readW (off base (2880 + 16 * c)) 128 = VG.Proof.Weierstrass.X86_64.accVal s.mem X 144 (16 * ·) m 64 c) :
    ∀ i < 18, Mont.word t.mem base (2880 + 8 * i) = if m = 0 then 0 else s.mem.readW (X + BitVec.ofNat 64 (144 * (m - 1) + 8 * i)) 64 := by
  intro i hi
  have h := congrArg (BitVec.extractLsb' (8 * (8 * (i % 2))) (8 * 8)) (hv (i / 2) (by omega))
  rw [readW_extract _ _ (by omega)] at h
  unfold off at h
  rw [Offset.add_add, show 2880 + 16 * (i / 2) + 8 * (i % 2) = 2880 + 8 * i by omega] at h
  show t.mem.readW (off base (2880 + 8 * i)) 64 = _
  unfold off
  rw [h, VG.Proof.Weierstrass.X86_64.accVal]
  by_cases h0 : m = 0
  · rw [ite_eq_right (by omega), ite_eq_left h0]
    exact BitVec.eq_of_toNat_eq (by simp)
  · rw [ite_eq_left ⟨by omega, hm⟩, ite_eq_right h0, readW_extract _ _ (by omega), Offset.add_add]
    congr 3
    omega

/-- What the code of `point` has done when it stores the entry. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (s g : State) : Prop where
  ck : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s g
  r9 : g.gpr .r9 = sg (decide (bcar 7 k (j + 1) = 1))
  r12 : g.gpr .r12 = sg (decide (bmag 7 k j = 0))
  ent : EntR (ent xy k j).1 (ent xy k j).2 g
  ue : Unch base [(2880, 144)] s.mem g.mem

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 3024 10 = 2 ^ 64 * k) {Q : State → Prop}
    (hQ : ∀ g, PG base xy k j s g → WP isa (.block saveE) g Q) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode) s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have he := ei_lt k j
  have hm := bmag_le (w := 7) (by decide) k j
  unfold Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (booth_ok hs (N := 10) (by decide) (by omega) hj hb hN) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (index_ok hm a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ sc => ?_
  have k0 : KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  rw [sb, sa, hT.sym] at cd
  rw [WP.block_append_iff]
  refine WP.mono (selPassYSt_ok hc' (X := T + BitVec.ofNat 64 (9216 * j)) (a := bmag 7 k j) (o := 2880) (n := 9) (st := 144) (H := 64)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by rw [kc.gpr _ (by decide)]; exact b8) cd
    (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) (by omega)) (by decide)) fun d ⟨hv, O, kd⟩ => ?_
  rw [m0] at hv
  have hw := sel_words hm hv
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 2880 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.EN).signExtend 64 = BitVec.ofNat 64 2880 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s f :=
    ⟨(k0.trans (kd.mono (by decide))).trans (kf.mono (by decide)), by rw [fm, ← m0]; exact O.unch.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 2880 := by rw [fd, hd.rdi]
  have tv := hT.val j hj _ he
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal f.mem (f.gpr .rdx) (8 * o) 9 =
      if bmag 7 k j = 0 then 0 else wordsVal s.mem T (9216 * j + 144 * ei k j + 8 * o) 9 := by
    rw [fd', wv_off, fm]
    by_cases h0 : bmag 7 k j = 0
    · rw [ite_eq_left h0]
      exact wv_zero 9 _ fun i hi => by
        rw [Nat.add_assoc, ← Nat.mul_add, hw _ (by omega), ite_eq_left h0]
    · rw [ite_eq_right h0]
      refine words_eq 9 _ _ fun i hi => ?_
      rw [Nat.add_assoc, ← Nat.mul_add, hw _ (by omega), ite_eq_right h0]
      show _ = s.mem.readW (off T _) 64
      unfold off
      rw [Offset.add_add, show ei k j = bmag 7 k j - 1 by unfold ei; rw [ite_eq_right h0],
        show 9216 * j + (144 * (bmag 7 k j - 1) + 8 * (o + i)) = 9216 * j + 144 * (bmag 7 k j - 1) + 8 * o + 8 * i by omega]
  have w0 : wordsVal f.mem (f.gpr .rdx) 0 9 = if bmag 7 k j = 0 then 0 else wordsVal s.mem T (9216 * j + 144 * ei k j) 9 :=
    (wv 0 (Or.inl rfl)).trans (by rw [Nat.mul_zero, Nat.add_zero])
  have w1 : wordsVal f.mem (f.gpr .rdx) 72 9 = if bmag 7 k j = 0 then 0 else wordsVal s.mem T (9216 * j + 144 * ei k j + 72) 9 :=
    (wv 9 (Or.inr rfl)).trans (by rw [show 8 * 9 = 72 from rfl])
  have lt (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal f.mem (f.gpr .rdx) (8 * o) 9 < 2 ^ 521 := by
    rw [wv o ho]
    split
    · decide
    · rcases ho with rfl | rfl
      · exact Nat.lt_trans tv.1.1 p_lt
      · exact Nat.lt_trans tv.1.2 p_lt
  rw [WP.block_append_iff]
  refine WP.mono (gEnt_ok (lt 0 (Or.inl rfl)) (lt 9 (Or.inr rfl)) fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, He⟩ => ?_
  have lg : CK base [] f g := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  refine hQ g ⟨k1.trans (lg.mono (by simp)), ?_, ?_, ?_, by rw [gm, fm, ← m0]; exact O.unch.mono (by decide)⟩
  · rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  · rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12
  · rw [w0, w1] at He
    unfold ent
    by_cases h0 : bmag 7 k j = 0
    · rw [ite_eq_left h0, ite_eq_left h0, toM_zero] at He
      rw [ite_eq_left h0]
      exact He
    · rw [ite_eq_right h0, ite_eq_right h0] at He
      rw [ite_eq_right h0, tv.2]
      exact He

/-- The accumulator's elements but the entry. -/
def cS : List Ent := cK.take 6

def svO : List Out := ((List.range 6).map fun i => ⟨(cS.getD i .zero).b, (cS.getD i .zero).k, t1 (4 + i)⟩) ++ [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem sv_chk : linChk par0 9 (ntK 9 0 ++ cS) svO ((List.range 9).map fun i => Vec.avx2.sts 9 SLOTS SE i i) = some () := by decide +kernel
theorem sv_le : LeK (outK (ntK 9 0 ++ cS) svO 1) cK := by decide +kernel

theorem cS_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 4192 ≤ w.1 ∨ w.1 + w.2 ≤ 3616) {x : Nat → Fin p} (h : Holds 0 9 s cS x) : Holds 0 9 t cS x :=
  holds_un 3616 4192 hs ht hU hW (by decide) h

theorem save_ok {s : State} (hc : CR base s) {b : Bool} (h9 : s.gpr .r9 = sg b) {x y : Fin p} (hE : EntR x y s) {A : J3 p} {R P : Fin p} {x₀ y₀ : Fin p}
    (hA : Holds 0 9 s cS (cX 1 A R P x₀ y₀)) : WP isa (.block saveE) s fun t => CK base [] s t ∧ Holds 0 9 t cK (cX 1 A R P x (sgn b y)) := by
  unfold saveE
  rw [WP.block_append_iff]
  refine WP.mono (sign_ok h9 hE) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
  have la : CK base [] s a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
  have ra := hc.ck la (by decide)
  have Aa : Holds 0 9 a cS (cX 1 A R P x₀ y₀) := cS_un hc.scr.rdi ra.scr.rdi (W := []) (by rw [am]; exact Unch.refl _ _ _) (by simp) hA
  refine WP.mono (lin_ok (P := par0) (by decide) ra.ctx (holds_app Ea Aa) sv_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  refine ⟨la.trans (.vs ra.scr.rdi (r.vs ra.ctx.small)), holds_le ht sv_le fun i hi => ?_⟩
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact one_term _ _

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 3024 10 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 9 s cS (cX 1 A R P x₀ y₀)) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode) s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧ t.gpr .r12 = sg (decide (bmag 7 k j = 0)) ∧
      Holds 0 9 t cK (cX 1 A R P (ent xy k j).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (ent xy k j).2)) :=
  pointG_ok hc hT hj hb hN fun _ h => by
    have hg := hc.ck h.ck (by decide)
    exact WP.mono (save_ok hg h.r9 h.ent (cS_un hc.scr.rdi hg.scr.rdi h.ue (by decide) hA)) fun t ⟨lt, Ht⟩ =>
      ⟨h.ck.trans (lt.mono (by simp)), (lt.keep.gpr _ (by decide)).trans h.r12, Ht⟩

/-- The entry's elements. -/
def eK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 2⟩]
def s0O : List Out := [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem s0_chk : linChk par0 9 (ntK 9 0) s0O ((List.range 9).map fun i => Vec.avx2.sts 9 SLOTS SE i i) = some () := by decide +kernel
theorem s0_le : LeK (outK (ntK 9 0) s0O 1) eK := by decide +kernel

theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 3024 10 = 2 ^ 64 * k) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode) s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧
      Holds 0 9 t eK (eX (ent xy k j).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (ent xy k j).2)) :=
  pointG_ok hc hT hj hb hN fun g h => by
    have hg := hc.ck h.ck (by decide)
    unfold saveE
    rw [WP.block_append_iff]
    refine WP.mono (sign_ok h.r9 h.ent) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
    have la : CK base [] g a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
    have ra := hg.ck la (by decide)
    refine WP.mono (lin_ok (P := par0) (by decide) ra.ctx Ea s0_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
    refine ⟨(h.ck.trans (la.mono (by simp))).trans ((CK.vs (rs := []) ra.scr.rdi (r.vs ra.ctx.small)).mono (by simp)), holds_le ht s0_le fun i hi => ?_⟩
    have hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact one_term _ _
end

/-! ## The loop -/

section
variable {base T : Addr}

/-- What the loop writes. -/
def lpW : List (Nat × Nat) := (2720, 32) :: cW

def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- The loop's invariant before digit `i + 1`, for a scalar that is valid if `V`. -/
structure LI (V : Prop) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k : Nat) (s : State) (i : Nat) (t : State) : Prop where
  rdy : CR base t
  tab : Tab base T xy t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  dg : wordsVal t.mem base 3024 10 = 2 ^ 64 * k
  keep : KeepRegs lpR s t
  unch : Unch base lpW s.mem t.mem
  acc : ∃ (z : Bool) (A : J3 p) (R P x y : Fin p), Holds 0 9 t cK (cX 1 A R P x y) ∧ (i < 75 → t.gpr .r12 = sg z ∧ (V → Sum Cv k (i + 1) z A R P)) ∧
    (i = 75 → V → InvJ Cv A.X A.Y A.Z (zmul (bpart 7 k 75) (G Cv)))
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {k : Nat}

theorem cK_cS {t : State} {A : J3 p} {R P x y : Fin p} (h : Holds 0 9 t cK (cX 1 A R P x y)) : Holds 0 9 t cS (cX 1 A R P x y) :=
  holds_le h (by decide) fun i _ => rfl

/-- The entry `(x, y)` is digit `j`'s if the digit is not zero. -/
def IsEnt (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (x y : Fin p) : Prop :=
  bmag 7 k j ≠ 0 → x = (xy j (ei k j)).1 ∧ y = sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2

theorem isEnt (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) :
    IsEnt xy k j (ent xy k j).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (ent xy k j).2) := fun h0 => by
  unfold ent; rw [ite_eq_right h0]; exact ⟨rfl, rfl⟩

theorem ent_rep (H : Hyp Cv 75 (2 ^ 521) xy k) {j : Nat} (hj : j < 75) {x y : Fin p} (he : IsEnt xy k j x y) :
    bmag 7 k j ≠ 0 → Rep Cv x y 1 (bentry Cv 7 k j) := fun h0 => by
  obtain ⟨rfl, rfl⟩ := he h0
  exact H.ent hj h0

/-- The next sum, from any entry where the digit is zero. -/
theorem next' (H : Hyp Cv 75 (2 ^ 521) xy k) {i : Nat} (hi : i + 1 < 75) {B : J3 p} (hB : InvJ Cv B.X B.Y B.Z (zmul (bpart 7 k (i + 1)) (G Cv)))
    {x y : Fin p} (he : IsEnt xy k (i + 1) x y) :
    Sum Cv k (i + 2) (decide (bmag 7 k (i + 1) = 0)) B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) := by
  obtain ⟨t, ht, hn⟩ := H.ord
  exact sum_next H.law H.am3 H.gen H.booth ht hn H.odd H.lt (by omega) hi hB (ent_rep H hi he)

/-- The next digit's entry, if there is one. -/
theorem next_ok {s : State} (hc : CR base s) (hT : Tab base T xy s) {i : Nat} (hi : i + 1 ≤ 75) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1))
    (hz : s.zf = some (decide (i + 1 = 75))) (hN : wordsVal s.mem base 3024 10 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 9 s cK (cX 1 A R P x₀ y₀)) :
    WP isa (.ite .e (.block []) (.block Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode)) s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧
      ∃ x y, Holds 0 9 t cK (cX 1 A R P x y) ∧ (i + 1 < 75 → t.gpr .r12 = sg (decide (bmag 7 k (i + 1) = 0)) ∧ IsEnt xy k (i + 1) x y) := by
  refine WP.ite (decide (i + 1 = 75)) hz (fun h => ?_) fun h => ?_
  · exact WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, _, _, hA, fun h' => absurd (of_decide_eq_true h) (by omega)⟩
  · have h := of_decide_eq_false h
    exact WP.mono (point_ok hc hT (by omega) hb hN (cK_cS hA)) fun t ⟨kt, t12, Ht⟩ => ⟨kt, _, _, Ht, fun _ => ⟨t12, isEnt xy k (i + 1)⟩⟩

theorem cmp_ok (s : State) {i : Nat} (hi : i ≤ 75) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm 75)]) s fun t => (t.zf = some (decide (i = 75)) ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (75 : BitVec 32) = BitVec.ofNat 64 75 := by decide
  have e : ∀ i < 76, (BitVec.ofNat 64 i - BitVec.ofNat 64 75 == 0) = decide (i = 75) := by decide
  xrun [hb, e6, e i (by omega)]

theorem step_ok {V : Prop} (H : V → Hyp Cv 75 (2 ^ 521) xy k) {s t : State} {i : Nat} (hi : i < 75) (I : LI V base T xy k s i t) :
    WP isa Impl.Fe48.X86_64.P521.Avx2.Comb.step.inline t fun u => LI V base T xy k s (i + 1) u ∧ u.zf = some (decide (i + 1 = 75)) := by
  have e0 : Impl.Fe48.X86_64.P521.Avx2.Comb.step.inline = .seq (.block (Impl.Fe48.X86_64.P521.Avx2.Comb.putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 75)] : List Instr)))
    (.seq (.ite .e (.block []) (.block Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode)) (.seq Impl.Fe48.X86_64.P521.Avx2.Comb.madd.inline (.block [.alu .cmp .rbx (.imm 75)]))) := rfl
  obtain ⟨z, A, R, P, x, y, HA, hz, _⟩ := I.acc
  obtain ⟨h12, hS⟩ := hz hi
  have hs := I.rdy.scr
  have nw := hs.nowrap
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (put_ok hs (o := 160) (by decide) (by decide) I.rdy.r10 4 (Nat.le_refl _)) fun a ⟨ka, ua, wa⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := 75) hi (by decide) (by rw [ka.gpr _ (by decide)]; exact I.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kb : KeepRegs [.rbx] a b := ⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩
  have kab : KeepRegs [.rbx] t b := (ka.mono (by decide)).trans kb
  have ub : Unch base [(2720, 32)] t.mem b.mem := by rw [bm]; exact ua
  have hb : CR base b := ⟨hs.of_keepRegs kab (by decide), I.rdy.kok.unch ub (by decide), (kab.gpr _ (by decide)).trans I.rdy.r10⟩
  have Tb := I.tab.next kab ub (by decide) (sb.trans sa)
  have mb : Mk base z b.mem := fun i hi => by rw [bm, wa i hi, h12]
  have db : wordsVal b.mem base 3024 10 = 2 ^ 64 * k := by rw [ub.wordsVal (by decide) (by omega)]; exact I.dg
  have Hb := cK_un hs.rdi hb.scr.rdi ub (by decide) HA
  refine WP.seq (WP.mono_syms (next_ok hb Tb hi bb bz db Hb) fun c ⟨kc, x', y', Hc, hc⟩ sc => ?_)
  have rc := hb.ck kc (by decide)
  have mc : Mk base z c.mem := fun i hi => by rw [kc.unch.word (by simp [cW]; omega) (by omega)]; exact mb i hi
  refine WP.seq (WP.mono_syms (madd_ok (mc.ctx rc) Hc rfl) fun d ⟨vd, x'', y'', Hd⟩ sd => ?_)
  have kd : CK base [] c d := .vs rc.scr.rdi vd
  have rd := rc.ck kd (by decide)
  have kbd := kc.trans (kd.mono (by simp))
  have db' : d.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [kbd.keep.gpr _ (by decide)]; exact bb
  refine WP.mono_syms (cmp_ok d hi db') fun e ⟨⟨ez, eb, em⟩, ke⟩ se sy => ?_
  have kbe : CK base lpR b e := (kbd.mono (by decide)).trans (.regs (ke.mono (by decide)) em)
  have re := hb.ck kbe (by decide)
  refine ⟨⟨re, Tb.next kbe.keep kbe.unch (by decide) (se.trans (sd.trans sc)), eb, ?_, (I.keep.trans (kab.mono (by decide))).trans kbe.keep, ?_,
    decide (bmag 7 k (i + 1) = 0), _, _, _, x'', y'',
    cK_un rd.scr.rdi re.scr.rdi (W := []) (by rw [em]; exact Unch.refl _ _ _) (by simp) Hd, fun h => ?_, fun h => ?_⟩, ez⟩
  · rw [kbe.unch.wordsVal (by decide) (by omega)]; exact db
  · exact ((I.unch.trans ub).trans kbe.unch).mono (by decide)
  · obtain ⟨c12, he⟩ := hc h
    exact ⟨by rw [ke.gpr _ (by decide), kd.keep.gpr _ (by decide)]; exact c12, fun v => next' (H v) h (hS v) he⟩
  · rw [← h]; exact hS
end

section
variable {base T : Addr}

def seK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 2⟩, ⟨136, 3, 1⟩]
def seX (x y : Fin p) (i : Nat) : Fin p := match i with | 0 => x | 1 => y | _ => 1
def seO : List Out := [⟨145, 0, t1 2⟩, ⟨145, 1, t1 2⟩, ⟨145, 2, t1 1⟩, ⟨145, 3, t1 0⟩, ⟨154, 2, t1 1⟩, ⟨154, 3, t1 0⟩, ⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem se_chk : linChk par0 9 seK seO ((List.range 9).flatMap fun i =>
    [Vec.avx2.lds 9 SLOTS i SE i, Vec.avx2.prm i i 3 3 1 0, Vec.avx2.sts 9 SLOTS SA i i, Vec.avx2.sts 9 SLOTS SB i i]) = some () := by decide +kernel
theorem se_le : LeK (outK seK seO 1) cK := by decide +kernel

theorem ones_ok (s : State) : WP isa (.block [.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)]) s fun t =>
    (t.gpr .r12 = sg true ∧ t.mem = s.mem) ∧ KeepRegs [.r12] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem set_ok {s : State} (hc : CR base s) {x y : Fin p} (hE : Holds 0 9 s eK (eX x y)) :
    WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.set) s fun t => CK base [.rax, .r12] s t ∧ t.gpr .r12 = sg true ∧ Holds 0 9 t cK (cX 1 ⟨x, y, 1⟩ y x x y) := by
  have hn := hc.scr.nowrap
  unfold Impl.Fe48.X86_64.P521.Avx2.Comb.set
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hc.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa ax 8 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (one_ok sb) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((3352, 8) :: (List.range 8).map fun i => (3352 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have hW : ∀ w ∈ ((3352, 8) :: (List.range 8).map fun i => (3352 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 3328 ≤ w.1 ∧ w.1 + w.2 ≤ 3616 := by
    decide
  have kl (l : Nat) (hl : l < 3) {u : Nat} {z : Fin p} (h' : Hd 0 9 s ⟨136, l, u⟩ z) : Hd 0 9 c ⟨136, l, u⟩ z :=
    hd_unch hc.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 136), (by decide : 136 + 9 ≤ 2 ^ 20), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 9 c seK (seX x y) := by
    intro i hi
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact kl 0 (by decide) (hE 0 (by decide))
    · exact kl 1 (by decide) (hE 1 (by decide))
    · exact (ment_hd sc'.rdi (by decide)).2 (ment_one c3 fun i hi => by rw [Uc.word (by simp; omega) (by omega)]; exact zb i hi)
  have lc : CK base [.rax, .r12] s c := ⟨((ka.trans (kb.mono (by simp))).trans kc).mono (by decide), U.cover fun w hw => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := hc.ck lc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (P := par0) (by decide) rc.ctx Hc se_chk) fun f ⟨⟨_, r⟩, hf⟩ => ?_
  have lf : CK base [] c f := .vs rc.scr.rdi (r.vs rc.ctx.small)
  refine WP.mono (ones_ok f) fun t ⟨⟨t12, tm⟩, kt⟩ => ⟨(lc.trans (lf.mono (by simp))).trans (.regs (kt.mono (by decide)) tm), t12, ?_⟩
  have rf := rc.ck lf (by decide)
  refine cK_un rf.scr.rdi ((kt.gpr _ (by decide)).trans rf.scr.rdi) (W := []) (by rw [tm]; exact Unch.refl _ _ _) (by simp)
    (holds_le hf se_le fun i hi => ?_)
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine (one_term _ _).trans ?_ <;> simp [Fe48.X86_64.Comb.cX, seX, Fin.mul_one]
end

section
variable {base T : Addr}

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1704, 72), (2560, 192), (3024, 80)]

theorem zero_ok {s : State} (hs : Scr s base 8192) : WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc Impl.Fe48.X86_64.P521.Avx2.Comb.KD) .rax]) s fun t =>
    (Mont.word t.mem base 3024 = 0 ∧ Unch base [(3024, 8)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc Impl.Fe48.X86_64.P521.Avx2.Comb.KD) = t.gpr .rdi + BitVec.ofNat 64 3024 := ea_sc t _
  have w := in_wr hs (d := 3024) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, hdi, w]
  exact ⟨word_writeW_self .., (writeW_outside s.mem base _ (by omega)).unch⟩

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.KC)), .alu32 .xor .rbx (.reg .rbx)]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2560 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P521.Avx2.Comb.KC).signExtend 64 = BitVec.ofNat 64 2560 := by decide
  xrun [i1]

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P521.Avx2.Comb.init) s fun t => CR base t ∧ t.gpr .rbx = 0 ∧
    KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∃ k', wordsVal t.mem base 3024 10 = 2 ^ 64 * k' ∧
      (0 < wordsVal s.mem base 2296 9 → wordsVal s.mem base 2296 9 < Spec.P521.curve.n → Od Spec.P521.curve.n (wordsVal s.mem base 2296 9) k') := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P521.Avx2.Comb.init
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 9 ha (o := 3032) (a := 2296) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.X86_64.oddScalar_ok hb (n := 9) (nv := Spec.P521.curve.n) (k := 3032) (t := 1704) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)) fun c ⟨⟨tv, ht, he, cv⟩, kc, Uc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [bv] at he cv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 24) (o := 2560) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hc.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e :=
    (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans ((kd.mono (by decide)).trans (ke.mono (by decide)))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kat_of dv, by rw [e10, hd.rdi]⟩, eb, K, ?_,
    if wordsVal s.mem base 2296 9 % 2 = 1 then wordsVal s.mem base 2296 9 else tv, ?_, fun h0 h1 => ?_⟩
  · rw [em]; exact ((Ua.trans Ob.unch).trans (Uc.trans Ud)).cover (by decide)
  · have z : Mont.word e.mem base 3024 = 0 := by
      rw [em, Ud.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    rw [wordsVal, z, em, Ud.wordsVal (by decide) (by omega), cv]
    exact Nat.zero_add _
  · unfold Od
    split
    · rfl
    · rcases he with he | he <;> omega
end

section
variable {base T : Addr}

def ouO : List Out := [⟨0, 0, t1 3⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 0⟩, ⟨0, 3, t1 0⟩, ⟨yp, 0, t1 1⟩, ⟨yp, 1, t1 0⟩, ⟨yp, 2, t1 1⟩, ⟨yp, 3, t1 1⟩]
def ouB : List Blk := [.lin ouO Impl.Fe48.X86_64.P521.Avx2.Comb.out, .mul]

theorem ou_run : Run par0 9 yp [(4480, 1408)] cK ouB one4 := by decide +kernel

theorem ouX {m : Nat} [NeZero m] (A : J3 m) (R P x y : Fin m) : seqX (cX 1 A R P x y) ouB 0 = A.X * (A.Z * A.Z * A.Z) ∧
    seqX (cX 1 A R P x y) ouB 1 = A.Y * (A.Z * A.Z) ∧ seqX (cX 1 A R P x y) ouB 2 = A.Z * A.Z * (A.Z * A.Z * A.Z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ouB, seqX, Blk.val, outX, ouO, t1, evF, ml4, Fe48.X86_64.Comb.cX, fin1, Fin.one_mul, Fin.mul_one]

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(1072, 288), (1992, 144), (2224, 72), (3328, 2560)]

theorem conv_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A : J3 p} {R P x y : Fin p}
    (hA : Holds 0 9 s cK (cX 1 A R P x y)) :
    WP isa (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.out) (.seq (.block (mulSplit ++ mulTiles)) (toW M).inline)) s fun t => Fr base oW s t ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      tm base t.mem 1072 = 2 * (A.X * (A.Z * A.Z * A.Z)) ∧ tm base t.mem 1144 = 2 * (A.Y * (A.Z * A.Z)) ∧ tm base t.mem 1216 = 2 * (A.Z * A.Z * (A.Z * A.Z * A.Z)) := by
  obtain ⟨o0, o1, o2⟩ := ouX A R P x y
  have h1 : WP isa (seqC (sqrSplit ++ sqrTiles) (mulSplit ++ mulTiles) ouB) s _ := run_ok pts.fld0 (by decide) ou_run hc.ctx hA (fun _ _ => rfl)
  refine WP.seq (WP.mono (WP.seq_iff.1 h1) fun a ha => WP.seq (WP.mono ha fun b ⟨vb, _, Hb⟩ => ?_))
  have lb : CK base [] s b := .vs hc.scr.rdi vb
  have rb := hc.ck lb (by decide)
  have Fb : Fr base oW s b := (Fr.refl hc.scr).next (rs := []) lb.keep (by decide) (by have := vb.mem; rw [hc.scr.rdi] at this; exact this)
    (W' := [(3328, 2560)]) (by simp [oW])
  refine WP.mono (toW_ok h rb.scr (hM.unch Fb.unch (by rw [h.n, h.mo]; decide) hc.scr.nowrap) (rb.ctx.zs (by decide) (by decide)) (by decide) Hb)
    fun t ⟨Ft, Mt, lt, x0, x1, x2⟩ => ?_
  exact ⟨Fb.fr Ft (by decide), Mt, lt, by rw [x0, o0], by rw [x1, o1], by rw [x2, o2]⟩
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (2560, 192), (2880, 144), (3024, 80), (3328, 2560)]

theorem n_lt : Cv.n < 2 ^ 521 := by decide +kernel

/-- What the loop starts with, and then ends with. -/
structure St (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k k' i : Nat) (s t : State) : Prop where
  od : 0 < k → k < Cv.n → Od Cv.n k k'
  inv : ∃ a, KeepRegs (powClob 9) s a ∧ Unch base iW s.mem a.mem ∧ LI (0 < k ∧ k < Cv.n) base T xy k' a i t

theorem start_ok {s : State} (hs : Scr s base 8192) (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp Cv 75 (2 ^ 521) xy k')
    {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) {c : Prog isa} {Q : State → Prop} (hQ : ∀ k' t, St base T xy k k' 0 s t → WP isa c t Q) :
    WP isa (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.init) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.set) c))) s Q := by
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
  have HV := H k' V.1 (Nat.lt_trans V.2 n_lt)
  exact HV.fst' (ent_rep HV (by decide) (isEnt xy k' 0))

theorem loop_ok (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp Cv 75 (2 ^ 521) xy k') {k k' : Nat} {s t : State} (h : St base T xy k k' 0 s t) :
    WP isa (.loop Impl.Fe48.X86_64.P521.Avx2.Comb.step.inline .ne) t fun u => St base T xy k k' 75 s u := by
  obtain ⟨a, ka, Ua, I⟩ := h.inv
  have HV (v : 0 < k ∧ k < Cv.n) : Hyp Cv 75 (2 ^ 521) xy k' := by
    have V := (h.od v.1 v.2).odd (by decide) v
    exact H k' V.1 (Nat.lt_trans V.2 n_lt)
  exact WP.mono (countLoop_ok (Q := fun t => LI (0 < k ∧ k < Cv.n) base T xy k' a 75 t) (Inv := fun r t => LI (0 < k ∧ k < Cv.n) base T xy k' a (75 - r) t) (n := 75)
    (fun r t h1 h2 hi => WP.mono (step_ok HV (by omega) hi) fun u ⟨hu, zu⟩ => ⟨by rw [show 75 - (r - 1) = 75 - r + 1 by omega]; exact hu, by
      rw [zu]; exact congrArg some (decide_eq_decide.2 (by omega))⟩) (fun _ h => h) (by decide) I) fun u hu => ⟨h.od, a, ka, Ua, hu⟩

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 280 9 = 0)
    (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp Cv 75 (2 ^ 521) xy k') (h2 : (2 : Fe Cv) ≠ 0) {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (Impl.Fe48.X86_64.P521.Avx2.Comb.comb M).inline s fun t => KeepRegs (powClob 9) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have e0 : (Impl.Fe48.X86_64.P521.Avx2.Comb.comb M).inline = .seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.init) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.pointCode) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.set)
    (.seq (.loop Impl.Fe48.X86_64.P521.Avx2.Comb.step.inline .ne) (.seq (.block Impl.Fe48.X86_64.P521.Avx2.Comb.out) (.seq (.block (mulSplit ++ mulTiles)) (.seq (toW M).inline
      (.block (Impl.Mont.X86_64.sub M S1 280 RY ++ Impl.Fe48.X86_64.Comb.parity KS ++ Impl.Weierstrass.X86_64.sel 9 RY RY S1)))))))) := rfl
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
  have w (o : Nat) (ho : o = 280 ∨ o = 2296) : wordsVal e.mem base o 9 = wordsVal s.mem base o 9 :=
    (Fe.val (by rcases ho with rfl | rfl <;> decide) (by omega)).trans (v o ho)
  refine WP.mono (P521.Comb.sign_ok' h Fe.scr Me ((w 280 (by simp)).trans hz) (le _ (by simp))) fun t ⟨Ft, lt, ty⟩ => ?_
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

end VG.Proof.Fe48.X86_64.P521.Avx2.Comb
