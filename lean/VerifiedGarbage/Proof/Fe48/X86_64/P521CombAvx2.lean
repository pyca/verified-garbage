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
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX2: the comb's accumulator and additions

The addition's blocks are those of AVX512_IFMA's comb (`Comb.lean`), with the second factors of products in their slots and
`x + ((y - x) & mask)` for a selection by a mask: the same checks hold of them. The signed comb (`P521HCombAvx2.lean`) is
proved with them.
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

/-- The entry's elements. -/
def eK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 2⟩]
def s0O : List Out := [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem s0_chk : linChk par0 9 (ntK 9 0) s0O ((List.range 9).map fun i => Vec.avx2.sts 9 SLOTS SE i i) = some () := by decide +kernel
theorem s0_le : LeK (outK (ntK 9 0) s0O 1) eK := by decide +kernel

end

/-! ## The loop -/

/-- What the loop keeps but the registers it uses. -/
def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

section
variable {base T : Addr}

theorem cK_cS {t : State} {A : J3 p} {R P x y : Fin p} (h : Holds 0 9 t cK (cX 1 A R P x y)) : Holds 0 9 t cS (cX 1 A R P x y) :=
  holds_le h (by decide) fun i _ => rfl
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

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (2560, 192), (2880, 144), (3024, 80), (3328, 2560)]

end VG.Proof.Fe48.X86_64.P521.Avx2.Comb
