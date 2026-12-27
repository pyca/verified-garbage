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

/-- The entry's elements. -/
def eK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 2⟩]
def s0O : List Out := [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem s0_chk : linChk par0 9 (ntK 9 0) s0O ((List.range 9).map fun i => Vec.avx2.sts 9 SLOTS SE i i) = some () := by decide +kernel
theorem s0_le : LeK (outK (ntK 9 0) s0O 1) eK := by decide +kernel

end

/-! ## The loop -/

/-- What the loop keeps but the registers it uses. -/
def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (2560, 192), (2880, 144), (3024, 80), (3328, 2560)]

end VG.Proof.Fe48.X86_64.P521.Avx2.Comb
