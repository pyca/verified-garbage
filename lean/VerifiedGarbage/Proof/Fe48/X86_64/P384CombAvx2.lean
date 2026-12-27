module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
public import VerifiedGarbage.Impl.Fe48.X86_64.P384CombAvx2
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
import VerifiedGarbage.Proof.Mont.WordsCanonical
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX2: `[k]G` by the comb

The addition's blocks are those of AVX512_IFMA's comb (`Comb.lean`), with the second factors of products in their slots and
`x + ((y - x) & mask)` for a selection by a mask, as P-521's (`P521CombAvx2.lean`): the same checks hold of them. The
accumulator's `ZZ` and `ZZZ` are times `ρ = R⁻¹`, so that an entry `(x R, y R)` of the table, in Montgomery's form, is
added as it is.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Avx2.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Comb (t1 a1O a2O a3O a4O mK kPar cX maX words_eq put_ok booth_ok sub_in Far z_sub)
open VG.Proof.Fe48.X86_64.P384.Comb (Tab table_ok rho top_zero MP tm tm_rho r2 slots6 unitR ops1)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The addition -/

/-- Where products take their second factors. -/
abbrev yp : Nat := Vec.avx2.yp 8

/-- The places of `Comb.lean`'s outputs, with the second factors in their slots. -/
def mo (l : List Out) : List Out := l.map fun o => if o.b = 8 then { o with b := yp } else o

theorem outX_mo {m : Nat} [NeZero m] (x : Nat → Fin m) (l : List Out) : outX x (mo l) = outX x l := by
  funext i
  unfold outX mo
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some o => simp only [Option.map_some, Option.getD_some]; split <;> rfl

/-- The accumulator's elements `[ZZ ρ, ZZZ ρ, Y, X]`, `R` and `P`, and an entry. -/
abbrev cK : List Ent := Fe48.X86_64.Comb.cK 8 102

def maB : List Blk := [.lin (mo (a1O 8 102)) (CombAvx2.madd1 8 SLOTS), .mul, .lin (mo (a2O 8 102)) (CombAvx2.madd2 8 SLOTS), .mul,
  .lin (mo (a3O 8 102)) (CombAvx2.madd3 8 SLOTS), .mul]

theorem run : Run (par0 .avx2) 8 yp (pz .avx2) cK maB (mK 8 102) := by decide +kernel
theorem a4 (k : Bool) : linChk (kPar (par0 .avx2) k) 8 (mK 8 102) (a4O 8 102 k) (CombAvx2.madd4 8 SLOTS 224) = some () := by cases k <;> decide +kernel
theorem le (k : Bool) : LeK (outK (mK 8 102) (a4O 8 102 k) (nn 8)) cK := by cases k <;> decide +kernel

/-! ## The working space -/

section
variable {base : Addr}

/-- What the loop's code writes: the entry selected, the slots and the products' zones. -/
def cW : List (Nat × Nat) := (3648, 96) :: lW .avx2

/-- What the loop's code keeps. -/
structure CK (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base cW s.mem t.mem

theorem CK.trans {rs : List Reg} {s t u : State} (h : CK base rs s t) (h' : CK base rs t u) : CK base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem CK.mono {rs rs' : List Reg} {s t : State} (h : CK base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : CK base rs' s t := ⟨h.keep.mono hr, h.unch⟩

theorem CK.regs {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : CK base rs s t := ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem CK.vs0 {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs (par0 .avx2) s t) : CK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

theorem CK.vs {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs (par .avx2) s t) : CK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

/-- What the blocks need: the constants at `r10`. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KOk base s.mem .avx2
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 3296

theorem CR.ck {rs : List Reg} {s t : State} (h : CR base s) (k : CK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx (par0 .avx2) s := ctx0_ok h.scr (by decide) h.r10 h.kok

theorem CR.ctxp {s : State} (h : CR base s) : Ctx (par .avx2) s := ctx_ok h.scr (by decide) h.r10 h.kok

/-- The mask that keeps the accumulator. -/
def Mk (base : Addr) (z : Bool) (m : Mem) : Prop := ∀ i < 4, Mont.word m base (3296 + 224 + 8 * i) = sg z

theorem Mk.ctx {s : State} (hc : CR base s) {z : Bool} (h : Mk base z s.mem) : Ctx (kPar (par0 .avx2) z) s :=
  ctxG_ok (A := .avx2) hc.scr (cst := (par0 .avx2).cst ++ List.replicate 4 (if z then 2 ^ 64 - 1 else 0)) (by cases z <;> decide) hc.r10 (fun i hi => by
    have hi : i < 32 := by cases z <;> exact hi
    by_cases h3 : i < 28
    · rw [hc.kok i h3]
      exact congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h3]; rfl)
    · have e := h (i - 28) (by omega)
      rw [show 3296 + 224 + 8 * (i - 28) = 3296 + 8 * i by omega] at e
      rw [e]
      clear e h
      rcases (by omega : i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31) with rfl | rfl | rfl | rfl <;> cases z <;> decide)
    (by decide) (by cases z <;> decide)

/-- Elements in slots between `lo` and `hi` are kept where nothing is written there. -/
theorem holds_un (lo hi : Nat) {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, hi ≤ w.1 ∨ w.1 + w.2 ≤ lo) {K : List Ent} (hK : ∀ a ∈ K, 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧ lo ≤ 32 * (a.b - 32) ∧ 32 * (a.b - 32) + 256 ≤ hi ∧ a.k < 4)
    {x : Nat → Fin p} (h : Holds 0 8 s K x) : Holds 0 8 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK _ ha
  exact hd_unch hs ht hU ⟨h1, h2, h5⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

end

/-! ## The entries -/

section
variable {base T : Addr}

/-- The magnitude into `r8`, and `r12` all ones for a digit of zero. -/
theorem index_ok {s : State} {m : Nat} (hm : m ≤ 64) (ha : s.gpr .rax = BitVec.ofNat 64 m) :
    WP isa (.block CombAvx2.index) s fun t => (t.gpr .r8 = BitVec.ofNat 64 m ∧ t.gpr .r12 = sg (decide (m = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.r8, .r12] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  unfold CombAvx2.index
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

/-- The registers that `point` changes. -/
def ptR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12]

/-- The accumulator's elements but the entry. -/
def cS : List Ent := cK.take 6

def svO : List Out := ((List.range 6).map fun i => ⟨(cS.getD i .zero).b, (cS.getD i .zero).k, t1 (4 + i)⟩) ++ [⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩]
theorem sv_chk : linChk (par0 .avx2) 8 (one4 ++ cS) svO (saveE .avx2) = some () := by decide +kernel
theorem sv_le : LeK (outK (one4 ++ cS) svO (nn 8)) cK := by decide +kernel

theorem cS_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 3008 ≤ w.1 ∨ w.1 + w.2 ≤ 2496) {x : Nat → Fin p} (h : Holds 0 8 s cS x) : Holds 0 8 t cS x :=
  holds_un 2496 3008 hs ht hU hW (by decide) h

theorem save_ok {s : State} (hc : CR base s) {x y : Fin p} (hE : Holds 0 8 s one4 (e4 x y)) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 8 s cS (cX rho A R P x₀ y₀)) : WP isa (.block (saveE .avx2)) s fun t => CK base [] s t ∧ Holds 0 8 t cK (cX rho A R P x y) := by
  refine WP.mono (lin_ok (P := par0 .avx2) (by decide) hc.ctx (Holds.mk hE hA) sv_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  refine ⟨.vs0 hc.scr.rdi (r.vs hc.ctx.small), holds_le ht sv_le fun i hi => ?_⟩
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact one_term _ _

end

/-! ## The loop -/

section
variable {base T : Addr}

/-- The constants are kept where nothing is written there. -/
theorem kok_unch {m m' : Mem} (h : KOk base m .avx2) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, 3520 ≤ w.1 ∨ w.1 + w.2 ≤ 3296) : KOk base m' .avx2 := fun i hi => by
  have : i < 28 := hi
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h i hi]

end

/-! ## The conversion -/

section
variable {base T : Addr}

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(736, 192), (2240, 1056), (4048, 48)] ++ xz .avx2

/-- A lane of the last product into words. -/
theorem lane_ok {M : Impl.Mont.Mod} (h : MP M) {s t : State} (F : Fr base 8192 oW s t) (hM : ModOkW M 8192 p s.mem base) {l o : Nat} (hl : l < 4)
    (ho : o = 736 ∨ o = 784 ∨ o = 832) (hb : ln base t.mem l < 2 * p) :
    WP isa (.block (pack M l o)) t fun u => wordsVal u.mem base o 6 = ln base t.mem l % p ∧ Fr base 8192 oW s u ∧
      Unch base [(o, 48), (4048, 48)] t.mem u.mem := by
  have hM' := hM.unch F.unch (by rw [h.n, h.mo]; decide) F.scr.nowrap
  refine WP.mono (pack_ok (m := p) F.scr (by decide) h.n hM' (by rw [h.tmp]; decide) hl (by omega) (by omega) (by rw [h.mo]; omega) hb) fun u ⟨v, k, U⟩ => ?_
  rw [h.tmp] at U
  refine ⟨v, F.next k (by decide) U fun w hw => ?_, U⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(736, 192), by simp [oW], by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(4048, 48), by simp [oW], by decide, by decide⟩

end

/-! ## The comb -/

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(640, 896), (1792, 96), (1952, 32), (2048, 64), (2240, 1312), (3648, 96), (3776, 64), (3968, 64), (4048, 48), (6016, 64), (7936, 256)]

end

end VG.Proof.Fe48.X86_64.P384.Avx2.Comb
