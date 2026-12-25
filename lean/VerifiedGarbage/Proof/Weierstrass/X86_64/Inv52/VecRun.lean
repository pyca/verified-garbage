module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Upd
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Slots
import VerifiedGarbage.Proof.Framework.Block

/-!
# The P-384 IFMA inversion on x86-64: the first group's update, piece by piece

The update's inputs lane by lane (`UIn`) give each limb's sum, carry and
result as words (`UIn.outW`). `Prog U i s` says that `s` has run the first
`i` pieces of the update from `U` (`Base U s`, its inputs, still in place);
each piece runs `Prog U i` into `Prog U (i + 1)` (`piece_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.X25519.X86_64.Ifma (mad52)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4)

def MASK52 : BitVec 64 := 0xfffffffffffff

/-- The update's inputs, quadword `k` of each, for `L` limbs. -/
structure UIn where
  L : Nat
  hL : L ≤ 11
  x : Nat → Nat → BitVec 64
  m : Nat → Nat → BitVec 64
  nd : Nat → BitVec 64
  nc : Nat → BitVec 64
  b1 : Nat → Bool
  b2 : Nat → Bool
  minv : Nat → BitVec 64
  dev : Nat → BitVec 64
  bias : Nat → BitVec 64

namespace UIn

variable (U : UIn)

def y (j k : Nat) : BitVec 64 := U.x j (sel4 177 k)
def d (k : Nat) : BitVec 64 := U.nd k &&& MASK52
def a (k : Nat) : BitVec 64 := U.nc k &&& MASK52
def unb (k : Nat) : BitVec 64 := (U.nd k + U.nc k).sshiftRight 1 - U.bias k
def low (k : Nat) : BitVec 64 := mad52 false (mad52 false 0 (U.d k) (U.x 0 k)) (U.a k) (U.y 0 k)
def t (k : Nat) : BitVec 64 := mad52 false 0 (U.low k &&& MASK52) (U.minv k) &&& U.dev k
def car0 (k : Nat) : BitVec 64 := mad52 false (U.low k) (U.t k) (U.m 0 k) >>> 52
def hiW (j k : Nat) : BitVec 64 := hiPart (U.b1 k) (U.b2 k) (U.x j k) (U.y j k) (U.d k) (U.a k) (U.t k) (U.m j k)
def sumOf (j k : Nat) (c : BitVec 64) : BitVec 64 :=
  loPart (U.hiW j k) (U.d k) (U.a k) (U.t k) (U.x (j + 1) k) (U.y (j + 1) k) (U.m (j + 1) k) c
def carW : Nat → Nat → BitVec 64
  | 0, k => U.car0 k
  | j + 1, k => (U.sumOf j k (carW j k)).sshiftRight 52
def sumW (j k : Nat) : BitVec 64 := U.sumOf j k (U.carW j k)
def outW (j k : Nat) : BitVec 64 :=
  if j + 1 < U.L then U.sumW j k &&& MASK52 else U.hiW j k - U.unb k + U.carW j k

end UIn

/-- The register of the swapped limb `i`. -/
def oR (i : Nat) : VReg := if i % 2 = 0 then VO else VON

/-- The update's constant inputs in place. -/
def Base (U : UIn) (s : State) : Prop :=
  ∀ k, k < 4 → qv s MASKV k = MASK52 ∧ qv s ZERO k = 0 ∧ qv s MINVV k = U.minv k ∧ qv s DEV k = U.dev k ∧
    qv s BIASV k = U.bias k ∧ (s.kreg .k1).getLsbD k = U.b1 k ∧ (s.kreg .k2).getLsbD k = U.b2 k ∧
    qword256 (sl s.mem (s.gpr .rdi) ND 256) k = U.nd k ∧ qword256 (sl s.mem (s.gpr .rdi) NC 256) k = U.nc k ∧
    ∀ j, j < U.L → qword256 (sl s.mem (s.gpr .rdi) (MV + 32 * j) 256) k = U.m j k

/-- The first `i` pieces of the update done: limbs below `i` written in place, the others as they were. -/
def Prog (U : UIn) (i : Nat) (s : State) : Prop :=
  ∀ k, k < 4 →
    (0 < i → qv s DIAG k = U.d k ∧ qv s ACR k = U.a k ∧ qv s TT k = U.t k ∧ qv s UNB k = U.unb k) ∧
    (0 < i → i < U.L → qv s CAR k = U.carW i k ∧ qv s (oR i) k = U.y i k) ∧
    (∀ j, j < i → j < U.L → qv s (xr j) k = U.outW j k) ∧
    (∀ j, i ≤ j → j < U.L → qv s (xr j) k = U.x j k) ∧
    (∀ j, j < i → j < 3 → qword256 (sl s.mem (s.gpr .rdi) (X0 + 32 * j) 256) k = U.outW j k)

/-! ## Registers apart -/

theorem limb_nodup : ∀ j, j < 10 →
    [xr j, xr (j + 1), oR j, ZERO, DIAG, ACR, TT, MASKV, oR (j + 1), CAR, SUM].Nodup := by decide
theorem top_nodup : ∀ j, j < 11 → [xr j, oR j, ZERO, DIAG, ACR, TT, UNB, CAR, SUM].Nodup := by decide

/-- The limbs' registers are apart, and apart from the update's others. -/
theorem xr_tab : ((List.range 11).all fun a => (List.range 11).all fun b =>
    decide (a = b) || !decide (xr a = xr b)) = true := by decide

theorem xr_ne : ∀ a, a < 11 → ∀ b, b < 11 → a ≠ b → xr a ≠ xr b := by
  intro a ha b hb hab e
  have h := List.all_eq_true.mp (List.all_eq_true.mp xr_tab a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  simp only [hab, e, decide_false, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true] at h
theorem xr_apart : ∀ j, j < 11 → xr j ≠ MASKV ∧ xr j ≠ ZERO ∧ xr j ≠ MINVV ∧ xr j ≠ DEV ∧ xr j ≠ BIASV ∧
    xr j ≠ DIAG ∧ xr j ≠ ACR ∧ xr j ≠ TT ∧ xr j ≠ UNB ∧ xr j ≠ CAR ∧ xr j ≠ SUM ∧ xr j ≠ VO ∧ xr j ≠ VON := by
  decide
theorem oR_apart : ∀ i, i < 12 → oR i ≠ MASKV ∧ oR i ≠ ZERO ∧ oR i ≠ MINVV ∧ oR i ≠ DEV ∧ oR i ≠ BIASV ∧
    oR i ≠ DIAG ∧ oR i ≠ ACR ∧ oR i ≠ TT ∧ oR i ≠ UNB ∧ oR i ≠ CAR ∧ oR i ≠ SUM ∧ oR i ≠ oR (i + 1) ∧
    ∀ j', j' < 11 → oR i ≠ xr j' := by decide
theorem fixed_apart : ∀ r, r ∈ [MASKV, ZERO, MINVV, DEV, BIASV, DIAG, ACR, TT, UNB] → r ≠ CAR ∧ r ≠ SUM := by
  decide

/-! ## A limb below the top -/

theorem oR_succ (j : Nat) : oR (j + 1) = if j % 2 = 0 then VON else VO := by
  unfold oR
  by_cases hj : j % 2 = 0
  · have h1 : ¬ (j + 1) % 2 = 0 := by omega
    simp only [h1, hj, ↓reduceIte]
  · have h1 : (j + 1) % 2 = 0 := by omega
    simp only [h1, hj, ↓reduceIte]

theorem updLimb_eq (C : Cfg) {j : Nat} (h : j + 1 < C.L) : updLimb C true j =
    limbCode (xr j) (xr (j + 1)) (oR j) (oR (j + 1)) (fr (MV + 32 * j)) (fr (MV + 32 * (j + 1))) ++
      (if j < 3 then [.evStore (fr (X0 + 32 * j)) (xr j)] else []) := by
  rw [oR_succ]
  simp only [updLimb, limbCode, oR, h, ↓reduceIte, Bool.true_and, decide_eq_true_eq, List.cons_append,
    List.nil_append]

theorem FRAME_eq : FRAME = 1056 := rfl
theorem STG_eq : STG = 672 := rfl
theorem SAV_eq : SAV = 1024 := rfl

theorem readW_sl' (m : Mem) (sp : Addr) (o n : Nat) : m.readW (sp + BitVec.ofNat 64 o) n = sl m sp o n := rfl

/-- The dump of limb `j` (or none): a write of the frame at `X0 + 32 j`. -/
theorem dump_ok {s : State} (hF : FrameOk s) (j : Nat) :
    WP isa (.block (if j < 3 then [.evStore (fr (X0 + 32 * j)) (xr j)] else [])) s fun s' =>
      s'.gpr = s.gpr ∧ s'.kreg = s.kreg ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r k, qv s' r k = qv s r k) ∧
      (∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (j < 3 → o + n / 8 ≤ X0 + 32 * j ∨ X0 + 32 * j + 32 ≤ o) →
        sl s'.mem (s'.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) ∧
      (j < 3 → sl s'.mem (s'.gpr .rdi) (X0 + 32 * j) 256 = s.vy (xr j)) := by
  by_cases hj : j < 3
  · simp only [hj, ↓reduceIte]
    have e := store256_fr hF (o := X0 + 32 * j) (by rw [FRAME_eq]; simp only [X0]; omega) (s.vy (xr j))
    refine VG.X86_64.Steps.WP.cons e (WP.block_nil ?_)
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun o n hn hlt ho => ?_, fun _ => sl_write_self256 _ _ _ _⟩
    exact sl_write _ _ _ hn (by omega) (by simp only [X0]; omega) (ho trivial)
  · simp only [hj, ↓reduceIte]
    exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun h => h.elim⟩

theorem sel177 : ∀ k, k < 4 → sel4 177 k < 4 := fun k _ => VG.Proof.Poly1305.X86_64.Avx2.sel4_lt 177 k

/-- What a piece of the update leaves for the side work of the scalar registers. -/
def VOut (s s' : State) : Prop :=
  s'.gpr = s.gpr ∧ s'.kreg = s.kreg ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
    ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) →
      sl s'.mem (s'.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n

theorem mv_fr {s : State} (hF : FrameOk s) {j : Nat} (hj : j < 11) :
    InRegions (s.rd ++ s.wr) (s.ea (fr (MV + 32 * j))) 32 := by
  rw [ea_fr]; exact fr_rw hF (by rw [FRAME_eq]; simp only [MV]; omega)

/-- The constant registers of `Base`: none that the update writes. -/
theorem fixed5 : ∀ r, r ∈ [MASKV, ZERO, MINVV, DEV, BIASV] → (∀ j, j < 11 → r ≠ xr j) ∧ r ≠ CAR ∧ r ≠ SUM ∧
    r ≠ VO ∧ r ≠ VON ∧ r ≠ DIAG ∧ r ≠ ACR ∧ r ≠ TT ∧ r ≠ UNB := by decide

theorem oR_cases (i : Nat) : oR i = VO ∨ oR i = VON := by unfold oR; split <;> simp

/-- `Base` from the registers and memory it reads, kept. -/
theorem Base.keep {U : UIn} {s t : State} (hB : Base U s) (hk : t.kreg = s.kreg)
    (hq : ∀ r k, k < 4 → r ∈ [MASKV, ZERO, MINVV, DEV, BIASV] → qv t r k = qv s r k)
    (hm : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) →
      sl t.mem (t.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) (hL : U.L ≤ 11) : Base U t := by
  intro k hk'
  obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bm⟩ := hB k hk'
  refine ⟨by rw [hq _ k hk' (by simp)]; exact bM, by rw [hq _ k hk' (by simp)]; exact bZ,
    by rw [hq _ k hk' (by simp)]; exact bMi, by rw [hq _ k hk' (by simp)]; exact bD,
    by rw [hq _ k hk' (by simp)]; exact bB, by rw [hk]; exact bk1, by rw [hk]; exact bk2,
    by rw [hm ND 256 (by decide) (by simp only [ND]; omega) (by simp only [ND, X0]; omega)]; exact bnd,
    by rw [hm NC 256 (by decide) (by simp only [NC]; omega) (by simp only [NC, X0]; omega)]; exact bnc,
    fun j hj => ?_⟩
  rw [hm _ 256 (by decide) (by simp only [MV]; omega) (by simp only [MV, X0]; omega)]; exact bm j hj


theorem limb_piece (C : Cfg) (U : UIn) (hC : C.L = U.L) (hL : U.L ≤ 11) {j : Nat} (hj : j + 1 < U.L) {s : State}
    (hF : FrameOk s) (hB : Base U s) (hP : Prog U j s)
    (hM : ∀ k, k < 4 → qv s DIAG k = U.d k ∧ qv s ACR k = U.a k ∧ qv s TT k = U.t k ∧ qv s UNB k = U.unb k ∧
      qv s CAR k = U.carW j k ∧ qv s (oR j) k = U.y j k) :
    WP isa (.block (updLimb C true j)) s fun s' => Base U s' ∧ Prog U (j + 1) s' ∧ VOut s s' := by
  have hz : ∀ k, k < 4 → qv s ZERO k = 0 := fun k hk => (hB k hk).2.1
  rw [updLimb_eq C (by omega), WP.block_append_iff]
  refine (limb_ok s (limb_nodup j (by omega)) hz (mv_fr hF (by omega)) (mv_fr hF (by omega))).mono
    fun s1 ⟨hk1, hl⟩ => ?_
  have hF1 : FrameOk s1 := by unfold FrameOk; rw [hk1.wr, hk1.gpr]; exact hF
  refine (dump_ok hF1 j).mono fun s2 ⟨g2, k2, r2, w2, q2, ma, mb⟩ => ?_
  have gs : s2.gpr = s.gpr := g2.trans hk1.gpr
  have ms : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (j < 3 → o + n / 8 ≤ X0 + 32 * j ∨ X0 + 32 * j + 32 ≤ o) →
      sl s2.mem (s2.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := fun o n hn hl ho => by
    rw [ma o n hn hl ho, hk1.mem, hk1.gpr]
  have key : ∀ k, k < 4 → qv s2 (xr j) k = U.outW j k ∧ qv s2 CAR k = U.carW (j + 1) k ∧
      qv s2 (oR (j + 1)) k = U.y (j + 1) k ∧
      ∀ r, r ≠ xr j → r ≠ CAR → r ≠ oR (j + 1) → r ≠ SUM → qv s2 r k = qv s r k := by
    intro k hk
    obtain ⟨bM, -, -, -, -, bk1, bk2, -, -, bm⟩ := hB k hk
    have bx := (hP k hk).2.2.2.1
    have bx' := (hP _ (sel177 k hk)).2.2.2.1
    obtain ⟨mD, mA, mT, -, mC, mO⟩ := hM k hk
    have h := hl k hk
    simp only [ea_fr, readW_sl', bk1, bk2, bx j (Nat.le_refl _) (by omega), bm j (by omega),
      bx (j + 1) (by omega) hj, bm (j + 1) hj, bx' (j + 1) (by omega) hj, mD, mA, mT, mC, mO, bM] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, fun r a b c d => by rw [q2, h4 r a b c d]⟩
    · rw [q2, h1]; simp only [UIn.outW, UIn.sumW, UIn.sumOf, UIn.hiW, UIn.y, hj, ↓reduceIte]
    · rw [q2, h2]; simp only [UIn.carW, UIn.sumOf, UIn.hiW, UIn.y]
    · rw [q2, h3]; rfl
  have xa := xr_apart j (by omega)
  have oa := oR_apart (j + 1) (by omega)
  refine ⟨Base.keep hB (k2.trans hk1.kreg) (fun r k hk hr => ?_)
      (fun o n hn hl ho => ms o n hn hl fun _ => by omega) hL, fun k hk => ?_,
    ⟨gs, k2.trans hk1.kreg, r2.trans hk1.rd, w2.trans hk1.wr, fun o n hn hl ho => ms o n hn hl fun _ => by omega⟩⟩
  · obtain ⟨c1, c2, c3, c4, c5, -⟩ := fixed5 r hr
    refine (key k hk).2.2.2 r (c1 j (by omega)) c2 ?_ c3
    rcases oR_cases (j + 1) with e | e <;> rw [e] <;> with_reducible assumption
  · have K := (key k hk).2.2.2
    obtain ⟨mD, mA, mT, mU, -, -⟩ := hM k hk
    obtain ⟨-, -, pO, pX, pD⟩ := hP k hk
    refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => ⟨(key k hk).2.1, (key k hk).2.2.1⟩, fun j' hj' hjL => ?_,
      fun j' hj' hjL => ?_, fun j' hj' h3 => ?_⟩
    · rw [K _ (Ne.symm xa.2.2.2.2.2.1) (by decide) (Ne.symm oa.2.2.2.2.2.1) (by decide)]; exact mD
    · rw [K _ (Ne.symm xa.2.2.2.2.2.2.1) (by decide) (Ne.symm oa.2.2.2.2.2.2.1) (by decide)]; exact mA
    · rw [K _ (Ne.symm xa.2.2.2.2.2.2.2.1) (by decide) (Ne.symm oa.2.2.2.2.2.2.2.1) (by decide)]; exact mT
    · rw [K _ (Ne.symm xa.2.2.2.2.2.2.2.2.1) (by decide) (Ne.symm oa.2.2.2.2.2.2.2.2.1) (by decide)]; exact mU
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · have a1 := xr_apart j' (by omega)
        rw [K _ (xr_ne j' (by omega) j (by omega) (by omega)) a1.2.2.2.2.2.2.2.2.2.1
          (Ne.symm (oa.2.2.2.2.2.2.2.2.2.2.2.2 j' (by omega))) a1.2.2.2.2.2.2.2.2.2.2.1]
        exact pO j' h hjL
      · exact (key k hk).1
    · have a1 := xr_apart j' (by omega)
      rw [K _ (xr_ne j' (by omega) j (by omega) (by omega)) a1.2.2.2.2.2.2.2.2.2.1
        (Ne.symm (oa.2.2.2.2.2.2.2.2.2.2.2.2 j' (by omega))) a1.2.2.2.2.2.2.2.2.2.2.1]
      exact pX j' (by omega) hjL
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · rw [ms _ 256 (by decide) (by simp only [X0]; omega) fun _ => by simp only [X0]; omega]
        exact pD j' h h3
      · rw [mb h3]
        show qv s1 (xr j') k = _
        rw [← q2]; exact (key k hk).1

theorem VOut.trans {s t u : State} (h : VOut s t) (h' : VOut t u) : VOut s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    fun o n hn hl ho => (h'.2.2.2.2 o n hn hl ho).trans (h.2.2.2.2 o n hn hl ho)⟩

theorem VOut.of_keep {s t : State} (h : VKeep s t) : VOut s t :=
  ⟨h.gpr, h.kreg, h.rd, h.wr, fun o n _ _ _ => by rw [h.mem, h.gpr]⟩

/-! ## The first piece: the start and limb 0 -/

theorem start_piece (C : Cfg) (U : UIn) (hC : C.L = U.L) (hL : U.L ≤ 11) (hL4 : 4 ≤ U.L) {s : State}
    (hF : FrameOk s) (hB : Base U s) (hP : Prog U 0 s) :
    WP isa (.block (updStart ++ updLimb C true 0)) s fun s' => Base U s' ∧ Prog U 1 s' ∧ VOut s s' := by
  have hn := fr_rw hF (o := ND) (k := 32) (by decide)
  have hc := fr_rw hF (o := NC) (k := 32) (by decide)
  have hm := fr_rw hF (o := MV) (k := 32) (by decide)
  rw [← ea_fr] at hn hc hm
  rw [WP.block_append_iff]
  refine (start_ok s (by decide) hn hc hm).mono fun s1 ⟨hk1, hl⟩ => ?_
  have hF1 : FrameOk s1 := by unfold FrameOk; rw [hk1.wr, hk1.gpr]; exact hF
  have key : ∀ k, k < 4 → qv s1 DIAG k = U.d k ∧ qv s1 ACR k = U.a k ∧ qv s1 UNB k = U.unb k ∧
      qv s1 VO k = U.y 0 k ∧ qv s1 TT k = U.t k ∧ qv s1 CAR k = U.carW 0 k ∧
      ∀ r, r ≠ DIAG → r ≠ ACR → r ≠ UNB → r ≠ VO → r ≠ TT → r ≠ CAR → r ≠ SUM → qv s1 r k = qv s r k := by
    intro k hk
    obtain ⟨bM, -, bMi, bD, bB, -, -, bnd, bnc, bm⟩ := hB k hk
    have bx := (hP k hk).2.2.2.1
    have bx' := (hP _ (sel177 k hk)).2.2.2.1
    have h := hl k hk
    have e0 : MV = MV + 32 * 0 := rfl
    rw [e0] at h
    simp only [ea_fr, readW_sl', bM, bnd, bnc, bx 0 (Nat.le_refl _) (by omega), bm 0 (by omega),
      bx' 0 (Nat.le_refl _) (by omega), bMi, bD, bB] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hB1 : Base U s1 := Base.keep hB hk1.kreg (fun r k hk hr => by
      obtain ⟨-, c2, c3, c4, -, c6, c7, c8, c9⟩ := fixed5 r hr
      exact (key k hk).2.2.2.2.2.2 r c6 c7 c9 c4 c8 c2 c3)
    (fun o n _ _ _ => by rw [hk1.mem, hk1.gpr]) hL
  have hP0 : Prog U 0 s1 := fun k hk =>
    ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h (Nat.not_lt_zero _),
      fun j _ hjL => by
        obtain ⟨-, -, -, -, -, a6, a7, a8, a9, a10, a11, a12, -⟩ := xr_apart j (by omega)
        rw [(key k hk).2.2.2.2.2.2 _ a6 a7 a9 a12 a8 a10 a11]
        exact (hP k hk).2.2.2.1 j (Nat.zero_le _) hjL,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hM0 : ∀ k, k < 4 → qv s1 DIAG k = U.d k ∧ qv s1 ACR k = U.a k ∧ qv s1 TT k = U.t k ∧
      qv s1 UNB k = U.unb k ∧ qv s1 CAR k = U.carW 0 k ∧ qv s1 (oR 0) k = U.y 0 k := fun k hk =>
    let h := key k hk
    ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1⟩
  exact (limb_piece C U hC hL (j := 0) (by omega) hF1 hB1 hP0 hM0).mono fun s2 ⟨b, p, v⟩ =>
    ⟨b, p, (VOut.of_keep hk1).trans v⟩

/-! ## The last piece: the top limb -/

theorem updLimb_top (C : Cfg) {j : Nat} (h : C.L = j + 1) :
    updLimb C true j = topCode (xr j) (oR j) (fr (MV + 32 * j)) := by
  simp only [updLimb, topCode, oR, h, Nat.lt_irrefl, ↓reduceIte, List.cons_append, List.nil_append]

theorem top_piece (C : Cfg) (U : UIn) (hC : C.L = U.L) (hL : U.L ≤ 11) (hL4 : 4 ≤ U.L) {j : Nat}
    (hj : U.L = j + 1) {s : State}
    (hF : FrameOk s) (hB : Base U s) (hP : Prog U j s) :
    WP isa (.block (updLimb C true j)) s fun s' => Base U s' ∧ Prog U (j + 1) s' ∧ VOut s s' := by
  have hz : ∀ k, k < 4 → qv s ZERO k = 0 := fun k hk => (hB k hk).2.1
  rw [updLimb_top C (hC.trans hj)]
  refine (top_ok s (top_nodup j (by omega)) hz (mv_fr hF (by omega))).mono fun s1 ⟨hk1, hl⟩ => ?_
  have xa := xr_apart j (by omega)
  refine ⟨Base.keep hB hk1.kreg (fun r k hk hr => ?_) (fun o n _ _ _ => by rw [hk1.mem, hk1.gpr]) hL,
    fun k hk => ?_, VOut.of_keep hk1⟩
  · obtain ⟨c1, -, c3, -⟩ := fixed5 r hr
    exact (hl k hk).2 r (c1 j (by omega)) c3
  · have K := fun r a b => (hl k hk).2 r a b
    obtain ⟨hP1, hP2, pO, pX, pD⟩ := hP k hk
    have j0 : 0 < j := by omega
    obtain ⟨mD, mA, mT, mU⟩ := hP1 j0
    obtain ⟨mC, mO⟩ := hP2 j0 (by omega)
    refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ h => absurd h (by omega), fun j' hj' hjL => ?_,
      fun j' hj' hjL => absurd hjL (by omega), fun j' hj' h3 => ?_⟩
    · rw [K _ (Ne.symm xa.2.2.2.2.2.1) (by decide)]; exact mD
    · rw [K _ (Ne.symm xa.2.2.2.2.2.2.1) (by decide)]; exact mA
    · rw [K _ (Ne.symm xa.2.2.2.2.2.2.2.1) (by decide)]; exact mT
    · rw [K _ (Ne.symm xa.2.2.2.2.2.2.2.2.1) (by decide)]; exact mU
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · rw [K _ (xr_ne j' (by omega) j (by omega) (by omega)) (xr_apart j' (by omega)).2.2.2.2.2.2.2.2.2.2.1]
        exact pO j' h hjL
      · obtain ⟨bM, -, -, -, -, bk1, bk2, -, -, bm⟩ := hB k hk
        have h := (hl k hk).1
        simp only [ea_fr, readW_sl', bk1, bk2, pX j' (Nat.le_refl _) (by omega), bm j' (by omega), mD, mA, mT, mC, mO,
          mU] at h
        rw [h]; simp only [UIn.outW, UIn.hiW, hj, Nat.lt_irrefl, ↓reduceIte]
    · rw [hk1.mem, hk1.gpr]; exact pD j' (by omega) h3

end VG.Proof.Weierstrass.X86_64.Inv52
