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

/-- The update's inputs, quadword `k` of each. -/
structure UIn where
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
def outW (j k : Nat) : BitVec 64 := if j < 7 then U.sumW j k &&& MASK52 else U.hiW 7 k - U.unb k + U.carW 7 k

end UIn

/-- The register of the swapped limb `i`. -/
def oR (i : Nat) : VReg := if i % 2 = 0 then VO else VON

/-- The update's inputs in place. -/
def Base (U : UIn) (s : State) : Prop :=
  ∀ k, k < 4 → qv s MASKV k = MASK52 ∧ qv s ZERO k = 0 ∧ qv s MINVV k = U.minv k ∧ qv s DEV k = U.dev k ∧
    qv s BIASV k = U.bias k ∧ (s.kreg .k1).getLsbD k = U.b1 k ∧ (s.kreg .k2).getLsbD k = U.b2 k ∧
    qword256 (sl s.mem (s.gpr .rdi) ND 256) k = U.nd k ∧ qword256 (sl s.mem (s.gpr .rdi) NC 256) k = U.nc k ∧
    ∀ j, j < 8 → qv s (xr j) k = U.x j k ∧ qword256 (sl s.mem (s.gpr .rdi) (MV + 32 * j) 256) k = U.m j k

/-- The first `i` pieces of the update done. -/
def Prog (U : UIn) (i : Nat) (s : State) : Prop :=
  ∀ k, k < 4 →
    (0 < i → qv s DIAG k = U.d k ∧ qv s ACR k = U.a k ∧ qv s TT k = U.t k ∧ qv s UNB k = U.unb k) ∧
    (0 < i → i < 8 → qv s CAR k = U.carW i k ∧ qv s (oR i) k = U.y i k) ∧
    (∀ j, j < i → qv s (nxr j) k = U.outW j k) ∧
    (∀ j, j < i → j < 3 → qword256 (sl s.mem (s.gpr .rdi) (X0 + 32 * j) 256) k = U.outW j k)

/-! ## Registers apart -/

theorem limb_nodup : ∀ j, j < 7 →
    [xr j, xr (j + 1), oR j, ZERO, DIAG, ACR, TT, MASKV, oR (j + 1), nxr j, CAR, SUM].Nodup := by decide
theorem top_nodup : [xr 7, oR 7, ZERO, DIAG, ACR, TT, UNB, CAR, nxr 7, SUM].Nodup := by decide

/-- The registers the update writes (`nxr j`, `oR i`, `CAR`, `SUM`) are none of its inputs. -/
theorem nxr_apart : ∀ j, j < 8 → nxr j ≠ MASKV ∧ nxr j ≠ ZERO ∧ nxr j ≠ MINVV ∧ nxr j ≠ DEV ∧ nxr j ≠ BIASV ∧
    nxr j ≠ DIAG ∧ nxr j ≠ ACR ∧ nxr j ≠ TT ∧ nxr j ≠ UNB ∧ nxr j ≠ CAR ∧ nxr j ≠ VO ∧ nxr j ≠ VON ∧
    ∀ j', j' < 8 → nxr j ≠ xr j' ∧ (j' ≠ j → nxr j ≠ nxr j') := by decide
theorem oR_apart : ∀ i, i < 9 → oR i ≠ MASKV ∧ oR i ≠ ZERO ∧ oR i ≠ MINVV ∧ oR i ≠ DEV ∧ oR i ≠ BIASV ∧
    oR i ≠ DIAG ∧ oR i ≠ ACR ∧ oR i ≠ TT ∧ oR i ≠ UNB ∧ oR i ≠ CAR ∧ oR i ≠ oR (i + 1) ∧
    ∀ j', j' < 8 → oR i ≠ xr j' ∧ oR i ≠ nxr j' := by decide
theorem fixed_apart : ∀ r, r ∈ [MASKV, ZERO, MINVV, DEV, BIASV, DIAG, ACR, TT, UNB] → r ≠ CAR ∧ r ≠ SUM := by
  decide
theorem xr_apart : ∀ j, j < 8 → xr j ≠ CAR ∧ xr j ≠ SUM := by decide
theorem nxr_sum : ∀ j, j < 8 → nxr j ≠ SUM := by decide
theorem oR_sum : ∀ i, oR i ≠ SUM ∧ oR i ≠ CAR := by
  intro i; unfold oR; split <;> decide


/-! ## A limb below the top -/

theorem updLimb_eq : ∀ j, j < 7 → updLimb true j =
    limbCode (xr j) (xr (j + 1)) (oR j) (oR (j + 1)) (nxr j) (fr (MV + 32 * j)) (fr (MV + 32 * (j + 1))) ++
      (if j < 3 then [.evStore (fr (X0 + 32 * j)) (nxr j)] else []) := by decide

theorem readW_sl' (m : Mem) (sp : Addr) (o n : Nat) : m.readW (sp + BitVec.ofNat 64 o) n = sl m sp o n := rfl

/-- The dump of limb `j` (or none): a write of the frame at `X0 + 32 j`. -/
theorem dump_ok {s : State} (hF : FrameOk s) (j : Nat) :
    WP isa (.block (if j < 3 then [.evStore (fr (X0 + 32 * j)) (nxr j)] else [])) s fun s' =>
      s'.gpr = s.gpr ∧ s'.kreg = s.kreg ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r k, qv s' r k = qv s r k) ∧
      (∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (j < 3 → o + n / 8 ≤ X0 + 32 * j ∨ X0 + 32 * j + 32 ≤ o) →
        sl s'.mem (s'.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) ∧
      (j < 3 → sl s'.mem (s'.gpr .rdi) (X0 + 32 * j) 256 = s.vy (nxr j)) := by
  by_cases hj : j < 3
  · simp only [hj, ↓reduceIte]
    have e := store256_fr hF (o := X0 + 32 * j) (by simp only [X0, FRAME]; omega) (s.vy (nxr j))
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

theorem limb_piece (U : UIn) {j : Nat} (hj : j < 7) {s : State} (hF : FrameOk s) (hB : Base U s)
    (hP : Prog U j s)
    (hM : ∀ k, k < 4 → qv s DIAG k = U.d k ∧ qv s ACR k = U.a k ∧ qv s TT k = U.t k ∧ qv s UNB k = U.unb k ∧
      qv s CAR k = U.carW j k ∧ qv s (oR j) k = U.y j k) :
    WP isa (.block (updLimb true j)) s fun s' => Base U s' ∧ Prog U (j + 1) s' ∧ VOut s s' := by
  have hz : ∀ k, k < 4 → qv s ZERO k = 0 := fun k hk => (hB k hk).2.1
  have hm1 := fr_rw hF (o := MV + 32 * j) (k := 32) (by simp only [MV, FRAME]; omega)
  have hm2 := fr_rw hF (o := MV + 32 * (j + 1)) (k := 32) (by simp only [MV, FRAME]; omega)
  rw [← ea_fr] at hm1 hm2
  rw [updLimb_eq j hj, WP.block_append_iff]
  refine (limb_ok s (limb_nodup j hj) hz hm1 hm2).mono fun s1 ⟨hk1, hl⟩ => ?_
  have hF1 : FrameOk s1 := by unfold FrameOk; rw [hk1.wr, hk1.gpr]; exact hF
  refine (dump_ok hF1 j).mono fun s2 ⟨g2, k2, r2, w2, q2, ma, mb⟩ => ?_
  have gs : s2.gpr = s.gpr := g2.trans hk1.gpr
  have ms : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (j < 3 → o + n / 8 ≤ X0 + 32 * j ∨ X0 + 32 * j + 32 ≤ o) →
      sl s2.mem (s2.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := fun o n hn hl ho => by
    rw [ma o n hn hl ho, hk1.mem, hk1.gpr]
  have key : ∀ k, k < 4 → qv s2 (nxr j) k = U.outW j k ∧ qv s2 CAR k = U.carW (j + 1) k ∧
      qv s2 (oR (j + 1)) k = U.y (j + 1) k ∧
      ∀ r, r ≠ nxr j → r ≠ CAR → r ≠ oR (j + 1) → r ≠ SUM → qv s2 r k = qv s r k := by
    intro k hk
    obtain ⟨bM, -, -, -, -, bk1, bk2, -, -, bx⟩ := hB k hk
    have bx' := (hB _ (sel177 k hk)).2.2.2.2.2.2.2.2.2
    obtain ⟨mD, mA, mT, -, mC, mO⟩ := hM k hk
    have h := hl k hk
    simp only [ea_fr, readW_sl', bk1, bk2, (bx j (by omega)).1, (bx j (by omega)).2, (bx (j + 1) (by omega)).1,
      (bx (j + 1) (by omega)).2, (bx' (j + 1) (by omega)).1, mD, mA, mT, mC, mO, bM] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, fun r a b c d => by rw [q2, h4 r a b c d]⟩
    · rw [q2, h1]; simp only [UIn.outW, UIn.sumW, UIn.sumOf, UIn.hiW, UIn.y, hj, ↓reduceIte]
    · rw [q2, h2]; simp only [UIn.carW, UIn.sumOf, UIn.hiW, UIn.y]
    · rw [q2, h3]; rfl
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -, -, -, nx⟩ := nxr_apart j (by omega)
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, -, -, ox⟩ := oR_apart (j + 1) (by omega)
  refine ⟨fun k hk => ?_, fun k hk => ?_, ⟨gs, k2.trans hk1.kreg, r2.trans hk1.rd, w2.trans hk1.wr,
    fun o n hn hl ho => ms o n hn hl fun _ => by omega⟩⟩
  · have K := (key k hk).2.2.2
    obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bx⟩ := hB k hk
    refine ⟨by rw [K _ (Ne.symm n1) (by decide) (Ne.symm o1) (by decide)]; exact bM,
      by rw [K _ (Ne.symm n2) (by decide) (Ne.symm o2) (by decide)]; exact bZ,
      by rw [K _ (Ne.symm n3) (by decide) (Ne.symm o3) (by decide)]; exact bMi,
      by rw [K _ (Ne.symm n4) (by decide) (Ne.symm o4) (by decide)]; exact bD,
      by rw [K _ (Ne.symm n5) (by decide) (Ne.symm o5) (by decide)]; exact bB,
      by rw [k2, hk1.kreg]; exact bk1, by rw [k2, hk1.kreg]; exact bk2,
      by rw [ms ND 256 (by decide) (by simp only [ND]; omega) fun _ => by simp only [ND, X0]; omega]; exact bnd,
      by rw [ms NC 256 (by decide) (by simp only [NC]; omega) fun _ => by simp only [NC, X0]; omega]; exact bnc,
      fun j' hj' => ⟨?_, ?_⟩⟩
    · rw [K _ (Ne.symm (nx j' hj').1) (xr_apart j' hj').1 (Ne.symm (ox j' hj').1) (xr_apart j' hj').2]
      exact (bx j' hj').1
    · rw [ms _ 256 (by decide) (by simp only [MV]; omega) fun h3 => by simp only [MV, X0]; omega]
      exact (bx j' hj').2
  · have K := (key k hk).2.2.2
    obtain ⟨mD, mA, mT, mU, -, -⟩ := hM k hk
    refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => ⟨(key k hk).2.1, (key k hk).2.2.1⟩, fun j' hj' => ?_,
      fun j' hj' h3 => ?_⟩
    · rw [K _ (Ne.symm n6) (by decide) (Ne.symm o6) (by decide)]; exact mD
    · rw [K _ (Ne.symm n7) (by decide) (Ne.symm o7) (by decide)]; exact mA
    · rw [K _ (Ne.symm n8) (by decide) (Ne.symm o8) (by decide)]; exact mT
    · rw [K _ (Ne.symm n9) (by decide) (Ne.symm o9) (by decide)]; exact mU
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · have a1 := nxr_apart j' (by omega)
        rw [K _ (Ne.symm ((nx j' (by omega)).2 (by omega))) a1.2.2.2.2.2.2.2.2.2.1 (Ne.symm (ox j' (by omega)).2)
          (nxr_sum j' (by omega))]
        exact (hP k hk).2.2.1 j' h
      · exact (key k hk).1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · rw [ms _ 256 (by decide) (by simp only [X0]; omega) fun _ => by simp only [X0]; omega]
        exact (hP k hk).2.2.2 j' h h3
      · rw [mb h3]
        show qv s1 (nxr j') k = _
        rw [← q2]; exact (key k hk).1

theorem VOut.trans {s t u : State} (h : VOut s t) (h' : VOut t u) : VOut s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    fun o n hn hl ho => (h'.2.2.2.2 o n hn hl ho).trans (h.2.2.2.2 o n hn hl ho)⟩

theorem VOut.of_keep {s t : State} (h : VKeep s t) : VOut s t :=
  ⟨h.gpr, h.kreg, h.rd, h.wr, fun o n _ _ _ => by rw [h.mem, h.gpr]⟩

theorem xr_apart2 : ∀ j, j < 8 → xr j ≠ DIAG ∧ xr j ≠ ACR ∧ xr j ≠ UNB ∧ xr j ≠ VO ∧ xr j ≠ TT ∧ xr j ≠ CAR ∧
    xr j ≠ SUM := by decide

/-! ## The first piece: the start and limb 0 -/

theorem start_piece (U : UIn) {s : State} (hF : FrameOk s) (hB : Base U s) :
    WP isa (.block (updStart ++ updLimb true 0)) s fun s' => Base U s' ∧ Prog U 1 s' ∧ VOut s s' := by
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
    obtain ⟨bM, -, bMi, bD, bB, -, -, bnd, bnc, bx⟩ := hB k hk
    have bx' := (hB _ (sel177 k hk)).2.2.2.2.2.2.2.2.2
    have h := hl k hk
    have e0 : MV = MV + 32 * 0 := rfl
    rw [e0] at h
    simp only [ea_fr, readW_sl', bM, bnd, bnc, (bx 0 (by decide)).1, (bx 0 (by decide)).2, (bx' 0 (by decide)).1,
      bMi, bD, bB] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hB1 : Base U s1 := by
    intro k hk
    have K := (key k hk).2.2.2.2.2.2
    obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bx⟩ := hB k hk
    refine ⟨by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bM,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bZ,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bMi,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bD,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bB,
      by rw [hk1.kreg]; exact bk1, by rw [hk1.kreg]; exact bk2, by rw [hk1.mem, hk1.gpr]; exact bnd,
      by rw [hk1.mem, hk1.gpr]; exact bnc, fun j hj => ⟨?_, by rw [hk1.mem, hk1.gpr]; exact (bx j hj).2⟩⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := xr_apart2 j hj
    rw [K _ a1 a2 a3 a4 a5 a6 a7]; exact (bx j hj).1
  have hP0 : Prog U 0 s1 := fun _ _ =>
    ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hM0 : ∀ k, k < 4 → qv s1 DIAG k = U.d k ∧ qv s1 ACR k = U.a k ∧ qv s1 TT k = U.t k ∧
      qv s1 UNB k = U.unb k ∧ qv s1 CAR k = U.carW 0 k ∧ qv s1 (oR 0) k = U.y 0 k := fun k hk =>
    let h := key k hk
    ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1⟩
  exact (limb_piece U (j := 0) (by decide) hF1 hB1 hP0 hM0).mono fun s2 ⟨b, p, v⟩ =>
    ⟨b, p, (VOut.of_keep hk1).trans v⟩

/-! ## The last piece: the top limb -/

theorem updLimb7 : updLimb true 7 = topCode (xr 7) (oR 7) (nxr 7) (fr (MV + 32 * 7)) := by decide

theorem top_piece (U : UIn) {s : State} (hF : FrameOk s) (hB : Base U s) (hP : Prog U 7 s) :
    WP isa (.block (updLimb true 7)) s fun s' => Base U s' ∧ Prog U 8 s' ∧ VOut s s' := by
  have hm := fr_rw hF (o := MV + 32 * 7) (k := 32) (by decide)
  rw [← ea_fr] at hm
  have hz : ∀ k, k < 4 → qv s ZERO k = 0 := fun k hk => (hB k hk).2.1
  rw [updLimb7]
  refine (top_ok s top_nodup hz hm).mono fun s1 ⟨hk1, hl⟩ => ?_
  refine ⟨fun k hk => ?_, fun k hk => ?_, VOut.of_keep hk1⟩
  · have K := fun r a b => (hl k hk).2 r a b
    obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bx⟩ := hB k hk
    refine ⟨by rw [K _ (by decide) (by decide)]; exact bM, by rw [K _ (by decide) (by decide)]; exact bZ,
      by rw [K _ (by decide) (by decide)]; exact bMi, by rw [K _ (by decide) (by decide)]; exact bD,
      by rw [K _ (by decide) (by decide)]; exact bB,
      by rw [hk1.kreg]; exact bk1, by rw [hk1.kreg]; exact bk2, by rw [hk1.mem, hk1.gpr]; exact bnd,
      by rw [hk1.mem, hk1.gpr]; exact bnc, fun j hj => ⟨?_, by rw [hk1.mem, hk1.gpr]; exact (bx j hj).2⟩⟩
    rw [K _ (Ne.symm ((nxr_apart 7 (by decide)).2.2.2.2.2.2.2.2.2.2.2.2 j hj).1) (xr_apart j hj).2]
    exact (bx j hj).1
  · have K := fun r a b => (hl k hk).2 r a b
    obtain ⟨hP1, hP2, mN, mX⟩ := hP k hk
    obtain ⟨mD, mA, mT, mU⟩ := hP1 (by decide)
    obtain ⟨mC, mO⟩ := hP2 (by decide) (by decide)
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -, -, -, nx⟩ := nxr_apart 7 (by decide)
    refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ h => absurd h (by decide), fun j hj => ?_, fun j hj h3 => ?_⟩
    · rw [K _ (Ne.symm n6) (by decide)]; exact mD
    · rw [K _ (Ne.symm n7) (by decide)]; exact mA
    · rw [K _ (Ne.symm n8) (by decide)]; exact mT
    · rw [K _ (Ne.symm n9) (by decide)]; exact mU
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · rw [K _ (Ne.symm ((nx j (by omega)).2 (by omega))) (nxr_sum j (by omega))]; exact mN j h
      · obtain ⟨bM, -, -, -, -, bk1, bk2, -, -, bx⟩ := hB k hk
        have h := (hl k hk).1
        simp only [ea_fr, readW_sl', bk1, bk2, (bx 7 (by decide)).1, (bx 7 (by decide)).2, mD, mA, mT, mC, mO,
          mU] at h
        rw [h]; simp only [UIn.outW, UIn.hiW, Nat.lt_irrefl, ↓reduceIte]
    · rw [hk1.mem, hk1.gpr]; exact mX j (by omega) h3

end VG.Proof.Weierstrass.X86_64.Inv52
