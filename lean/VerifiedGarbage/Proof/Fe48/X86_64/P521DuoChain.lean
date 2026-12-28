module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Look8
import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: the machine's part, which needs none of the points' lemmas that its importer brings in

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's chain, two products at a time: the machine

`P521Duo.chainCode` takes the state from column to column by `col_ok`'s step, with the entries that the digits choose
(`chainCode_ok`), for any predicate `Q` that such steps carry on.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Duo

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.Duo VG.Impl.Fe48.X86_64.P521Duo
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.P521C6 (tab CS MK)
open VG.Proof.Fe48.X86_64.P521C6 (tX tN Tab dg entOf OutZ hdW_unch)
open VG.Proof.Fe48.X86_64.Duo
open VG.Proof.Mont (word)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Fe48.X86_64.P521W (UW)
open VG.Spec.P521 (p)

/-! ## Rows that a program does not write -/

/-- Rows from `M` on are not written. -/
def stLt (M : Nat) : DI → Bool
  | .st r _ => Nat.blt r M
  | _ => true

theorem run_rows {C : Nat → Nat → BitVec 64} {M : Nat} : ∀ (is : List DI) (v : MS), is.all (stLt M) = true → ∀ r, M ≤ r →
    (run C v is).m r = v.m r
  | [], _, _, _, _ => rfl
  | i :: is, v, h, r, hr => by
    rw [List.all_cons, Bool.and_eq_true] at h
    refine (run_rows is (step C v i) h.2 r hr).trans ?_
    cases i with
    | st q a =>
      have hq : q < M := Nat.blt_eq.mp h.1
      simp only [step, upd, show r ≠ q by omega, ↓reduceIte]
    | _ => rfl

/-- The state as the programs of a layout see it. -/
def msL (L : Lay) (s : State) : MS :=
  ⟨fun r j => s.vzqword (vreg r) j, fun r j => s.mem.readW (s.ea (L.row r) + BitVec.ofNat 64 (8 * j)) 64⟩

theorem atL_self (L : Lay) (N : Nat) (s : State) : At L N s s (msL L s) := ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- Memory outside the rows below `M` is unchanged, if the program leaves the others. -/
theorem at_unch {L : Lay} {N M : Nat} {s t : State} {u : MS} (h : At L N s t u) (hm : ∀ r, M ≤ r → u.m r = (msL L s).m r) (x : Addr)
    (hx : ∀ r < N, r < M → ¬ (x - s.ea (L.row r)).toNat < 64) : t.mem x = s.mem x := by
  by_cases hr : ∃ r < N, (x - s.ea (L.row r)).toNat < 64
  · obtain ⟨r, hr, hi⟩ := hr
    have hM : M ≤ r := Nat.le_of_not_lt fun h' => hx r hr h' hi
    generalize he : s.ea (L.row r) = a at hi
    generalize hk : (x - a).toNat = i at hi
    have ex : x = a + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega, ← hk, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.add_comm, BitVec.sub_add_cancel]
    have e1 := h.row r hr (i / 8) (by omega)
    rw [hm r hM, he] at e1
    have e2 : (msL L s).m r (i / 8) = s.mem.readW (a + BitVec.ofNat 64 (8 * (i / 8))) 64 := by rw [← he]; rfl
    rw [e2] at e1
    have b1 := Mem.extractLsb'_read t.mem (a + BitVec.ofNat 64 (8 * (i / 8))) (n := 8) (j := i % 8) (by omega)
    have b2 := Mem.extractLsb'_read s.mem (a + BitVec.ofNat 64 (8 * (i / 8))) (n := 8) (j := i % 8) (by omega)
    rw [ex, ← b1, ← b2]
    exact congrArg (BitVec.extractLsb' (8 * (i % 8)) 8) e1
  · exact h.mem x fun r h1 h2 => hr ⟨r, h1, h2⟩

/-! ## The layouts -/

/-- The whole working space. -/
def zW : List (Nat × Nat) := [(0, 16384)]

/-- The displacement of row `r` of `layC` with `r11` at quadword `k` of the planes. -/
def rowC (k r : Nat) : Nat := if r < 14 then SB + 64 * r else if r < 25 then XB + 8 * k + 64 * (r - 14) else NB + 8 * k + 64 * (r - 25)

theorem ea_nC : ∀ k < 7, ∀ i < 11, BitVec.ofNat 64 (XB + 8 * k) + BitVec.ofInt 64 (((64 * i : Nat) : Int) - (XB - NB : Nat)) =
    BitVec.ofNat 64 (NB + 8 * k + 64 * i) := by decide +kernel

theorem ea_layC {s : State} {W : Addr} {k : Nat} (hk : k < 7) (hd : s.gpr .rdi = W) (h11 : s.gpr .r11 = W + BitVec.ofNat 64 (XB + 8 * k))
    {r : Nat} (hr : r < 36) : s.ea (layC.row r) = W + BitVec.ofNat 64 (rowC k r) := by
  unfold rowC
  simp only [layC]
  split
  · show s.gpr .rdi + BitVec.ofNat 64 (SB + 64 * r) = _
    rw [hd]
  split
  · show s.gpr .r11 + BitVec.ofNat 64 (64 * (r - 14)) = _
    rw [h11, BitVec.add_assoc, ← BitVec.ofNat_add]
  · show s.gpr .r11 + BitVec.ofInt 64 (((64 * (r - 25) : Nat) : Int) - (XB - NB : Nat)) = _
    rw [h11, BitVec.add_assoc, ea_nC k hk _ (by omega)]

/-- A layout with its rows at displacements `f` of the working space. -/
theorem env_layL {L : Lay} {N : Nat} {f : Nat → Nat} {s : State} (hc : DCtx zW s) (hk : Ks s)
    (hL : ∀ c, L.cst c = at_ .r10 (CB + 64 * c)) (hf : ∀ r < N, s.ea (L.row r) = s.gpr .rdi + BitVec.ofNat 64 (f r) ∧ f r + 64 ≤ 16384)
    (hs : ∀ r < N, ∀ r' < N, r ≠ r' → f r + 64 ≤ f r' ∨ f r' + 64 ≤ f r) : Env L N 42 duoC s := by
  have ec : ∀ c, s.ea (L.cst c) = s.gpr .r10 + BitVec.ofNat 64 (CB + 64 * c) := fun c => by rw [hL]; rfl
  refine ⟨fun r hr => ?_, fun r hr r' hr' hne => ?_, fun c h => ?_, fun c h r hr => ?_, fun c h j hj => ?_, hk⟩
  · rw [(hf r hr).1]; exact hc.wr _ (hf r hr).2
  · rw [(hf r hr).1, (hf r' hr').1]
    exact Offset.sep _ (hs r hr r' hr' hne) (by have := (hf r hr).2; omega) (by have := (hf r' hr').2; omega)
  · rw [ec]; exact hc.rd c h
  · rw [ec, (hf r hr).1]
    have hr' := (hf r hr).2
    intro x h1 h2
    refine hc.sep c h (0, 16384) (List.mem_singleton_self _) x h1 ?_
    rw [Offset.lt_iff _ _ (by omega)] at h2
    rw [Offset.lt_iff _ _ (by decide)]
    simp only
    omega
  · rw [ec]; exact hc.cst c h j hj

theorem env_layC {s : State} (hc : DCtx zW s) (hK : Ks s) {k : Nat} (hk : k < 7)
    (h11 : s.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (XB + 8 * k)) : Env layC 36 42 duoC s := by
  refine env_layL (f := rowC k) hc hK (fun _ => rfl) (fun r hr => ⟨ea_layC hk rfl h11 hr, ?_⟩) fun r hr r' hr' hne => ?_
  · unfold rowC SB XB NB; split <;> [skip; split] <;> omega
  · unfold rowC SB XB NB
    split <;> [skip; split] <;> (split <;> [skip; split]) <;> omega

theorem ea_layI (s : State) (r : Nat) : s.ea (layI.row r) = s.gpr .rdi + BitVec.ofNat 64 (IB + 64 * r) := rfl

theorem env_layI {s : State} (hc : DCtx zW s) (hK : Ks s) : Env layI 12 42 duoC s :=
  env_layL (f := fun r => IB + 64 * r) hc hK (fun _ => rfl) (fun r hr => ⟨ea_layI s r, by unfold IB; omega⟩) fun r _ r' _ hne => by omega

/-! ## What the chain keeps -/

/-- The registers that the chain keeps. -/
def kpR : Reg → Bool
  | .rax | .rbx | .rcx | .r8 | .r9 | .r11 => false
  | _ => true

/-- What the chain writes: the state's rows, the planes, its spills, and its results' slots. -/
def zG : List (Nat × Nat) := [(IB, 768), (NB, 704), (XB, 704), (SB, 896), (8000, 352), (9408, 352), (15040, 352)]

structure FC (s t : State) : Prop where
  gpr : ∀ r, kpR r = true → t.gpr r = s.gpr r
  kreg : ∀ k, k ≠ .k6 → k ≠ .k7 → t.kreg k = s.kreg k
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mem : Unch (s.gpr .rdi) zG s.mem t.mem

theorem FC.refl (s : State) : FC s s := ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, Unch.refl _ _ _⟩

theorem FC.trans {s t u : State} (h : FC s t) (h' : FC t u) : FC s u :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), fun k h1 h2 => (h'.kreg k h1 h2).trans (h.kreg k h1 h2), h'.rd.trans h.rd,
    h'.wr.trans h.wr, fun x hx => by
      rw [h'.mem x (by rw [h.gpr _ rfl]; exact hx), h.mem x hx]⟩

theorem FC.dctx {s t : State} (h : FC s t) (hc : DCtx zW s) : DCtx zW t :=
  hc.unch (by decide) (h.gpr _ rfl) (h.gpr _ rfl) h.rd h.wr (h.mem.cover (by decide))

/-! ## A column's step -/

theorem Is.cg {f g : Nat → Nat → BitVec 64} {l : Loc} {x : Fin p} (H : Is f l x) (hb : l.b < 1000) (he : l.e < 2)
    (h : ∀ i < 3, ∀ j < 8, g (l.b + i) j = f (l.b + i) j) : Is g l x := by
  have e : ∀ i < 11, g (l.b + i / 4) (2 * (i % 4) + l.e) = f (l.b + i / 4) (2 * (i % 4) + l.e) := fun i hi => h _ (by omega) _ (by omega)
  refine ⟨fun i hi => by rw [e i hi]; exact H.bd i hi, Eq.trans (fe_congr fun i hi => ?_) H.val⟩
  obtain ⟨h1, h2⟩ := at_row (b := l.b) (by omega) he hi g
  exact ⟨congrArg (· % p) (h1.trans ((congrArg BitVec.toNat (e i hi)).trans (at_row (b := l.b) (by omega) he hi f).1.symm)), h2, h2⟩

theorem CInv.congr {U X e z K u : Fin p} {f g : Nat → Nat → BitVec 64} (H : CInv f U X e z K u) (h : ∀ r < 12, ∀ j < 8, g r j = f r j) :
    CInv g U X e z K u := by
  have k : ∀ {l : Loc} {x : Fin p}, l.b ≤ 9 → l.e < 2 → Is f l x → Is g l x := fun hb he H =>
    H.cg (by omega) he fun i hi j hj => h _ (by omega) j hj
  exact ⟨k (by decide) (by decide) H.hU, k (by decide) (by decide) H.hX, k (by decide) (by decide) H.he, k (by decide) (by decide) H.hz,
    k (by decide) (by decide) H.hK, k (by decide) (by decide) H.hu⟩

theorem IsP.congr {f g : Nat → Nat → BitVec 64} {b b' j j' a c : Nat} {x : Fin p} (H : IsP f b j a c x) (hb : b < 100) (hb' : b' < 100)
    (hj : j < 8) (hj' : j' < 8) (h : ∀ l < 11, g (b' + l) j' = f (b + l) j) : IsP g b' j' a c x := by
  refine ⟨fun l hl => by rw [h l hl]; exact H.bd l hl, Eq.trans (fe_congr fun i hi => ?_) H.val⟩
  have hr := slotRow_lt11 i
  rw [planes_at _ _ _ hi, planes_at _ _ _ hi]
  refine ⟨?_, by unfold one; omega, by unfold one; omega⟩
  rw [show (8 * b' + 8 * slotRow i + j') / 8 = b' + slotRow i by omega, show (8 * b' + 8 * slotRow i + j') % 8 = j' by omega,
    show (8 * b + 8 * slotRow i + j) / 8 = b + slotRow i by omega, show (8 * b + 8 * slotRow i + j) % 8 = j by omega, h _ hr]

theorem col_ex : cBody.all (exOk 36 42) = true := by decide +kernel
theorem col_st : cBody.all (stLt 14) = true := by decide +kernel

/-- The state's values. -/
structure CS6 where
  (U X e z K u : Fin p)

/-- The registers hold the state. -/
def CH (s : State) (v : CS6) : Prop := CInv (fun r j => s.vzqword (vreg r) j) v.U v.X v.e v.z v.K v.u

theorem CH.congr {s t : State} {v : CS6} (H : CH s v) (h : ∀ r < 12, ∀ j < 8, t.vzqword (vreg r) j = s.vzqword (vreg r) j) : CH t v :=
  CInv.congr H h

open Fin.CommRing in
/-- A column's step on values, with the entry `(x, n)`, the next column's `x'` and the last one's `m`. -/
def CStep (x' x n m : Fin p) (v w : CS6) : Prop :=
  ∃ I N1 G rr Sv d u1 EE f dk' Nn EEE w2 X1' : Fin p,
    VG.Proof.Weierstrass.Step5r4.Prods 0 m v.z (v.K * v.u) v.e v.X v.U x n x' I N1 G rr Sv d u1 EE f dk' Nn EEE w.z w2 w.e X1' w.U ∧
      w.K * w.u = 2 * w2 ∧ w.X = X1' + 4 * dk'

/-- The spills. -/
def zS1 : List (Nat × Nat) := [(SB, 896)]

/-- What a program of vector instructions keeps. -/
structure VF (zs : List (Nat × Nat)) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  kreg : t.kreg = s.kreg
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mem : Unch (s.gpr .rdi) zs s.mem t.mem

theorem VF.fc {zs : List (Nat × Nat)} {s t : State} (h : VF zs s t) (hz : ∀ z ∈ zs, ∃ z' ∈ zG, z'.1 ≤ z.1 ∧ z.1 + z.2 ≤ z'.1 + z'.2) :
    FC s t := ⟨fun r _ => by rw [h.gpr], fun k _ _ => by rw [h.kreg], h.rd, h.wr, h.mem.cover hz⟩

theorem step_ok {s : State} (hc : DCtx zW s) (hK : Ks s) {k : Nat} (hk : k < 7)
    (h11 : s.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (XB + 8 * k)) {v : CS6} (hv : CH s v) {x' x n m : Fin p}
    (hx' : IsP (plF s.mem (s.gpr .rdi) XB) 0 k XA XC x') (hx : IsP (plF s.mem (s.gpr .rdi) XB) 0 (k + 1) XA XC x)
    (hn : IsP (plF s.mem (s.gpr .rdi) NB) 0 k NA NC n) (hm : IsP (plF s.mem (s.gpr .rdi) NB) 0 (k + 1) NA NC m) :
    WP isa (.block (code layC cBody)) s fun t => VF zS1 s t ∧ ∃ w, CH t w ∧ CStep x' x n m v w := by
  refine WP.mono (run_exec (env_layC hc hK hk h11) cBody col_ex (atL_self layC 36 s)) fun t A => ?_
  have rowx : ∀ l < 11, ∀ j < 2, (msL layC s).m (14 + l) j = plF s.mem (s.gpr .rdi) XB (0 + l) (k + j) := fun l hl j hj => by
    show s.mem.readW (s.ea (layC.row (14 + l)) + _) 64 = _
    rw [ea_layC hk rfl h11 (by omega), rowC, ite_eq_right (by omega), ite_eq_left (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, plF, wd]
    exact congrArg (fun n => s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 n) 64) (by omega)
  have rown : ∀ l < 11, ∀ j < 2, (msL layC s).m (25 + l) j = plF s.mem (s.gpr .rdi) NB (0 + l) (k + j) := fun l hl j hj => by
    show s.mem.readW (s.ea (layC.row (25 + l)) + _) 64 = _
    rw [ea_layC hk rfl h11 (by omega), rowC, ite_eq_right (by omega), ite_eq_right (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, plF, wd]
    exact congrArg (fun n => s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 n) 64) (by omega)
  refine ⟨⟨A.gpr, A.kreg, A.rd, A.wr, fun x hx => ?_⟩, ?_⟩
  · refine at_unch (M := 14) A (fun r hr => run_rows cBody _ col_st r hr) x fun r hr hr' h => ?_
    rw [ea_layC hk rfl h11 hr, rowC, ite_eq_left hr', Offset.lt_iff _ _ (by unfold SB; omega)] at h
    have := hx (SB, 896) (by decide)
    simp only [VG.Proof.Mont.ofs] at this
    omega
  · obtain ⟨I, N1, G, rr, Sv, d, u1, EE, f, dk', Nn, EEE, z2, w2, e2, X1', U', K', u', P, hw, C⟩ := col_ok (v := msL layC s) hv
      (hx'.congr (by decide) (by decide) (by omega) (by decide) fun l hl => rowx l hl 0 (by decide))
      (hx.congr (by decide) (by decide) (by omega) (by decide) fun l hl => rowx l hl 1 (by decide))
      (hn.congr (by decide) (by decide) (by omega) (by decide) fun l hl => rown l hl 0 (by decide))
      (hm.congr (by decide) (by decide) (by omega) (by decide) fun l hl => rown l hl 1 (by decide))
    exact ⟨⟨U', X1' + 4 * dk', e2, z2, K', u'⟩, C.congr fun r hr j hj => A.reg r (by omega) j hj,
      I, N1, G, rr, Sv, d, u1, EE, f, dk', Nn, EEE, w2, X1', P, hw, rfl⟩

/-! ## The columns of a batch -/

/-- The planes hold, in quadword `j` up to `k`, the values `Ex` (one before the column) and `En` of column `b + j`. -/
structure Pl (s : State) (Ex En : Nat → Fin p) (b k : Nat) : Prop where
  x : ∀ j ≤ k, IsP (plF s.mem (s.gpr .rdi) XB) 0 j XA XC (Ex (b + j))
  n : ∀ j ≤ k, IsP (plF s.mem (s.gpr .rdi) NB) 0 j NA NC (En (b + j))

/-- Memory changed only apart from the planes keeps their elements. -/
theorem isP_unch {s t : State} {o j a c : Nat} {x : Fin p} (H : IsP (plF s.mem (s.gpr .rdi) o) 0 j a c x) (ho : o = XB ∨ o = NB) (hj : j < 8)
    (hd : t.gpr .rdi = s.gpr .rdi) {zs : List (Nat × Nat)} (hm : Unch (s.gpr .rdi) zs s.mem t.mem)
    (hz : ∀ z ∈ zs, (z.1 + z.2 ≤ XB ∨ XB + 704 ≤ z.1) ∧ (z.1 + z.2 ≤ NB ∨ NB + 704 ≤ z.1)) : IsP (plF t.mem (t.gpr .rdi) o) 0 j a c x := by
  refine H.congr (by decide) (by decide) hj hj fun l hl => ?_
  rw [hd]
  refine hm.word (fun w hw => ?_) (by rcases ho with rfl | rfl <;> simp only [XB, NB] <;> omega)
  have := hz w hw
  rcases ho with rfl | rfl <;> omega

theorem Pl.congr {s t : State} {Ex En : Nat → Fin p} {b k : Nat} (h : Pl s Ex En b k) (hk : k < 8) (hd : t.gpr .rdi = s.gpr .rdi)
    {zs : List (Nat × Nat)} (hm : Unch (s.gpr .rdi) zs s.mem t.mem)
    (hz : ∀ z ∈ zs, (z.1 + z.2 ≤ XB ∨ XB + 704 ≤ z.1) ∧ (z.1 + z.2 ≤ NB ∨ NB + 704 ≤ z.1)) : Pl t Ex En b k :=
  ⟨fun j hj => isP_unch (h.x j hj) (.inl rfl) (by omega) hd hm hz, fun j hj => isP_unch (h.n j hj) (.inr rfl) (by omega) hd hm hz⟩

/-- A predicate on the state before column `86 - D` that the columns' steps carry on. -/
def QS (Ex En : Nat → Fin p) (Q : Nat → CS6 → Prop) : Prop :=
  ∀ D < 87, ∀ v w, Q D v → CStep (Ex (86 - D)) (Ex (87 - D)) (En (86 - D)) (En (87 - D)) v w → Q (D + 1) w

/-- The pointer's and the count's steps. -/
theorem colAlu_ok (s : State) {n a : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) (ha : 8 ≤ a) (ha' : a < 2 ^ 31) {W : Addr}
    (hc : s.gpr .r8 = BitVec.ofNat 64 n) (h11 : s.gpr .r11 = W + BitVec.ofNat 64 a) :
    WP isa (.block [.alu .sub .r11 (.imm 8), .alu .sub .r8 (.imm 1)]) s fun t =>
      t.gpr .r11 = W + BitVec.ofNat 64 (a - 8) ∧ t.gpr .r8 = BitVec.ofNat 64 (n - 1) ∧
      t.zf = some (decide (n - 1 = 0)) ∧ (∀ r, r ≠ .r8 → r ≠ .r11 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧ ∀ r k, t.vzqword r k = s.vzqword r k := by
  have e0 : W + BitVec.ofNat 64 a - 8 = W + BitVec.ofNat 64 (a - 8) := by
    apply BitVec.eq_of_toNat_eq
    have := W.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]; omega
  have e1 : BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]; omega
  have e2 : (BitVec.ofNat 64 (n - 1) == 0) = decide (n - 1 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this; omega
    · intro h; rw [h]; rfl
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  refine ⟨?_, ?_, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl, fun r k => by cases r <;> rfl⟩
  · show s.gpr .r11 - 8 = _
    rw [h11, e0]
  · show s.gpr .r8 - 1 = _
    rw [hc, e1]
  · show some (s.gpr .r8 - 1 == 0) = _
    rw [hc, e1, e2]
  · cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem Ks.of {s t : State} (h : Ks s) (hk : t.kreg = s.kreg) : Ks t := fun o j hj => by rw [hk]; exact h o j hj

theorem cols_ok {Ex En : Nat → Fin p} {Q : Nat → CS6 → Prop} (hQ : QS Ex En Q) {s : State} (hc : DCtx zW s) (hK : Ks s)
    {n k b D : Nat} (hn : 1 ≤ n) (hnk : n ≤ k + 1) (hk : k < 7) (hD : D + k + b = 86) (h8 : s.gpr .r8 = BitVec.ofNat 64 n)
    (h11 : s.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (XB + 8 * k)) (hP : Pl s Ex En b (k + 1)) {v : CS6} (hv : CH s v) (hq : Q D v) :
    WP isa colsCode s fun t => FC s t ∧ Ks t ∧ t.gpr .rbx = s.gpr .rbx ∧ Unch (s.gpr .rdi) zS1 s.mem t.mem ∧ ∃ w, CH t w ∧ Q (D + n) w := by
  let Inv (j : Nat) (t : State) : Prop := (∀ r, r ≠ .r8 → r ≠ .r11 → t.gpr r = s.gpr r) ∧ t.kreg = s.kreg ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
    Unch (s.gpr .rdi) zS1 s.mem t.mem ∧ t.gpr .r8 = BitVec.ofNat 64 j ∧
    t.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (XB + 8 * k - 8 * (n - j)) ∧ ∃ w, CH t w ∧ Q (D + (n - j)) w
  refine VG.Proof.Weierstrass.X86_64.countLoop_ok (Inv := Inv) (fun j t hj hjn ⟨g, kr, rd, wr, m, r8, r11, w, hw, hqw⟩ => ?_)
    (fun t ⟨g, kr, rd, wr, m, r8, r11, w, hw, hqw⟩ => ⟨⟨fun r hr => g r ?_ ?_, fun k _ _ => by rw [kr], rd, wr, m.cover (by decide)⟩,
      hK.of kr, g _ (by decide) (by decide), m, w, hw, hqw⟩) hn
    ⟨fun _ _ _ => rfl, rfl, rfl, rfl, Unch.refl _ _ _, h8, by rw [Nat.sub_self]; exact h11, v, hv, by rw [Nat.sub_self]; exact hq⟩
  rotate_left
  · rintro rfl; cases hr
  · rintro rfl; cases hr
  have hd := g .rdi (by decide) (by decide)
  have hP' := hP.congr (by omega) hd m (by decide)
  have hc' : DCtx zW t := hc.unch (by decide) hd (g .r10 (by decide) (by decide)) rd wr (m.cover (by decide))
  obtain ⟨i, hi⟩ : ∃ i, i = k - (n - j) := ⟨_, rfl⟩
  have e11 : XB + 8 * k - 8 * (n - j) = XB + 8 * i := by omega
  rw [e11, ← hd] at r11
  refine WP.seq (WP.mono (step_ok hc' (hK.of kr) (k := i) (by omega) r11 hw (hP'.x i (by omega)) (hP'.x (i + 1) (by omega))
    (hP'.n i (by omega)) (hP'.n (i + 1) (by omega))) fun u ⟨V, w', hw', hs⟩ => ?_)
  refine WP.mono (colAlu_ok u (n := j) (a := XB + 8 * i) (W := s.gpr .rdi) hj (by omega) (by unfold XB; omega) (by unfold XB; omega)
    (by rw [V.gpr]; exact r8) (by rw [V.gpr, r11, hd])) fun z ⟨z11, z8, zz, zg, zm, zr, zw, zk, zv⟩ => ⟨⟨fun r h1 h2 => ?_, ?_, ?_, ?_, ?_, z8, ?_, w', ?_, ?_⟩, zz⟩
  · rw [zg r h1 h2, V.gpr]; exact g r h1 h2
  · rw [zk, V.kreg, kr]
  · rw [zr, V.rd, rd]
  · rw [zw, V.wr, wr]
  · rw [zm]; intro x hx
    rw [V.mem x (by rw [hd]; exact hx), m x hx]
  · rw [z11]
    exact congrArg (fun n => s.gpr .rdi + BitVec.ofNat 64 n) (by unfold XB; omega)
  · exact CH.congr hw' fun r _ j _ => zv _ _
  · have := hQ (D + (n - j)) (by omega) w w' hqw
    rw [show 86 - (D + (n - j)) = b + i by omega, show 87 - (D + (n - j)) = b + (i + 1) by omega] at this
    rw [show D + (n - (j - 1)) = D + (n - j) + 1 by omega]
    exact this hs

/-! ## A batch -/

section Batch
open Fin.CommRing

/-- What the chain reads: the table, the bias, and the digits. -/
structure Fx (s : State) (X N : Nat → Fin p) : Prop where
  ctx : DCtx zW s
  tab : Tab s X N
  bias : HdW UW 0 11 s ⟨147, 1, 134217728, -134217727⟩ (0 : Fin p)
  dgs : ∀ c < 87, dg s c < 64

theorem tab_out : ∀ i < 32, OutZ zG (tX i) ∧ OutZ zG (tN i) := by decide

theorem FC.bt {s t : State} (h : FC s t) {i : Nat} (hi : i < 200) : bt t i = bt s i := by
  unfold P521Duo.bt
  rw [h.gpr .rdi rfl]
  exact congrArg BitVec.toNat (h.mem.byte (d := MK - 1 + i) (fun w hw => .inl (Nat.le_trans (show _ ≤ 4736 by unfold VG.Impl.Fe48.X86_64.P521C6.MK; omega)
    ((by decide : ∀ w ∈ zG, 4736 ≤ w.1) w hw))) (by unfold VG.Impl.Fe48.X86_64.P521C6.MK; omega))

theorem FC.fx {s t : State} (h : FC s t) {X N : Nat → Fin p} (hF : Fx s X N) : Fx t X N :=
  ⟨h.dctx hF.ctx, fun i hi => ⟨hdW_unch (h.gpr _ rfl) h.mem (tab_out i hi).1 (hF.tab i hi).1,
      hdW_unch (h.gpr _ rfl) h.mem (tab_out i hi).2 (hF.tab i hi).2⟩, hdW_unch (h.gpr _ rfl) h.mem (by decide) hF.bias,
    fun c hc => by rw [← bt_succ, h.bt (by omega), bt_succ]; exact hF.dgs c hc⟩

/-- The `x` that byte `i` of the digits chooses: column `i - 1`'s. -/
def exV (s : State) (X : Nat → Fin p) (i : Nat) : Fin p := X (bt s i % 32)

/-- Column `c`'s `n`, 0 after the first column. -/
def enV (s : State) (X N : Nat → Fin p) (c : Nat) : Fin p := if c < 87 then (entOf X N (dg s c)).2 else 0

/-- The lookup: the planes. -/
theorem lk_ok {s₀ s : State} {X N : Nat → Fin p} (hF : Fx s₀ X N) (hs : FC s₀ s) {b : Nat} (hb : s.gpr .rbx = BitVec.ofNat 64 b)
    (hb2 : b ≤ 87) : WP isa (lookCode tab (CS + 8) MK) s fun t => FC s t ∧ Unch (s.gpr .rdi) zL s.mem t.mem ∧
      t.gpr .rbx = s.gpr .rbx ∧ t.kreg = s.kreg ∧ (∀ r < 16, ∀ j < 8, t.vzqword (vreg r) j = s.vzqword (vreg r) j) ∧
      (∀ j < 8, IsP (plF t.mem (t.gpr .rdi) XB) 0 j XA XC (exV s₀ X (b + j))) ∧
      ∀ j < 8, b + j < 87 → IsP (plF t.mem (t.gpr .rdi) NB) 0 j NA NC (enV s₀ X N (b + j)) := by
  have hF' := hs.fx hF
  refine WP.mono (look_ok hF'.ctx hF'.tab hF'.bias hb hb2) fun t h => ?_
  have hd : t.gpr .rdi = s.gpr .rdi := h.gpr _ (by decide) (by decide) (by decide)
  refine ⟨⟨fun r hr => h.gpr r (by rintro rfl; cases hr) (by rintro rfl; cases hr) (by rintro rfl; cases hr), fun k _ _ => by rw [h.kreg],
    h.rd, h.wr, h.mem.cover (by decide)⟩, h.mem, h.gpr _ (by decide) (by decide) (by decide), h.kreg, h.low, fun j hj => ?_, fun j hj hc => ?_⟩
  · have := h.x j hj
    rwa [hs.bt (by omega), ← hd] at this
  · have e : dg s (b + j) = dg s₀ (b + j) := by rw [← bt_succ, ← bt_succ, hs.bt (by omega)]
    have := h.n j hj (hF'.dgs _ hc)
    rw [e, ← hd] at this
    rw [enV, ite_eq_left hc]; exact this

/-- The planes' address and the number of steps. -/
theorem pre_ok (s : State) (o n : Nat) (hn : n < 2 ^ 31) : WP isa (.block (colsPre o n)) s fun t =>
      t.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (XB + o) ∧ t.gpr .r8 = BitVec.ofNat 64 n ∧
      (∀ r, r ≠ .r8 → r ≠ .r11 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧ ∀ r k, t.vzqword r k = s.vzqword r k := by
  have e : BitVec.ofInt 64 ((XB + o : Nat) : Int) = BitVec.ofNat 64 (XB + o) := BitVec.ofInt_natCast ..
  have e' : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine WP.block_cons_iff.2 ⟨s.setReg .r11 (s.ea (at_ .rdi (XB + o))), rfl, ?_⟩
  generalize hu : s.setReg .r11 (s.ea (at_ .rdi (XB + o))) = u
  have hu1 : u.gpr .r11 = s.gpr .rdi + BitVec.ofInt 64 ((XB + o : Nat) : Int) := by rw [← hu]; rfl
  have hu2 : ∀ r, r ≠ .r11 → u.gpr r = s.gpr r := fun r h => by
    rw [← hu]; cases r <;> first | exact absurd rfl h | rfl
  have hu3 : u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.kreg = s.kreg ∧ ∀ r k, u.vzqword r k = s.vzqword r k := by
    rw [← hu]; exact ⟨rfl, rfl, rfl, rfl, fun r k => by cases r <;> rfl⟩
  clear hu
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩
  refine ⟨by rw [← e]; exact hu1, e', fun r h1 h2 => ?_, hu3.1, hu3.2.1, hu3.2.2.1, hu3.2.2.2.1, fun r k => ?_⟩
  · rw [← hu2 r h2]
    cases r <;> first | exact absurd rfl h1 | rfl
  · rw [← hu3.2.2.2.2 r k]; cases r <;> rfl

/-- The steps of a batch, from its planes. -/
theorem bat_ok {Ex En : Nat → Fin p} {Q : Nat → CS6 → Prop} (hQ : QS Ex En Q) {s : State} (hc : DCtx zW s) (hK : Ks s)
    {k b D : Nat} (hk : k < 7) (hD : D + k + b = 86) (hP : Pl s Ex En b (k + 1)) {v : CS6} (hv : CH s v) (hq : Q D v) :
    WP isa (.seq (.block (colsPre (8 * k) (k + 1))) colsCode) s fun t => FC s t ∧ Ks t ∧ t.gpr .rbx = s.gpr .rbx ∧
      Unch (s.gpr .rdi) zS1 s.mem t.mem ∧ ∃ w, CH t w ∧ Q (D + (k + 1)) w := by
  refine WP.seq (WP.mono (pre_ok s (8 * k) (k + 1) (by omega)) fun t ⟨t11, t8, tg, tm, tr, tw, tk, tv⟩ => ?_)
  have hd := tg .rdi (by decide) (by decide)
  have hU : Unch (s.gpr .rdi) [] s.mem t.mem := by rw [tm]; exact Unch.refl _ _ _
  have F : FC s t := ⟨fun r hr => tg r (by rintro rfl; cases hr) (by rintro rfl; cases hr), fun k _ _ => by rw [tk], tr, tw,
    hU.cover (by decide)⟩
  refine WP.mono (cols_ok hQ (F.dctx hc) (hK.of tk) (n := k + 1) (k := k) (b := b) (D := D) (by omega) (Nat.le_refl _) hk hD t8
    (by rw [hd]; exact t11) (hP.congr (by omega) hd hU (by decide)) (CH.congr hv fun r _ j _ => tv _ _) hq) fun u ⟨F', K', b', U', w⟩ =>
    ⟨F.trans F', K', b'.trans (tg _ (by decide) (by decide)), by rw [hd, tm] at U'; exact U', w⟩

/-- After the batches down to column `7 n`. -/
def BI (s₀ : State) (X N : Nat → Fin p) (Q : Nat → CS6 → Prop) (n : Nat) (t : State) : Prop :=
  FC s₀ t ∧ Ks t ∧ t.gpr .rbx = BitVec.ofNat 64 (7 * n) ∧ (∃ v, CH t v ∧ Q (87 - 7 * n) v) ∧
    (n < 12 → Pl t (exV s₀ X) (enV s₀ X N) (7 * n) 7)

/-- The count of a batch. -/
theorem sub7_ok (s : State) {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 12) (hb : s.gpr .rbx = BitVec.ofNat 64 (7 * n)) :
    WP isa (.block [.alu .sub .rbx (.imm 7)]) s fun t => t.gpr .rbx = BitVec.ofNat 64 (7 * (n - 1)) ∧
      (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧
      ∀ r k, t.vzqword r k = s.vzqword r k := by
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨?_, fun r h => ?_, rfl, rfl, rfl, rfl, fun r k => by cases r <;> rfl⟩⟩
  · show s.gpr .rbx - 7 = _
    rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (7 : BitVec 64).toNat = 7 from rfl]; omega
  · cases r <;> first | exact absurd rfl h | rfl

theorem tst_ok (s : State) {n : Nat} (hn' : n ≤ 12) (hb : s.gpr .rbx = BitVec.ofNat 64 (7 * n)) :
    WP isa (.block [.alu .test .rbx (.reg .rbx)]) s fun t => t.gpr = s.gpr ∧ t.zf = some (decide (n = 0)) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg ∧ ∀ r k, t.vzqword r k = s.vzqword r k := by
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨rfl, ?_, rfl, rfl, rfl, rfl, fun r k => by cases r <;> rfl⟩⟩
  show some (s.gpr .rbx &&& s.gpr .rbx == 0) = _
  rw [hb]
  exact congrArg some ((by decide : ∀ n ≤ 12, (BitVec.ofNat 64 (7 * n) &&& BitVec.ofNat 64 (7 * n) == 0) = decide (n = 0)) n hn')

theorem batch_ok {s₀ : State} {X N : Nat → Fin p} (hF : Fx s₀ X N) {Q : Nat → CS6 → Prop} (hQ : QS (exV s₀ X) (enV s₀ X N) Q) {n : Nat}
    (hn : 1 ≤ n) (hn' : n ≤ 12) {s : State} (h : BI s₀ X N Q n s) :
    WP isa (.seq (.block [.alu .sub .rbx (.imm 7)]) <| .seq (lookCode tab (CS + 8) MK) <|
      .seq (.block (colsPre 48 7)) <| .seq colsCode (.block [.alu .test .rbx (.reg .rbx)])) s fun t =>
      BI s₀ X N Q (n - 1) t ∧ t.zf = some (decide (n - 1 = 0)) := by
  obtain ⟨F, K, hb, ⟨v, hv, hq⟩, -⟩ := h
  refine WP.seq (WP.mono (sub7_ok s hn hn' hb) fun s1 ⟨b1, g1, m1, r1, w1, k1, z1⟩ => ?_)
  have F1 : FC s₀ s1 := F.trans ⟨fun r hr => g1 r (by rintro rfl; cases hr), fun _ _ _ => by rw [k1], r1, w1, by rw [m1]; exact Unch.refl _ _ _⟩
  refine WP.seq (WP.mono (lk_ok hF F1 b1 (by omega)) fun s2 ⟨F2, _, b2, k2, l2, x2, n2⟩ => ?_)
  have P2 : Pl s2 (exV s₀ X) (enV s₀ X N) (7 * (n - 1)) 7 := ⟨fun j hj => x2 j (by omega), fun j hj => n2 j (by omega) (by omega)⟩
  refine WP.seq_assoc (WP.seq (WP.mono (bat_ok hQ ((F1.trans F2).dctx hF.ctx) ((K.of k1).of k2) (k := 6) (b := 7 * (n - 1)) (D := 87 - 7 * n)
    (by decide) (by omega) P2 (CH.congr hv fun r hr j hj => (l2 r (by omega) j hj).trans (z1 _ _)) hq) fun s3 ⟨F3, K3, b3, U3, w, hw, hqw⟩ => ?_))
  refine WP.mono (tst_ok s3 (n := n - 1) (by omega) (by rw [b3, b2, b1])) fun s4 ⟨g4, z4, m4, r4, w4, k4, v4⟩ => ⟨⟨?_, K3.of k4, ?_, ⟨w, ?_, ?_⟩, fun _ => ?_⟩, z4⟩
  · exact ((F1.trans F2).trans F3).trans ⟨fun r _ => by rw [g4], fun _ _ _ => by rw [k4], r4, w4, by rw [m4]; exact Unch.refl _ _ _⟩
  · rw [g4, b3, b2, b1]
  · exact CH.congr hw fun r _ j _ => v4 _ _
  · rw [show 87 - 7 * (n - 1) = 87 - 7 * n + (6 + 1) by omega]; exact hqw
  · exact P2.congr (by decide) (by rw [g4]; exact F3.gpr _ rfl) (zs := zS1) (by rw [m4]; exact U3) (by decide)

/-! ## The start -/

/-- What stores of `rax` at the displacements `l` do. -/
theorem sts_ok {W : Addr} : ∀ (l : List Nat) (s : State), s.gpr .rdi = W → (∀ d, d + 64 ≤ 16384 → InRegions s.wr (W + BitVec.ofNat 64 d) 64) →
    (∀ d ∈ l, d + 8 ≤ 16384) → l.Pairwise (fun a b => a + 8 ≤ b ∨ b + 8 ≤ a) →
    WP isa (.block (l.map fun d => .store (at_ .rdi d) .rax)) s fun t => (t.gpr = s.gpr ∧ t.kreg = s.kreg ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      ∀ r k, t.vzqword r k = s.vzqword r k) ∧ (∀ d ∈ l, word t.mem W d = s.gpr .rax) ∧ Unch W (l.map fun d => (d, 8)) s.mem t.mem
  | [], _, _, _, _, _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ h => absurd h List.not_mem_nil, Unch.refl _ _ _⟩
  | d :: l, s, hW, hw, hl, hp => by
    have hd := hl d List.mem_cons_self
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    have ea : s.ea (at_ .rdi d) = W + BitVec.ofNat 64 d := by rw [← hW]; rfl
    have hin : InRegions s.wr (s.ea (at_ .rdi d)) 8 := by
      rw [ea]
      obtain ⟨r, hr, h⟩ := in32 (rs := []) (n := 8) hw hd (by decide) (by decide)
      exact ⟨r, by simpa using hr, h⟩
    refine WP.block_cons_iff.2 ⟨{ s with mem := s.mem.writeW (s.ea (at_ .rdi d)) (s.gpr .rax) },
      by simp only [exec, State.store64, hin, ite_true], ?_⟩
    refine WP.mono (sts_ok l _ hW hw (fun d h => hl d (List.mem_cons_of_mem _ h)) hp2) fun t ⟨⟨g, k, rd, wr, z⟩, v, m⟩ =>
      ⟨⟨g, k, rd, wr, fun r k => (z r k).trans (vzq_mem _ _ _ _)⟩, fun e he => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · refine (m.word (fun w hw' => ?_) (by omega)).trans ?_
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw'; exact hp1 b hb
        · show Mem.readW (s.mem.writeW (s.ea (at_ .rdi e)) (s.gpr .rax)) (W + BitVec.ofNat 64 e) 64 = _
          rw [ea]; exact Mem.readW_writeW_self64 _ _ _
      · exact v e he
    · rw [m x fun w hw' => hx w (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hw')]
      show s.mem.writeW (s.ea (at_ .rdi d)) (s.gpr .rax) x = _
      rw [ea]
      have h1 := hx (d, 8) (by rw [List.map_cons]; exact List.mem_cons_self)
      refine Mem.write_apply (n := 8) fun h => ?_
      rw [Offset.lt_iff x W (by omega)] at h
      simp only [VG.Proof.Mont.ofs] at h1; omega

def zn : List Nat := (List.range 11).map fun l => NB + 24 + 64 * l

theorem zn_ok : zn.Pairwise (fun a b => a + 8 ≤ b ∨ b + 8 ≤ a) := by decide +kernel

theorem zero_ok (s : State) (hw : ∀ d, d + 64 ≤ 16384 → InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 d) 64) :
    WP isa (.block zeroN) s fun t => ((∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.kreg = s.kreg ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      ∀ r k, t.vzqword r k = s.vzqword r k) ∧ (∀ l < 11, plF t.mem (s.gpr .rdi) NB l 3 = 0) ∧
      Unch (s.gpr .rdi) (zn.map fun d => (d, 8)) s.mem t.mem := by
  have ez : zeroN = .alu32 .xor .rax (.reg .rax) :: zn.map fun d => .store (at_ .rdi d) .rax := by
    rw [zn, List.map_map]; rfl
  rw [ez]
  refine WP.block_cons_iff.2 ⟨_, rfl, ?_⟩
  refine WP.mono (sts_ok (W := s.gpr .rdi) zn _ rfl hw (by decide +kernel) zn_ok) fun t ⟨⟨g, k, rd, wr, z⟩, v, m⟩ =>
    ⟨⟨fun r h => ?_, k, rd, wr, fun r k => (z r k).trans (by cases r <;> rfl)⟩, fun l hl => ?_, m⟩
  · rw [g]; cases r <;> first | exact absurd rfl h | rfl
  · refine Eq.trans ?_ ((v (NB + 24 + 64 * l) (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)).trans ?_)
    · exact congrArg (word t.mem (s.gpr .rdi)) (by omega)
    · show (BitVec.setWidth 64 ((s.gpr .rax).setWidth 32 ^^^ (s.gpr .rax).setWidth 32)) = 0
      rw [BitVec.xor_self]; rfl

theorem isP_zero {f : Nat → Nat → BitVec 64} {j a c : Nat} (hj : j < 8) (h : ∀ l < 11, f l j = 0) : IsP f 0 j a c 0 := by
  refine isP_of (by decide) hj (g := fun _ => 0) (fun l hl => ⟨by rw [Nat.zero_add, h l hl]; rfl, Int.le_refl _, Int.natCast_nonneg _⟩) ?_
  decide +kernel

theorem bnd_p : ∀ i < 11, bndL XA XC (slotRow i) ≤ nth 0 (bnd (2 ^ 47 + 2 ^ 24) (2 ^ 48 + 2 ^ 24)) i ∧ nth 0 (bnd 0 0) i = 0 := by decide +kernel

/-- A plane's element, gathered to rows. -/
theorem is_of_isP {f g : Nat → Nat → BitVec 64} {b e j : Nat} (hb : b < 1000) (he : e < 2) (hj : j < 8) {x : Fin p} (H : IsP g 0 j XA XC x)
    (h : ∀ i < 11, f (b + i / 4) (2 * (i % 4) + e) = g (slotRow i) j) : Is f (lR b e) x := by
  refine ⟨fun i hi => ?_, Eq.trans (fe_congr fun i hi => ?_) H.val⟩
  · have h1 := H.bd _ (slotRow_lt11 i)
    rw [Nat.zero_add, ← h i hi] at h1
    obtain ⟨h2, h3⟩ : bndL XA XC (slotRow i) ≤ nth 0 (lR b e).hi i ∧ nth 0 (lR b e).lo i = 0 := bnd_p i hi
    exact ⟨by rw [h3]; exact Nat.zero_le _, Nat.le_trans h1 h2⟩
  · obtain ⟨h1, h2⟩ := at_row hb he hi f
    have hr := slotRow_lt11 i
    refine ⟨congrArg (· % p) (h1.trans ?_), h2, by rw [planes_at _ _ _ hi]; unfold one; omega⟩
    rw [planes_at _ _ _ hi, h i hi, show (8 * 0 + 8 * slotRow i + j) / 8 = slotRow i by omega,
      show (8 * 0 + 8 * slotRow i + j) % 8 = j by omega]

/-- An element of the planes copied to a slot's lane. -/
theorem hdW_of_isP {g : Nat → Nat → BitVec 64} {j : Nat} (hj : j < 8) {x : Fin p} (H : IsP g 0 j NA NC x) {s : State} {q k : Nat}
    (hq : 32 ≤ q) (h : ∀ l < 11, word s.mem (s.gpr .rdi) (32 * (q + l - 32) + 8 * k) = g l j) : HdW UW 0 11 s ⟨q, k, 134217728, 0⟩ x := by
  have hu : ∀ l < 11, bndL NA NC l ≤ 134217728 * UW l ∧ 134217728 * UW l < 2 ^ 63 := by decide +kernel
  have hp : ∀ l < 11, pl 0 s (q + l) k = ((g l j).toNat : Int) := fun l hl => by
    rw [pl_slot rfl (by omega), h l hl]
    exact toInt_small (by have := H.bd l hl; have := hu l hl; rw [Nat.zero_add] at *; omega)
  refine ⟨fun l hl => ?_, ?_⟩
  · simp only
    rw [hp l hl]
    have := H.bd l hl; have := hu l hl; rw [Nat.zero_add] at *; omega
  · simp only
    rw [numL_cg hp, ← H.val]
    refine ofI_num (a := fun l => (g l j).toNat) fun i hi => ?_
    have hr := slotRow_lt11 i
    rw [planes_at _ _ _ hi]
    refine ⟨?_, by unfold one; omega⟩
    rw [show (8 * 0 + 8 * slotRow i + j) / 8 = slotRow i by omega, show (8 * 0 + 8 * slotRow i + j) % 8 = j by omega]

theorem gatherC_ok : cpyOk 16384 (gatherC 11872 11520) = true := by decide +kernel
theorem gatherC_in : ∀ c ∈ gatherC 11872 11520, 4736 ≤ c.1 ∧ c.1 + 16 ≤ 5504 := by decide +kernel
theorem in_exC : cIn.all (exOk 12 42) = true := by decide +kernel
theorem out_exC : cOut.all (exOk 12 42) = true := by decide +kernel

theorem w16 {s : State} (hc : DCtx zW s) : ∀ d, d + 16 ≤ 16384 → InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 d) 16 := fun d hd => by
  obtain ⟨r, hr, h⟩ := in32 (rs := []) (n := 16) hc.wr hd (by decide) (by decide)
  exact ⟨r, by simpa using hr, h⟩

/-- The programs on the state's rows keep memory but for these. -/
theorem fr_layI {s t : State} {u : MS} (h : At layI 12 s t u) : VF [(IB, 768)] s t := by
  refine ⟨h.gpr, h.kreg, h.rd, h.wr, fun x hx => h.mem x fun r hr h' => ?_⟩
  have := hx _ (List.mem_singleton_self _)
  rw [ea_layI, Offset.lt_iff _ _ (by unfold IB; omega)] at h'
  simp only [VG.Proof.Mont.ofs, IB] at this h'
  omega

/-- The state before the first column. -/
def v0 (U x y : Fin p) : CS6 := ⟨U, x, 1, 1, 2, y⟩

/-- From `2 P` in slots and the first column's `x` in the planes to the state in registers. -/
theorem start_ok {s : State} (hc : DCtx zW s) (hK : Ks s) {x y U : Fin p} (hx : HdW UW 0 11 s ⟨403, 0, 16777217, 0⟩ x)
    (hy : HdW UW 0 11 s ⟨392, 0, 16777217, 0⟩ y) (hU : IsP (plF s.mem (s.gpr .rdi) XB) 0 3 XA XC U) :
    WP isa (.seq (.block ((gatherC 11872 11520).flatMap cpy)) (.block (code layI cIn))) s fun t =>
      VF [(IB, 768)] s t ∧ CH t (v0 U x y) := by
  refine WP.seq (WP.mono (cpys_ok (by decide) _ s gatherC_ok rfl (w16 hc)) fun t ⟨K, R, M⟩ => ?_)
  have hd : t.gpr .rdi = s.gpr .rdi := by rw [K.gpr]
  have V1 : VF [(IB, 768)] s t := ⟨K.gpr, K.kreg, K.rd, K.wr, M.cover fun z hz => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    have := gatherC_in c hc
    exact ⟨_, List.mem_singleton_self _, this.1, this.2⟩⟩
  have hc1 := (V1.fc (by decide)).dctx hc
  have row (b o e : Nat) (g : Nat → Nat) (hbk : ∀ i < 11, (IB + 64 * b + 16 * i, g i) ∈ gatherC 11872 11520) (he : e < 2) :
      ∀ i < 11, (msL layI t).m (b + i / 4) (2 * (i % 4) + e) = word s.mem (s.gpr .rdi) (g i + 8 * e) := fun i hi => by
    have := cpy_word (R _ (hbk i hi)) he
    show t.mem.readW (t.ea (layI.row _) + _) 64 = _
    rw [ea_layI, hd, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine Eq.trans ?_ this
    refine congrArg (fun n => t.mem.readW (_ + BitVec.ofNat 64 n) 64) ?_
    simp only; omega
  have rx := row 0 0 0 (fun i => 11872 + 32 * slotRow i) (by decide +kernel) (by decide)
  have ry := row 3 0 0 (fun i => 11520 + 32 * slotRow i) (by decide +kernel) (by decide)
  have ru := row 6 0 1 (fun i => XB + 16 + 64 * slotRow i) (by decide +kernel) (by decide)
  have D := cin_ok (u := msL layI t)
    (is_of_hdW (b := 0) (e := 0) (by decide) (by decide) (by decide) (fun i hi => (rx i hi).trans (congrArg (word s.mem (s.gpr .rdi)) (by omega))) hx)
    (is_of_hdW (b := 3) (e := 0) (by decide) (by decide) (by decide) (fun i hi => (ry i hi).trans (congrArg (word s.mem (s.gpr .rdi)) (by omega))) hy)
    (is_of_isP (b := 6) (e := 1) (by decide) (by decide) (by decide) hU fun i hi => (ru i hi).trans (congrArg (word s.mem (s.gpr .rdi)) (by omega)))
  refine WP.mono (run_exec (env_layI hc1 (hK.of K.kreg)) cIn in_exC (atL_self layI 12 t)) fun u A => ⟨?_, D.congr fun r hr j hj => A.reg r (by omega) j hj⟩
  have V2 := fr_layI A
  exact ⟨V2.gpr.trans V1.gpr, V2.kreg.trans V1.kreg, V2.rd.trans V1.rd, V2.wr.trans V1.wr, fun x hx => by
    rw [V2.mem x (by rw [hd]; exact hx), V1.mem x hx]⟩

/-! ## The end -/

/-- What the chain leaves in slots. -/
structure CO (t : State) (w : CS6) (n : Fin p) : Prop where
  X : HdW UW 0 11 t ⟨326, 1, 16777219, 0⟩ w.X
  e : HdW UW 0 11 t ⟨326, 2, 16777219, 0⟩ w.e
  z : HdW UW 0 11 t ⟨326, 3, 16777219, 0⟩ w.z
  K : HdW UW 0 11 t ⟨282, 1, 50331654, 0⟩ w.K
  u : HdW UW 0 11 t ⟨282, 3, 33554438, 0⟩ w.u
  n : HdW UW 0 11 t ⟨502, 0, 134217728, 0⟩ n

theorem scatterC_ok : cpyOk 16384 (scatterC 9408 8000 15040) = true := by decide +kernel
theorem scatterC_in : ∀ c ∈ scatterC 9408 8000 15040, ∃ z' ∈ zG, z'.1 ≤ c.1 ∧ c.1 + 16 ≤ z'.1 + z'.2 := by decide +kernel

theorem hh_X : ∀ i < 11, nth 0 lCX.hi i ≤ 16777219 * UW (slotRow i) ∧ 16777219 * UW (slotRow i) < 2 ^ 63 := by decide +kernel
theorem hh_K : ∀ i < 11, nth 0 lCK.hi i ≤ 50331654 * UW (slotRow i) ∧ 50331654 * UW (slotRow i) < 2 ^ 63 := by decide +kernel
theorem hh_u : ∀ i < 11, nth 0 lCu.hi i ≤ 33554438 * UW (slotRow i) ∧ 33554438 * UW (slotRow i) < 2 ^ 63 := by decide +kernel

theorem end_ok {s : State} (hc : DCtx zW s) (hK : Ks s) {w : CS6} (hw : CH s w) {n : Fin p}
    (hn : IsP (plF s.mem (s.gpr .rdi) NB) 0 0 NA NC n) :
    WP isa (.seq (.block (code layI cOut)) (.block ((scatterC 9408 8000 15040).flatMap cpy))) s fun t => FC s t ∧ CO t w n := by
  refine WP.seq (WP.mono (run_exec (env_layI hc hK) cOut out_exC (atL_self layI 12 s)) fun t A => ?_)
  have V1 := fr_layI A
  have hd : t.gpr .rdi = s.gpr .rdi := by rw [V1.gpr]
  have F1 := V1.fc (by decide)
  refine WP.mono (cpys_ok (by decide) _ t scatterC_ok rfl (w16 (F1.dctx hc))) fun u ⟨K, R, M⟩ => ?_
  have F2 : FC t u := ⟨fun r _ => by rw [K.gpr], fun k _ _ => by rw [K.kreg], K.rd, K.wr, M.cover fun z hz => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    exact scatterC_in c hc⟩
  have hu : u.gpr .rdi = t.gpr .rdi := by rw [K.gpr]
  have rows : ∀ r < 12, ∀ j < 8, t.mem.readW (s.ea (layI.row r) + BitVec.ofNat 64 (8 * j)) 64 = s.vzqword (vreg r) j := fun r hr j hj => by
    rw [A.row r hr j hj]
    have key : ∀ r < 12, ∀ j, (run duoC (msL layI s) cOut).m r j = (msL layI s).r r j := by
      intro r hr j
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact key r hr j
  have same (b k q : Nat) (hb : b + 2 < 12) (hq : 32 ≤ q)
      (hbk : ∀ i < 11, (32 * (q - 32) + 32 * slotRow i + 16 * (k / 2), IB + 64 * b + 16 * i) ∈ scatterC 9408 8000 15040) :
      Same (fun r j => s.vzqword (vreg r) j) b (k % 2) u q k := fun i hi => by
    have := cpy_word (R _ (hbk i hi)) (e := k % 2) (Nat.mod_lt _ (by decide))
    show s.vzqword (vreg (b + i / 4)) (2 * (i % 4) + k % 2) = _
    rw [← rows _ (by omega) _ (by omega), ea_layI, BitVec.add_assoc, ← BitVec.ofNat_add, hu, ← hd]
    refine Eq.trans ?_ (this.symm.trans ?_)
    · refine congrArg (fun n => t.mem.readW (_ + BitVec.ofNat 64 n) 64) ?_
      simp only; omega
    · refine congrArg (fun n => u.mem.readW (_ + BitVec.ofNat 64 n) 64) ?_
      simp only; omega
  refine ⟨F1.trans F2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdW_of (l := lCX) (by decide) (by decide) hh_X (by decide) (same 0 1 326 (by decide) (by decide) (by decide +kernel)) hw.hX
  · exact hdW_of (l := lCe) (by decide) (by decide) hh_X (by decide) (same 3 2 326 (by decide) (by decide) (by decide +kernel)) hw.he
  · exact hdW_of (l := lCz) (by decide) (by decide) hh_X (by decide) (same 3 3 326 (by decide) (by decide) (by decide +kernel)) hw.hz
  · exact hdW_of (l := lCK) (by decide) (by decide) hh_K (by decide) (same 6 1 282 (by decide) (by decide) (by decide +kernel)) hw.hK
  · exact hdW_of (l := lCu) (by decide) (by decide) hh_u (by decide) (same 9 3 282 (by decide) (by decide) (by decide +kernel)) hw.hu
  · have hP := isP_unch hn (.inr rfl) (by decide) hd V1.mem (by decide)
    refine hdW_of_isP (by decide) hP (by decide) fun l hl => ?_
    obtain ⟨i, hi, rfl⟩ := slotRow_surj l hl
    have hm : ∀ i < 11, (15040 + 32 * slotRow i, NB + 64 * slotRow i) ∈ scatterC 9408 8000 15040 := by decide +kernel
    have := cpy_word (R _ (hm i hi)) (e := 0) (by decide)
    rw [hu]
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg (word u.mem (t.gpr .rdi)) (by omega)
    · rfl

/-! ## The chain -/

theorem mov84_ok (s : State) : WP isa (.block [.mov32 .rbx (.imm 84)]) s fun t => t.gpr .rbx = BitVec.ofNat 64 84 ∧
      (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.kreg = s.kreg := by
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨rfl, fun r h => ?_, rfl, rfl, rfl, rfl⟩⟩
  cases r <;> first | exact absurd rfl h | rfl

/-- The chain: from `2 P` in slots, and a predicate `Q` that the columns' steps carry on, to the state after the 87
columns in slots. -/
theorem chainCode_ok {s : State} {X N : Nat → Fin p} (hF : Fx s X N) {x y : Fin p} (hx : HdW UW 0 11 s ⟨403, 0, 16777217, 0⟩ x)
    (hy : HdW UW 0 11 s ⟨392, 0, 16777217, 0⟩ y) {Q : Nat → CS6 → Prop} (hQ : QS (exV s X) (enV s X N) Q)
    (h0 : Q 0 (v0 (exV s X 87) x y)) :
    WP isa (chainCode tab (CS + 8) MK 11872 11520 9408 8000 15040).inlineAll s fun t =>
      FC s t ∧ ∃ w, Q 87 w ∧ CO t w (enV s X N 0) := by
  show WP isa (.seq (.block (VG.Impl.Fe48.X86_64.LanesK.setK .k6 0x55 ++ VG.Impl.Fe48.X86_64.LanesK.setK .k7 0xAA ++ [.mov32 .rbx (.imm 84)])) <|
    .seq (lookCode tab (CS + 8) MK) <|
    .seq (.block (zeroN ++ (gatherC 11872 11520).flatMap cpy)) <| .seq (.block (code layI cIn)) <|
    .seq (.block (colsPre 16 3)) <| .seq colsCode <|
    .seq (.loop (.seq (.block [.alu .sub .rbx (.imm 7)]) <| .seq (lookCode tab (CS + 8) MK) <|
      .seq (.block (colsPre 48 7)) <| .seq colsCode (.block [.alu .test .rbx (.reg .rbx)])) .ne) <|
    .seq (.block (code layI cOut)) (.block ((scatterC 9408 8000 15040).flatMap cpy))) s _
  -- the masks and the count
  refine WP.seq (WP.block_append_iff.2 (WP.mono (masks_ok s) fun t₁ ⟨f1, K1, m1, _⟩ => WP.mono (mov84_ok t₁) fun s1 ⟨b1, g1, n1, r1, w1, k1⟩ => ?_))
  have F1 : FC s s1 := ⟨fun r hr => (g1 r (by rintro rfl; cases hr)).trans (f1.gpr r (by rintro rfl; cases hr) (by rintro rfl; cases hr)),
    fun k h6 h7 => by rw [k1]; exact f1.kreg k h6 h7, r1.trans f1.rd, w1.trans f1.wr, by rw [n1, m1]; exact Unch.refl _ _ _⟩
  replace K1 := K1.of k1
  -- the first three columns' planes
  refine WP.seq (WP.mono (lk_ok hF F1 b1 (by decide)) fun s2 ⟨F2, m2, b2, k2, _, x2, n2⟩ => ?_)
  have F12 := F1.trans F2
  refine WP.seq (WP.block_append_iff.2 (WP.mono (zero_ok s2 (F12.dctx hF.ctx).wr) fun s3 ⟨⟨g3, k3, r3, w3, _⟩, z3, m3⟩ => ?_))
  have d3 : s3.gpr .rdi = s2.gpr .rdi := g3 _ (by decide)
  have F3 : FC s2 s3 := ⟨fun r hr => g3 r (by rintro rfl; cases hr), fun k _ _ => by rw [k3], r3, w3, m3.cover (by decide +kernel)⟩
  have F13 := F12.trans F3
  have keep : ∀ o, o = XB ∨ o = NB → ∀ j < 8, (o = XB ∨ j ≠ 3) → ∀ l < 11,
      plF s3.mem (s3.gpr .rdi) o (0 + l) j = plF s2.mem (s2.gpr .rdi) o (0 + l) j := fun o ho j hj ho' l hl => by
    rw [d3, Nat.zero_add]
    refine m3.word (fun w hw => ?_) (by rcases ho with rfl | rfl <;> simp only [XB, NB] <;> omega)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hd
    have := List.mem_range.1 hl'
    rcases ho with rfl | rfl
    · simp only [XB, NB]; omega
    · have hj3 : j ≠ 3 := ho'.resolve_left (by decide)
      simp only [NB]; omega
  have P3 : Pl s3 (exV s X) (enV s X N) 84 3 := by
    refine ⟨fun j hj => (x2 j (by omega)).congr (by decide) (by decide) (by omega) (by omega) (keep XB (.inl rfl) j (by omega) (.inl rfl)), fun j hj => ?_⟩
    by_cases h3 : j = 3
    · subst h3
      rw [enV, ite_eq_right (by decide)]
      exact isP_zero (by decide) fun l hl => by rw [d3]; exact z3 l hl
    · exact (n2 j (by omega) (by omega)).congr (by decide) (by decide) (by omega) (by omega) (keep NB (.inr rfl) j (by omega) (.inr h3))
  have m13 : Unch (s.gpr .rdi) zL s.mem s3.mem := fun x hx => by
    rw [m3.cover (W' := zL) (by decide +kernel) x (by rw [F12.gpr _ rfl]; exact hx), m2 x (by rw [F1.gpr _ rfl]; exact hx), n1, m1]
  -- `2 P`
  have K3 := (K1.of k2).of k3
  refine WP.mono (WP.seq_iff.1 (start_ok (F13.dctx hF.ctx) K3 (hdW_unch (F13.gpr _ rfl) m13 (by decide) hx)
    (hdW_unch (F13.gpr _ rfl) m13 (by decide) hy) (P3.x 3 (Nat.le_refl _)))) fun _ h => WP.seq (WP.mono h fun s4 ⟨V4, H4⟩ => ?_)
  have F4 := V4.fc (by decide)
  have F14 := F13.trans F4
  -- the first three columns
  refine WP.seq_assoc (WP.seq (WP.mono (bat_ok hQ (F14.dctx hF.ctx) (K3.of V4.kreg) (k := 2) (b := 84) (D := 0) (by decide) (by decide)
    (P3.congr (by decide) (F4.gpr _ rfl) V4.mem (by decide)) H4 h0) fun s5 ⟨F5, K5, b5, _, v, hv, hq⟩ => ?_))
  have B12 : BI s X N Q 12 s5 := ⟨F14.trans F5, K5, by rw [b5, V4.gpr, g3 _ (by decide), b2, b1], ⟨v, hv, hq⟩, fun h => absurd h (by decide)⟩
  -- the others
  refine WP.seq (WP.mono (Q := fun t => BI s X N Q 0 t) ?_ fun s6 ⟨F6, K6, _, ⟨w, hw, hqw⟩, P6⟩ => ?_)
  · exact WP.loop (M := isa) (fun n t => 1 ≤ n ∧ n ≤ 12 ∧ BI s X N Q n t) (fun n t ⟨h1, h2, h3⟩ => by
      refine WP.mono (batch_ok hF hQ h1 h2 h3) fun u ⟨hu, hz⟩ => ?_
      by_cases hn : n - 1 = 0
      · refine .inl ⟨?_, by rw [hn] at hu; exact hu⟩
        show u.zf.map (!·) = some false
        rw [hz, hn]; rfl
      · refine .inr ⟨?_, n - 1, by omega, by omega, by omega, hu⟩
        show u.zf.map (!·) = some true
        rw [hz, decide_eq_false hn]; rfl) 12 s5 ⟨by decide, by decide, B12⟩
  -- the results
  exact WP.mono (end_ok (F6.dctx hF.ctx) K6 hw ((P6 (by decide)).n 0 (by decide))) fun t ⟨F7, h⟩ => ⟨F6.trans F7, w, hqw, h⟩

end Batch

end VG.Proof.Fe48.X86_64.P521Duo
