module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSS
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombS
public import VerifiedGarbage.Proof.Weierstrass.HambShort
public import VerifiedGarbage.Proof.Weierstrass.JacMaddAny
import VerifiedGarbage.Proof.Weierstrass.Arm.TCombC
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves
import VerifiedGarbage.Proof.Framework.Arm.Syms

/-!
# Hamburg's signed comb with one accumulator and a narrower top comb, on 32-bit ARM

`combSS` (`Impl/Weierstrass/Arm/TCombSS.lean`): two rounds of `J` combs of
`w` teeth and a top comb of `w'`, the rounds' widths `ts = J × w ++ [w']`
(`Proof/Weierstrass/HambShort.lean`), into one Jacobian accumulator in the
point functions' `P`, by the incomplete mixed additions and one doubling,
exact by `gamb_r1` and `gamb_r0` but the last (`gamb_last`). The top comb's
entry is read by the comb of `w'` teeth (`topK`) from row `J 2^(w - w')` of the
table in rows of `2^(w' - 1)` entries (`topTbl`), at a constant offset from the
table's address (`selectT`, `hentryT_ok`).
-/

-- separate module: the comb with a narrower top comb, which only the generators of the curves on it use.

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombSS

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH VG.Proof.Weierstrass.Arm.TCombS
open VG.Proof.Weierstrass.Arm.Point
open VG.Proof.X25519.Arm (Rest Upd wp_mov wp_dp wp_movw op2_imm op2_reg dpVal addr_toNat)
open Spec.Weierstrass


/-! ## The table in rows of the top comb's width -/

/-- `c` pieces of `k` elements of `l`. -/
def chunkS {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | c + 1, l => l.take k :: chunkS k c (l.drop k)

theorem chunkS_length {α : Type} (k : Nat) : ∀ (c : Nat) (l : List α), (chunkS k c l).length = c
  | 0, _ => rfl
  | c + 1, l => by simp only [chunkS, List.length_cons, chunkS_length k c]

theorem chunkS_flatMap {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (c : Nat) (l : List α), (chunkS k c l).flatMap (fun t => t.flatMap f) = (l.take (k * c)).flatMap f
  | 0, _ => by simp [chunkS]
  | c + 1, l => by
    rw [chunkS, List.flatMap_cons, chunkS_flatMap f k c, Nat.mul_succ, Nat.add_comm, List.take_add,
      List.flatMap_append]

private theorem getD_app_l {α : Type} {l r : List α} {i : Nat} {d : α} (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_app_r {α : Type} {l r : List α} {i : Nat} {d : α} (h : l.length ≤ i) :
    (l ++ r).getD i d = r.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem chunkS_getD_length {α : Type} (k : Nat) :
    ∀ (c : Nat) (l : List α), k * c ≤ l.length → ∀ j < c, ((chunkS k c l).getD j []).length = k
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, l, hl, j, hj => by
    cases j with
    | zero =>
      simp only [chunkS, List.getD_cons_zero, List.length_take]
      exact Nat.min_eq_left (by rw [Nat.mul_succ] at hl; omega_using [hl])
    | succ j =>
      simp only [chunkS, List.getD_cons_succ]
      exact chunkS_getD_length k c _ (by rw [List.length_drop, Nat.mul_succ] at *; omega_using [hl])
        j (by omega_using [hj])

/-- The full combs' rows cut in rows of `k`, `M` each, then the top comb's. -/
def topTbl (k M J : Nat) (tbl : List (List (Nat × Nat))) : List (List (Nat × Nat)) :=
  (tbl.take J).flatMap (chunkS k M) ++ [tbl.getD J []]

theorem topTbl_length (k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1) :
    (topTbl k M J tbl).length = J * M + 1 := by
  simp only [topTbl, List.length_append, List.length_flatMap, chunkS_length, List.length_singleton]
  rw [List.map_const', List.sum_replicate_nat, List.length_take, Nat.min_eq_left (by omega_using [hl])]

theorem take_getD_eq {α : Type} {l : List α} {J : Nat} {d : α} (hl : l.length = J + 1) :
    l = l.take J ++ [l.getD J d] := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  by_cases hi : i < J
  · rw [List.getElem_append_left (by simp only [List.length_take]; omega_using [hi, hl]), List.getElem_take]
  · obtain rfl : i = J := by omega_using [hi, h1, hl]
    rw [List.getElem_append_right (by simp only [List.length_take]; omega_using [hl])]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.length_take, Nat.min_eq_left (show i ≤ l.length by omega_using [hl]), Nat.sub_self,
      List.getElem_singleton]

theorem topTbl_words (n R p k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1)
    (hr : ∀ j < J, (tbl.getD j []).length = k * M) :
    tcombWords n R p (topTbl k M J tbl) = tcombWords n R p tbl := by
  conv => rhs; rw [take_getD_eq (d := []) hl]
  simp only [topTbl, tcombWords, List.flatMap_append, List.flatMap_assoc]
  congr 1
  apply flatMap_congr'
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  simp only [List.length_take] at hj
  rw [chunkS_flatMap, List.take_of_length_le]
  rw [List.getElem_take, ← hr j (by omega_using [hj]), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega_using [hj, hl]), Option.getD_some]

theorem topTbl_top (k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1) (m : Nat) :
    combAt (topTbl k M J tbl) (J * M) m = combAt tbl J m := by
  have hlen : ((tbl.take J).flatMap (chunkS k M)).length = J * M := by
    have := topTbl_length k M J tbl hl
    simp only [topTbl, List.length_append, List.length_singleton] at this
    omega_using [this]
  simp only [combAt, topTbl]
  rw [getD_app_r (by omega_using [hlen]), hlen, Nat.sub_self]
  rfl

theorem topTbl_rows (k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1)
    (hr : ∀ j < J, (tbl.getD j []).length = k * M) (htop : (tbl.getD J []).length = k) :
    ∀ j < J * M + 1, ((topTbl k M J tbl).getD j []).length = k := by
  induction J generalizing tbl with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega_using [hj]
    simpa [topTbl] using htop
  | succ J ih =>
    intro j hj
    obtain ⟨r, rs, rfl⟩ : ∃ r rs, tbl = r :: rs := by
      cases tbl with
      | nil => simp at hl
      | cons r rs => exact ⟨r, rs, rfl⟩
    have hrs : rs.length = J + 1 := by simpa using hl
    have e : topTbl k M (J + 1) (r :: rs) = chunkS k M r ++ topTbl k M J rs := by
      simp [topTbl, List.take_succ_cons, List.flatMap_cons, List.append_assoc]
    rw [e]
    have hr0 : r.length = k * M := by simpa using hr 0 (by omega_using [])
    by_cases hjm : j < M
    · rw [getD_app_l (by rw [chunkS_length]; exact hjm)]
      exact chunkS_getD_length k M r (by omega_using [hr0]) j hjm
    · rw [getD_app_r (by rw [chunkS_length]; omega_using [hjm]), chunkS_length]
      exact ih rs hrs (fun j hj => by simpa using hr (j + 1) (by omega_using [hj])) (by simpa using htop) _
        (by rw [Nat.succ_mul] at hj; omega_using [hj, hjm])

/-! ## The doubling for any `a`, in place -/

/-! ## The selection of a row at a constant offset -/

theorem selectSetupT_ok (K : TCombCfg) {s : State} {base : Addr} {size off : Nat}
    (hs : Scr s base size) (ho : K.Q.x+16*K.L.M.n ≤ size) (_hoff : off < 2^32) :
    WP isa (.block (K.selectSetupT off)) s fun t =>
      t.gpr .r8=s.syms K.tsym+BitVec.ofNat 32 off ∧
      t.gpr .r7=1 ∧ (∀ i<4*K.L.M.n,w32 t.mem base (K.Q.x+4*i)=0) ∧
      Rest [.r4,.r7,.r8] s t ∧ Outside base K.Q.x (16*K.L.M.n) s.mem t.mem := by
  have hy : K.Q.y=K.Q.x+8*K.L.M.n := rfl
  have hn := hs.nowrap
  unfold TCombCfg.selectSetupT
  simp only [movImm, List.cons_append, List.nil_append, List.append_assoc]
  refine VG.Proof.X25519.Arm.WP.cons (s' := s.setReg .r8 (s.syms K.tsym)) rfl ?_
  let s₁ := s.setReg .r8 (s.syms K.tsym)
  obtain u₁ : Upd s s₁ .r8 (s.syms K.tsym) := Upd.setReg _ _ _
  refine wp_movw fun s₂ u₂ => wp_movt fun s₃ u₃ => wp_dp (op2_reg _ _) fun s₄ u₄ => ?_
  obtain k₄ : Rest [.r4,.r8] s s₄ := (u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans
    ((u₃.rest (by simp)).trans (u₄.rest (by simp))))
  obtain hs₄ := hs.of_rest k₄ (by decide)
  obtain mem₄ : s₄.mem=s.mem := by rw [u₄.mem,u₃.mem,u₂.mem,u₁.mem]
  obtain g₈ : s₄.gpr .r8=s.syms K.tsym+BitVec.ofNat 32 off := by
    rw [u₄.gpr,dpVal,u₃.other .r8 (by decide),u₂.other .r8 (by decide),u₁.gpr,
      u₃.gpr,u₂.gpr,movImm_val]
  rw [setConst_eq]
  refine VG.Proof.X25519.Arm.WP.append
    (constSteps_ok hs₄ (o := K.Q.x) (x := 0) (2*K.L.M.n) (by omega_using [ho]))
    fun s₅ ⟨vx,k₅,Ox⟩ => ?_
  obtain hs₅ := hs₄.of_rest k₅ (by decide)
  rw [setConst_eq]
  refine VG.Proof.X25519.Arm.WP.append
    (constSteps_ok hs₅ (o := K.Q.y) (x := 0) (2*K.L.M.n) (by rw [hy]; omega_using [ho]))
    fun s₆ ⟨vy,k₆,Oy⟩ => ?_
  refine wp_mov (op2_imm (by decide)) fun s₇ u₇ => WP.block_nil ?_
  have mem₇ : s₇.mem=s₆.mem := u₇.mem
  obtain k₄₇ : Rest [.r4,.r7] s₄ s₇ := (k₅.mono (by simp)).trans
    ((k₆.mono (by simp)).trans (u₇.rest (by simp)))
  refine ⟨?_,u₇.gpr,?_,(k₄.mono (by simp)).trans (k₄₇.mono (by simp)),?_⟩
  · rw [k₄₇.gpr .r8 (by decide),g₈]
  · intro i hi
    rw [mem₇]
    by_cases hx : i<2*K.L.M.n
    · rw [Oy.w32 (by rw [hy]; omega_using [hx]) (by omega_using [ho, hn, hi]),vx i hx]
      simp only [Nat.zero_shiftRight,Nat.zero_mod]
    · have hyi : i-2*K.L.M.n<2*K.L.M.n := by omega_using [hi]
      rw [show K.Q.x+4*i=K.Q.y+4*(i-2*K.L.M.n) by rw [hy]; omega_using [hx],vy _ hyi]
      simp only [Nat.zero_shiftRight,Nat.zero_mod]
  · rw [mem₇,← mem₄]
    exact (Ox.mono (Nat.le_refl _) (by omega_using [])).trans (Oy.mono (by rw [hy]; omega_using []) (by rw [hy]; omega_using []))


private theorem val32_congr_at {m m' : Mem} {base base' : Addr} {d d' : Nat} :
    ∀ {k : Nat}, (∀ i<k,w32 m base (d+4*i)=w32 m' base' (d'+4*i)) →
      val32 m base d k=val32 m' base' d' k
  | 0,_ => rfl
  | k+1,h => by
    rw [val32_succ,val32_succ,h k (Nat.lt_succ_self _),
      val32_congr_at fun i hi => h i (by omega_using [hi])]

theorem selectRowT_ok (K : TCombCfg) {s : State} {base X : Addr} {size a j : Nat}
    (hs : Scr s base size) (hq : K.Q.x+24*K.L.M.n≤size)
    (hzle : K.zero+8*K.L.M.n≤size)
    (hza : K.zero+8*K.L.M.n≤K.Q.x ∨ K.Q.x+24*K.L.M.n≤K.zero)
    (hone : K.one<2^(64*K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n=0)
    (hn : 1≤K.L.M.n) (hH : K.H+1<2^31) (ha : a≤K.H)
    (ga : s.gpr .r9=BitVec.ofNat 32 a) (hoff : 16*K.L.M.n*K.H*j<2^32)
    (hX : State.addr (s.syms K.tsym+BitVec.ofNat 32 (16*K.L.M.n*K.H*j))=X)
    (fit : X.toNat+16*K.L.M.n*K.H≤2^32)
    (hr : InRegions (s.rd ++ s.wr) X (16*K.L.M.n*K.H))
    (hd : Region.Disjoint ⟨X,16*K.L.M.n*K.H⟩ ⟨base,size⟩)
    (es : encodable (BitVec.ofNat 32 (16*K.L.M.n))=true)
    (eh : encodable (BitVec.ofNat 32 (K.H+1))=true) :
    WP isa (K.selectT (16*K.L.M.n*K.H*j)) s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n=
        (if a=0 then 0 else wordsVal s.mem X (16*K.L.M.n*(a-1)) K.L.M.n) ∧
      wordsVal t.mem base K.Q.y K.L.M.n=
        (if a=0 then K.one else wordsVal s.mem X (16*K.L.M.n*(a-1)+8*K.L.M.n) K.L.M.n) ∧
      wordsVal t.mem base K.Q.z K.L.M.n=(if a=0 then 0 else K.one) ∧
      Rest [.r4,.r5,.r7,.r8,.r10] s t ∧ Outside base K.Q.x (24*K.L.M.n) s.mem t.mem := by
  have hy : K.Q.y=K.Q.x+8*K.L.M.n := rfl
  have small := hs.small
  obtain hHp : 1≤K.H := Nat.two_pow_pos _
  obtain span : 16*K.L.M.n*(a-1)+16*K.L.M.n≤16*K.L.M.n*K.H := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega_using [ha, hHp])
  unfold TCombCfg.selectT
  rw [WP.seq_iff]
  refine WP.mono (selectSetupT_ok K hs (by omega_using [hq]) hoff) fun s₁ ⟨p₁,g₁,z₁,k₁,O₁⟩ => ?_
  obtain hs₁ := hs.of_rest k₁ (by decide)
  obtain hx₁ : State.addr (s₁.gpr .r8)=X := by rw [p₁]; exact hX
  obtain hr₁ : InRegions (s₁.rd ++ s₁.wr) X (16*K.L.M.n*K.H) := by rw [k₁.rd,k₁.wr]; exact hr
  obtain ga₁ : s₁.gpr .r9=BitVec.ofNat 32 a := by rw [k₁.gpr .r9 (by decide),ga]
  rw [WP.seq_iff]
  refine WP.mono (scan_loop_ok K hs₁ hx₁ (by omega_using [hq]) (by have := hs.small; omega_using [hq, small])
    fit hr₁ hd hn hH ha ga₁ es eh g₁ z₁) fun s₂ I => ?_
  obtain keep₂ : Rest [.r4,.r5,.r7,.r8,.r10] s s₂ := (k₁.mono (by simp)).trans I.keep
  obtain hs₂ := hs.of_rest keep₂ (by decide)
  obtain source : ∀ i<4*K.L.M.n,
      w32 s₁.mem X (16*K.L.M.n*(a-1)+4*i)=w32 s.mem X (16*K.L.M.n*(a-1)+4*i) := by
    intro i hi
    apply congrArg BitVec.toNat
    exact (outside_frame (size := size) O₁ (by omega_using [hq])).readW
      (r := ⟨X,16*K.L.M.n*K.H⟩)
      (Offset.contains_base (d := 16*K.L.M.n*(a-1)+4*i) (n := 4) X (by omega_using [span, hi]) (by omega_using [fit, span, hi]))
      (fun r hr' => by rcases List.mem_singleton.mp hr' with rfl; exact hd) (by decide)
  obtain raw : ∀ i<4*K.L.M.n,w32 s₂.mem base (K.Q.x+4*i)=
      if a=0 then 0 else w32 s.mem X (16*K.L.M.n*(a-1)+4*i) := by
    intro i hi
    rw [I.val i hi,source i hi]
    by_cases zero : a=0
    · have no : ¬(1≤a ∧ a<K.H+1) := by omega_using [zero]
      rw [ite_eq_right_of_eq_false _ _ (eq_false no)]
      simp only [zero,↓reduceIte]
    · have one : 1≤a := by omega_using [zero]
      obtain last : a<K.H+1 := by omega_using [ha]
      simp only [zero,one,last,and_self,↓reduceIte]
  obtain x₂ : wordsVal s₂.mem base K.Q.x K.L.M.n=
      if a=0 then 0 else wordsVal s.mem X (16*K.L.M.n*(a-1)) K.L.M.n := by
    simp only [wordsVal_eq_val32]
    by_cases zero : a=0
    · simp only [zero,↓reduceIte]
      exact val32_of_shifts _ _ _ _ 0 (Nat.two_pow_pos _) fun i hi => by
        rw [raw i (by omega_using [hi])]
        simp only [zero,↓reduceIte,Nat.zero_shiftRight,Nat.zero_mod]
    · simp only [zero,↓reduceIte]
      exact val32_congr_at fun i hi => by rw [raw i (by omega_using [hi])]; simp only [zero,↓reduceIte]
  obtain y₂ : wordsVal s₂.mem base K.Q.y K.L.M.n=
      if a=0 then 0 else wordsVal s.mem X (16*K.L.M.n*(a-1)+8*K.L.M.n) K.L.M.n := by
    simp only [wordsVal_eq_val32]
    obtain word : ∀ i<2*K.L.M.n,w32 s₂.mem base (K.Q.y+4*i)=
        if a=0 then 0 else w32 s.mem X (16*K.L.M.n*(a-1)+8*K.L.M.n+4*i) := by
      intro i hi
      obtain e := raw (2*K.L.M.n+i) (by omega_using [hi])
      rw [show K.Q.x+4*(2*K.L.M.n+i)=K.Q.y+4*i by rw [hy]; omega_using [],
        show 16*K.L.M.n*(a-1)+4*(2*K.L.M.n+i)=16*K.L.M.n*(a-1)+8*K.L.M.n+4*i by omega_using []] at e
      exact e
    by_cases zero : a=0
    · simp only [zero,↓reduceIte]
      exact val32_of_shifts _ _ _ _ 0 (Nat.two_pow_pos _) fun i hi => by
        rw [word i hi]
        simp only [zero,↓reduceIte,Nat.zero_shiftRight,Nat.zero_mod]
    · simp only [zero,↓reduceIte]
      exact val32_congr_at fun i hi => by rw [word i hi]; simp only [zero,↓reduceIte]
  obtain zero₂ : wordsVal s₂.mem base K.zero K.L.M.n=0 := by
    rw [I.unch.wordsVal (by omega_using [hza]) (by omega_using [hzle, small]),O₁.wordsVal (by omega_using [hza]) (by omega_using [hzle, small]),hz]
  refine WP.mono (selectTail_ok K (a := a) hs₂ hq hzle hza hone (by omega_using [hH, ha])
    (by rw [keep₂.gpr .r9 (by decide),ga]) zero₂) fun s₃ ⟨x₃,y₃,z₃,k₃,O₃⟩ => ?_
  refine ⟨by rw [x₃,x₂],?_,z₃,keep₂.trans (k₃.mono (by simp)),?_⟩
  · rw [y₃,y₂]
    by_cases zero : a=0 <;> simp only [zero,↓reduceIte]
  · exact ((O₁.mono (Nat.le_refl _) (by omega_using [])).trans
      (I.unch.mono (Nat.le_refl _) (by omega_using []))).trans O₃

theorem selectTableT_ok (K : TCombCfg) {s : State} {base T : Addr} {size a j J' R p : Nat}
    {tbl : List (List (Nat × Nat))}
    (hs : Scr s base size) (hq : K.Q.x+24*K.L.M.n≤size)
    (hzle : K.zero+8*K.L.M.n≤size)
    (hza : K.zero+8*K.L.M.n≤K.Q.x ∨ K.Q.x+24*K.L.M.n≤K.zero)
    (hone : K.one<2^(64*K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n=0)
    (hn : 1≤K.L.M.n) (hH : K.H+1<2^31) (ha : a≤K.H)
    (ga : s.gpr .r9=BitVec.ofNat 32 a) (hoff : 16*K.L.M.n*K.H*j<2^32)
    (hT : TableMem s T (tcombWords K.L.M.n R p tbl)) (sym : State.addr (s.syms K.tsym)=T)
    (hJ : tbl.length=J') (hRows : ∀ j<J',(tbl.getD j []).length=K.H) (hj : j<J')
    (hp : 0<p) (hpfit : p≤2^(64*K.L.M.n))
    (hd : Region.Disjoint ⟨T,8*(tcombWords K.L.M.n R p tbl).length⟩ ⟨base,size⟩)
    (es : encodable (BitVec.ofNat 32 (16*K.L.M.n))=true)
    (eh : encodable (BitVec.ofNat 32 (K.H+1))=true) :
    WP isa (K.selectT (16*K.L.M.n*K.H*j)) s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n=
        (if a=0 then 0 else (combAt tbl j (a-1)).1*R%p) ∧
      wordsVal t.mem base K.Q.y K.L.M.n=
        (if a=0 then K.one else (combAt tbl j (a-1)).2*R%p) ∧
      wordsVal t.mem base K.Q.z K.L.M.n=(if a=0 then 0 else K.one) ∧
      Rest [.r4,.r5,.r7,.r8,.r10] s t ∧ Outside base K.Q.x (24*K.L.M.n) s.mem t.mem := by
  obtain total := table_bytes (n := K.L.M.n) (R := R) (p := p) hJ hRows
  let X := off T (16*K.L.M.n*K.H*j)
  obtain row := hT.row total hj hd
  change X.toNat+16*K.L.M.n*K.H≤2^32 ∧
    InRegions (s.rd ++ s.wr) X (16*K.L.M.n*K.H) ∧
    Region.Disjoint ⟨X,16*K.L.M.n*K.H⟩ ⟨base,size⟩ at row
  obtain hHp : 1≤K.H := Nat.two_pow_pos _
  obtain span : 16*K.L.M.n*K.H*j+16*K.L.M.n*K.H≤8*(tcombWords K.L.M.n R p tbl).length := by
    rw [total,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj
  obtain pos : 0<16*K.L.M.n*K.H := Nat.mul_pos (by omega_using [hn]) hHp
  obtain ptr : State.addr (s.syms K.tsym+BitVec.ofNat 32 (16*K.L.M.n*K.H*j))=X := by
    have fit := hT.fit
    obtain sn : (s.syms K.tsym).toNat=T.toNat := by rw [← sym,addr_toNat]
    rw [VG.Arm.addr_add (by rw [sn]; omega_using [hq, hzle, hza, hn, hH, ha, hj, total, hHp, span, pos, fit, sn]),sym]
  obtain entry := hT.entry hJ hRows hj (show a-1<K.H by omega_using [ha, hHp])
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit)
  rw [Nat.mul_comm j (16*K.L.M.n*K.H)] at entry
  change wordsVal s.mem X (16*K.L.M.n*(a-1)) K.L.M.n=(combAt tbl j (a-1)).1*R%p ∧
    wordsVal s.mem X (16*K.L.M.n*(a-1)+8*K.L.M.n) K.L.M.n=(combAt tbl j (a-1)).2*R%p at entry
  refine WP.mono (selectRowT_ok K hs hq hzle hza hone hz hn hH ha ga hoff ptr
    row.1 row.2.1 row.2.2 es eh) fun t ⟨x,y,z,keep,unch⟩ => ?_
  exact ⟨by rw [x,entry.1],by rw [y,entry.2],z,keep,unch⟩



/-- `HConfig`'s side conditions of a comb's code, without its table's: those
the signed entry at a constant row needs, for the top comb (`J = 1`). -/
structure TConfig (K : TCombCfg) (C : Curve) (st hb : Nat) : Prop where
  layout : Layout K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  st10 : st ≤ 1023
  bitsEnd : hb + K.w * st * K.J ≤ 4096
  bitsApart : ∀ r ∈ writes K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  encWs : encodable (BitVec.ofNat 32 (K.w * st)) = true
  encEntry : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true
  encH : encodable (BitVec.ofNat 32 (K.H + 1)) = true
  qBase : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n := by rfl

theorem TConfig.loopApart {K : TCombCfg} {C : Curve} {st hb : Nat} (h : TConfig K C st hb) :
    ∀ r ∈ loopWrites K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb := by
  intro r hr
  obtain ⟨t, ht, h1, h2⟩ := h.layout.loop_cover r hr
  rcases h.bitsApart t ht with e | e
  · exact .inl (by omega_using [e, h1])
  · exact .inr (by omega_using [e, h2])

theorem TConfig.halfBound {K : TCombCfg} {C : Curve} {st hb : Nat} (h : TConfig K C st hb) : K.H + 1 < 2 ^ 31 := by
  have hw := h.w9
  have bound : K.H ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega_using [hw])
  omega_using [bound]

theorem TConfig.keep {K : TCombCfg} {C : Curve} {st hb : Nat} (h : TConfig K C st hb) {base T : Addr}
    {ws : List (BitVec 64)} {B a b : Nat} {s t : State} {rs : List Reg}
    (i : HInputs K base T ws B hb (K.w * st * K.J) a b s)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : HInputs K base T ws B hb (K.w * st * K.J) a b t :=
  i.keep h.layout h.loopApart h.bitsEnd hd keep r12 mem syms

/-- The entry of comb `c` in round `i` (`r11 = c + 2²² i`), signed, in the
point functions' `Q`: `[hDig B w st 0 i]P`. -/
theorem hentryT_ok (K : TCombCfg) {C : Curve} {P : Point C} {F : List (List (Nat × Nat))} {st hb : Nat}
    (h : TConfig K C st hb) (hC : Law C) {s : State} {base T : Addr} {ws : List (BitVec 64)} {B i c j J' a b : Nat}
    (inp : HInputs K base T ws B hb (K.w * st * K.J) a b s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) (hc8 : c < 256)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 4096⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hoff : 16 * K.L.M.n * K.H * j < 2 ^ 32)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 4096⟩)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryT hb st (16 * K.L.M.n * K.H * j)) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  unfold TCombCfg.hentryT
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  have lo := h.layout.low
  obtain hl := lay_nums h.layout.n3 h.layout.n6
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨rx, ry, rz, zlo, nlo⟩ := lo
  obtain qx : K.Q.x = Impl.Weierstrass.Point.qAt K.L.M.n := by simp only [TCombCfg.Q, ptAt, h.qBase]
  have hbE := h.bitsEnd
  obtain hi10 : i < 1024 := by have := h.st10; omega_using [hi, this]
  refine WP.seq (WP.mono_syms (hdigit_ok K inp.scr h.w2 h.w9 h.encWs hi hc hbE hc8 hi10 gc inp.bits)
    fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HInputs K base T ws B hb (K.w * st * K.J) a b u :=
    h.keep inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain htFu : TableMem u T (tableWords K C F) :=
    ⟨htF.fit, by rw [ku.keep.rd, ku.keep.wr]; exact htF.readable, by rw [ku.mem]; exact htF.words⟩
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTableT_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by simp only [TCombCfg.Q, ptAt, h.qBase]; omega_using [hl]) (by omega_using [hl, zlo])
    (.inl (by rw [qx]; exact Nat.le_trans zlo (oAt_le_qAt _))) (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.layout.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    hoff htFu iu.symbol hFl hFr hj hp hfit hdF h.encEntry h.encH) fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv := ov.unch.cover (h.layout.q_cover h.qBase)
  obtain iv : HInputs K base T ws B hb (K.w * st * K.J) a b v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    obtain lowx := h.layout.low x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    rw [ov.wordsVal (.inl (by rw [qx]; exact Nat.le_trans lowx (oAt_le_qAt _)))
      (by have := inp.scr.nowrap; omega_using [hl, lowx]), ku.mem]
  obtain hbL := h.loopApart
  obtain mask : ∀ a, Rest VG.Proof.Weierstrass.Arm.Mont.callClob v a →
      Unch base [(K.neg, 8 * K.L.M.n), (VG.Impl.Weierstrass.Arm.Mont.own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMask hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] a b := by
    intro a keep mem
    refine hsignMask_ok K (iv.scr.of_rest keep (by decide)) (by have := h.w2; omega_using [this]) h.encWs hi hc
      hbE hc8 hi10 (by rw [keep.gpr .r11 (by decide), kv.gpr .r11 (by decide), ku.keep.gpr .r11 (by decide), gc])
      fun q hq => ?_
    obtain mem' := mem.cover h.layout.sub_cover
    obtain ap : ∀ w ∈ loopWrites K, hb + q + 1 ≤ w.1 ∨ w.1 + w.2 ≤ hb + q := fun w hw =>
      (hbL w hw).elim (fun e => .inl (by omega_using [e, hq])) (fun e => .inr (by omega_using [e]))
    rw [mem'.byte ap (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negate_ok K (hTop B K.w st c i = true) h.layout h.qBase iv.scr iv.far
    h.fieldM h.fieldK h.modulus iv.zero ylt mask) fun t ⟨kt, ot, rt, xt, yt, zt, pt⟩ => ?_
  obtain ku' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s u := ku.keep.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  obtain kv' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u v := kv.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  refine ⟨ku'.trans (kv'.trans kt), ?_, fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_, ?_⟩
  · have ou : Unch base (loopWrites K) s.mem u.mem := by rw [ku.mem]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans ot)).cover fun w hw => ⟨w, by
      simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [xt, yt, zt, xv, zv]
    refine ⟨Nat.mod_lt _ hp, ?_, h.one_lt⟩
    split
    · exact ylt
    · exact Nat.mod_lt _ hp
  · obtain hR : Rep C (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.x K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.y K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.z K.L.M.n))
        (ptN C (combAt F j (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hE]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [zt, zv, h.one]
  · intro x hx
    obtain px : x + 8 * K.L.M.n ≤ K.Q.x := by
      rw [qx]
      simp only [TCombCfg.P, TCombCfg.O, ptAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Impl.Weierstrass.Point.elemBytes] at hl
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Impl.Weierstrass.Point.elemBytes]) <;>
        omega_using [hl]
    rw [pt x hx, ov.wordsVal (.inl px) (by have := inp.scr.nowrap; omega_using [hl, px, qx]), ku.mem]

/-! ## The widths -/

/-- The rows' starts (in teeth) and widths: `J` combs of `w`, then one of `w'`. -/
def sSpec (w J w' : Nat) : List (Nat × Nat) := (List.range J).map (fun c => (c * w, w)) ++ [(J * w, w')]

/-- A round's widths. -/
def sTs (w J w' : Nat) : List Nat := List.replicate J w ++ [w']

theorem sSpec_length (w J w' : Nat) : (sSpec w J w').length = J + 1 := by simp [sSpec]

theorem sSpec_lo {w J w' c : Nat} (hc : c < J) : (sSpec w J w').getD c (0, 0) = (c * w, w) := by
  simp only [sSpec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hc)]
  simp [hc]

theorem sSpec_top (w J w' : Nat) : (sSpec w J w').getD J (0, 0) = (J * w, w') := by
  simp only [sSpec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem sTs_length (w J w' : Nat) : (sTs w J w').length = J + 1 := by simp [sTs]

theorem sTs_lo {w J w' c : Nat} (hc : c < J) : (sTs w J w').getD c 0 = w := by
  simp only [sTs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hc)]
  simp [hc]

theorem sTs_top (w J w' : Nat) : (sTs w J w').getD J 0 = w' := by
  simp only [sTs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem sTs_sum (w J w' : Nat) : (sTs w J w').sum = w * J + w' := by
  simp [sTs, List.sum_replicate_nat, Nat.mul_comm]

theorem sTs_start {w J w' : Nat} : ∀ {c : Nat}, c ≤ J → gStart (sTs w J w') c = c * w
  | 0, _ => by rw [gStart_zero, Nat.zero_mul]
  | c + 1, hc => by
    rw [gStart_succ (by rw [sTs_length]; omega_using [hc]), sTs_start (by omega_using [hc]),
      sTs_lo (by omega_using [hc]), Nat.succ_mul]

theorem sTs_teeth {w J w' : Nat} (hw : 1 ≤ w) (hw' : 1 ≤ w') : TeethOk (sTs w J w') := by
  intro c hc
  rw [sTs_length] at hc
  by_cases h : c < J
  · rw [sTs_lo h]; exact hw
  · obtain rfl : c = J := by omega_using [h, hc]
    rw [sTs_top]; exact hw'

/-- A full comb's digit, in either form. -/
theorem hDig_g (B w c i : Nat) : hDig B w 2 c i = gDig B (c * w) w i := rfl

/-- The full combs' digits: steps of `gPart`. -/
theorem gPart_stepS {B w J w' i j : Nat} (h1 : 1 ≤ j) (hj : j ≤ J) :
    gPart B (sTs w J w') i (j - 1) = gPart B (sTs w J w') i j + hDig B w 2 (j - 1) i := by
  rw [gPart_step h1 (by rw [sTs_length]; omega_using [hj]), sTs_start (by omega_using [hj]),
    sTs_lo (by omega_using [h1, hj]), hDig_g, Int.add_comm]

/-- The top comb alone. -/
theorem gPart_topS (B w J w' i : Nat) : gPart B (sTs w J w') i J = gDig B (J * w) w' i := by
  have e := gPart_step (B := B) (ts := sTs w J w') (i := i) (j := J + 1) (by omega_using [])
    (by rw [sTs_length])
  rw [Nat.add_sub_cancel] at e
  rw [e, sTs_start (Nat.le_refl _), sTs_top, show J + 1 = (sTs w J w').length by rw [sTs_length], gPart_top,
    Int.add_zero]

/-! ## The rows -/


/-! ## The top comb's entry -/

theorem hTop_shiftJ {B J w w' i : Nat} (hw : w' ≤ w) :
    hTop (B >>> (2 * (J * (w - w')))) w' 2 J i = gTop B (J * w) w' i := by
  simp only [hTop, gTop, Nat.testBit_shiftRight]
  congr 1
  have e : J * (w - w') + J * w' = J * w := by rw [← Nat.mul_add, Nat.sub_add_cancel hw]
  rw [show J * w' * 2 = 2 * (J * w') by omega_using []]
  omega_using [e]

theorem hIdx_shiftJ {B J w w' i : Nat} (hw : w' ≤ w) :
    hIdx (B >>> (2 * (J * (w - w')))) w' 2 J i = gEnt B (J * w) w' i := by
  have e : J * (w - w') + J * w' = J * w := by rw [← Nat.mul_add, Nat.sub_add_cancel hw]
  have el : hLow (B >>> (2 * (J * (w - w')))) w' 2 J i = gLow B (J * w) w' i := hornerS_congr fun j _ => by
    simp only [hBitN, Nat.testBit_shiftRight]
    congr 2
    rw [show J * w' * 2 = 2 * (J * w') by omega_using []]
    omega_using [e]
  simp only [hIdx, gEnt, el, hTop_shiftJ hw]

/-- The top comb's entry, comb `J` of the shifted bits, from row `J M` of the
table in rows of `k`. -/
theorem top_entryJ {C : Curve} {P : Point C} {w J w' : Nat} {tbl : List (List (Nat × Nat))}
    (hR : GRows C P (sSpec w J w') tbl) (hw : w' ≤ w) (M B i : Nat) :
    zmul (gDig B (J * w) w' i) P =
      if hTop (B >>> (2 * (J * (w - w')))) w' 2 J i then
        ptN C (combAt (topTbl (2 ^ (w' - 1)) M J tbl) (J * M) (hIdx (B >>> (2 * (J * (w - w')))) w' 2 J i))
      else negPt (ptN C (combAt (topTbl (2 ^ (w' - 1)) M J tbl) (J * M)
        (hIdx (B >>> (2 * (J * (w - w')))) w' 2 J i))) := by
  have hl : tbl.length = J + 1 := by rw [hR.len, sSpec_length]
  have := gDig_pt hR (r := J) (by rw [sSpec_length]; omega_using []) B i
  rw [sSpec_top] at this
  rw [this, hTop_shiftJ hw, hIdx_shiftJ hw, topTbl_top _ _ _ _ hl]

/-- A table's words' prefix. -/
theorem TableMem.append_left {s : State} {T : Addr} {ws ws' : List (BitVec 64)} (h : TableMem s T (ws ++ ws')) :
    TableMem s T ws := by
  obtain hfit := h.fit
  rw [List.length_append] at hfit
  obtain rd := CallLay.inRegions_sub (off := 0) (l := 8 * ws.length) h.readable
    (by rw [List.length_append]; omega_using []) (by rw [List.length_append]; omega_using [hfit])
  rw [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T] at rd
  refine ⟨by omega_using [hfit], rd, fun i hi => ?_⟩
  rw [h.words i (by rw [List.length_append]; omega_using [hi])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The full combs' table is a prefix of the whole. -/
theorem tableWords_take (K : TCombCfg) (C : Curve) {tbl : List (List (Nat × Nat))} {J : Nat}
    (hl : tbl.length = J + 1) :
    tableWords K C tbl = tableWords K C (tbl.take J) ++ tableWords K C [tbl.getD J []] := by
  conv => lhs; rw [take_getD_eq (d := []) hl]
  simp only [tableWords, tcombWords, List.flatMap_append]

/-! ## The point functions for any `a` -/

section
open VG.Proof.X25519.Arm VG.Proof.Weierstrass.Arm.TCombA

theorem dblAP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (dblJAIP sId pId) E 3, runOps (dblJAIP sId pId) E 4, runOps (dblJAIP sId pId) E 5) =
      dblJAF (E 9) (E 3) (E 4) (E 5) := by
  simp only [dblJAIP, sId, pId, runOps, List.foldl, FOp.run, Fun.update_apply, dblJAF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dblAP_okW : OpsOkW rIds (dblJAIP sId pId) := ⟨by decide, by decide, by decide, by decide⟩

variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- `P = P + Q` in place, on any curve: `jmaddPG_ok` by `InvJ.maddAny`. -/
theorem jmaddPGA_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C} {g : Prop}
    (hA : onCurve C A = true) (hE : onCurve C E = true) (lp : PLt K C base s.mem K.P)
    (jp : g → JAt K C base s K.P A) (qa : QAt K C base s E) (hsafe : g → A ≠ .infinity ∧ A ≠ E) :
    WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ (g → JAt K C base t K.P (Spec.Weierstrass.add A E)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jmadd" jmaddP_okW
    (bounds8 h iv lp qa.1.1)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [jmaddIP, sId, pId, qId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, rt, qt, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := jmaddIP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2] at e5
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, eb_P0, eb_P1, eb_P2, eb_Q0 h.qBase, eb_Q1 h.qBase]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  obtain ⟨hA0, hne⟩ := hsafe hg
  exact InvJ.maddAny hC hA hE (jp hg).2 (invJ_z_ne (jp hg).2 hA0) hne

/-- `P = 2 P` in place on any curve, by the doubling for any `a`. -/
theorem dblAPG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop} (hA : onCurve C A = true)
    (lp : PLt K C base s.mem K.P) (jp : g → JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbla" (dblJAIP sId pId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ (g → JAt K C base t K.P (Spec.Weierstrass.add A A)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jdbla" dblAP_okW
    (bounds8 h iv lp lq)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [dblJAIP, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, rt, qt, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := dblAP_run (Eb K.L.M.n C.p false s.mem base)
  obtain ea : Eb K.L.M.n C.p false s.mem base 9 = Fin.ofNat C.p C.a := by
    rw [Eb, enc_9, iv.coeffA, toM_mont h.unit]
  rw [ea, Prod.mk.injEq, Prod.mk.injEq] at r
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5, r.1, r.2.1, r.2.2]
  refine InvJ.dblAny hC hA ?_
  rw [eb_P0, eb_P1, eb_P2]
  exact (jp hg).2

/-- `A = A + Q` in place, on any curve: words reduced, and the sum where `g`
makes it exact. -/
theorem accAddA_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C} {g : Prop}
    (hA : onCurve C A = true) (hE : onCurve C E = true) (lp : PLt K C base s.mem K.P) (lz : ZLt K C base s.mem)
    (jp : g → AccAt K C base s A) (qa : QAt K C base s E) (hsafe : g → A ≠ .infinity ∧ A ≠ E) :
    WP isa K.accAdd s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ ZLt K C base t.mem ∧ (g → AccAt K C base t (Spec.Weierstrass.add A E)) := by
  unfold TCombCfg.accAdd
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.mono (jmaddPGA_ok h hC iv hA hE lp (fun hg => (jp hg).2 hx) qa hsafe)
      fun t ⟨kt, ut, rt, qt, lt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun e => absurd (hx.symm.trans e) (by decide),
        fun hg => ⟨fun e => absurd (hx.symm.trans e) (by decide), fun _ => jt hg⟩⟩
  · simp only [↓reduceIte]
    exact WP.mono (zmaddPG_ok h hC iv hA hE lp (lz hx) (fun hg => (jp hg).1 hx) qa hsafe)
      fun t ⟨kt, ut, rt, qt, lt, zt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun _ => zt,
        fun hg => ⟨fun _ => jt hg, fun e => absurd (hx.symm.trans e) (by decide)⟩⟩

/-- `A = 2 A` in place, by the form `f` (`dblOf`). -/
theorem accDblOf_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {f : CombForm} (hf : f = .m3 → AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop}
    (hA : onCurve C A = true) (lp : PLt K C base s.mem K.P) (lz : ZLt K C base s.mem)
    (jp : g → AccAt K C base s A) (lq : PLt K C base s.mem K.Q) :
    WP isa (K.dblOf f) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ ZLt K C base t.mem ∧ (g → AccAt K C base t (Spec.Weierstrass.add A A)) := by
  obtain gen : WP isa K.accDblA s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ ZLt K C base t.mem ∧ (g → AccAt K C base t (Spec.Weierstrass.add A A)) := by
    unfold TCombCfg.accDblA
    cases hx : K.xyzz
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact WP.mono (dblAPG_ok h hC iv hA lp (fun hg => (jp hg).2 hx) lq)
        fun t ⟨kt, ut, rt, qt, lt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun e => absurd (hx.symm.trans e) (by decide),
          fun hg => ⟨fun e => absurd (hx.symm.trans e) (by decide), fun _ => jt hg⟩⟩
    · simp only [↓reduceIte]
      exact WP.mono (zdblPG_ok h hC iv hA lp (lz hx) (fun hg => (jp hg).1 hx) lq)
        fun t ⟨kt, ut, rt, qt, lt, zt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun _ => zt,
          fun hg => ⟨fun _ => jt hg, fun e => absurd (hx.symm.trans e) (by decide)⟩⟩
  cases f with
  | m3 => exact accDbl3_ok h hC (hf rfl) iv hA lp lz jp lq
  | gen => exact gen
  | m0 => exact gen

/-- `HSafe2` but for `a = -3`: what the comb's exactness needs of the curve. -/
structure HSafe2A (C : Curve) : Prop where
  nG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1

theorem HSafe2.toA {C : Curve} {J w : Nat} (h : HSafe2 C J w) : HSafe2A C := ⟨h.nG, h.n0, h.cop, h.odd⟩

theorem zmul_ne_ofA {P : Point C} (hC : Law C) (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hS : HSafe2A C) {a b : Int} (h : ¬ (C.n : Int) ∣ a - b) : zmul a P ≠ zmul b P := fun e =>
  h (hC.zmul_dvd_half hP h2 hS.nG hS.n0 hS.cop e)

theorem zmul_ne_inf_ofA {P : Point C} (hC : Law C) (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hS : HSafe2A C) {a : Int} (h : ¬ (C.n : Int) ∣ a) : zmul a P ≠ .infinity := by
  intro e
  refine zmul_ne_ofA hC hP h2 hS (a := a) (b := 0) (by rw [Int.sub_zero]; exact h) ?_
  rw [e]
  show _ = (if (0 : Int) ≤ 0 then mul (0 : Int).toNat P else _)
  rw [ite_eq_left (Int.le_refl 0)]
  show _ = mul 0 P
  rw [Spec.Weierstrass.mul]; simp

end

/-! ## The comb's configuration and invariant -/

section
open VG.Proof.X25519.Arm VG.Proof.Weierstrass.Arm.TCombA
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' : Nat}

/-- The full combs' rows are the table `HambOk` wants. -/
theorem hambOk_of_gRows {C : Curve} {P : Point C} {w J w' : Nat} {tbl : List (List (Nat × Nat))}
    (hR : GRows C P (sSpec w J w') tbl) : HambOk C P J w 2 (tbl.take J) := by
  have hl : tbl.length = J + 1 := by rw [hR.len, sSpec_length]
  have tk : ∀ c < J, (tbl.take J).getD c [] = tbl.getD c [] := fun c hc => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hc, ↓reduceIte]
  refine ⟨by simp only [List.length_take, hl]; omega_using [], fun c hc => ?_, fun c hc m hm => ?_,
    fun c hc m hm => ?_, hR.onP, hR.dbl, hR.ord⟩
  · rw [tk c hc]
    have := hR.lenR c (by rw [sSpec_length]; omega_using [hc])
    rwa [sSpec_lo hc] at this
  · simp only [combAt]; rw [tk c hc]
    have := hR.lt c (by rw [sSpec_length]; omega_using [hc]) m (by rw [sSpec_lo hc]; exact hm)
    exact this
  · simp only [combAt]; rw [tk c hc]
    have := hR.entry c (by rw [sSpec_length]; omega_using [hc]) m (by rw [sSpec_lo hc]; exact hm)
    rw [sSpec_lo hc] at this
    simp only [combAt] at this
    rw [← this, hVal, hValQ, Nat.mul_assoc]

/-- What the comb with a narrower top comb needs, but the scalar's bits and
the state: the full combs' configuration, of the table's first `J` rows; the
top comb's code's; the rows. -/
structure STop (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (hb w' : Nat) : Prop where
  cfg : HConfigR K C P (tbl.take K.J) 2 hb
  top : TConfig (K.topK w') C 2 (hb + 2 * K.J * (K.w - w'))
  rows : GRows C P (sSpec K.w K.J w') tbl
  ww : w' ≤ K.w
  off : 16 * K.L.M.n * (K.topK w').H * (K.J * 2 ^ (K.w - w')) < 2 ^ 32
  topOff : K.topOff = 16 * K.L.M.n * (K.topK w').H * (K.J * 2 ^ (K.w - w'))

/-- The top comb's inputs: the bits from `2 J (w - w')`, the whole table. -/
abbrev TIn (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb w' : Nat)
    (s : State) : Prop :=
  HInputs (K.topK w') base T (tableWords K C tbl) (B >>> (2 * (K.J * (K.w - w')))) (hb + 2 * K.J * (K.w - w'))
    ((K.topK w').w * 2 * (K.topK w').J) (C.a * 2 ^ (64 * K.L.M.n) % C.p)
    ((CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p) s

theorem TIn.keep (h : STop K C P tbl hb w') {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : TIn K C tbl base T B hb w' s) (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : TIn K C tbl base T B hb w' t :=
  h.top.keep i hdw keep r12 mem syms

/-- The accumulator's invariant: the full combs' and the top comb's inputs,
`P`'s words reduced and, where `g`, a Jacobian triple of `[z]P`; `Q` reduced. -/
structure SSInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb w' : Nat) (s₀ : State) (g : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  ab : ABase K C (tbl.take K.J) base T B hb 2 s₀ j s
  top : TIn K C tbl base T B hb w' s
  lp : PLt K C base s.mem K.P
  lz : ZLt K C base s.mem
  acc : g → AccAt K C base s (zmul z P)
  lq : PLt K C base s.mem K.Q

/-- Comb `c`'s signed entry, from its row in `r11` or, for `rowR`, in `r6`
(`entrySS`): `hentry_ok` or `hentryR_ok`. -/
theorem entrySS_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb : Nat}
    (h : HConfigR K C P tbl 2 hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputs K C tbl base T B hb 2 s) (hi : i < 2) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.entrySS hb) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w 2 c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  unfold TCombCfg.entrySS
  cases hr : K.rowR with
  | false =>
    obtain hw : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0 := by
      simpa only [TCombCfg.rowR, bne_eq_false_iff_eq] using hr
    exact hentry_ok K { h with rowWrap := hw } hC inp hi hc gc hd
  | true =>
    obtain hc8 : c < 256 := by have := h.J8; omega_using [hc, this]
    obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
    refine WP.seq (WP.mono_syms (show WP isa (.block [.dp .and .r6 .r11 (.imm 255)]) s
        (fun u => u.gpr .r6 = BitVec.ofNat 32 c ∧ RegOnly [.r6] s u) from
      wp_dp (op2_imm (by decide)) fun s₁ u₁ => WP.block_nil ⟨by rw [u₁.gpr, dpVal, gc, hctr_and hc8],
        ⟨u₁.rest (by simp), u₁.mem⟩⟩) fun u ⟨g6, ku⟩ syu => ?_)
    obtain iv : HCurveInputs K C tbl base T B hb 2 u :=
      h.keep inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
    refine WP.mono (TCombC.hentryR_ok K h hC iv hi hc (by rw [ku.keep.gpr .r11 (by decide), gc]) hd iv.table h.hamb.len
      h.hamb.lenH hc hd (by rw [g6, TCombC.row_mul]) (D := hDig B K.w 2 c i) (hDig_pt h.hamb hw1 hc B i))
      fun t ⟨kt, ut, rt, qt, pt, zt, pk⟩ => ?_
    refine ⟨(ku.keep.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])).trans kt, by rw [ku.mem] at ut; exact ut,
      fun x hx => by rw [rt x hx, ku.mem], qt, pt, zt, fun x hx => by rw [pk x hx, ku.mem]⟩

/-- Comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: its signed entry added
to `P` in place, exact where `g` makes it so, and `Z` for `c = 0`. -/
theorem stepSS_ok (h : STop K C P tbl hb w') (hC : Law C) {g : Prop}
    {s₀ s : State} {base T : Addr} {B i c : Nat} {z : Int}
    (I : SSInv K C P tbl base T B hb w' s₀ g z (TCombCfg.hctr (c + 1) i) s)
    (safe : g → zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w 2 c i) P)
    (hi : i < 2) (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.stepSS hb) s fun t =>
      SSInv K C P tbl base T B hb w' s₀ g (z + hDig B K.w 2 c i) (TCombCfg.hctr c i) t ∧ t.z = decide (c = 0) := by
  apply WP.of_syms
  unfold TCombCfg.stepSS
  obtain hh := h.cfg
  have hJ8 := hh.J8
  obtain hP := h.rows.onP
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain e1 : TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i := by unfold TCombCfg.hctr; omega_using []
  obtain dec : WP isa (.block [decCounter]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) ∧ RegOnly [.r11] s u :=
    wp_decCounter (by unfold TCombCfg.hctr; omega_using []) I.ab.r11 fun u up =>
      WP.block_nil ⟨by rw [up.gpr, e1], ⟨up.rest (by simp), up.mem⟩⟩
  refine WP.seq (WP.mono_syms dec fun u ⟨gu, ku⟩ syu => ?_)
  obtain Iu : ABase K C (tbl.take K.J) base T B hb 2 s₀ (TCombCfg.hctr c i) u :=
    I.ab.next hh hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) (by rw [ku.mem]; exact Unch.refl _ _ _)
      gu syu
  obtain Tu := I.top.keep h hdw ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  refine WP.seq (WP.mono_syms (entrySS_ok K hh hC Iu.inp hi hc gu hd) fun v ⟨kv, ov, rv, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), gu]
  obtain iv := hh.keep Iu.inp hd kv (by decide) ov syv
  obtain Tv := Tu.keep h hdw kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain qv : QAt K C base v (zmul (hDig B K.w 2 c i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain epw : PV K v.mem base K.P = PV K s.mem base K.P := epv.trans (by rw [ku.mem])
  obtain ezw : wordsVal v.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n := by
    rw [pk _ (by simp), ku.mem]
  refine WP.seq (WP.mono_syms (accAddA_ok hh hC iv (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
    (I.lp.congr epw) (I.lz.congr ezw) (fun hg => (I.acc hg).congr epw ezw) qv safe)
    fun a ⟨ka, ua, _, qa, la, za, ja⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gv]
  refine WP.mono_syms (hlast_ok hc8 ga) fun t ⟨zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, zt⟩
  · refine Iu.next hh hd ?_ ?_ (by rw [kt.keep.gpr .r11 (by decide), ga]) (by rw [syt, sya, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])))
    · rw [kt.mem]
      exact unch_lw ov ua
  · refine (Tv.keep h hdw ka (by decide) ua sya).keep h hdw kt.keep (by decide) ?_ syt
    rw [kt.mem]; exact Unch.refl _ _ _
  · exact la.congr (p' := K.P) (by rw [kt.mem])
  · exact za.congr (by rw [kt.mem])
  · intro hg
    rw [← Int.add_comm (hDig B K.w 2 c i) z, Int.add_comm, ← hC.add_zmul hP]
    exact (ja hg).congr (by rw [kt.mem]) (by rw [kt.mem])
  · exact (qv.1.1.congr qa).congr (p' := K.Q) (by rw [kt.mem])

end

/-! ## A round -/

section
open VG.Proof.X25519.Arm VG.Proof.Weierstrass.Arm.TCombA
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' : Nat}

/-- A round's full combs from `J - 1` down, after `[z₀]P` and the top comb. -/
theorem loopSS_ok (h : STop K C P tbl hb w') (hC : Law C) {g : Prop} {s₀ : State}
    {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < 2) {z₀ : Int}
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → g →
      zmul (z₀ + gPart B (sTs K.w K.J w') i j) P ≠ .infinity ∧
      zmul (z₀ + gPart B (sTs K.w K.J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P)
    {s : State} (I : SSInv K C P tbl base T B hb w' s₀ g (z₀ + gPart B (sTs K.w K.J w') i K.J)
      (TCombCfg.hctr K.J i) s) :
    WP isa (.loop (K.stepSS hb) .ne) s fun t =>
      SSInv K C P tbl base T B hb w' s₀ g (z₀ + gPart B (sTs K.w K.J w') i 0) (TCombCfg.hctr 0 i) t := by
  have hJ2 := h.cfg.J2
  refine countLoop_ok (Inv := fun j t => SSInv K C P tbl base T B hb w' s₀ g
    (z₀ + gPart B (sTs K.w K.J w') i j) (TCombCfg.hctr j i) t) (fun j t h1 h2 L => ?_) (fun t L => L)
    (by omega_using [hJ2]) I
  obtain e : TCombCfg.hctr (j - 1 + 1) i = TCombCfg.hctr j i := by rw [Nat.sub_add_cancel h1]
  obtain eP : z₀ + gPart B (sTs K.w K.J w') i j + hDig B K.w 2 (j - 1) i = z₀ + gPart B (sTs K.w K.J w') i (j - 1) := by
    rw [gPart_stepS h1 h2]; omega_using []
  refine WP.mono (stepSS_ok h hC (s₀ := s₀) (c := j - 1) (by rw [e]; exact L) (safe j h1 h2) hi (by omega_using [h1, h2])
    hd hdw) fun t' ⟨I', z'⟩ => ⟨by rw [eP] at I'; exact I', z'⟩

/-- `Z` for round `1`, from `r11 = J + 2²² i`. -/
theorem topFirst_ok (K : TCombCfg) {s : State} {v : Nat} (eJ : encodable (BitVec.ofNat 32 K.J) = true)
    (hv : v < 2 ^ 32) (ht : TCombCfg.hctr K.J 1 < 2 ^ 32) (g : s.gpr .r11 = BitVec.ofNat 32 v) :
    WP isa (.block K.topFirst) s fun t => t.z = decide (v = TCombCfg.hctr K.J 1) ∧ RegOnly [.r4] s t := by
  unfold TCombCfg.topFirst
  refine wp_mov (op2_imm (by decide)) fun s₁ u₁ => wp_dp (op2_imm eJ) fun s₂ u₂ => wp_cmp (op2_reg _ _) fun s₃ f₃ z₃ =>
    WP.block_nil ⟨?_, ⟨(u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans (f₃.rest _)),
      by rw [f₃.mem, u₂.mem, u₁.mem]⟩⟩
  rw [z₃, u₂.other .r11 (by decide), u₁.other .r11 (by decide), g, u₂.gpr, dpVal, u₁.gpr, ← BitVec.ofNat_add,
    show 4194304 + K.J = TCombCfg.hctr K.J 1 by rw [TCombCfg.hctr, Nat.add_comm, Nat.mul_one]]
  exact ofNat_sub_beq hv ht

/-- Round `i`'s top comb (`r11 = J + 2²² i`): its signed entry loaded into `P`
in round `1`, else added to `[z]P`, exact where `g` makes it so. -/
theorem topSS_ok (h : STop K C P tbl hb w') (hC : Law C) {g : Prop} {s₀ s : State}
    {base T : Addr} {B i : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) (hi : i < 2)
    (ab : ABase K C (tbl.take K.J) base T B hb 2 s₀ (TCombCfg.hctr K.J i) s) (top : TIn K C tbl base T B hb w' s)
    (hacc : i = 0 → PLt K C base s.mem K.P ∧ ZLt K C base s.mem ∧ (g → AccAt K C base s (zmul z P)))
    (safe : i = 0 → g → zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P) :
    WP isa (K.topSS hb w') s fun t =>
      SSInv K C P tbl base T B hb w' s₀ g ((if i = 1 then 0 else z) + gPart B (sTs K.w K.J w') i K.J)
        (TCombCfg.hctr K.J i) t := by
  apply WP.of_syms
  unfold TCombCfg.topSS
  rw [h.topOff]
  obtain hh := h.cfg
  have hJ8 := hh.J8
  have hl : tbl.length = K.J + 1 := by rw [h.rows.len, sSpec_length]
  obtain hP := h.rows.onP
  obtain hww := h.ww
  obtain hw2 := h.top.w2
  obtain hkM : 2 ^ (w' - 1) * 2 ^ (K.w - w') = 2 ^ (K.w - 1) := by
    rw [← Nat.pow_add]; congr 1; change 2 ≤ w' at hw2; omega_using [hww, hw2]
  obtain hfr : ∀ j < K.J, (tbl.getD j []).length = 2 ^ (w' - 1) * 2 ^ (K.w - w') := fun j hj => by
    rw [hkM]
    have := h.rows.lenR j (by rw [sSpec_length]; omega_using [hj])
    rwa [sSpec_lo hj] at this
  obtain htop : (tbl.getD K.J []).length = 2 ^ (w' - 1) := by
    have := h.rows.lenR K.J (by rw [sSpec_length]; omega_using [])
    rwa [sSpec_top] at this
  obtain hw : tableWords (K.topK w') C (topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl) = tableWords K C tbl :=
    topTbl_words _ _ _ _ _ _ tbl hl hfr
  refine WP.seq (WP.mono_syms (hentryT_ok (K.topK w') h.top hC (F := topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl)
    (J' := K.J * 2 ^ (K.w - w') + 1) (j := K.J * 2 ^ (K.w - w')) (c := K.J) top hi (show K.J < K.J + 1 by omega_using [])
    ab.r11 (by exact hJ8) hdw (by rw [hw]; exact top.table) (topTbl_length _ _ _ _ hl)
    (topTbl_rows _ _ _ _ hl hfr htop) (by omega_using []) h.off (by rw [hw]; exact hdw)
    (top_entryJ h.rows hww (2 ^ (K.w - w')) B i)) fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J i) := by rw [kv.gpr .r11 (by decide), ab.r11]
  obtain abv := ab.next hh hd (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob,
    VG.Proof.Mont.Arm.clob])) ov gv syv
  obtain Tv := top.keep h hdw kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K s.mem base K.P := PV.of_words fun x hx => pk x (by
    change x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain qv : QAt K C base v (zmul (gDig B (K.J * K.w) w' i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain ezv : wordsVal v.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n := pk _ (by
    change K.O.z ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z]; simp)
  obtain hs10 := hh.st10
  obtain hv32 : TCombCfg.hctr K.J i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hJ8, hi]
  obtain ht32 : TCombCfg.hctr K.J 1 < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hJ8]
  refine WP.seq (WP.mono_syms (topFirst_ok K hh.encJ hv32 ht32 gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain abw := abv.next hh hd (kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
    (by rw [mw]; exact Unch.refl _ _ _) (by rw [kw.keep.gpr .r11 (by decide), gv]) syw
  obtain Tw := Tv.keep h hdw kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (gDig B (K.J * K.w) w' i) P) := QAt.congr (s := v) (ewv _) qv
  rw [gPart_topS]
  by_cases hf : i = 1
  · subst hf
    apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true rfl])
    · intro _
      refine WP.mono_syms (accLoad_ok hh abw.inp.scr qw) fun a ⟨ka, ua, qa, la, za, ja⟩ sya _ =>
        ⟨abw.next hh hd (ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) ua
          (by rw [ka.gpr .r11 (by decide)]; exact abw.r11) sya,
          Tw.keep h hdw ka (by decide) ua sya, la, za, fun _ => ?_, qw.1.1.congr qa⟩
      simp only [↓reduceIte, Int.zero_add]
      exact ja
    · intro e; cases e
  · obtain hi0 : i = 0 := by omega_using [hi, hf]
    apply WP.ite false (by
      change some w.z = some false
      rw [zw, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hf, hJ8, hi])])
    · intro e; cases e
    · intro _
      obtain ⟨lp, lz, ja⟩ := hacc hi0
      obtain epw : PV K w.mem base K.P = PV K s.mem base K.P := (ewv _).trans epv
      obtain ezw : wordsVal w.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n := by rw [mw, ezv]
      refine WP.mono_syms (accAddA_ok hh hC abw.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        (lp.congr epw) (lz.congr ezw) (fun hg => (ja hg).congr epw ezw) qw (safe hi0))
        fun a ⟨ka, ua, _, qa, la, za, jaa⟩ sya _ =>
        ⟨abw.next hh hd (ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) ua
          (by rw [ka.gpr .r11 (by decide)]; exact abw.r11) sya,
          Tw.keep h hdw ka (by decide) ua sya, la, za, fun hg => ?_, qw.1.1.congr qa⟩
      rw [ite_eq_right hf, ← hC.add_zmul hP]
      exact jaa hg


/-! ## The rounds -/

/-- Before round `k - 1`: the inputs, at comb `J`, and for round `0`, `P` at
`[2 r₁]P` for round `1`'s digits `r₁`; after round `0`, `P` at all of them. -/
def SSR (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb w' : Nat) (s₀ : State) (g : Prop) (k : Nat) (s : State) : Prop :=
  if k = 0 then SSInv K C P tbl base T B hb w' s₀ g
    (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 0) (TCombCfg.hctr 0 0) s
  else ABase K C (tbl.take K.J) base T B hb 2 s₀ (TCombCfg.hctr K.J (k - 1)) s ∧ TIn K C tbl base T B hb w' s ∧
    (k = 1 → PLt K C base s.mem K.P ∧ ZLt K C base s.mem ∧
      (g → AccAt K C base s (zmul (2 * gPart B (sTs K.w K.J w') 1 0) P)))

/-- Round `k - 1`, and the doubling and counter for the next. -/
theorem roundSS_ok (h : STop K C P tbl hb w') (hC : Law C) {f : CombForm} (hf : f = .m3 → AM3 C) {g : Prop} {s₀ : State}
    {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ 2)
    (safeT : k = 1 → g → zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ .infinity ∧
      zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ zmul (gDig B (K.J * K.w) w' 0) P)
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → g →
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        .infinity ∧
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        zmul (hDig B K.w 2 (j - 1) (k - 1)) P)
    {s : State} (I : SSR K C P tbl base T B hb w' s₀ g k s) :
    WP isa (K.roundSS hb w' f) s fun t =>
      SSR K C P tbl base T B hb w' s₀ g (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundSS
  obtain hh := h.cfg
  have hs10 := hh.st10
  have hJ8 := hh.J8
  have hJ2 := hh.J2
  obtain hP := h.rows.onP
  rw [SSR, ite_eq_right (by omega_using [h1])] at I
  obtain ⟨ab, top, hacc⟩ := I
  refine WP.seq (WP.mono_syms (topSS_ok h hC (z := 2 * gPart B (sTs K.w K.J w') 1 0) (i := k - 1) hd hdw
    (by omega_using [h1, h2]) ab top (fun e => hacc (by omega_using [e, h1]))
    (fun e => by rw [e]; exact safeT (by omega_using [e, h1]))) fun s₁ I₁ sy₁ => ?_)
  refine WP.seq (WP.mono_syms (loopSS_ok h hC hd hdw (i := k - 1) (by omega_using [h1, h2]) safe I₁)
    fun s₂ I₂ sy₂ => ?_)
  have tc : WP isa (.block [testCounter]) s₂ fun s₃ =>
      Fupd s₂ s₃ ∧ s₃.z = decide (TCombCfg.hctr 0 (k - 1) = 0) :=
    wp_testCounter (by unfold TCombCfg.hctr; omega_using [h2]) I₂.ab.r11 fun s₃ f₃ z₃ => WP.block_nil ⟨f₃, z₃⟩
  refine WP.seq (WP.mono_syms tc fun s₃ ⟨f₃, z₃⟩ sy₃ => ?_)
  obtain I₃ : SSInv K C P tbl base T B hb w' s₀ g
      ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) 0)
      (TCombCfg.hctr 0 (k - 1)) s₃ :=
    ⟨I₂.ab.next hh hd (f₃.rest _) (by rw [f₃.mem]; exact Unch.refl _ _ _)
      (by rw [f₃.gpr]; exact I₂.ab.r11) sy₃,
      I₂.top.keep h hdw (f₃.rest []) (by decide) (by rw [f₃.mem]; exact Unch.refl _ _ _) sy₃,
      I₂.lp.congr (p' := K.P) (by rw [f₃.mem]), I₂.lz.congr (by rw [f₃.mem]),
      fun hg => (I₂.acc hg).congr (by rw [f₃.mem]) (by rw [f₃.mem]),
      I₂.lq.congr (p' := K.Q) (by rw [f₃.mem])⟩
  by_cases hk : k - 1 = 0
  · apply WP.ite true (by
      change some s₃.z = some true
      rw [z₃, decide_eq_true (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro _
      refine WP.block_nil fun _ => ⟨?_, by rw [z₃, decide_eq_true hk, decide_eq_true (by
        unfold TCombCfg.hctr; omega_using [hk])]⟩
      rw [SSR, ite_eq_left hk]
      rw [hk, show TCombCfg.hctr 0 0 = 0 from rfl, ite_eq_right (by decide)] at I₃
      exact I₃
    · intro e; cases e
  · obtain hk1 : k - 1 = 1 := by omega_using [hk, h2]
    apply WP.ite false (by
      change some s₃.z = some false
      rw [z₃, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro e; cases e
    · intro _
      rw [ite_eq_left hk1, Int.zero_add, hk1] at I₃
      refine WP.seq (WP.mono_syms (accDblOf_ok hh hC hf I₃.ab.inp (hC.onCurve_zmul hP _) I₃.lp I₃.lz I₃.acc
        I₃.lq) fun s₄ ⟨k₄, u₄, _, q₄, l₄, z₄, j₄⟩ sy₄ => ?_)
      obtain ab₄ := I₃.ab.next hh hd (k₄.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) u₄
        (by rw [k₄.gpr .r11 (by decide)]; exact I₃.ab.r11) sy₄
      obtain T₄ := I₃.top.keep h hdw k₄ (by decide) u₄ sy₄
      refine WP.mono_syms (nextRound_ok K (i := 1) (by decide) (by decide) hJ8
        (by omega_using [hJ2]) hh.encJ ab₄.r11) fun t ⟨gt, zt, kt⟩ syt _ => ⟨?_, ?_⟩
      · rw [SSR, ite_eq_right hk, hk1]
        refine ⟨ab₄.next hh hd (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
          (by rw [kt.mem]; exact Unch.refl _ _ _) gt syt,
          T₄.keep h hdw kt.keep (by decide) (by rw [kt.mem]; exact Unch.refl _ _ _) syt,
          fun _ => ⟨?_, z₄.congr (by rw [kt.mem]), fun hg => ?_⟩⟩
        · exact l₄.congr (p' := K.P) (by rw [kt.mem])
        · rw [Int.two_mul, ← hC.add_zmul hP]
          exact (j₄ hg).congr (by rw [kt.mem]) (by rw [kt.mem])
      · rw [zt, decide_eq_false hk]


/-! ## The comb -/

/-- The scalars whose `[k]G` the comb gives: its last addition is of distinct points. -/
def SGoodS (C : Curve) (B w J w' : Nat) : Prop :=
  ¬ (C.n : Int) ∣ ((2 * gPart B (sTs w J w') 1 0 + gPart B (sTs w J w') 0 0) - 2 * gDig B 0 w 0)

private theorem b3_ne' {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f with
  | m3 => exact absurd rfl h
  | m0 => rfl
  | gen => rfl

/-- The signed comb of two rounds with one accumulator and a narrower top comb: `R`'s words reduced,
and `R` `jtoh` of a Jacobian triple of `[z]P`, for all its digits `z`, for the scalars `SGoodS` holds of,
from the `N = 2 (w J + w')` bits of `B` at `hb`, with only the registers of `powClob` and the memory
of `writes` changed. -/
theorem combSS_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' : Nat}
    (hT : STop K C P tbl hb w') (hC : Law C) (hS : HSafe2A C)
    (hfm : CombForm.ofA C.p C.a = .m3 → AM3 C) (hN : 2 ^ (2 * (K.w * K.J + w')) < 2 * C.n)
    {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < 2 * (K.w * K.J + w'), s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combSS hb w' (CombForm.ofA C.p C.a) bm) s fun t =>
      Rest powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (SGoodS C B K.w K.J w' → OAt K C base t K.L.R
        (zmul (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 0) P)) := by
  apply WP.of_syms
  unfold TCombCfg.combSS
  obtain h := hT.cfg
  have htl : tbl.length = K.J + 1 := by rw [hT.rows.len, sSpec_length]
  obtain htw := tableWords_take K C (tbl := tbl) htl
  obtain ht' : TableMem s T (tableWords K C (tbl.take K.J)) := by rw [htw] at ht; exact TableMem.append_left ht
  obtain hd' : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩ :=
    hd.sub_left (Region.sub_prefix (by rw [htw, List.length_append]; omega_using []))
  have hk3 := h.layout.n3
  have hk6 := h.layout.n6
  obtain hl := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have hbE := h.bitsEnd
  have hJ2 := h.J2
  obtain hP := hT.rows.onP
  obtain h2 := hT.rows.dbl
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  obtain setup : WP isa (.block (ladderSetup K.L ++ K.formSetup (CombForm.ofA C.p C.a) bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))]))
      s fun u' =>
      Rest [.r4, .r11] s u' ∧ Unch base (writes K) s.mem u'.mem ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
          (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p ∧
        u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J 1) := by
    rw [List.append_assoc]
    refine VG.Proof.X25519.Arm.WP.append (ladderSetup_ok hs hk3 hk6 h.layout.point) fun u ⟨ku, ou, cp⟩ => ?_
    refine VG.Proof.X25519.Arm.WP.append (formSetup_ok K h.layout (hs.of_rest ku (by decide)) _ bmlt)
      fun u₂ ⟨k₂, ob, bv, bm'⟩ => ?_
    obtain ou₂ : Unch base [(Impl.Weierstrass.Point.oAt K.L.M.n, 4096 - Impl.Weierstrass.Point.oAt K.L.M.n)]
        s.mem u₂.mem :=
      (ou.trans ob.unch).cover fun w hw' => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega_using [hl], by dsimp only; omega_using [hl]⟩
    obtain ua : wordsVal u₂.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n =
        C.a * 2 ^ (64 * K.L.M.n) % C.p := by
      rw [ob.wordsVal (.inl (by omega_using [hl])) (by omega_using [hl]), cp.2.2.2.1, coeffA]
    obtain ub : wordsVal u₂.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
        (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
      by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [bv hf3, hbm, hf3]; rfl
      · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_ne' hf3]
    exact wp_mov (op2_imm (by decide)) fun u₁ uu₁ => wp_dp (op2_imm h.encJ) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((k₂.mono (by simp)).trans ((uu₁.rest (by simp)).trans (uu.rest (by simp)))),
        by rw [uu.mem, uu₁.mem]; exact ou₂.mono fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; simp [writes],
        by rw [uu.mem, uu₁.mem]; exact ua,
        by rw [uu.mem, uu₁.mem]; exact ub,
        by rw [uu.gpr, dpVal, uu₁.gpr, ← BitVec.ofNat_add, TCombCfg.hctr, Nat.add_comm, Nat.mul_one]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ou', ua, ub, gu'⟩ syu' => ?_)
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) h.layout.bounded) (Nat.le_refl _)
  obtain zero' : wordsVal u'.mem base K.zero K.L.M.n = 0 := by
    rw [ou'.wordsVal (by
      intro r hr
      simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h.layout.zeroApart _ (by simp)
      · exact h.layout.zeroApart _ (by simp)
      · exact h.layout.zeroApart _ (by simp)
      · exact (h.layout.negApart K.zero (by simp)).symm
      · exact .inl zlo) (by omega_using [hl, zlo]), zero]
  obtain tu : TIn K C tbl base T B hb w' u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, zero', fun q hq => ?_, ua, ub⟩
    obtain hww := hT.ww
    obtain hbt := hT.top.bitsEnd
    change q < w' * 2 * (K.J + 1) at hq
    obtain e1 : 2 * (K.J * (K.w - w')) + q < 2 * (K.w * K.J + w') := by
      have hA : K.J * (K.w - w') + K.J * w' = K.J * K.w := by rw [← Nat.mul_add, Nat.sub_add_cancel hww]
      have hB : w' * 2 * (K.J + 1) = 2 * (K.J * w') + 2 * w' := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w' 2,
        Nat.mul_assoc, Nat.mul_comm w' K.J]
      rw [Nat.mul_comm K.w K.J]; omega_using [hq, hA, hB]
    rw [ou'.byte (fun w hw' => by
        rcases hT.top.bitsApart w hw' with e | e
        · exact .inl (by change hb + 2 * K.J * (K.w - w') + w' * 2 * (K.J + 1) ≤ w.1 at e; omega_using [e, hq])
        · exact .inr (by omega_using [e])) (by
          change hb + 2 * K.J * (K.w - w') + w' * 2 * (K.J + 1) ≤ 4096 at hbt; omega_using [hbt, hq]),
      show hb + 2 * K.J * (K.w - w') + q = hb + (2 * (K.J * (K.w - w')) + q) by rw [Nat.mul_assoc]; omega_using [],
      bits _ e1, Nat.testBit_shiftRight]
  obtain iu : HCurveInputs K C (tbl.take K.J) base T B hb 2 u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ht'.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd'),
      by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou'.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact (h.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [hl, zlo]), zero]
    · intro q hq
      rw [ou'.byte (fun w hw' => by
          rcases h.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]),
        bits q (by
          change q < K.w * 2 * K.J at hq; rw [Nat.mul_comm K.w 2, Nat.mul_assoc] at hq
          omega_using [hq])]
    · exact ua
    · exact ub
  -- The additions' safety, from `HambShort.lean`.
  obtain hts := sTs_teeth (w := K.w) (J := K.J) (w' := w') hw1 (by have := hT.top.w2; change 2 ≤ w' at this; omega_using [this])
  obtain hsum : 2 ^ ((sTs K.w K.J w').sum + (sTs K.w K.J w').sum) < 2 * C.n := by
    rw [sTs_sum, show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []]; exact hN
  obtain hlen : (sTs K.w K.J w').length = K.J + 1 := sTs_length _ _ _
  obtain safeT : 1 = 1 → SGoodS C B K.w K.J w' →
      zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ .infinity ∧
      zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ zmul (gDig B (K.J * K.w) w' 0) P := fun _ _ => by
    obtain ⟨r0, r0d⟩ := gamb_r0 (B := B) hts hts (by omega_using [hlen]) (.inl rfl) hsum hS.odd
      (j := K.J + 1) (by omega_using []) (by omega_using [hlen])
    rw [show K.J + 1 = (sTs K.w K.J w').length from hlen.symm, gPart_top, Int.add_zero] at r0 r0d
    refine ⟨zmul_ne_inf_ofA hC hP h2 hS r0, zmul_ne_ofA hC hP h2 hS ?_⟩
    obtain d := r0d (by omega_using [hlen, hJ2])
    rwa [hlen, Nat.add_sub_cancel, sTs_start (Nat.le_refl _), sTs_top] at d
  obtain safe : ∀ k, 1 ≤ k → k ≤ 2 → ∀ j, 1 ≤ j → j ≤ K.J → SGoodS C B K.w K.J w' →
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        .infinity ∧
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        zmul (hDig B K.w 2 (j - 1) (k - 1)) P := by
    intro k k1 k2 j j1 j2 hg
    obtain eS : gDig B (gStart (sTs K.w K.J w') (j - 1)) ((sTs K.w K.J w').getD (j - 1) 0) (k - 1) =
        hDig B K.w 2 (j - 1) (k - 1) := by
      rw [sTs_start (by omega_using [j2]), sTs_lo (by omega_using [j1, j2]), hDig_g]
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [k1, k2]
    · rw [ite_eq_right (by decide)]
      obtain ⟨r0, r0d⟩ := gamb_r0 (B := B) hts hts (by omega_using [hlen]) (.inl rfl) hsum hS.odd j1
        (by omega_using [hlen, j2])
      refine ⟨zmul_ne_inf_ofA hC hP h2 hS r0, zmul_ne_ofA hC hP h2 hS ?_⟩
      rw [← eS]
      by_cases hj : 2 ≤ j
      · exact r0d hj
      · obtain rfl : j = 1 := by omega_using [hj, j1]
        rw [Nat.sub_self, gStart_zero, gamb_last (B := B) (ts0 := sTs K.w K.J w') (ts1 := sTs K.w K.J w')
          (by omega_using [hlen])]
        obtain e0 : (sTs K.w K.J w').getD 0 0 = K.w := sTs_lo (by omega_using [hJ2])
        rw [e0]
        exact hg
    · rw [ite_eq_left rfl, Int.zero_add]
      obtain ⟨r1, r1d⟩ := gamb_r1 (B := B) hts (Nat.le_refl _) hsum j1 (by omega_using [hlen, j2])
      rw [← eS]
      exact ⟨zmul_ne_inf_ofA hC hP h2 hS r1, zmul_ne_ofA hC hP h2 hS r1d⟩
  obtain I₀ : SSR K C P tbl base T B hb w' s (SGoodS C B K.w K.J w') 2 u' := by
    rw [SSR, ite_eq_right (by decide)]
    exact ⟨⟨iu, gu', ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]), ou'⟩, tu, fun e => absurd e (by decide)⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := SSR K C P tbl base T B hb w' s (SGoodS C B K.w K.J w'))
    (fun k t h1 h2 I => roundSS_ok hT hC hfm hd' hd h1 h2 (fun e hg => by rw [e] at h1; exact safeT rfl hg)
      (safe k h1 h2) I) (fun t I => I) (by decide) I₀)
    fun v I sv => ?_)
  rw [SSR, ite_eq_left rfl] at I
  refine WP.seq (WP.mono_syms (accToh_ok h hC I.ab.inp I.lp I.lz I.acc I.lq)
    fun w ⟨kw, uw, lw, jw⟩ sw => ?_)
  obtain iw := h.keep I.ab.inp hd' kw (by decide) uw sw
  refine WP.mono (copy4_ok h.layout h.qBase iw.scr .r .p) fun t ⟨kt, ut, ct⟩ _ =>
    ⟨I.ab.keep.trans ((kw.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))),
      (I.ab.unch.trans ((unch_lw uw ut).cover h.layout.loop_cover)).cover fun r hr => ⟨r, by
        simpa only [List.mem_append, or_self] using hr, Nat.le_refl _, Nat.le_refl _⟩,
      lw.congr (p' := K.P) (ct .r), fun hg => OAt.congr (p' := K.P) (ct .r) (jw hg)⟩


end

end VG.Proof.Weierstrass.Arm.TCombSS
