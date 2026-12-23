module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Contracts
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Bits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.YHint
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.YBits
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Contracts
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Bits
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend

/-!
# ML-DSA on x86-64: sums, rounding and hints with AVX-512

Most of the code does the same to each doubleword of its registers, whatever
the others hold: `eval` runs it on the values of one doubleword of each
register (`eval_ok`). A loop over a polynomial (`zloop`) loads, evaluates and
stores sixteen coefficients at a time; what each function computes of a
coefficient is then a fact about one value.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Round.Avx512

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round.Avx512
open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zb zadd)
open VG.Impl.MlDsa.X86_64.Arith (yepi)
open VG.Impl.MlKem.X86_64 (rcxLoop yconst at_)
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.X86_64.Arith.Avx512
open VG.Proof.MlKem.X86_64 (Keep ifp ifn add_ofNat_zero sx_ofNat wp_countdown writesIn writesOnly_of WP.keep gprPreserved_of)
open VG.Proof.MlDsa (coeffAt)

/-! ## Code that does the same to every doubleword -/

/-- `vpmaddwd` on a doubleword. -/
def mwD (a b : BitVec 32) : BitVec 32 :=
  mulWordsSigned (a.extractLsb' 0 16) (b.extractLsb' 0 16) + mulWordsSigned (a.extractLsb' 16 16) (b.extractLsb' 16 16)

/-- `vpmullw` on a doubleword. -/
def mlD (a b : BitVec 32) : BitVec 32 :=
  (mulWordsSigned (a.extractLsb' 16 16) (b.extractLsb' 16 16)).extractLsb' 0 16 ++
    (mulWordsSigned (a.extractLsb' 0 16) (b.extractLsb' 0 16)).extractLsb' 0 16

/-- `vpminud` on a doubleword. -/
def minD (a b : BitVec 32) : BitVec 32 := if a.ult b then a else b

/-- What an operation does to a doubleword. -/
def binD : ZBinOp → Option (BitVec 32 → BitVec 32 → BitVec 32)
  | .vpaddd => some (· + ·)
  | .vpsubd => some (· - ·)
  | .vpminud => some minD
  | .vpandq => some (· &&& ·)
  | .vpxord => some (· ^^^ ·)
  | .vpmulld => some (· * ·)
  | .vpmaddwd => some mwD
  | .vpmullw => some mlD
  | _ => none

/-- What a shift does to a doubleword. -/
def shD (n : Nat) : ZShiftOp → Option (BitVec 32 → BitVec 32)
  | .vpslld => some (· <<< n)
  | .vpsrld => some (· >>> n)
  | .vpsrad => some (·.sshiftRight n)
  | _ => none

/-- The register an instruction writes, and what it writes to a doubleword of it, from those of the registers. -/
def op : Instr → Option (XReg × ((XReg → BitVec 32) → BitVec 32))
  | .zop (.zbin o d a b) => (binD o).map fun f => (d, fun x => f (x a) (x b))
  | .zop (.vshift o d a n) => if n.toNat < 32 then (shD n.toNat o).map fun f => (d, fun x => f (x a)) else none
  | _ => none

/-- The registers of one doubleword after `is`. -/
def eval : List Instr → (XReg → BitVec 32) → XReg → BitVec 32
  | [], x => x
  | i :: is, x => match op i with
    | some (d, f) => eval is fun r => if r = d then f x else x r
    | none => x

/-- The registers `is` writes, and that it is such code. -/
def dsts (is : List Instr) : List XReg := is.filterMap fun i => (op i).map (·.1)
def ops (is : List Instr) : Bool := is.all fun i => (op i).isSome

theorem word_lo (x : BitVec 128) (i : Nat) : word x (2 * i) = (dword x i).extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [word, dword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    decide_eq_true (show 0 + j < 32 by omega_using [hj])]
  exact congrArg _ (by omega_using [])

theorem word_hi (x : BitVec 128) (i : Nat) : word x (2 * i + 1) = (dword x i).extractLsb' 16 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [word, dword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    decide_eq_true (show 16 + j < 32 by omega_using [hj])]
  exact congrArg _ (by omega_using [])

theorem binD_ok {o : ZBinOp} {f : BitVec 32 → BitVec 32 → BitVec 32} (h : binD o = some f) (a b : BitVec 128) {i : Nat}
    (hi : i < 4) : dword (o.sse.eval a b) i = f (dword a i) (dword b i) := by
  cases o <;> simp only [binD, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact dword_paddd _ _ hi
  · exact dword_pxor _ _ _
  · exact dword_pand _ _ _
  · exact dword_pmulld _ _ hi
  · exact VG.Proof.MlDsa.X86_64.Arith.dword_psubd _ _ hi
  · exact VG.Proof.MlDsa.X86_64.Arith.Lazy.dword_pminud _ _ hi
  · rw [VG.Proof.MlDsa.X86_64.Sample.dword_words', show ZBinOp.vpmullw.sse = .pmullw from rfl, word_pmullw _ _ (by omega_using [hi]),
      word_pmullw _ _ (by omega_using [hi]), word_lo, word_lo, word_hi, word_hi]; rfl
  · rw [show ZBinOp.vpmaddwd.sse = .pmaddwd from rfl, VG.Proof.MlKem.X86_64.dword_pmaddwd _ _ hi, word_lo, word_lo, word_hi, word_hi]; rfl

theorem shD_ok {n : BitVec 8} (hn : n.toNat < 32) {o : ZShiftOp} {f : BitVec 32 → BitVec 32} (h : shD n.toNat o = some f)
    (a : BitVec 128) {i : Nat} (hi : i < 4) : dword (o.sse.eval a n) i = f (dword a i) := by
  cases o <;> simp only [shD, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact dword_pslld _ _ hn hi
  · exact dword_psrld _ _ hn hi
  · refine (VG.Proof.MlDsa.X86_64.Arith.dword_psrad _ _ hi).trans ?_
    rw [Nat.min_eq_left (Nat.le_of_lt hn)]

theorem op_ok {i : Instr} {d : XReg} {f : (XReg → BitVec 32) → BitVec 32} (h : op i = some (d, f)) (s : State) :
    ∃ o, i = .zop o ∧ DUpd s (o.exec s) d fun e => f fun r => s.zdword r e := by
  unfold op at h
  split at h
  · obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨_, rfl, (upd_bin ..).congr fun e _ => binD_ok hg _ _ (mod4_lt e)⟩
  · split at h
    · rename_i hn
      obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact ⟨_, rfl, (DUpd.setZ s _ fun l => ZShiftOp.sse _ |>.eval (s.zlane _ l) _).congr fun e _ => shD_ok hn hg _ (mod4_lt e)⟩
    · cases h
  · cases h

theorem eval_ok : ∀ {is : List Instr}, ops is = true → ∀ s : State, WP isa (.block is) s fun s' =>
    Same (dsts is) s s' ∧ ∀ e < 16, ∀ r, s'.zdword r e = eval is (fun r => s.zdword r e) r
  | [], _, s => WP.block_nil ⟨⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
  | i :: is, h, s => by
    simp only [ops, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨d, f⟩, hi⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨o, rfl, u⟩ := op_ok hi s
    refine wp_zop u fun s1 u1 => WP.mono (eval_ok (is := is) h.2 s1) fun s2 ⟨a, v⟩ => ⟨?_, fun e he r => ?_⟩
    · rw [dsts, List.filterMap_cons, hi]
      exact (u1.same.trans a).mono fun _ h => h
    · rw [v e he r, eval, hi]
      dsimp only
      refine congrArg (fun x => eval is x r) (funext fun r' => ?_)
      split
      · rename_i e'; subst e'; exact u1.val e he
      · rename_i e'; exact u1.other r' e' e he

/-! ## A loop over a polynomial -/

/-- Loads of sixteen coefficients each, a store of sixteen if there is an output, and the pointers to the next ones. -/
def lds (L : List (XReg × Reg)) : List Instr := L.map fun l => zld l.1 l.2
def sto (o : Option (Reg × XReg)) : List Instr := (o.map fun w => zst w.1 w.2).toList
def adds (ps : List Reg) : List Instr := ps.map fun p => zadd p 1

/-- The registers of one doubleword after `lds L`, where the coefficients are those at `k`. -/
def ldv (m : Mem) (p : Reg → Addr) (k : Nat) : List (XReg × Reg) → (XReg → BitVec 32) → XReg → BitVec 32
  | [], x => x
  | l :: L, x => ldv m p k L fun r => if r = l.1 then coeffAt m (p l.2) k else x r

theorem ea_at0 (s : State) (r : Reg) : s.ea (at_ r 0) = s.gpr r := by rw [VG.Proof.MlKem.X86_64.ea_at, add_ofNat_zero]

theorem zld_ok {s : State} {a : Addr} {d : XReg} {r : Reg} {j : Nat} (hj : j < 16) (hm : s.gpr r = coeffAddr a (16 * j))
    (hr : pR a ∈ s.rd ++ s.wr) : WP isa (.block [zld d r]) s fun s' => DUpd s s' d fun e => coeffAt s.mem a (16 * j + e) :=
  zload_ok hj (by rw [ea_at0, hm]) hr

theorem lds_ok {p : Reg → Addr} {j : Nat} (hj : j < 16) : ∀ {L : List (XReg × Reg)} {s : State},
    (∀ l ∈ L, s.gpr l.2 = coeffAddr (p l.2) (16 * j) ∧ pR (p l.2) ∈ s.rd ++ s.wr) →
    WP isa (.block (lds L)) s fun s' => Same (L.map (·.1)) s s' ∧
      ∀ e < 16, ∀ r, s'.zdword r e = ldv s.mem p (16 * j + e) L (fun r => s.zdword r e) r
  | [], s, _ => WP.block_nil ⟨⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
  | l :: L, s, h => by
    rw [show lds (l :: L) = [zld l.1 l.2] ++ lds L from rfl, WP.block_append_iff]
    refine WP.mono (zld_ok hj (h l List.mem_cons_self).1 (h l List.mem_cons_self).2) fun s1 u => ?_
    refine WP.mono (lds_ok (p := p) hj fun l' hl => by rw [u.gpr, u.rd, u.wr]; exact h l' (List.mem_cons_of_mem _ hl)) fun s2 ⟨a, v⟩ =>
      ⟨u.same.trans a, fun e he r => ?_⟩
    rw [v e he r, u.mem, ldv]
    refine congrArg (fun x => ldv s.mem p (16 * j + e) L x r) (funext fun r' => ?_)
    split
    · rename_i e'; subst e'; exact u.val e he
    · rename_i e'; exact u.other r' e' e he

theorem adds_ok : ∀ {ps : List Reg}, ps.Nodup → ∀ s : State, WP isa (.block (adds ps)) s fun s' =>
    (∀ p ∈ ps, s'.gpr p = s.gpr p + BitVec.ofNat 64 64) ∧ Keep ps s s' ∧ s'.mem = s.mem ∧ ∀ r e, s'.zdword r e = s.zdword r e
  | [], _, s => WP.block_nil ⟨fun _ h => (List.not_mem_nil h).elim, Keep.refl _ _, rfl, fun _ _ => rfl⟩
  | p :: ps, h, s => by
    rw [List.nodup_cons] at h
    rw [show adds (p :: ps) = [zadd p 1] ++ adds ps from rfl, WP.block_append_iff]
    refine WP.mono (zadd_ok s p (k := 1) (by decide)) fun s1 o => WP.mono (adds_ok h.2 s1) fun s2 ⟨a, k, m, z⟩ =>
      ⟨fun p' hp => ?_, o.keep.trans k, m.trans o.mem, fun r e => (z r e).trans (o.zd r e)⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [k.gpr h.1, o.val]
    · rw [a p' hp, o.keep.gpr (by intro e; rw [List.mem_singleton] at e; subst e; exact h.1 (by assumption))]

theorem ldv_congr {m m' : Mem} {p : Reg → Addr} {k : Nat} : ∀ {L : List (XReg × Reg)},
    (∀ l ∈ L, coeffAt m (p l.2) k = coeffAt m' (p l.2) k) → ∀ x, ldv m p k L x = ldv m' p k L x
  | [], _, _ => rfl
  | l :: L, h, x => by
    rw [ldv, ldv, h l List.mem_cons_self]; exact ldv_congr (fun l' h' => h l' (List.mem_cons_of_mem _ h')) _

/-- After `i` iterations from `s₀`: the pointers, the coefficients stored, which are `v`'s, and in each doubleword `K`. -/
structure LInv (s₀ : State) (ps : List Reg) (o : Option (Reg × XReg)) (v : Nat → BitVec 32)
    (K : Nat → Nat → (XReg → BitVec 32) → Prop) (i : Nat) (s : State) : Prop where
  ptr : ∀ p ∈ ps, s.gpr p = coeffAddr (s₀.gpr p) (16 * i)
  keep : Keep (.rcx :: ps) s₀ s
  frame : Frame (o.map fun w => pR (s₀.gpr w.1)).toList s₀.mem s.mem
  coeff : ∀ w ∈ o, ∀ k < 256, coeffAt s.mem (s₀.gpr w.1) k = if k < 16 * i then v k else coeffAt s₀.mem (s₀.gpr w.1) k
  regs : ∀ e < 16, K i e fun r => s.zdword r e

section
variable {s₀ : State} {L : List (XReg × Reg)} {ps : List Reg} {o : Option (Reg × XReg)} {is : List Instr} {v : Nat → BitVec 32}
  {K : Nat → Nat → (XReg → BitVec 32) → Prop}

theorem sto_ok {i : Nat} (hi : i < 16) {s : State} (hp : ∀ w ∈ o, s.gpr w.1 = coeffAddr (s₀.gpr w.1) (16 * i) ∧ pR (s₀.gpr w.1) ∈ s.wr)
    (hf : Frame (o.map fun w => pR (s₀.gpr w.1)).toList s₀.mem s.mem)
    (hc : ∀ w ∈ o, ∀ k < 256, coeffAt s.mem (s₀.gpr w.1) k = if k < 16 * i then v k else coeffAt s₀.mem (s₀.gpr w.1) k)
    (hv : ∀ w ∈ o, ∀ e < 16, s.zdword w.2 e = v (16 * i + e)) :
    WP isa (.block (sto o)) s fun s' => Keep [] s s' ∧ (∀ r e, s'.zdword r e = s.zdword r e) ∧
      Frame (o.map fun w => pR (s₀.gpr w.1)).toList s₀.mem s'.mem ∧
      ∀ w ∈ o, ∀ k < 256, coeffAt s'.mem (s₀.gpr w.1) k = if k < 16 * (i + 1) then v k else coeffAt s₀.mem (s₀.gpr w.1) k := by
  cases o with
  | none => exact WP.block_nil ⟨Keep.refl _ _, fun _ _ => rfl, hf, fun _ h => by cases h⟩
  | some w =>
    refine WP.mono (zstore_ok hi (by rw [ea_at0]; exact (hp w rfl).1) (hp w rfl).2) fun s' ⟨k, _, z, f, c⟩ =>
      ⟨k, z, hf.trans f, fun w' hw k hk => ?_⟩
    cases hw
    rw [c k hk, hc w rfl k hk]
    by_cases h : k / 16 = i
    · rw [ifp h, ifp (by omega_using [h]), hv w rfl _ (by omega_using [])]
      exact congrArg v (by omega_using [h])
    · rw [ifn h]
      by_cases h' : k < 16 * i
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h, h'])]

theorem zloop_ok (hps : ps.Nodup) (hcx : .rcx ∉ ps)
    (hL : ∀ l ∈ L, l.2 ∈ ps ∧ pR (s₀.gpr l.2) ∈ s₀.rd ++ s₀.wr ∧
      ∀ w ∈ o, l.2 = w.1 ∨ (pR (s₀.gpr l.2)).Disjoint (pR (s₀.gpr w.1)))
    (ho : ∀ w ∈ o, w.1 ∈ ps ∧ pR (s₀.gpr w.1) ∈ s₀.wr) (his : ops is = true)
    (h0 : ∀ e < 16, K 0 e fun r => s₀.zdword r e)
    (hs : ∀ i < 16, ∀ e < 16, ∀ x, K i e x → K (i + 1) e (eval is (ldv s₀.mem s₀.gpr (16 * i + e) L x)) ∧
      ∀ w ∈ o, eval is (ldv s₀.mem s₀.gpr (16 * i + e) L x) w.2 = v (16 * i + e)) :
    WP isa (rcxLoop 16 (lds L ++ (is ++ (sto o ++ adds ps)))) s₀ (LInv s₀ ps o v K 16) := by
  refine WP.seq (WP.mono (zcnt_ok s₀ .rcx (n := 16) (by decide)) fun s o1 => ?_)
  refine wp_countdown (by decide) (by decide) (LInv s₀ ps o v K) (fun i hi s hI hc => ?_) (fun _ h => h)
    ⟨fun p hp => ?_, o1.keep.mono (by simp), by rw [o1.mem]; exact Frame.refl _ _, fun _ _ k _ => by rw [o1.mem, ifn (by omega_using [])],
      fun e he => by rw [show (fun r => s.zdword r e) = fun r => s₀.zdword r e from funext fun r => o1.zd r e]; exact h0 e he⟩ o1.val
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
    refine WP.mono (lds_ok (p := s₀.gpr) hi fun l hl => ⟨hI.ptr _ (hL l hl).1, by
      rw [hI.keep.2.1, hI.keep.2.2]; exact (hL l hl).2.1⟩) fun s1 ⟨a1, v1⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (eval_ok his s1) fun s2 ⟨a2, v2⟩ => ?_
    have a12 := a1.trans a2
    have hm : ∀ e < 16, ∀ (x : XReg → BitVec 32), ldv s.mem s₀.gpr (16 * i + e) L x = ldv s₀.mem s₀.gpr (16 * i + e) L x := by
      intro e he
      have h1 : ∀ l ∈ L, coeffAt s.mem (s₀.gpr l.2) (16 * i + e) = coeffAt s₀.mem (s₀.gpr l.2) (16 * i + e) := fun l hl => by
        cases ho' : o with
        | none =>
          have := hI.frame; rw [ho'] at this
          exact coeffAt_frame this (by simp) (by rw [n_eq]; omega_using [hi, he])
        | some w =>
          rcases (hL l hl).2.2 w ho' with h | h
          · rw [h, hI.coeff w ho' _ (by omega_using [hi, he]), ifn (by omega_using [])]
          · have := hI.frame; rw [ho'] at this
            exact coeffAt_frame this (by simpa using h) (by rw [n_eq]; omega_using [hi, he])
      exact fun x => ldv_congr h1 x
    have hx : ∀ e < 16, (fun r => s2.zdword r e) = eval is (ldv s₀.mem s₀.gpr (16 * i + e) L fun r => s.zdword r e) := fun e he => by
      funext r
      rw [v2 e he r, show (fun r => s1.zdword r e) = _ from funext (v1 e he), hm e he]
    have hk := fun e he => hs i hi e he _ (hI.regs e he)
    rw [WP.block_append_iff]
    refine WP.mono (sto_ok (s₀ := s₀) (s := s2) (o := o) (v := v) hi (fun w hw => ⟨by rw [a12.gpr]; exact hI.ptr _ (ho w hw).1, by
        rw [a12.wr, hI.keep.2.2]; exact (ho w hw).2⟩) (by rw [a12.mem]; exact hI.frame)
      (by rw [a12.mem]; exact hI.coeff) (fun w hw e he => by
        rw [show s2.zdword w.2 e = (fun r => s2.zdword r e) w.2 from rfl, hx e he]; exact (hk e he).2 w hw)) fun s3 ⟨k3, z3, f3, c3⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (adds_ok hps s3) fun s4 ⟨p4, k4, m4, z4⟩ => WP.mono (zdec_ok s4 .rcx) fun s5 ⟨o5, hz⟩ => ?_
    have e4 : s4.gpr .rcx = s.gpr .rcx := by rw [k4.gpr hcx, k3.gpr (by simp), a12.gpr]
    refine ⟨⟨fun p hp => ?_, ?_, by rw [o5.mem, m4]; exact f3, by rw [o5.mem, m4]; exact c3, fun e he => ?_⟩, by rw [o5.val, e4], by rw [hz, e4]⟩
    · rw [o5.keep.gpr (by intro e; rw [List.mem_singleton] at e; subst e; exact hcx hp), p4 p hp, k3.gpr (by simp), a12.gpr, hI.ptr p hp]
      exact (coeffAddr_add _ _ 16).trans (congrArg _ (by omega_using []))
    · have k2 : Keep [] s s2 := ⟨fun r _ => by rw [a12.gpr], a12.rd, a12.wr⟩
      refine ((((hI.keep.trans k2).trans k3).trans k4).trans o5.keep).mono fun r hr => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with (((h | h) | h) | h) <;> first | exact h | exact h.elim | exact .inr h | exact .inl h
    · rw [show (fun r => s5.zdword r e) = fun r => s2.zdword r e from funext fun r => by rw [o5.zd, z4, z3], hx e he]
      exact (hk e he).1
  · rw [o1.keep.gpr (by intro e; rw [List.mem_singleton] at e; subst e; exact hcx hp), coeffAddr, Nat.mul_zero, BitVec.add_zero]

end

/-! ## Constants -/

/-- `rax`'s low doubleword to every doubleword of `r`. -/
def bcast (r : XReg) : List Instr := [.vop (.vmovq r .rax), .vop (.vpbroadcastd .l256 r r), .zop (.vpbroadcastq r r)]

theorem bcast_ok (r : XReg) (s : State) : WP isa (.block (bcast r)) s fun s' =>
    (∀ e < 16, s'.zdword r e = (s.gpr .rax).setWidth 32) ∧ Same [r] s s' := by
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩⟩⟩
  have hd : dword ((s.setV .l128 r ((0 : BitVec 64) ++ s.gpr .rax) 0).xmm r) 0 = (s.gpr .rax).setWidth 32 := by
    rw [RegUpd.xmm_setV, ifp rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
    simp [show i < 64 by omega_using [hi], hi]
  refine ⟨fun e he => ?_, fun r' hr' e he => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · rw [State.zdword, zlane_vpbroadcastq _ _ _ _ (by omega_using [he]), ifp rfl]
    simp only [VOp.exec]
    rw [RegUpd.xmm_setV, ifp rfl, hd]
    generalize (s.gpr .rax).setWidth 32 = v
    have h4 := mod4_lt e
    generalize e % 4 = d at h4
    rcases cases4 h4 with rfl | rfl | rfl | rfl
    · rw [show 0 = 2 * 0 from rfl, dword_lo, qword_app0, ← dword_lo, dword_ofDwords_0]
    · rw [show 1 = 2 * 0 + 1 from rfl, dword_hi, qword_app0, ← dword_hi, dword_ofDwords_1]
    · rw [show 2 = 2 * 1 from rfl, dword_lo, qword_app1, ← dword_lo, dword_ofDwords_0]
    · rw [show 3 = 2 * 1 + 1 from rfl, dword_hi, qword_app1, ← dword_hi, dword_ofDwords_1]
  · have hr : r' ≠ r := by simpa using hr'
    have hl : e / 4 < 4 := by omega_using [he]
    rw [State.zdword, zlane_vpbroadcastq _ _ _ _ hl, ifn hr]
    simp only [VOp.exec]
    rw [VG.Proof.MlKem.X86_64.S4.State.zlane_setV256 _ _ _ _ _ hl, ifn hr, State.zlane_setV128 _ _ _ _ _ hl, ifn hr]; rfl

theorem zconst_ok (r : XReg) (v : BitVec 32) (s : State) : WP isa (.block (zconst r v)) s fun s' =>
    (∀ e < 16, s'.zdword r e = v) ∧ (∀ r', r' ≠ r → ∀ e < 16, s'.zdword r' e = s.zdword r' e) ∧ Keep [.rax] s s' ∧ s'.mem = s.mem := by
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.mono (bcast_ok r _) fun s' ⟨h, k⟩ => ⟨fun e he => ?_, fun r' hr e he => ?_, ⟨fun r' hr => ?_, k.rd, k.wr⟩, k.mem⟩⟩
  · rw [h e he]
    show BitVec.setWidth 32 ((s.setReg .rax (v.setWidth 64)).gpr .rax) = v
    rw [RegUpd.gpr_setReg_self, VG.Proof.MlDsa.X86_64.Round.sw3264]
  · exact k.other r' (by simpa using hr) e he
  · rw [k.gpr]; exact RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr)

/-- Constants, each in every doubleword of its register. -/
def csts (cs : List (XReg × BitVec 32)) : List Instr := cs.flatMap fun c => zconst c.1 c.2

theorem csts_ok : ∀ {cs : List (XReg × BitVec 32)}, (cs.map (·.1)).Nodup → ∀ s : State, WP isa (.block (csts cs)) s fun s' =>
    (∀ e < 16, ∀ c ∈ cs, s'.zdword c.1 e = c.2) ∧ (∀ r, r ∉ cs.map (·.1) → ∀ e < 16, s'.zdword r e = s.zdword r e) ∧
      Keep [.rax] s s' ∧ s'.mem = s.mem
  | [], _, s => WP.block_nil ⟨fun _ _ _ h => (List.not_mem_nil h).elim, fun _ _ _ _ => rfl, Keep.refl _ _, rfl⟩
  | c :: cs, h, s => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [show csts (c :: cs) = zconst c.1 c.2 ++ csts cs from rfl, WP.block_append_iff]
    refine WP.mono (zconst_ok c.1 c.2 s) fun s1 ⟨v1, o1, k1, m1⟩ => WP.mono (csts_ok h.2 s1) fun s2 ⟨v2, o2, k2, m2⟩ =>
      ⟨fun e he c' hc => ?_, fun r hr e he => ?_, (k1.trans k2).mono (by simp), m2.trans m1⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · rw [o2 _ h.1 e he, v1 e he]
      · exact v2 e he c' hc
    · rw [List.map_cons, List.mem_cons, not_or] at hr
      rw [o2 r hr.2 e he, o1 r hr.1 e he]

/-! ## One doubleword from sixteen -/

/-- The last instructions of `total` and `least`: `r` and a permutation of it in `t`, by `op`, to `r`. -/
def fold4 (o : ZBinOp) (r t : XReg) : List Instr :=
  [.zop (.vshufi32x4 t r r 0x4E), zb o r r t, .zop (.vshufi32x4 t r r 0xB1), zb o r r t,
    .zop (.vpshufd t r 0x4E), zb o r r t, .zop (.vpshufd t r 0xB1), zb o r r t]

theorem upd_shufi (s : State) (t r : XReg) (n : BitVec 8) :
    DUpd s ((ZOp.vshufi32x4 t r r n).exec s) t fun e => s.zdword r (4 * (n.extractLsb' (2 * (e / 4)) 2).toNat + e % 4) :=
  (DUpd.setZ s t (shuf4Lanes (s.zlane r) (s.zlane r) n)).congr fun e _ => by
    rw [shuf4Lanes_eq, ite_self, State.zdword]
    generalize (n.extractLsb' (2 * (e / 4)) 2).toNat = k
    rw [show (4 * k + e % 4) / 4 = k by omega_using [], show (4 * k + e % 4) % 4 = e % 4 by omega_using []]

theorem upd_pshufd (s : State) (t r : XReg) (n : BitVec 8) :
    DUpd s ((ZOp.vpshufd t r n).exec s) t fun e => s.zdword r (4 * (e / 4) + (n.extractLsb' (2 * (e % 4)) 2).toNat) :=
  (DUpd.setZ s t fun l => shufDwords (s.zlane r l) n).congr fun e _ => by
    rw [dword_shufDwords _ _ (mod4_lt e), State.zdword]
    have := (n.extractLsb' (2 * (e % 4)) 2).isLt
    generalize (n.extractLsb' (2 * (e % 4)) 2).toNat = k at this ⊢
    rw [show (4 * (e / 4) + k) / 4 = e / 4 by omega_using [this], show (4 * (e / 4) + k) % 4 = k by omega_using [this]]

theorem half_ok {o : ZBinOp} {f : BitVec 32 → BitVec 32 → BitVec 32} (hf : binD o = some f) {r t : XReg} (hrt : r ≠ t) {z : ZOp}
    {p : Nat → Nat} {is : List Instr} {s : State} {Q : State → Prop} (hz : DUpd s (z.exec s) t fun e => s.zdword r (p e))
    (k : ∀ s', (∀ e < 16, s'.zdword r e = f (s.zdword r e) (s.zdword r (p e))) → Same [t, r] s s' → WP isa (.block is) s' Q) :
    WP isa (.block (.zop z :: zb o r r t :: is)) s Q :=
  wp_zop hz fun s1 u1 => wp_zop (upd_bin o s1 r r t) fun s2 u2 => k s2 (fun e he => by
    rw [u2.val e he, binD_ok hf _ _ (mod4_lt e), ← u1.other r hrt e he, ← u1.val e he]; rfl) (u1.same.trans u2.same)

/-- `f` of the sixteen values `x`, as `fold4` groups them. -/
def f16 (f : BitVec 32 → BitVec 32 → BitVec 32) (x : Nat → BitVec 32) : BitVec 32 :=
  let g := fun e => f (f (x e) (x (e + 8))) (f (x (e + 4)) (x (e + 12)))
  f (f (g 0) (g 2)) (f (g 1) (g 3))

theorem fold4_ok {o : ZBinOp} {f : BitVec 32 → BitVec 32 → BitVec 32} (hf : binD o = some f) {r t : XReg} (hrt : r ≠ t) (s : State) :
    WP isa (.block (fold4 o r t)) s fun s' => s'.zdword r 0 = f16 f (fun e => s.zdword r e) ∧ Same [t, r] s s' :=
  half_ok hf hrt (upd_shufi ..) fun s1 v1 a1 => half_ok hf hrt (upd_shufi ..) fun s2 v2 a2 => half_ok hf hrt (upd_pshufd ..) fun s3 v3 a3 =>
    half_ok hf hrt (upd_pshufd ..) fun s4 v4 a4 => WP.block_nil ⟨by
      have w1 : ∀ e < 8, s1.zdword r e = f (s.zdword r e) (s.zdword r (e + 8)) := fun e he => by
        rw [v1 e (by omega_using [he])]; refine congrArg (fun k => f (s.zdword r e) (s.zdword r k)) ?_; revert e; decide
      have w2 : ∀ e < 4, s2.zdword r e = f (s1.zdword r e) (s1.zdword r (e + 4)) := fun e he => by
        rw [v2 e (by omega_using [he])]; refine congrArg (fun k => f (s1.zdword r e) (s1.zdword r k)) ?_; revert e; decide
      have w3 : ∀ e < 2, s3.zdword r e = f (s2.zdword r e) (s2.zdword r (e + 2)) := fun e he => by
        rw [v3 e (by omega_using [he])]; refine congrArg (fun k => f (s2.zdword r e) (s2.zdword r k)) ?_; revert e; decide
      rw [v4 0 (by decide), show 4 * (0 / 4) + ((0xB1 : BitVec 8).extractLsb' (2 * (0 % 4)) 2).toNat = 1 by decide]
      simp (disch := decide) only [w3, w2, w1, f16, Nat.zero_add, Nat.reduceAdd],
      (((a1.trans a2).trans a3).trans a4).mono (by simp)⟩

theorem f16_add {x : Nat → BitVec 32} {y : Nat → Nat} (h : ∀ e < 16, (x e).toNat = y e) (hy : ∀ e < 16, y e ≤ 16) :
    (f16 (· + ·) x).toNat = csum y 16 := by
  have a : ∀ {u v : BitVec 32} {m n : Nat}, u.toNat = m → v.toNat = n → m + n < 4294967296 → (u + v).toNat = m + n := by
    intro u v m n h1 h2 h3; subst h1; subst h2; rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h3
  have g : ∀ e < 4, (((x e) + (x (e + 8))) + ((x (e + 4)) + (x (e + 12)))).toNat = (y e + y (e + 8)) + (y (e + 4) + y (e + 12)) := fun e he => by
    have h1 := hy e (by omega_using [he]); have h2 := hy (e + 8) (by omega_using [he])
    have h3 := hy (e + 4) (by omega_using [he]); have h4 := hy (e + 12) (by omega_using [he])
    exact a (a (h _ (by omega_using [he])) (h _ (by omega_using [he])) (by omega_using [h1, h2]))
      (a (h _ (by omega_using [he])) (h _ (by omega_using [he])) (by omega_using [h3, h4])) (by omega_using [h1, h2, h3, h4])
  have b : ∀ e < 4, (y e + y (e + 8)) + (y (e + 4) + y (e + 12)) ≤ 64 := fun e he => by
    have h1 := hy e (by omega_using [he]); have h2 := hy (e + 8) (by omega_using [he])
    have h3 := hy (e + 4) (by omega_using [he]); have h4 := hy (e + 12) (by omega_using [he])
    omega_using [h1, h2, h3, h4]
  have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide); have b3 := b 3 (by decide)
  refine (a (a (g 0 (by decide)) (g 2 (by decide)) (by omega_using [b0, b2])) (a (g 1 (by decide)) (g 3 (by decide))
    (by omega_using [b1, b3])) (by omega_using [b0, b1, b2, b3])).trans ?_
  simp only [csum, Nat.reduceAdd]
  omega_using []

theorem minD_le {b : Nat} {u v : BitVec 32} : b ≤ (minD u v).toNat ↔ b ≤ u.toNat ∧ b ≤ v.toNat := by
  unfold minD
  split <;> rename_i h <;> rw [BitVec.ult, decide_eq_true_iff] at h <;> omega_using [h]

theorem f16_min {b : Nat} {x : Nat → BitVec 32} : b ≤ (f16 minD x).toNat ↔ ∀ e < 16, b ≤ (x e).toNat := by
  simp only [f16, minD_le, Nat.zero_add, Nat.reduceAdd]
  constructor
  · rintro ⟨⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩, ⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩ e he
    rcases (by omega_using [he] : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨
      e = 12 ∨ e = 13 ∨ e = 14 ∨ e = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      with_reducible assumption
  · intro h
    exact ⟨⟨⟨⟨h _ (by decide), h _ (by decide)⟩, h _ (by decide), h _ (by decide)⟩, ⟨h _ (by decide), h _ (by decide)⟩,
      h _ (by decide), h _ (by decide)⟩, ⟨⟨h _ (by decide), h _ (by decide)⟩, h _ (by decide), h _ (by decide)⟩,
      ⟨h _ (by decide), h _ (by decide)⟩, h _ (by decide), h _ (by decide)⟩

/-! ## What the code computes of a coefficient -/

section
open VG.Proof.MlDsa.X86_64.Round
open VG.Proof.MlDsa.Round hiding pR coeffAddr polyIs_of_toNat coeffAt_frame n_eq polyAt_val polyAt_get
open VG.Impl.MlDsa.X86_64.Round (g32 g88 dMod qImm)
open VG.Proof.MlDsa (gamma2s)
open VG.Spec.MlDsa (q)

/-- `s` less than `2q`, reduced. -/
theorem minD_csub {s : BitVec 32} (h : s.toNat < 2 * q) : minD s (s - qImm) = csubL s := by
  apply BitVec.eq_of_toNat_eq
  rw [csubL_toNat h, condSub, minD, show q = 8380417 from rfl]
  rw [show q = 8380417 from rfl] at h
  have e : (s - qImm).toNat = (s.toNat + 4286586879) % 4294967296 := by
    rw [BitVec.toNat_sub, show qImm.toNat = 8380417 from rfl]; omega_using []
  split <;> rename_i h1 <;> rw [BitVec.ult, decide_eq_true_iff, e] at h1 <;> [skip; rw [e]] <;> split <;> omega_arith

/-- A difference of values less than `q`, reduced. -/
theorem minD_cadd {d : BitVec 32} (h : d.toNat < q ∨ 2 ^ 32 - q ≤ d.toNat) : minD d (d + qImm) = caddL d := by
  apply BitVec.eq_of_toNat_eq
  rw [caddL_toNat, minD, show q = 8380417 from rfl]
  rw [show q = 8380417 from rfl] at h
  have hd := d.isLt
  have e : (d + qImm).toNat = (d.toNat + 8380417) % 4294967296 := by
    rw [BitVec.toNat_add, show qImm.toNat = 8380417 from rfl]
  split <;> rename_i h1 <;> rw [BitVec.ult, decide_eq_true_iff, e] at h1 <;> [skip; rw [e]] <;> split <;> omega_arith

theorem sub_range {a b : BitVec 32} (ha : a.toNat < q) (hb : b.toNat ≤ q) : (a - b).toNat < q ∨ 2 ^ 32 - q ≤ (a - b).toNat := by
  rw [BitVec.toNat_sub]; rw [show q = 8380417 from rfl] at *; omega_using [ha, hb]

/-- What `high` computes, with the constants `k15`, `k14` and `k13`. -/
def hiD (g : Nat) (k15 k14 k13 x : BitVec 32) : BitVec 32 :=
  let d := mwD ((x + k15) >>> 9) k14 >>> qSh g
  if g = g32 then d &&& k13 else d &&& (d - k13).sshiftRight 31

/-- What `twoG` computes, with the constant `k11`. -/
def tgD (g : Nat) (k11 d : BitVec 32) : BitVec 32 := if g = g32 then d <<< 19 - d <<< 9 else mlD d k11 <<< 11

def k13 (g : Nat) : BitVec 32 := BitVec.ofNat 32 (if g = g32 then 15 else 44)

theorem ext_lo {x : BitVec 32} (h : x.toNat < 65536) : (x.extractLsb' 0 16).toNat = x.toNat ∧ (x.extractLsb' 16 16).toNat = 0 := by
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega_using [h]

/-- The product of two words that are not negative. -/
theorem mulWordsSigned_small {x y : BitVec 16} (hx : x.toNat < 2 ^ 15) (hy : y.toNat < 2 ^ 15) :
    (mulWordsSigned x y).toNat = x.toNat * y.toNat := by
  obtain ex : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega_arith)
  obtain ey : y.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega_arith)
  obtain e1 : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega_arith)
  obtain e2 : (y.setWidth 32).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega_arith)
  rw [mulWordsSigned, BitVec.signExtend_eq_setWidth_of_msb_false ex, BitVec.signExtend_eq_setWidth_of_msb_false ey,
    BitVec.toNat_mul, e1, e2]
  have := Nat.mul_lt_mul'' hx hy
  exact Nat.mod_eq_of_lt (by omega_arith)

theorem mwD_small {x y : BitVec 32} (hx : x.toNat < 32768) (hy : y.toNat < 32768) : (mwD x y).toNat = x.toNat * y.toNat := by
  obtain ⟨x0, x1⟩ := ext_lo (x := x) (by omega_using [hx])
  obtain ⟨y0, y1⟩ := ext_lo (x := y) (by omega_using [hy])
  have hp : x.toNat * y.toNat ≤ 32767 * 32767 := Nat.mul_le_mul (by omega_using [hx]) (by omega_using [hy])
  rw [mwD, BitVec.toNat_add, mulWordsSigned_small (by rw [x0]; exact hx) (by rw [y0]; exact hy),
    mulWordsSigned_small (by rw [x1]; decide) (by rw [y1]; decide), x0, y0, x1, Nat.zero_mul, Nat.add_zero]
  exact Nat.mod_eq_of_lt (by omega_using [hp])

/-- The quotient of `high`. -/
theorem quot_eq {g : Nat} (h : g ∈ gamma2s) {x : BitVec 32} (hx : x.toNat < q) :
    mwD ((x + BitVec.ofNat 32 (g - 1)) >>> 9) (BitVec.ofNat 32 (qMul g)) >>> qSh g = hbFL g x := by
  apply BitVec.eq_of_toNat_eq
  rw [hbF32 h hx, hbF]
  rw [show q = 8380417 from rfl] at hx
  have e1 : (x + BitVec.ofNat 32 (g - 1)).toNat = x.toNat + (g - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases mem_gamma2s h with rfl | rfl <;> omega_using [hx]
  have e2 : ((x + BitVec.ofNat 32 (g - 1)) >>> 9).toNat = (x.toNat + (g - 1)) / 512 := by
    rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_ushiftRight, mwD_small (by rw [e2]; rcases mem_gamma2s h with rfl | rfl <;> omega_using [hx])
    (by rcases mem_gamma2s h with rfl | rfl <;> decide), e2, Nat.shiftRight_eq_div_pow]
  rcases mem_gamma2s h with rfl | rfl
  · rw [show (BitVec.ofNat 32 (qMul 95232)).toNat = 22551 from rfl, show 2 ^ qSh 95232 = 8388608 from rfl]
    omega_using [hx]
  · rw [show (BitVec.ofNat 32 (qMul 261888)).toNat = 16401 from rfl, show 2 ^ qSh 261888 = 16777216 from rfl]
    omega_using [hx]

theorem hiD_eq {g : Nat} (h : g ∈ gamma2s) {x : BitVec 32} (hx : x.toNat < q) :
    hiD g (BitVec.ofNat 32 (g - 1)) (BitVec.ofNat 32 (qMul g)) (k13 g) x = hbL g x := by
  have hq := quot_eq h hx
  unfold hiD
  rw [hq]
  rcases mem_gamma2s h with rfl | rfl
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [hbL_toNat h hx, show hbM 261888 = 2 ^ 4 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, ← hbF32 h hx]
    exact BitVec.toNat_and ..

theorem tgD_eq {g : Nat} (h : g ∈ gamma2s) {d : BitVec 32} (hd : d.toNat ≤ 44) : tgD g 93 d = mul2L g d := by
  rcases mem_gamma2s h with rfl | rfl
  · apply BitVec.eq_of_toNat_eq
    rw [mul2L_toNat h hd]
    obtain ⟨x0, x1⟩ := ext_lo (x := d) (by omega_using [hd])
    rw [tgD, ite_eq_right (by decide)]
    have e : (mlD d 93).toNat = d.toNat * 93 := by
      rw [mlD, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
        mulWordsSigned_small (by rw [x1]; decide) (by decide),
        mulWordsSigned_small (by rw [x0]; omega_using [hd]) (by decide), x0, x1,
        show (BitVec.extractLsb' 0 16 (93 : BitVec 32)).toNat = 93 from rfl, Nat.zero_mul, Nat.zero_shiftRight, Nat.zero_mod,
        Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero]
      omega_using [hd]
    rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq]
    omega_using [hd]
  · rw [tgD, mul2L, ite_eq_left (by decide), ite_eq_left (by decide)]

theorem hbL_le {g : Nat} (h : g ∈ gamma2s) {x : BitVec 32} (hx : x.toNat < q) : (hbL g x).toNat < hbM g := by
  rw [hbL_toNat h hx]; exact Nat.mod_lt _ (by rcases mem_gamma2s h with rfl | rfl <;> decide)

theorem lb_eq {g : Nat} (h : g ∈ gamma2s) {x : BitVec 32} (hx : x.toNat < q) :
    minD (x - tgD g 93 (hbL g x)) (x - tgD g 93 (hbL g x) + qImm) = lbL g x := by
  have hl := hbL_le h hx
  have hM : hbM g ≤ 44 := by rcases mem_gamma2s h with rfl | rfl <;> decide
  have hle : (hbL g x).toNat * (2 * g) ≤ q := by
    have := Nat.mul_le_mul_right (2 * g) (Nat.le_of_lt hl)
    rw [hbM_mul h] at this; exact Nat.le_trans this (Nat.sub_le _ _)
  have hd : (hbL g x).toNat ≤ 44 := by omega_using [hl, hM]
  rw [tgD_eq h hd, minD_cadd (sub_range hx (by rw [mul2L_toNat h hd]; exact hle))]
  rfl

end

/-! ## `vg_mldsa_add_avx512` and `vg_mldsa_sub_avx512` -/

section
open VG.Proof.MlDsa (polyAt)
open VG.Impl.MlDsa.X86_64.Round (qImm)
open VG.Spec.MlDsa (n Poly)

theorem yepi_ok (s : State) : WP isa (.block yepi) s fun s' => s'.mem = s.mem ∧ s'.gpr = s.gpr := by
  simp only [yepi]; vrund; exact ⟨rfl, rfl⟩

/-- The loop of a sum: `f` of the coefficients at `rdi` and `rsi`. -/
theorem acc_ok {t : Poly → Poly → Poly} {is : List Instr} {f : BitVec 32 → BitVec 32 → BitVec 32} (s : State) (hs : (accK t).pre s)
    (hi : ops is = true) (h15 : ∀ x, eval is x .xmm15 = x .xmm15)
    (h0 : ∀ x, x .xmm15 = qImm → eval is x .xmm0 = f (x .xmm0) (x .xmm1))
    (hv : ∀ k < 256, (f (coeffAt s.mem (s.gpr .rdi) k) (coeffAt s.mem (s.gpr .rsi) k)).toNat =
      ((t (polyAt s.mem (s.gpr .rdi)) (polyAt s.mem (s.gpr .rsi)))[k]!).val)
    {c : Prog isa} (hc : c = .seq (.block (csts [(.xmm15, qImm)])) (.seq (rcxLoop 16 (lds [(.xmm0, .rdi), (.xmm1, .rsi)] ++
      (is ++ (sto (some (.rdi, .xmm0)) ++ adds [.rdi, .rsi])))) (.block yepi)))
    (hw : Code.allInstrs (writesIn [.rax, .rdi, .rsi, .rcx]) c = true) (hm : Code.allInstrs (fun i => !loadsMxcsr i) c = true) :
    ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧ (accK t).post s s' := by
  have hW : WP isa c s fun s' => Frame [pR (s.gpr .rdi)] s.mem s'.mem ∧ ∀ k < 256, coeffAt s'.mem (s.gpr .rdi) k =
      f (coeffAt s.mem (s.gpr .rdi) k) (coeffAt s.mem (s.gpr .rsi) k) := by
    rw [hc]
    refine WP.seq (WP.mono (csts_ok (cs := [(.xmm15, qImm)]) (by simp) s) fun s1 ⟨c1, _, k1, m1⟩ => ?_)
    have g1 : s1.gpr .rdi = s.gpr .rdi := k1.gpr (by decide)
    have g2 : s1.gpr .rsi = s.gpr .rsi := k1.gpr (by decide)
    refine WP.seq (WP.mono (zloop_ok (o := some (.rdi, .xmm0))
      (v := fun k => f (coeffAt s.mem (s.gpr .rdi) k) (coeffAt s.mem (s.gpr .rsi) k)) (K := fun _ _ x => x .xmm15 = qImm)
      (by decide) (by decide) (fun l hl => ?_) (fun w hw => ?_) hi (fun e he => c1 e he _ (List.mem_singleton_self _))
      fun i hi' e he x hx => ?_) fun s2 hI => WP.mono (yepi_ok s2) fun s3 ⟨m3, _⟩ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by decide, by rw [g1, k1.2.2, hs.2.1]; simp, fun w hw => by cases hw; exact .inl rfl⟩
      · exact ⟨by decide, by rw [g2, k1.2.1, hs.1]; simp, fun w hw => by cases hw; exact .inr (by rw [g1, g2]; exact hs.2.2.1.symm)⟩
    · cases hw; exact ⟨by decide, by rw [g1, k1.2.2, hs.2.1]; simp⟩
    · refine ⟨(h15 _).trans hx, fun w hw => ?_⟩
      cases hw
      refine (h0 (ldv s1.mem s1.gpr (16 * i + e) [(.xmm0, .rdi), (.xmm1, .rsi)] x) hx).trans ?_
      rw [m1]
      show f (coeffAt s.mem (s1.gpr .rdi) _) (coeffAt s.mem (s1.gpr .rsi) _) = _
      rw [g1, g2]
    · have hf := hI.frame; have hc := hI.coeff _ rfl
      rw [m3]
      rw [Option.map_some, Option.toList_some, m1, g1] at hf
      dsimp only at hc
      rw [g1] at hc
      exact ⟨hf, fun k hk => by rw [hc k hk, ifp hk]⟩
  obtain ⟨tr, s', he, ⟨hf, hco⟩, hk⟩ := WP.keep _ hW (writesOnly_of hw)
  exact ⟨tr, s', he, abiPreserved_of_exec hm he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.1)),
    VG.Proof.MlDsa.Arith.polyIs_of_toNat fun k hk => by rw [hco k hk]; exact hv k hk⟩

theorem add_correct (s : State) (hs : (accK Spec.MlDsa.add).pre s) :
    ∃ t s', Exec isa addZ s t s' ∧ abiPreserved s s' ∧ (accK Spec.MlDsa.add).post s s' :=
  acc_ok (f := fun a b => minD (a + b) (a + b - qImm))
    (is := [zb .vpaddd .xmm0 .xmm0 .xmm1, zb .vpsubd .xmm1 .xmm0 .xmm15, zb .vpminud .xmm0 .xmm0 .xmm1]) s hs
    (by decide) (fun _ => rfl) (fun x h => by rw [← h]; rfl) (fun k hk => by
      have ha := hs.2.2.2.2.2.1 k hk; have hb := hs.2.2.2.2.2.2 k hk
      rw [minD_csub (by rw [BitVec.toNat_add]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega_using [ha, hb])), add_get _ _ hk,
        addD_toNat ha hb, ← polyAt_val hs.2.2.2.2.2.1 hk, ← polyAt_val hs.2.2.2.2.2.2 hk, val_add])
    rfl (by decide +kernel) (by decide +kernel)

theorem sub_correct (s : State) (hs : (accK Spec.MlDsa.sub).pre s) :
    ∃ t s', Exec isa subZ s t s' ∧ abiPreserved s s' ∧ (accK Spec.MlDsa.sub).post s s' :=
  acc_ok (f := fun a b => minD (a - b) (a - b + qImm))
    (is := [zb .vpsubd .xmm0 .xmm0 .xmm1, zb .vpaddd .xmm1 .xmm0 .xmm15, zb .vpminud .xmm0 .xmm0 .xmm1]) s hs
    (by decide) (fun _ => rfl) (fun x h => by rw [← h]; rfl) (fun k hk => by
      have ha := hs.2.2.2.2.2.1 k hk; have hb := hs.2.2.2.2.2.2 k hk
      rw [minD_cadd (sub_range ha (Nat.le_of_lt hb)), sub_get _ _ hk,
        subD_toNat ha hb, ← polyAt_val hs.2.2.2.2.2.1 hk, ← polyAt_val hs.2.2.2.2.2.2 hk, val_sub])
    rfl (by decide +kernel) (by decide +kernel)

theorem add_verified : Verified X86_64.target addZ (Proof.MlDsa.addContract X86_64.abi) :=
  Verified.of_correct add_correct (VG.Taint.constantTime (A := taint) accτ acc_agree (by taint_decide)) (by
    mldsa_implies [Proof.MlDsa.addContract, Proof.MlDsa.accSig, accK, X86_64.abi, X86_64.argRegs]
      [accSat] using accSat)

theorem sub_verified : Verified X86_64.target subZ (Proof.MlDsa.subContract X86_64.abi) :=
  Verified.of_correct sub_correct (VG.Taint.constantTime (A := taint) accτ acc_agree (by taint_decide)) (by
    mldsa_implies [Proof.MlDsa.subContract, Proof.MlDsa.accSig, accK, X86_64.abi, X86_64.argRegs]
      [accSat] using accSat)

end

/-! ## The functions with `γ₂` -/

section
open VG.Proof.MlDsa.X86_64.Round
open VG.Proof.MlDsa.Round hiding pR coeffAddr polyIs_of_toNat coeffAt_frame n_eq polyAt_val polyAt_get
open VG.Impl.MlDsa.X86_64.Round (g32 g88 gammaCmp qImm)
open VG.Proof.MlDsa (gamma2s polyAt)
open VG.Spec.MlDsa (q)

theorem prologue_ok {gr oa : Reg} (h : (gr = .rsi ∧ oa = .rdx) ∨ (gr = .rdx ∧ oa = .rcx)) (s : State) :
    WP isa (.block (gammaCmp gr ++ ([.mov .r10 (.reg oa)] : List Instr))) s (Prologue gr oa s) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine WP.keep _ ?_ (writesOnly_of (by decide))
    unfold gammaCmp
    xrun [List.cons_append, List.nil_append]

theorem byGamma_ok {gr oa : Reg} {cst body : Nat → List Instr} {e : List Instr} {s₀ : State} {P Q : State → Prop}
    (hr : (gr = .rsi ∧ oa = .rdx) ∨ (gr = .rdx ∧ oa = .rcx)) (hg : arg32 s₀ gr ∈ gamma2s)
    (h : ∀ g, g ∈ gamma2s → arg32 s₀ gr = g → ∀ s, s.gpr .r10 = s₀.gpr oa → s.mem = s₀.mem → Keep [gr, .r10] s₀ s →
      WP isa (.seq (.block (cst g)) (rcxLoop 16 (body g))) s P)
    (he : ∀ s, P s → WP isa (.block e) s Q) : WP isa (byGamma gr oa cst body e) s₀ Q := by
  refine WP.seq (WP.mono (prologue_ok hr s₀) fun s ⟨⟨h10, hz, hm⟩, hk⟩ => ?_)
  refine WP.seq (WP.mono (WP.ite (M := isa) _ (show isa.eval .e s = _ from hz) (fun h' => ?_) (fun h' => ?_)) he)
  · rw [sub_beq_zero32, decide_eq_true_eq] at h'
    exact h _ (by decide) ((gamma_cases hg).1 h') s h10 hm hk
  · rw [sub_beq_zero32, decide_eq_false_iff_not] at h'
    exact h _ (by decide) ((gamma_cases hg).2 h') s h10 hm hk

/-- The constants of `high`, and `q`. -/
def hcs (g : Nat) : List (XReg × BitVec 32) :=
  [(.xmm15, BitVec.ofNat 32 (g - 1)), (.xmm14, BitVec.ofNat 32 (qMul g)), (.xmm13, k13 g), (.xmm12, qImm)]

/-! ### `vg_mldsa_low_bits_avx512` -/

def lbIs (g : Nat) : List Instr := high g .xmm1 .xmm0 .xmm2 ++ twoG g .xmm1 .xmm2 ++
  [zb .vpsubd .xmm0 .xmm0 .xmm1, zb .vpaddd .xmm1 .xmm0 .xmm12, zb .vpminud .xmm0 .xmm0 .xmm1]

theorem lb_eval {g : Nat} (h : g ∈ gamma2s) {x : XReg → BitVec 32} (hc : ∀ c ∈ hcs g ++ [(.xmm11, 93)], x c.1 = c.2)
    (hx : (x .xmm0).toNat < q) :
    (∀ c ∈ hcs g ++ [(.xmm11, 93)], eval (lbIs g) x c.1 = c.2) ∧ eval (lbIs g) x .xmm0 = lbL g (x .xmm0) := by
  have h15 := hc (.xmm15, BitVec.ofNat 32 (g - 1)) (by simp [hcs]); have h14 := hc (.xmm14, BitVec.ofNat 32 (qMul g)) (by simp [hcs])
  have h13 := hc (.xmm13, k13 g) (by simp [hcs]); have h12 := hc (.xmm12, qImm) (by simp [hcs])
  have h11 := hc (.xmm11, 93) (by simp [hcs])
  dsimp only at h15 h14 h13 h12 h11
  constructor
  · intro c hc'
    refine Eq.trans ?_ (hc c hc')
    simp only [hcs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases mem_gamma2s h with rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [← lb_eq h hx, ← hiD_eq h hx, ← h15, ← h14, ← h13, ← h12, ← h11]
    rcases mem_gamma2s h with rfl | rfl <;> rfl

theorem lowBits_correct (s₀ : State) (hp : lowBitsK.pre s₀) :
    ∃ t s', Exec isa lowBitsZ s₀ t s' ∧ abiPreserved s₀ s' ∧ lowBitsK.post s₀ s' := by
  have hr : Proof.MlDsa.Reduced s₀.mem (s₀.gpr .rdi) := hp.2.2.2.2.2.2
  have hg : arg32 s₀ .rsi ∈ gamma2s := hp.2.2.2.2.2.1
  have hW : WP isa lowBitsZ s₀ fun s' => Frame [pR (s₀.gpr .rdx)] s₀.mem s'.mem ∧
      ∀ k < 256, coeffAt s'.mem (s₀.gpr .rdx) k = lbL (arg32 s₀ .rsi) (coeffAt s₀.mem (s₀.gpr .rdi) k) := by
    refine byGamma_ok (.inl ⟨rfl, rfl⟩) hg (P := fun s' => Frame [pR (s₀.gpr .rdx)] s₀.mem s'.mem ∧
      ∀ k < 256, coeffAt s'.mem (s₀.gpr .rdx) k = lbL (arg32 s₀ .rsi) (coeffAt s₀.mem (s₀.gpr .rdi) k))
      (fun g hg' hge s h10 hm hk => ?_) fun s h => WP.mono (yepi_ok s) fun s' ⟨m', _⟩ => by rw [m']; exact h
    rw [hge]
    refine WP.seq (WP.mono (show WP isa (.block (csts (hcs g ++ [(.xmm11, 93)]))) s _ from csts_ok (by simp [hcs]) s) fun s1 ⟨c1, _, k1, m1⟩ => ?_)
    have g1 : s1.gpr .rdi = s₀.gpr .rdi := by rw [k1.gpr (by decide), hk.gpr (by decide)]
    have g2 : s1.gpr .r10 = s₀.gpr .rdx := by rw [k1.gpr (by decide), h10]
    have hb : ([zld .xmm0 .rdi] ++ high g .xmm1 .xmm0 .xmm2 ++ twoG g .xmm1 .xmm2 ++
        [zb .vpsubd .xmm0 .xmm0 .xmm1, zb .vpaddd .xmm1 .xmm0 .xmm12, zb .vpminud .xmm0 .xmm0 .xmm1,
          zst .r10 .xmm0, zadd .rdi 1, zadd .r10 1]) =
        lds [(.xmm0, .rdi)] ++ (lbIs g ++ (sto (some (.r10, .xmm0)) ++ adds [.rdi, .r10])) := by
      rcases mem_gamma2s hg' with rfl | rfl <;> rfl
    rw [hb]
    refine WP.mono (zloop_ok (o := some (.r10, .xmm0))
      (v := fun k => lbL g (coeffAt s₀.mem (s₀.gpr .rdi) k)) (K := fun _ _ x => ∀ c ∈ hcs g ++ [(.xmm11, 93)], x c.1 = c.2)
      (by decide) (by decide) (fun l hl => ?_) (fun w hw => ?_) (by rcases mem_gamma2s hg' with rfl | rfl <;> decide) c1
      fun i hi' e he x hx => ?_) fun s2 hI => ?_
    · cases List.mem_singleton.mp hl
      exact ⟨by decide, by rw [g1, k1.2.1, hk.2.1, hp.1]; simp, fun w hw => by cases hw; exact .inr (by rw [g1, g2]; exact hp.2.2.1)⟩
    · cases hw; exact ⟨by decide, by rw [g2, k1.2.2, hk.2.2, hp.2.1]; simp⟩
    · have hv : ldv s1.mem s1.gpr (16 * i + e) [(.xmm0, .rdi)] x .xmm0 = coeffAt s₀.mem (s₀.gpr .rdi) (16 * i + e) := by
        rw [← hm, ← m1, ← g1]; rfl
      obtain ⟨a, b⟩ := lb_eval hg' (x := ldv s1.mem s1.gpr (16 * i + e) [(.xmm0, .rdi)] x) (fun c hc => by
        refine Eq.trans ?_ (hx c hc)
        simp only [hcs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl) (by rw [hv]; exact hr _ (by rw [n_eq]; omega_using [hi', he]))
      exact ⟨a, fun w hw => by cases hw; rw [← hv]; exact b⟩
    · have hf := hI.frame; have hc := hI.coeff _ rfl
      rw [Option.map_some, Option.toList_some, m1, hm, g2] at hf
      dsimp only at hc
      rw [g2] at hc
      exact ⟨hf, fun k hk => by rw [hc k hk, ifp hk]⟩
  obtain ⟨t, s', he, ⟨hf, hv⟩, hk⟩ := WP.keep [.rax, .rcx, .rsi, .rdi, .r10] hW (writesOnly_of (by decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simpa using hp.2.2.2.2.1)),
    VG.Proof.MlDsa.Round.polyIs_of_toNat fun k hk => ?_⟩
  rw [hv k hk, map_get _ _ hk, lbL_toNat hg (hr k hk), VG.Proof.MlDsa.Round.polyAt_get _ _ hk]

theorem lowBits_verified : Verified X86_64.target lowBitsZ (Proof.MlDsa.lowBitsContract X86_64.abi) :=
  Verified.of_correct lowBits_correct (VG.Taint.constantTime (A := X86_64.taint) bitsτ bits_agree (by taint_decide)) (by
    round_implies [Proof.MlDsa.lowBitsContract, Proof.MlDsa.bitsSig, lowBitsK, bitsK, X86_64.abi, X86_64.argRegs] [bitsSat]
      using bitsSat)

/-! ### `vg_mldsa_norm_lt_avx512` -/

/-- `b`, at most `(q + 1) / 2`: whether `a` is good. -/
theorem good_iff {b a : BitVec 32} (hb : b.toNat ≤ 4190209) (ha : a.toNat < q) :
    8380418 ≤ (a - b).toNat + 2 * b.toNat ↔ Good b.toNat a.toNat := by
  rw [Good, BitVec.toNat_sub]; rw [show q = 8380417 from rfl] at *; omega_using [hb, ha]

theorem good_clampZ {B a : Nat} (ha : a < q) : Good (min B 4190209) a ↔ Good B a := by
  rw [Good, Good]; rw [show q = 8380417 from rfl] at *; omega_using [ha]

/-- The bound, clamped. -/
theorem npro_ok (s₀ : State) : WP isa (.seq (.block [.mov32 .rsi (.reg .rsi), .alu32 .cmp .rsi (.imm 4190209)])
    (.ite .b (.block []) (.block [.mov32 .rsi (.imm 4190209)]))) s₀ fun s => (s.mem = s₀.mem ∧
      ∃ b : BitVec 32, s.gpr .rsi = b.setWidth 64 ∧ b.toNat = min (arg32 s₀ .rsi) 4190209) ∧ Keep [.rsi] s₀ s := by
  refine WP.keep _ ?_ (writesOnly_of (by decide))
  refine WP.seq (WP.mono (Q := fun (s₁ : State) => s₁.cf = some (decide (((s₀.gpr .rsi).setWidth 32).toNat < 4190209)) ∧
      s₁.mem = s₀.mem ∧ s₁.gpr .rsi = BitVec.setWidth 64 ((s₀.gpr .rsi).setWidth 32)) (by xrun; rfl) fun s₁ ⟨hc, hm, hsi⟩ => ?_)
  refine WP.ite (M := isa) _ (show isa.eval .b s₁ = _ from hc) (fun h => ?_) (fun h => ?_)
  · rw [decide_eq_true_iff] at h
    exact WP.block_nil ⟨hm, _, hsi, by rw [Nat.min_eq_left (by unfold arg32; omega_using [h])]⟩
  · rw [decide_eq_false_iff_not] at h
    refine WP.mono (Q := fun (s₂ : State) => s₂.gpr .rsi = BitVec.setWidth 64 (4190209 : BitVec 32) ∧ s₂.mem = s₁.mem) (by xrun)
      fun s₂ ⟨h1, h2⟩ => ⟨h2.trans hm, _, h1, by rw [Nat.min_eq_right (by unfold arg32; omega_using [h])]; rfl⟩

/-- The lowest doubleword, as `vmovq` reads it. -/
theorem movq_low (s : State) (r : XReg) : BitVec.setWidth 32 (BitVec.extractLsb' 0 64 (s.xmm r)) = s.zdword r 0 := by
  rw [State.zdword]; show _ = BitVec.extractLsb' 0 32 (s.xmm r); apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; omega

theorem end_eq {m b : BitVec 32} (hb : b.toNat ≤ 4190209) :
    BitVec.setWidth 32 (((BitVec.setWidth 64 m + (BitVec.setWidth 64 b + BitVec.setWidth 64 b) -
      BitVec.signExtend 64 (8380418 : BitVec 32)) >>> 63) ^^^ BitVec.signExtend 64 (1 : BitVec 32)) =
      if 8380418 ≤ m.toNat + 2 * b.toNat then 1 else 0 := by
  have h1 := m.isLt
  obtain ⟨x, hx⟩ : ∃ x, x = BitVec.setWidth 64 m + (BitVec.setWidth 64 b + BitVec.setWidth 64 b) -
      BitVec.signExtend 64 (8380418 : BitVec 32) := ⟨_, rfl⟩
  have hn : x.toNat = (2 ^ 64 - 8380418 + (m.toNat + 2 * b.toNat)) % 2 ^ 64 := by
    rw [hx, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      show (BitVec.signExtend 64 (8380418 : BitVec 32)).toNat = 8380418 by decide]
    omega_using [h1, hb]
  rw [← hx]
  split
  · rename_i h
    rw [show x >>> 63 = 0 from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hn]; show _ = 0; omega_using [h, h1, hb])]; decide
  · rename_i h
    rw [show x >>> 63 = 1 from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hn]; show _ = 1; omega_using [h, h1, hb])]; decide

/-- The end: whether the least difference is not too small. -/
theorem nend_ok {s : State} {b : BitVec 32} (hb : b.toNat ≤ 4190209) (hsi : s.gpr .rsi = b.setWidth 64) :
    WP isa (.block (([.movqR .rax .xmm0, .mov32 .rax (.reg .rax), .alu .add .rsi (.reg .rsi), .alu .add .rax (.reg .rsi),
      .alu .sub .rax (.imm 8380418), .shift .shr .rax 63, .alu .xor .rax (.imm 1)] : List Instr) ++ yepi)) s fun s' =>
      (s'.gpr .rax).setWidth 32 = (if 8380418 ≤ (s.zdword .xmm0 0).toNat + 2 * b.toNat then 1 else 0) ∧ s'.mem = s.mem := by
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun (s1 : State) => s1.gpr .rax = ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 0 64 (s.xmm .xmm0))) +
    (s.gpr .rsi + s.gpr .rsi) - BitVec.signExtend 64 (8380418 : BitVec 32)) >>> 63) ^^^ BitVec.signExtend 64 (1 : BitVec 32) ∧ s1.mem = s.mem)
    (by xrun; first | done | exact ⟨rfl, rfl⟩ | rfl) fun s1 ⟨h1, m1⟩ => WP.mono (yepi_ok s1) fun s2 ⟨m2, g2⟩ => ⟨?_, m2.trans m1⟩
  rw [g2, h1, hsi, movq_low, end_eq hb]

theorem normLt_correct (s₀ : State) (hp : normLtK.pre s₀) :
    ∃ t s', Exec isa normLtZ s₀ t s' ∧ abiPreserved s₀ s' ∧ normLtK.post s₀ s' := by
  have hr : Proof.MlDsa.Reduced s₀.mem (s₀.gpr .rdi) := hp.2.2.2
  have hW : WP isa normLtZ s₀ fun s' =>
      ((s'.gpr .rax).setWidth 32 = if Spec.MlDsa.normRq [polyAt s₀.mem (s₀.gpr .rdi)] < arg32 s₀ .rsi then 1 else 0) ∧
        Frame [] s₀.mem s'.mem := by
    refine WP.seq (WP.mono (WP.seq_iff.mp (npro_ok s₀)) fun _ h => WP.seq (WP.mono h fun s ⟨⟨m, b, hsi, hb⟩, k⟩ => ?_))
    have hb' : b.toNat ≤ 4190209 := by rw [hb]; exact Nat.min_le_right _ _
    refine WP.seq (WP.mono (Q := fun (s1 : State) => ((∀ e < 16, s1.zdword .xmm15 e = b ∧ s1.zdword .xmm0 e = 0xFFFFFFFF) ∧
      Keep [.rax] s s1) ∧ s1.mem = s.mem) ?_ fun s1 ⟨⟨c1, k1⟩, m1⟩ => ?_)
    · rw [show (([.mov32 .rax (.reg .rsi), .vop (.vmovq .xmm15 .rax), .vop (.vpbroadcastd .l256 .xmm15 .xmm15),
        .zop (.vpbroadcastq .xmm15 .xmm15)] : List Instr) ++ zconst .xmm0 0xFFFFFFFF) =
        [.mov32 .rax (.reg .rsi)] ++ (bcast .xmm15 ++ zconst .xmm0 0xFFFFFFFF) from rfl, WP.block_append_iff]
      refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
      rw [WP.block_append_iff]
      refine WP.mono (bcast_ok .xmm15 _) fun u1 ⟨v1, a1⟩ => WP.mono (zconst_ok .xmm0 _ u1) fun u2 ⟨v2, o2, k2, m2⟩ =>
        ⟨⟨fun e he => ⟨?_, v2 e he⟩, ⟨fun r hr => ?_, k2.2.1.trans a1.rd, k2.2.2.trans a1.wr⟩⟩, m2.trans a1.mem⟩
      · rw [o2 _ (by decide) e he, v1 e he]
        show BitVec.setWidth 32 ((s.setReg .rax _).gpr .rax) = b
        rw [RegUpd.gpr_setReg_self, VG.Proof.MlDsa.X86_64.Round.sw3264, hsi, VG.Proof.MlDsa.X86_64.Round.sw3264]
      · rw [k2.gpr hr, a1.gpr]; exact RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr)
    have g1 : s1.gpr .rdi = s₀.gpr .rdi := by rw [k1.gpr (by decide), k.gpr (by decide)]
    refine WP.seq (WP.mono (zloop_ok (o := none) (ps := [.rdi]) (L := [(.xmm1, .rdi)]) (v := fun _ => 0)
      (is := [zb .vpsubd .xmm1 .xmm1 .xmm15, zb .vpminud .xmm0 .xmm0 .xmm1])
      (K := fun i e x => x .xmm15 = b ∧ (8380418 - 2 * b.toNat ≤ (x .xmm0).toNat ↔
        ∀ j < i, 8380418 - 2 * b.toNat ≤ (coeffAt s₀.mem (s₀.gpr .rdi) (16 * j + e) - b).toNat))
      (by decide) (by decide) (fun l hl => ?_) (fun w hw => by cases hw) (by decide)
      (fun e he => ⟨(c1 e he).1, by
        show 8380418 - 2 * b.toNat ≤ (s1.zdword .xmm0 e).toNat ↔ _
        rw [(c1 e he).2]; exact iff_of_true (Nat.le_trans (Nat.sub_le _ _) (by decide)) fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      fun i hi' e he x hx => ⟨⟨hx.1, ?_⟩, fun w hw => by cases hw⟩) fun s2 hI => ?_)
    · cases List.mem_singleton.mp hl
      exact ⟨by decide, by rw [g1, k1.2.1, k.2.1, hp.1]; simp, fun w hw => by cases hw⟩
    · show 8380418 - 2 * b.toNat ≤ (minD (x .xmm0) (coeffAt s1.mem (s1.gpr .rdi) (16 * i + e) - x .xmm15)).toNat ↔ _
      rw [minD_le, hx.1, hx.2, m1, m, g1]
      refine ⟨fun ⟨h1, h2⟩ j hj => ?_, fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h i (Nat.lt_succ_self i)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      exacts [h1 j hj, h2]
    rw [show (least .xmm0 .xmm1 ++ ([.movqR .rax .xmm0, .mov32 .rax (.reg .rax), .alu .add .rsi (.reg .rsi), .alu .add .rax (.reg .rsi),
      .alu .sub .rax (.imm 8380418), .shift .shr .rax 63, .alu .xor .rax (.imm 1)] : List Instr) ++ yepi) = fold4 .vpminud .xmm0 .xmm1 ++
      ([.movqR .rax .xmm0, .mov32 .rax (.reg .rax), .alu .add .rsi (.reg .rsi), .alu .add .rax (.reg .rsi),
      .alu .sub .rax (.imm 8380418), .shift .shr .rax 63, .alu .xor .rax (.imm 1)] ++ yepi) from rfl, WP.block_append_iff]
    refine WP.mono (fold4_ok (f := minD) rfl (by decide) s2) fun s3 ⟨v3, a3⟩ => ?_
    refine WP.mono (nend_ok (b := b) hb' (by rw [a3.gpr, hI.keep.gpr (by decide), k1.gpr (by decide), hsi])) fun s4 ⟨h4, m4⟩ => ⟨?_, ?_⟩
    · rw [h4, v3]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      rw [VG.Proof.MlDsa.Round.normRq_lt, show 8380418 ≤ (f16 minD fun e => s2.zdword .xmm0 e).toNat + 2 * b.toNat ↔
        8380418 - 2 * b.toNat ≤ (f16 minD fun e => s2.zdword .xmm0 e).toNat by omega_using [], f16_min]
      have key : ∀ k < 256, 8380418 - 2 * b.toNat ≤ (coeffAt s₀.mem (s₀.gpr .rdi) k - b).toNat ↔
          Spec.MlDsa.normZq (polyAt s₀.mem (s₀.gpr .rdi))[k]! < arg32 s₀ .rsi := fun k hk => by
        rw [VG.Proof.MlDsa.Round.normZq_lt, VG.Proof.MlDsa.Round.polyAt_val hr hk, ← Good,
          ← good_clampZ (hr k hk), ← hb, ← good_iff hb' (hr k hk)]
        omega_using []
      constructor
      · intro h k hk
        have := ((hI.regs (k % 16) (by omega_using [])).2.mp (h _ (by omega_using []))) (k / 16) (by rw [n_eq] at hk; omega_using [hk])
        rw [show 16 * (k / 16) + k % 16 = k by omega_using []] at this
        exact (key k hk).mp this
      · intro h e he
        exact (hI.regs e he).2.mpr fun j hj => (key _ (by omega_using [he, hj])).mpr (h _ (by rw [n_eq]; omega_using [he, hj]))
    · rw [m4, a3.mem]
      have := hI.frame
      rw [m1, m] at this
      exact this
  obtain ⟨t, s', he, ⟨hv, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rsi, .rdi] hW (writesOnly_of (by decide +kernel))
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simp)), hv⟩

/-! ### `vg_mldsa_make_hint_avx512` -/

theorem condSub_lt' {x : Nat} (h : x < 2 * q) : condSub x < q := by
  rw [condSub]; rw [show q = 8380417 from rfl] at *; split <;> omega_arith

theorem eval_append : ∀ {l l' : List Instr}, ops l = true → ∀ x, eval (l ++ l') x = eval l' (eval l x)
  | [], _, _, _ => rfl
  | i :: l, l', h, x => by
    simp only [ops, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨d, f⟩, hi⟩ := Option.isSome_iff_exists.mp h.1
    rw [List.cons_append, eval, eval, hi]
    exact eval_append h.2 _

theorem high_eval3 {g : Nat} (h : g ∈ gamma2s) (x : XReg → BitVec 32) {r : XReg} (hr : r ≠ .xmm2) :
    eval (high g .xmm3 .xmm0 .xmm2) x r = if r = .xmm3 then hiD g (x .xmm15) (x .xmm14) (x .xmm13) (x .xmm0) else x r := by
  rcases mem_gamma2s h with rfl | rfl <;> cases r <;> first | exact absurd rfl hr | rfl

theorem high_eval0 {g : Nat} (h : g ∈ gamma2s) (x : XReg → BitVec 32) {r : XReg} (hr : r ≠ .xmm2) :
    eval (high g .xmm0 .xmm1 .xmm2) x r = if r = .xmm0 then hiD g (x .xmm15) (x .xmm14) (x .xmm13) (x .xmm1) else x r := by
  rcases mem_gamma2s h with rfl | rfl <;> cases r <;> first | exact absurd rfl hr | rfl

def mhA : List Instr := [zb .vpaddd .xmm1 .xmm1 .xmm0, zb .vpsubd .xmm2 .xmm1 .xmm12, zb .vpminud .xmm1 .xmm1 .xmm2]
def mhZ : List Instr :=
  [zb .vpxord .xmm0 .xmm0 .xmm3, zb .vpaddd .xmm0 .xmm0 .xmm11, zsh .vpsrld .xmm0 .xmm0 6, zb .vpaddd .xmm10 .xmm10 .xmm0]

def mhIs (g : Nat) : List Instr :=
  mhA ++ (high g .xmm3 .xmm0 .xmm2 ++ (high g .xmm0 .xmm1 .xmm2 ++ mhZ))

theorem mh_eval {g : Nat} (h : g ∈ gamma2s) {x : XReg → BitVec 32} (hc : ∀ c ∈ hcs g ++ [(.xmm11, 63)], x c.1 = c.2)
    (h0 : (x .xmm0).toNat < q) (h1 : (x .xmm1).toNat < q) :
    (∀ c ∈ hcs g ++ [(.xmm11, 63)], eval (mhIs g) x c.1 = c.2) ∧ eval (mhIs g) x .xmm0 = mhL g (x .xmm1) (x .xmm0) ∧
      eval (mhIs g) x .xmm10 = x .xmm10 + mhL g (x .xmm1) (x .xmm0) := by
  have h15 := hc (.xmm15, BitVec.ofNat 32 (g - 1)) (by simp [hcs]); have h14 := hc (.xmm14, BitVec.ofNat 32 (qMul g)) (by simp [hcs])
  have h13 := hc (.xmm13, k13 g) (by simp [hcs]); have h12 := hc (.xmm12, qImm) (by simp [hcs])
  have h11 := hc (.xmm11, 63) (by simp [hcs])
  dsimp only at h15 h14 h13 h12 h11
  have hs : (x .xmm1 + x .xmm0).toNat < 2 * q := by
    rw [BitVec.toNat_add]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega_using [h0, h1])
  have hs' : (csubL (x .xmm1 + x .xmm0)).toNat < q := by
    rw [csubL_toNat hs]; exact condSub_lt' hs
  have e : ((hiD g (x .xmm15) (x .xmm14) (x .xmm13) (minD (x .xmm1 + x .xmm0) (x .xmm1 + x .xmm0 - x .xmm12)) ^^^
      hiD g (x .xmm15) (x .xmm14) (x .xmm13) (x .xmm0)) + x .xmm11) >>> 6 = mhL g (x .xmm1) (x .xmm0) := by
    rw [h15, h14, h13, h12, h11, minD_csub hs, hiD_eq h hs', hiD_eq h h0, mhL, BitVec.add_comm (x .xmm1)]; rfl
  have o1 : ops (high g .xmm3 .xmm0 .xmm2) = true := by rcases mem_gamma2s h with rfl | rfl <;> decide
  have o2 : ops (high g .xmm0 .xmm1 .xmm2) = true := by rcases mem_gamma2s h with rfl | rfl <;> decide
  obtain ⟨y, hy⟩ : ∃ y, y = eval (high g .xmm0 .xmm1 .xmm2) (eval (high g .xmm3 .xmm0 .xmm2) (eval mhA x)) := ⟨_, rfl⟩
  have hY : ∀ r, r ≠ .xmm2 → r ≠ .xmm0 → r ≠ .xmm3 → r ≠ .xmm1 → y r = x r := fun r n2 n0 n3 n1 => by
    rw [hy, high_eval0 h _ n2, ifn n0, high_eval3 h _ n2, ifn n3]
    cases r <;> first | exact absurd rfl n1 | exact absurd rfl n2 | rfl
  have y0 : y .xmm0 = hiD g (x .xmm15) (x .xmm14) (x .xmm13) (minD (x .xmm1 + x .xmm0) (x .xmm1 + x .xmm0 - x .xmm12)) := by
    rw [hy, high_eval0 h _ (by decide), ifp rfl]
    simp only [high_eval3 h _ (show XReg.xmm15 ≠ .xmm2 by decide), high_eval3 h _ (show XReg.xmm14 ≠ .xmm2 by decide),
      high_eval3 h _ (show XReg.xmm13 ≠ .xmm2 by decide), high_eval3 h _ (show XReg.xmm1 ≠ .xmm2 by decide), reduceCtorEq, ite_false]
    rfl
  have y3 : y .xmm3 = hiD g (x .xmm15) (x .xmm14) (x .xmm13) (x .xmm0) := by
    rw [hy, high_eval0 h _ (by decide), ifn (by decide), high_eval3 h _ (by decide), ifp rfl]; rfl
  rw [mhIs, eval_append (by decide), eval_append o1, eval_append o2, ← hy]
  refine ⟨fun c hc' => ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (hc c hc')
    simp only [hcs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl <;> exact hY _ XReg.noConfusion XReg.noConfusion XReg.noConfusion XReg.noConfusion
  · rw [← e, ← y0, ← y3, ← hY .xmm11 (by decide) (by decide) (by decide) (by decide)]; rfl
  · rw [← e, ← y0, ← y3, ← hY .xmm11 (by decide) (by decide) (by decide) (by decide),
      ← hY .xmm10 (by decide) (by decide) (by decide) (by decide)]; rfl

theorem normLt_ct : ConstantTime isa normLtK.pre normLtK.pub normLtZ :=
  VG.Taint.constantTime (A := X86_64.taint) (regsLo [.rdi, .rsp] [.rsi])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hp.1, hp.2.1]) fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2)
    (by taint_decide)

theorem normLt_verified : Verified X86_64.target normLtZ (Proof.MlDsa.normLtContract X86_64.abi) :=
  Verified.of_correct normLt_correct normLt_ct (by
    round_implies [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, normLtK, X86_64.abi, X86_64.argRegs] [normSat] using normSat)

/-- A sum over the sixteen lanes' sums. -/
theorem csum_split (f : Nat → Nat) : ∀ m, csum f (16 * m) = csum (fun e => csum (fun j => f (16 * j + e)) m) 16
  | 0 => rfl
  | m + 1 => by
    have ih := csum_split f m
    simp only [csum] at ih ⊢
    rw [Nat.mul_succ]
    simp only [csum, ih, Nat.add_zero]
    omega_using []

theorem makeHint_correct (s₀ : State) (hp : makeHintK.pre s₀) :
    ∃ t s', Exec isa makeHintZ s₀ t s' ∧ abiPreserved s₀ s' ∧ makeHintK.post s₀ s' := by
  have hg : arg32 s₀ .rdx ∈ gamma2s := hp.2.2.2.2.2.2.2.1
  have hz : Reduced s₀.mem (s₀.gpr .rdi) := hp.2.2.2.2.2.2.2.2.1
  have hr : Reduced s₀.mem (s₀.gpr .rsi) := hp.2.2.2.2.2.2.2.2.2
  let F : Nat → BitVec 32 := fun k => mhL (arg32 s₀ .rdx) (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)
  have hF : ∀ k < 256, (F k).toNat ≤ 1 := fun k hk => mhL_le hg (hz k (by rw [n_eq]; exact hk)) (hr k (by rw [n_eq]; exact hk))
  have hW : WP isa makeHintZ s₀ fun s' => Frame [pR (s₀.gpr .rcx)] s₀.mem s'.mem ∧
      (∀ k < 256, coeffAt s'.mem (s₀.gpr .rcx) k = F k) ∧ ((s'.gpr .rax).setWidth 32).toNat = csum (fun k => (F k).toNat) 256 := by
    refine byGamma_ok (.inr ⟨rfl, rfl⟩) hg (P := fun s' => Frame [pR (s₀.gpr .rcx)] s₀.mem s'.mem ∧
      (∀ k < 256, coeffAt s'.mem (s₀.gpr .rcx) k = F k) ∧
      ∀ e < 16, (s'.zdword .xmm10 e).toNat = csum (fun j => (F (16 * j + e)).toNat) 16)
      (fun g hg' hge s h10 hm hk => ?_) fun s ⟨hf, hc, hv⟩ => ?_
    · refine WP.seq (WP.mono (show WP isa (.block (csts (hcs g ++ [(.xmm11, 63), (.xmm10, 0)]))) s _ from csts_ok (by simp [hcs]) s)
        fun s1 ⟨c1, _, k1, m1⟩ => ?_)
      have g1 : s1.gpr .rdi = s₀.gpr .rdi := by rw [k1.gpr (by decide), hk.gpr (by decide)]
      have g3 : s1.gpr .rsi = s₀.gpr .rsi := by rw [k1.gpr (by decide), hk.gpr (by decide)]
      have g2 : s1.gpr .r10 = s₀.gpr .rcx := by rw [k1.gpr (by decide), h10]
      have hb : ([zld .xmm0 .rsi, zld .xmm1 .rdi, zb .vpaddd .xmm1 .xmm1 .xmm0, zb .vpsubd .xmm2 .xmm1 .xmm12, zb .vpminud .xmm1 .xmm1 .xmm2] ++
          high g .xmm3 .xmm0 .xmm2 ++ high g .xmm0 .xmm1 .xmm2 ++
          [zb .vpxord .xmm0 .xmm0 .xmm3, zb .vpaddd .xmm0 .xmm0 .xmm11, zsh .vpsrld .xmm0 .xmm0 6, zb .vpaddd .xmm10 .xmm10 .xmm0,
            zst .r10 .xmm0, zadd .rdi 1, zadd .rsi 1, zadd .r10 1]) =
          lds [(.xmm0, .rsi), (.xmm1, .rdi)] ++ (mhIs g ++ (sto (some (.r10, .xmm0)) ++ adds [.rdi, .rsi, .r10])) := by
        rcases mem_gamma2s hg' with rfl | rfl <;> rfl
      rw [hb]
      refine WP.mono (zloop_ok (o := some (.r10, .xmm0)) (v := F)
        (K := fun i e x => (∀ c ∈ hcs g ++ [(.xmm11, 63)], x c.1 = c.2) ∧ (x .xmm10).toNat = csum (fun j => (F (16 * j + e)).toNat) i)
        (by decide) (by decide) (fun l hl => ?_) (fun w hw => ?_) (by rcases mem_gamma2s hg' with rfl | rfl <;> decide)
        (fun e he => ⟨fun c hc => c1 e he c (by
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ hc
          · cases List.mem_singleton.mp hc; simp), by
          show (s1.zdword .xmm10 e).toNat = 0
          rw [show s1.zdword .xmm10 e = 0 from c1 e he (.xmm10, 0) (by simp)]; rfl⟩)
        fun i hi' e he x hx => ?_) fun s2 hI => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨by decide, by rw [g3, k1.2.1, hk.2.1, hp.1]; simp, fun w hw => by cases hw; exact .inr (by rw [g3, g2]; exact hp.2.2.2.1)⟩
        · exact ⟨by decide, by rw [g1, k1.2.1, hk.2.1, hp.1]; simp, fun w hw => by cases hw; exact .inr (by rw [g1, g2]; exact hp.2.2.1)⟩
      · cases hw; exact ⟨by decide, by rw [g2, k1.2.2, hk.2.2, hp.2.1]; simp⟩
      · obtain ⟨y, hy⟩ : ∃ y, y = ldv s1.mem s1.gpr (16 * i + e) [(.xmm0, .rsi), (.xmm1, .rdi)] x := ⟨_, rfl⟩
        have h0 : y .xmm0 = coeffAt s₀.mem (s₀.gpr .rsi) (16 * i + e) := by rw [hy, ← hm, ← m1, ← g3]; rfl
        have h1 : y .xmm1 = coeffAt s₀.mem (s₀.gpr .rdi) (16 * i + e) := by rw [hy, ← hm, ← m1, ← g1]; rfl
        have hlt : 16 * i + e < 256 := by omega_using [hi', he]
        obtain ⟨a, b, c⟩ := mh_eval hg' (x := y) (fun c hc => by
          refine Eq.trans ?_ (hx.1 c hc)
          simp only [hcs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> (rw [hy]; rfl)) (by rw [h0]; exact hr _ (by rw [n_eq]; exact hlt))
          (by rw [h1]; exact hz _ (by rw [n_eq]; exact hlt))
        have e1 : mhL g (y .xmm1) (y .xmm0) = F (16 * i + e) := by rw [h0, h1, ← hge]
        have h10' : y .xmm10 = x .xmm10 := by rw [hy]; rfl
        rw [← hy]
        refine ⟨⟨a, ?_⟩, fun w hw => by cases hw; exact b.trans e1⟩
        rw [c, e1, h10', BitVec.toNat_add, hx.2, csum]
        refine Nat.mod_eq_of_lt ?_
        have := Arith.YHintL.csum_le (f := fun j => (F (16 * j + e)).toNat) (m := i) fun j hj => hF _ (by omega_using [hj, he, hi'])
        have h2 := hF _ hlt
        omega_using [this, h2, hi']
      · have hf := hI.frame; have hc := hI.coeff _ rfl
        rw [Option.map_some, Option.toList_some, m1, hm, g2] at hf
        dsimp only at hc
        rw [g2] at hc
        exact ⟨hf, fun k hk => by rw [hc k hk, ifp hk], fun e he => (hI.regs e he).2⟩
    · rw [show (total .xmm10 .xmm0 ++ [.movqR .rax .xmm10, .mov32 .rax (.reg .rax)] ++ yepi) = fold4 .vpaddd .xmm10 .xmm0 ++
        (([.movqR .rax .xmm10, .mov32 .rax (.reg .rax)] : List Instr) ++ yepi) from rfl, WP.block_append_iff]
      refine WP.mono (fold4_ok (f := (· + ·)) rfl (by decide) s) fun s3 ⟨v3, a3⟩ => ?_
      rw [WP.block_append_iff]
      refine WP.mono (Q := fun (s4 : State) => s4.gpr .rax = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 0 64 (s3.xmm .xmm10))) ∧ s4.mem = s3.mem)
        (by xrun; first | done | exact ⟨rfl, rfl⟩ | rfl) fun s4 ⟨h4, m4⟩ => WP.mono (yepi_ok s4) fun s5 ⟨m5, g5⟩ => ?_
      rw [m5, m4, a3.mem, g5, h4, VG.Proof.MlDsa.X86_64.Round.sw3264, movq_low, v3, f16_add hv fun e he =>
        Arith.YHintL.csum_le (m := 16) fun j hj => hF _ (by omega_using [he, hj])]
      exact ⟨hf, hc, (csum_split (fun k => (F k).toNat) 16).symm⟩
  obtain ⟨t, s', he, ⟨hf, hv, hax⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r10] hW (writesOnly_of (by decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simpa using hp.2.2.2.2.2.2.1)), ?_, ?_⟩
  · refine hintIs_of_toNat fun k hk' => ?_
    apply BitVec.eq_of_toNat_eq
    rw [hv k hk', mhL_toNat hg (hz k hk') (hr k hk'), zipWith_get _ _ _ hk', VG.Proof.MlDsa.Round.polyAt_get _ _ hk', VG.Proof.MlDsa.Round.polyAt_get _ _ hk']
    simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide))).symm
  · have e := csum_onesFrom (Vector.zipWith (Spec.MlDsa.makeHint (arg32 s₀ .rdx)) (polyAt s₀.mem (s₀.gpr .rdi))
      (polyAt s₀.mem (s₀.gpr .rsi))) (fun k => (F k).toNat) (fun k hk' => by
        rw [zipWith_get _ _ _ (by rw [n_eq]; exact hk'), VG.Proof.MlDsa.Round.polyAt_get _ _ (by rw [n_eq]; exact hk'),
          VG.Proof.MlDsa.Round.polyAt_get _ _ (by rw [n_eq]; exact hk')]
        exact mhL_toNat hg (hz k (by rw [n_eq]; exact hk')) (hr k (by rw [n_eq]; exact hk'))) 256 (Nat.le_refl _)
    obtain e0 : onesFrom (Vector.zipWith (Spec.MlDsa.makeHint (arg32 s₀ .rdx)) (polyAt s₀.mem (s₀.gpr .rdi))
        (polyAt s₀.mem (s₀.gpr .rsi))) 256 = 0 := onesFrom_n _
    rw [hax, hintOnes_single]
    omega_using [e, e0]

theorem makeHint_ct : ConstantTime isa makeHintK.pre makeHintK.pub makeHintZ :=
  VG.Taint.constantTime (A := X86_64.taint) (regsLo [.rdi, .rsi, .rcx, .rsp] [.rdx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]) fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2.2.2)
    (by taint_decide)

theorem makeHint_verified : Verified X86_64.target makeHintZ (Proof.MlDsa.makeHintContract X86_64.abi) :=
  Verified.of_correct makeHint_correct makeHint_ct (by
    round_implies [Proof.MlDsa.makeHintContract, Proof.MlDsa.makeHintSig, makeHintK, hintK, X86_64.abi, X86_64.argRegs] [hintSat]
      using hintSat)

end

end VG.Proof.MlDsa.X86_64.Round.Avx512
