module

public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Comb
public import VerifiedGarbage.Proof.Weierstrass.OddComb
public import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Framework.AArch64.InterleaveTable
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# P-521's multiples of the generator in nine limbs of 58 bits (AArch64)

`Impl/Fe58/AArch64/P521Comb.lean`.
-/

-- separate module: the comb's proofs, which a change to the function's literal or its checks does not rebuild
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Comb
open VG.Proof.Mont (off word ofs)
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb

variable {b : Addr}

theorem _root_.VG.Proof.Fe58.AArch64.Kv.mono {rs : List Reg} {vs vs' : List VReg} {W : Nat → Prop} {m m' : M} (h : Kv rs vs W m m') (hv : ∀ r ∈ vs, r ∈ vs') : Kv rs vs' W m m' :=
  ⟨h.g, fun r hr => h.v r fun c => hr (hv r c), h.w⟩

theorem _root_.VG.Proof.Fe58.AArch64.Kv.mono' {rs rs' : List Reg} {vs : List VReg} {W W' : Nat → Prop} {m m' : M} (h : Kv rs vs W m m') (hr : ∀ r ∈ rs, r ∈ rs')
    (hW : ∀ i, W i → W' i) : Kv rs' vs W' m m' :=
  ⟨fun r h' => h.g r fun c => h' (hr r c), h.v, fun i hi => h.w i fun c => hi (hW i c)⟩

theorem _root_.VG.Proof.Fe58.AArch64.T.env' {c : Prog isa} {m : M} {Q : M → Prop} (h : T b c m Q) : T b c m fun m' => Q m' ∧ m'.e = m.e :=
  T.env (T.mono h fun _ q e => ⟨q, e⟩)

/-! ## A product and loads from the table, woven -/

/-- A scalar instruction that stores only into the area, at `x0` or where the result goes. -/
def scal1 (i : Instr) : Bool :=
  scalOk .x0 .x30 1024 i && scalOk .x0 OP 1024 i || scalOk OP .x30 1024 i && scalOk OP .x0 1024 i

/-- The table's nine entries are apart from where the product's instructions store. -/
structure Ap (s : State) : Prop where
  x0 : TabApart .x0 .x30 1024 1296 s
  op : TabApart OP .x30 1024 1296 s

/-- A pair of loads or stores as two. -/
def two : Instr → Option (Instr × Instr)
  | .ldp t t' n o => if t ≠ t' ∧ t ≠ n ∧ o % 8 = 0 ∧ o ≤ 504 then some (.ldr .x t n o, .ldr .x t' n (o + 8)) else none
  | .stp t t' n o => if o % 8 = 0 ∧ o ≤ 504 then some (.str .x t n o, .str .x t' n (o + 8)) else none
  | _ => none

theorem addr_x (s : State) (n : Reg) {o : Nat} (h : o % 8 = 0) (h' : o < 8 * 4096) : addr s Size.x.bytes n o = some (s.gpr n + BitVec.ofNat 64 o) :=
  ite_eq_left ⟨h, h'⟩

theorem two_ok {i x y : Instr} (h : two i = some (x, y)) (s : State) : exec i s = (exec x s).bind (exec y) := by
  unfold two at h
  split at h
  · rename_i t t' n o
    split at h
    · rename_i c
      cases h
      have e2 (x : BitVec 64) : (s.write .x t x).gpr n + BitVec.ofNat 64 (o + 8) = s.gpr n + BitVec.ofNat 64 o + 8 := by
        rw [show (s.write .x t x).gpr n = s.gpr n from ite_eq_right fun e => c.2.1 e.symm, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      refine (ite_eq_left ⟨c.1, c.2.2⟩).trans ?_
      show _ = ((addr s Size.x.bytes n o).bind _).bind _
      rw [addr_x s n c.2.2.1 (by omega)]
      show (s.load (s.gpr n + BitVec.ofNat 64 o) 8).bind _ = ((s.load (s.gpr n + BitVec.ofNat 64 o) 8).map _).bind _
      cases s.load (s.gpr n + BitVec.ofNat 64 o) 8 with
      | none => rfl
      | some v =>
        show _ = (addr _ Size.x.bytes n (o + 8)).bind _
        rw [addr_x _ n (by omega) (by omega)]
        show _ = ((s.write .x t v).load ((s.write .x t v).gpr n + BitVec.ofNat 64 (o + 8)) 8).map _
        rw [e2]
        rfl
    · cases h
  · rename_i t t' n o
    split at h
    · rename_i c
      cases h
      refine (ite_eq_left c).trans ?_
      show _ = ((addr s Size.x.bytes n o).bind _).bind _
      rw [addr_x s n c.1 (by omega)]
      show _ = (s.store (s.gpr n + BitVec.ofNat 64 o) 8 _).bind _
      refine Option.bind_congr fun u hu => ?_
      have k : u.gpr = s.gpr := by
        unfold State.store at hu
        split at hu
        · cases hu; rfl
        · cases hu
      show _ = (addr u Size.x.bytes n (o + 8)).bind _
      rw [addr_x u n (by omega) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
      show _ = u.store _ 8 ((u.gpr t').setWidth 64)
      rw [k]
      rfl
    · cases h
  · cases h

/-- The product's instructions: no vector registers, and stores only into the area. -/
def scal (i : Instr) : Bool := match two i with
  | some (x, y) => scal1 x && scal1 y
  | none => scal1 i

theorem scal1_keeps {i : Instr} (h : scal1 i = true) {s s' : State} (e : exec i s = some s') (a : Ap s) : Ap s' := by
  have k : s'.gpr .x0 = s.gpr .x0 ∧ s'.gpr OP = s.gpr OP ∧ s'.gpr .x30 = s.gpr .x30 := by
    simp only [scal1, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨(Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxt⟩
    · exact ⟨(Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps p e).hxt⟩
  exact ⟨fun o ho t ht => by rw [k.1, k.2.2]; exact a.x0 o ho t ht, fun o ho t ht => by rw [k.2.1, k.2.2]; exact a.op o ho t ht⟩

theorem scal_keeps {i : Instr} (h : scal i = true) {s s' : State} (e : exec i s = some s') (a : Ap s) : Ap s' := by
  unfold scal at h
  split at h
  · rename_i x y t
    rw [two_ok t] at e
    cases k : exec x s with
    | none => rw [k] at e; cases e
    | some u => rw [k] at e; exact scal1_keeps (Bool.and_eq_true_iff.mp h).2 e (scal1_keeps (Bool.and_eq_true_iff.mp h).1 k a)
  · exact scal1_keeps h e a

theorem vec_keeps {i : Instr} (h : vecOk .x30 1296 i = true) {s s' : State} (e : exec i s = some s') (a : Ap s) : Ap s' :=
  ⟨Interleave.vec_preserves h s s' a.x0 e, Interleave.vec_preserves h s s' a.op e⟩

theorem comm1 {x y : Instr} (hx : scal1 x = true) (hy : vecOk .x30 1296 y = true) : VG.Interleave.CommuteOn isa Ap x y := fun s a => by
  simp only [scal1, Bool.or_eq_true, Bool.and_eq_true] at hx
  rcases hx with ⟨p, -⟩ | ⟨p, -⟩
  · exact Interleave.comm_tab p hy s a.x0
  · exact Interleave.comm_tab p hy s a.op

theorem comm {x y : Instr} (hx : scal x = true) (hy : vecOk .x30 1296 y = true) : VG.Interleave.CommuteOn isa Ap x y := fun s a => by
  unfold scal at hx
  split at hx
  · rename_i x1 x2 t
    have h1 : (exec x1 s).bind (exec y) = (exec y s).bind (exec x1) := comm1 (Bool.and_eq_true_iff.mp hx).1 hy s a
    show (exec x s).bind (exec y) = (exec y s).bind (exec x)
    rw [two_ok t, show exec x = fun u => (exec x1 u).bind (exec x2) from funext (two_ok t)]
    refine Eq.trans ?_ ((congrArg (·.bind (exec x2)) h1).trans (Option.bind_assoc ..))
    cases k : exec x1 s with
    | none => rfl
    | some u => exact comm1 (Bool.and_eq_true_iff.mp hx).2 hy u (scal1_keeps (Bool.and_eq_true_iff.mp hx).1 k a)
  · exact comm1 hx hy s a

/-- A product woven with loads from the table runs as the loads and then the product. -/
theorem weave_ok {x y : List Instr} (hx : x.all scal = true) (hy : y.all (vecOk .x30 1296) = true) {s : State} (a : Ap s) {Q : State → Prop}
    (h : WP isa (.block (y ++ x)) s Q) : WP isa (.block (Impl.Weave.weave x y)) s Q :=
  VG.Interleave.WP.merge (Interleave.merge_swap (VG.Interleave.weave_merge x y))
    ⟨fun y h _ _ a e => vec_keeps (List.all_eq_true.mp hy y h) e a, fun x h _ _ a e => scal_keeps (List.all_eq_true.mp hx x h) e a,
      fun y hy' x hx' s a => (comm (List.all_eq_true.mp hx x hx') (List.all_eq_true.mp hy y hy') s a).symm⟩ a h

theorem scal_mul : (mulC false).all scal = true := by decide +kernel

theorem vec_sel : sel9.all (vecOk .x30 1296) = true := by decide +kernel

/-! ## Entries of a table -/

/-- A table of 64 entries of 144 bytes at `τ`, outside the area, which can be read. -/
structure Tn (b : Addr) (E : Env) (τ : Addr) : Prop where
  rd : ∀ o, o + 16 ≤ 9216 → InRegions E.rg (τ + BitVec.ofNat 64 o) 16
  ap : ∀ o < 9216, 4096 ≤ ofs b (τ + BitVec.ofNat 64 o)

theorem ldq_ok {m : M} {τ : Addr} (H : Tn b m.e τ) {n : Reg} {u o : Nat} (hn : m.g n = τ + BitVec.ofNat 64 u) (h : u + o + 16 ≤ 9216) (ho : o % 16 = 0) (t : VReg) :
    ex b (.ldrq t n o) m = some (m.setV t (m.e.o.read (τ + BitVec.ofNat 64 (u + o)) 16)) := by
  have e : m.g n + BitVec.ofNat 64 o = τ + BitVec.ofNat 64 (u + o) := by rw [hn, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx : m.ix b n o = none := by
    refine ite_eq_right fun c => ?_
    have k := H.ap (u + o) (by omega)
    rw [← e] at k
    have k' : 4096 ≤ (m.g n + BitVec.ofNat 64 o - b).toNat := k
    have e' : m.g n + BitVec.ofNat 64 o - b = (m.g n - b) + BitVec.ofNat 64 o := by grind
    rw [e', BitVec.toNat_add, BitVec.toNat_ofNat] at k'
    omega_using [c, k']
  have ht : m.tab b (τ + BitVec.ofNat 64 (u + o)) = some (m.e.o.read (τ + BitVec.ofNat 64 (u + o)) 16) :=
    ite_eq_left ⟨H.rd _ h, fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact H.ap _ (by omega)⟩
  simp only [ex, ho, ite_true, hx, e, ht, show o < 65536 by omega, Option.map_some]

/-- The pair of words `i` of entry `x`, once `e` entries are read. -/
def tq (E : Env) (τ : Addr) (x : BitVec 64) (e i : Nat) : BitVec 128 := if x.toNat < e then E.o.read (τ + BitVec.ofNat 64 (144 * x.toNat + 16 * i)) 16 else 0

/-- A selection after `e` entries. -/
structure Se (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  a : m.v .v24 = dup2 x
  c : m.v .v19 = dup2 (BitVec.ofNat 64 e)
  o : m.v .v20 = dup2 1
  q : ∀ i < 9, m.v (Q i) = tq m.e τ x e i

/-- What changes only `selV`. -/
structure Vs (m m' : M) : Prop where
  g : m'.g = m.g
  w : m'.w = m.w
  e : m'.e = m.e
  v : ∀ r, r ∉ selV → m'.v r = m.v r

theorem Vs.trans {m m' m'' : M} (h : Vs m m') (k : Vs m' m'') : Vs m m'' :=
  ⟨k.g.trans h.g, k.w.trans h.w, k.e.trans h.e, fun r hr => (k.v r hr).trans (h.v r hr)⟩

theorem Vs.set {m m' : M} (h : Vs m m') {d : VReg} (hd : d ∈ selV) (x : BitVec 128) : Vs m (m'.setV d x) :=
  ⟨h.g, h.w, h.e, fun r hr => (M.vn _ _ fun e => hr (by rw [e]; exact hd)).trans (h.v r hr)⟩

theorem sel1_ok {τ : Addr} {x : BitVec 64} {e t : Nat} {m : M} (H : Tn b m.e τ) (ht : t < 9) (he : e + 9 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (144 * e)) (I : Se τ x (e + t) m) :
    T b (.block (([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
      ((List.range 9).flatMap fun i => [.ldrq .v17 .x30 (144 * t + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]))) m fun m' => Se τ x (e + t + 1) m' ∧ Vs m m' := by
  have hj : x = BitVec.ofNat 64 (e + t) ↔ x.toNat = e + t := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (m.v .v19) (m.v .v24) = if x.toNat = e + t then BitVec.allOnes 128 else 0 := by
    rw [I.c, I.a, cmeq_dup2]
    exact ite_congr (propext (eq_comm.trans hj)) (fun _ => rfl) fun _ => rfl
  have e19 : VArr.d2.map2 (fun _ x y => x + y) (m.v .v19) (m.v .v20) = dup2 (BitVec.ofNat 64 (e + t + 1)) := by
    rw [I.c, I.o]
    simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.ofNat_add]
    rfl
  let m1 := (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).setV .v19 (dup2 (BitVec.ofNat 64 (e + t + 1)))
  refine T.app (T.run (m' := m1) ?_ ?_)
  · simp only [run, ex, VOp.eval, M.st, Option.map_some, Option.bind_some, e18]
    rw [show (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).v .v19 = m.v .v19 from rfl, show (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).v .v20 = m.v .v20 from rfl, e19]
  have k1 : Vs m m1 := (Vs.set ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ (by decide) _).set (by decide) _
  refine T.mono (T.each (fun i m' => (∀ n < 9, m'.v (Q n) = tq m.e τ x (e + t + (if n < i then 1 else 0)) n) ∧ m'.v .v18 = m1.v .v18 ∧
    m'.v .v19 = m1.v .v19 ∧ m'.v .v20 = m1.v .v20 ∧ m'.v .v24 = m1.v .v24 ∧ Vs m m') (fun i hi m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_)
    ⟨fun n hn => ?_, rfl, rfl, rfl, rfl, k1⟩) fun m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_
  · have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨y, hy⟩ : ∃ y, m.e.o.read (τ + BitVec.ofNat 64 (144 * e + (144 * t + 16 * i))) 16 = y := ⟨_, rfl⟩
    refine T.cons (m' := m2.setV .v17 y) ?_ (T.cons (m' := (m2.setV .v17 y).setV (Q i) (if x.toNat = e + t then y else m2.v (Q i))) ?_ (T.nil ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · rw [ldq_ok (τ := τ) (u := 144 * e) (by rw [k2.e]; exact H) (by rw [k2.g]; exact hn) (by omega) (by omega), k2.e, hy]
    · simp only [ex, VOp.eval, M.st, Option.map_some, M.setV, ite_true, hq.1, ite_false]
      rw [show (if VReg.v18 = VReg.v17 then y else m2.v .v18) = if x.toNat = e + t then BitVec.allOnes 128 else 0 from a2, bit_mask]
    · have en : ∀ r, r ≠ Q i → r ≠ .v17 → ((m2.setV .v17 y).setV (Q i) (if x.toNat = e + t then y else m2.v (Q i))).v r = m2.v r := fun r h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)
      by_cases e' : n = i
      · subst e'
        refine (ite_eq_left rfl).trans ?_
        rw [q2 n hi, ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n)]
        unfold tq
        by_cases hx' : x.toNat = e + t
        · rw [ite_eq_left hx', ite_eq_left (by omega), ← hy]
          exact congrArg (fun k => m.e.o.read (τ + BitVec.ofNat 64 k) 16) (by omega)
        · rw [ite_eq_right hx']
          exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · have h17 := Q_nq n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h17
        rw [en _ (Q_ne n hn i hi e') h17.1, q2 n hn]
        exact congrArg (fun k => tq m.e τ x (e + t + k) n) (by split <;> split <;> omega)
    · exact ((M.vn _ _ (Ne.symm hq.2.1)).trans (M.vn _ _ (by decide))).trans a2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.1)).trans (M.vn _ _ (by decide))).trans c2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.1)).trans (M.vn _ _ (by decide))).trans o2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.2.1)).trans (M.vn _ _ (by decide))).trans d2
    · exact (k2.set (by decide) _).set (Q_mem hi) _
  · have hq := Q_nq n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact ((ite_eq_right hq.2.2.1).trans (ite_eq_right hq.2.1)).trans (I.q n hn)
  · refine ⟨⟨d2.trans ?_, c2.trans (M.vs _ _ _), o2.trans ?_, fun i hi => ?_⟩, k2⟩
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.a
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.o
    · rw [q2 i hi, ite_eq_left hi, k2.e]

/-- Nine entries. -/
theorem sel9_ok {τ : Addr} {x : BitVec 64} {e : Nat} {m : M} (H : Tn b m.e τ) (he : e + 9 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (144 * e)) (I : Se τ x e m) :
    T b (.block sel9) m fun m' => Se τ x (e + 9) m' ∧ Vs m m' :=
  T.each (fun t m' => Se τ x (e + t) m' ∧ Vs m m') (fun t ht m' ⟨I', k⟩ => T.mono (sel1_ok (by rw [k.e]; exact H) ht he (by rw [k.g]; exact hn) I') fun _ ⟨J, k'⟩ => ⟨J, k.trans k'⟩)
    ⟨I, rfl, rfl, rfl, fun _ _ => rfl⟩

/-! ## Steps that select -/

/-- A selection after `e` entries, and where the next one is. -/
structure Sp (b : Addr) (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  s : Se τ x e m
  p : (m.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (144 * e)
  H : Tn b m.e τ

theorem Sp.kv {τ : Addr} {x : BitVec 64} {e : Nat} {m m' : M} (h : Sp b τ x e m) (hv : m'.v = m.v) (he : m'.e = m.e) : Sp b τ x e m' := by
  obtain ⟨⟨a, c, o, q⟩, p, H⟩ := h
  exact ⟨⟨by rw [hv]; exact a, by rw [hv]; exact c, by rw [hv]; exact o, fun i hi => by rw [hv, he]; exact q i hi⟩, by rw [hv]; exact p, by rw [he]; exact H⟩

theorem ap_of {τ : Addr} {e u : Nat} {s : State} (H : Tn b (look b s).e τ) (h0 : (look b s).g .x0 = b) (ho : (look b s).g OP = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 9 ≤ 64) (hn : (look b s).g .x30 = τ + BitVec.ofNat 64 (144 * e)) : Ap s := by
  have k (v : Nat) (hv : v < 4096) (t : Nat) (ht : t < 1296) : b + BitVec.ofNat 64 v ≠ s.gpr .x30 + BitVec.ofNat 64 t := fun c => by
    have a := H.ap (144 * e + t) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hn] at a
    have a' : 4096 ≤ (s.gpr .x30 + BitVec.ofNat 64 t - b).toNat := a
    rw [← c, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at a'
    omega
  refine ⟨fun o ho t ht c => k o (by omega) t ht ?_, fun o ho' t ht c => k (u + o) (by omega) t ht ?_⟩
  · rw [← c]; exact congrArg (· + _) h0.symm
  · rw [← c, BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + _) ho.symm

theorem weave_t {τ : Addr} {e u : Nat} {m : M} (H : Tn b m.e τ) (h0 : m.g .x0 = b) (ho : m.g OP = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 9 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (144 * e)) {Q : M → Prop} (h : T b (.block (sel9 ++ mulC false)) m Q) :
    T b (.block (Impl.Weave.weave (mulC false) sel9)) m Q := fun s hs hm => by
  subst hm
  exact weave_ok scal_mul vec_sel (ap_of H h0 ho hu he hn) (h s hs rfl)

/-- The lanes of `v29`, with one written. -/
theorem ln29 (x : BitVec 128) (y : BitVec 64) {i j : Nat} (hi : i < 2) (hj : j < 2) : (setLane x 64 i y).extractLsb' (64 * j) 64 = if i = j then y else x.extractLsb' (64 * j) 64 := by
  exact extract_setLane64 x y hi hj

theorem num0 : num (fun _ => 0) = 0 := by simp only [num, sumN, Nat.zero_mul, Nat.add_zero]

/-- A product with nine entries' selection. -/
theorem mulS_ok {τ : Addr} {x : BitVec 64} {e u : Nat} (hu : Rng u) (hu' : 8 * u + 1024 ≤ 4096) {a c : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61)
    {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) {m : M} (h : Opd b u a c m) (I : Sp b τ x e m) (he : e + 9 ≤ 64) :
    T b mulS m fun m' => Res Z u (num a * num c) m' ∧ Sp b τ x (e + 9) m' ∧ Kv (.x30 :: mulR) (.v29 :: selV) (fun j => j < 36 ∨ u ≤ j ∧ j < u + 9) m m' := by
  refine T.callE fun n gn vn wn en => ?_
  have In := I.kv vn en
  have k0 : Kv [.x30, .x16, .x17] [] nW m n := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact gn r hr.1 hr.2.1 hr.2.2, fun _ _ => by rw [vn], fun i _ => by rw [wn]⟩
  rw [List.append_assoc]
  obtain ⟨n1, hn1⟩ : ∃ n1, (n.setV .v29 (setLane (n.v .v29) 64 0 (n.g .x30))).set .x30 ((setLane (n.v .v29) 64 0 (n.g .x30)).extractLsb' (64 * 1) 64) = n1 := ⟨_, rfl⟩
  refine T.app (T.cons (ins_ex (by decide)) (T.cons (m' := n1) (by rw [← hn1]; rfl) (T.nil ?_)))
  have p1 : n1.g .x30 = τ + BitVec.ofNat 64 (144 * e) := by rw [← hn1]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans In.p
  have l1 : (n1.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by rw [← hn1]; exact (ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)
  have e1 : n1.e = m.e := by rw [← hn1]; exact en
  have k1 : Kv [.x30] [.v29] nW n n1 := by
    rw [← hn1]
    exact ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  clear hn1
  have v1 : ∀ r, r ≠ .v29 → n1.v r = n.v r := fun r hr => k1.v r (by simp [hr])
  have S1 : Se τ x e n1 := ⟨(v1 _ (by decide)).trans In.s.a, (v1 _ (by decide)).trans In.s.c, (v1 _ (by decide)).trans In.s.o,
    fun i hi => by rw [v1 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e1, ← en]; exact In.s.q i hi⟩
  have k1' : Kv [.x30, .x16, .x17] [.v29] nW m n1 := (k0.mono (by simp)).trans k1 (by decide) (by simp) fun _ h => h
  have H1 : Tn b n1.e τ := by rw [e1]; exact I.H
  have O1 : Opd b u a c n1 := ⟨fun i hi => by rw [k1'.g _ ((by decide : ∀ i < 9, A i ∉ [.x30, .x16, .x17]) i hi)]; exact h.a i hi,
    fun i hi => by rw [k1'.g _ ((by decide : ∀ i < 9, B i ∉ [.x30, .x16, .x17]) i hi)]; exact h.c i hi, (k1'.g _ (by decide)).trans h.x0, (k1'.g _ (by decide)).trans h.op,
    (congrArg _ (k1'.g _ (by decide))).trans h.msk⟩
  refine T.app (weave_t (e := e) H1 O1.x0 O1.op hu' he p1 ?_)
  refine T.app (T.mono (sel9_ok H1 he p1 S1) fun n2 ⟨S2, k2⟩ => ?_)
  have O2 : Opd b u a c n2 := ⟨by rw [k2.g]; exact O1.a, by rw [k2.g]; exact O1.c, by rw [k2.g]; exact O1.x0, by rw [k2.g]; exact O1.op, by rw [k2.g]; exact O1.msk⟩
  refine T.mono (T.env' (mulC_ok (e := fun _ => 0) hu ha hc hZ false O2 fun _ _ => rfl)) fun n3 ⟨⟨q3, k3⟩, e3⟩ => ?_
  have g3 : n3.g .x30 = τ + BitVec.ofNat 64 (144 * e) := (k3.g _ (by decide)).trans ((congrFun k2.g _).trans p1)
  have v29 : n3.v .v29 = n1.v .v29 := by rw [k3.v]; exact k2.v _ (by decide)
  obtain ⟨n4, hn4⟩ : ∃ n4, ((n3.set .x30 (n3.g .x30 + 1296#64)).setV .v29 (setLane (n3.v .v29) 64 1 (n3.g .x30 + 1296#64))).set .x30 ((setLane (n3.v .v29) 64 1 (n3.g .x30 + 1296#64)).extractLsb' (64 * 0) 64) = n4 := ⟨_, rfl⟩
  refine T.run (m' := n4) (by rw [← hn4]; rfl) ?_
  have p4 : (n4.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (144 * (e + 9)) := by
    rw [← hn4]
    refine ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans ?_
    rw [g3, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  have g4 : n4.g .x30 = n.g .x30 := by
    rw [← hn4]
    exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans (by rw [v29]; exact l1)
  have k4 : Kv [.x30] [.v29] nW n3 n4 := by
    rw [← hn4]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have e4 : n4.e = n2.e := by rw [← hn4]; exact e3
  have w4 : n4.w = n3.w := funext fun i => k4.w i id
  clear hn4
  have v4 : ∀ r, r ≠ .v29 → n4.v r = n2.v r := fun r hr => (k4.v r (by simp [hr])).trans (by rw [k3.v])
  refine ⟨g4, ⟨fun i hi => ?_, ?_⟩, ⟨⟨(v4 _ (by decide)).trans S2.a, (v4 _ (by decide)).trans S2.c, (v4 _ (by decide)).trans S2.o,
    fun i hi => by rw [v4 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e4]; exact S2.q i hi⟩, p4, by rw [e4, k2.e]; exact H1⟩, ?_⟩
  · rw [M.l, w4]; exact q3.lt i hi
  · rw [show n4.l u = n3.l u by unfold M.l; rw [w4]]
    obtain ⟨K, K', q⟩ := q3.eq
    exact ⟨K, K', by rw [q, num0]; exact congrArg (· + _) (Nat.add_zero _)⟩
  · have k12 : Kv [.x30, .x16, .x17] (.v29 :: selV) nW m n2 := (k1'.mono (by simp)).trans ⟨fun _ _ => by rw [k2.g], k2.v, fun _ _ => by rw [k2.w]⟩ (rs' := []) (by simp) (fun _ h => .tail _ h) fun _ h => h
    exact ((k12.mono' (by decide) fun _ h => absurd h id).trans (k3.kv []) (by decide) (by simp) fun _ h => h).trans k4 (by decide) (by simp) fun _ h => absurd h id

variable {p : Nat} [NeZero p]

abbrev spV : List VReg := .v29 :: selV

/-- A step with nine entries' selection. -/
theorem stepS_ok {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {τ : Addr} {x : BitVec 64} {k : Nat} (hk : k + 9 ≤ 64) {E : Nat → Fin p} {V : List Nat} {m : M} (c : Cx b m)
    (hV : Sv E V m) (I : Sp b τ x k m) {o : Nat} {e f : Fo} (hs : okS ⟨o, e, some f, .no⟩ = true) (ho' : o < 42) (hr : ∀ n ∈ rdS ⟨o, e, some f, .no⟩, n ∈ V) :
    T b (stepS ⟨o, e, some f, .no⟩) m fun m' => Sv (upd E o (Step.ev E ⟨o, e, some f, .no⟩)) (o :: V) m' ∧ Sp b τ x (k + 9) m' ∧ Kv stepR spV (wrS o) m m' := by
  have rd : ∀ n ∈ rdS ⟨o, e, some f, .no⟩, okN n = true ∧ ∀ i < 9, m.sl n i < lm n := fun n hn => ⟨hV.ok n (hr n hn), hV.lt n (hr n hn)⟩
  refine T.seq (T.mono (T.env' (pre_ok c.x0 hs rd)) fun m₁ ⟨h, e1⟩ => ?_)
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨ho, h14⟩, he⟩, hf⟩, -⟩ := hs
  have re : ∀ n ∈ rdF e, n ∈ rdS ⟨o, e, some f, .no⟩ := fun n hn => List.mem_append_left _ (List.mem_append_left _ hn)
  have rf : ∀ n ∈ rdF f, n ∈ rdS ⟨o, e, some f, .no⟩ := fun n hn => List.mem_append_left _ (List.mem_append_right _ hn)
  have Ee : el p (limF m.sl e) = Fo.ev E e := (el_form hZ hp he fun n hn => (rd n (re n hn)).2).trans (evF hV fun n hn => hr n (re n hn))
  have Ef : el p (limF m.sl f) = Fo.ev E f := (el_form hZ hp hf fun n hn => (rd n (rf n hn)).2).trans (evF hV fun n hn => hr n (rf n hn))
  refine T.mono (mulS_ok (okN_rng ho) (by omega) (limF_lt he fun n hn => (rd n (re n hn)).2) (limF_lt hf fun n hn => (rd n (rf n hn)).2) hZ
    ⟨h.a, h.f f rfl, (h.kp.g _ (by decide)).trans c.x0, h.op, by rw [h.kp.g _ (by decide)]; exact c.msk⟩ (I.kv h.kp.v e1) hk) fun m₂ ⟨q, I2, k2⟩ => ?_
  have k1 : Kv stepR spV (wrS o) m m₁ := (h.kp.kv spV).mono' (by decide) fun _ h => .inr (.inl h)
  have kk : Kv stepR spV (wrS o) m m₂ := k1.trans k2 (by decide) (fun _ h => h) fun j hj => hj.elim .inl fun h => .inr (.inr h)
  refine ⟨hV.out hp ho h14 q kk.w ?_, I2, kk⟩
  rw [fm]
  exact (congr (congrArg HMul.hMul Ee) Ef).trans (add_0 _).symm

/-- The steps read only slots with an element, and write slots 8 to 11 and 15 to 19. -/
def okT (V : List Nat) : List (Bool × Step) → Bool
  | [] => true
  | (b, s) :: ss => okS s && (8 ≤ s.o && s.o < 12 || 15 ≤ s.o && s.o < 20) && (rdS s).all V.contains && (!b || s.f.isSome && s.ad == .no) && okT (s.o :: V) ss

/-- How many entries the steps select from. -/
def cntS : List (Bool × Step) → Nat
  | [] => 0
  | (b, _) :: ss => (if b then 9 else 0) + cntS ss

/-- The words that the steps write. -/
abbrev mW : Nat → Prop := fun j => j < 36 ∨ 72 ≤ j ∧ j < 117 ∨ 135 ≤ j ∧ j < 180

theorem stepsS_ok {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {τ : Addr} {x : BitVec 64} : ∀ (ss : List (Bool × Step)) {k : Nat} {E : Nat → Fin p} {V : List Nat} {m : M},
    Cx b m → Sv E V m → Sp b τ x k m → okT V ss = true → k + cntS ss ≤ 64 →
    T b (stepsS ss) m fun m' => Sv (evs E (ss.map (·.2))) (outV V (ss.map (·.2))) m' ∧ Sp b τ x (k + cntS ss) m' ∧ Kv stepR spV mW m m'
  | [], _, _, _, _, _, hV, I, _, _ => T.nil ⟨hV, I, Kv.refl _ _ _ _⟩
  | (d, s) :: ss, k, E, V, m, c, hV, I, hs, hk => by
    simp only [okT, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hd⟩, h4⟩ := hs
    have hr : ∀ n ∈ rdS s, n ∈ V := fun n hn => by simpa using List.all_eq_true.mp h3 n hn
    have h42 : s.o < 42 := by omega
    have w : ∀ j, wrS s.o j → mW j := fun j hj => by rcases hj with h | h | h <;> show j < 36 ∨ _ <;> omega
    have hk' : k + (if d then 9 else 0) ≤ 64 ∧ k + (if d then 9 else 0) + cntS ss = k + cntS ((d, s) :: ss) := by
      have e : cntS ((d, s) :: ss) = (if d then 9 else 0) + cntS ss := rfl
      omega
    have one : T b (if d then stepS s else Impl.Fe58.AArch64.step s) m fun m' => Sv (upd E s.o (Step.ev E s)) (s.o :: V) m' ∧ Sp b τ x (k + if d then 9 else 0) m' ∧ Kv stepR spV mW m m' := by
      match d, hd, hk' with
      | false, _, _ => exact T.mono (T.env' (step_ok hZ hp c.x0 c.msk hV h1 hr)) fun m' ⟨⟨q, kk⟩, e⟩ => ⟨q, I.kv kk.v e, (kk.kv spV).mono' (fun _ h => h) w⟩
      | true, hd, hk' =>
        simp only [Bool.not_true, Bool.false_eq_true, false_or, beq_iff_eq] at hd
        obtain ⟨o, e, f, ad⟩ := s
        match f, hd with
        | some f, hd =>
          obtain rfl : ad = .no := hd.2
          exact T.mono (stepS_ok hZ hp hk'.1 c hV I h1 h42 hr) fun m' ⟨q, J, kk⟩ => ⟨q, J, kk.mono' (fun _ h => h) w⟩
    match ss, h4, hk' with
    | [], _, _ => exact one
    | s' :: ss, h4, hk' =>
      refine T.seq (T.mono one fun m₁ ⟨q, J, kk⟩ => T.mono (stepsS_ok hZ hp (s' :: ss) (c.kv kk (by decide) (by decide)) q J h4 (by omega)) fun m₂ ⟨q', J', kk'⟩ =>
        ⟨q', by rw [← hk'.2]; exact J', kk.trans kk' (fun _ h => h) (fun _ h => h) fun _ h => h⟩)

theorem maddS_ev (E : Nat → Fin p) (A : J3 p) (h4 : E 4 = A.X) (h5 : E 5 = A.Y) (h6 : E 6 = A.Z * A.Z) (h7 : E 7 = A.Z * A.Z * A.Z) :
    let B := A.next (A.Z * A.Z * A.Z * E 14 - A.Y) (A.Z * A.Z * E 13 - A.X)
    let E' := evs E (Comb.maddS.map (·.2))
    E' 16 = B.X ∧ E' 17 = B.Y ∧ E' 18 = B.Z * B.Z ∧ E' 19 = B.Z * B.Z * B.Z := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  obtain ⟨X, Y, Z⟩ := A
  simp only [evs, Comb.maddS, List.map_cons, List.map_nil, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, J3.next, h4, h5, h6, h7]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

variable {C : Curve}

/-- The accumulator, from slot `n`. -/
structure Acc (n : Nat) (A : J3 C.p) (m : M) : Prop where
  x : ev C.p m n = A.X
  y : ev C.p m (n + 1) = A.Y
  zz : ev C.p m (n + 2) = A.Z * A.Z
  zzz : ev C.p m (n + 3) = A.Z * A.Z * A.Z
  lt : ∀ j < 4, ∀ i < 9, m.sl (n + j) i < 2 ^ 59

theorem madd_ok (H : Crv C) {τ : Addr} {x : BitVec 64} {m : M} (c : Cx b m) (I : Sp b τ x 1 m) {A : J3 C.p} (hA : Acc 4 A m) (hB : Bd [13, 14] m) :
    T b (stepsS Comb.maddS) m fun m' => Acc 16 (A.next (A.Z * A.Z * A.Z * ev C.p m 14 - A.Y) (A.Z * A.Z * ev C.p m 13 - A.X)) m' ∧ Sp b τ x 64 m' ∧ Kv stepR spV mW m m' := by
  have l4 : ∀ n ∈ [4, 5, 6, 7], ∀ i < 9, m.sl n i < lm n := fun n hn i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact hA.lt 0 (by decide) i hi
    · exact hA.lt 1 (by decide) i hi
    · exact hA.lt 2 (by decide) i hi
    · exact hA.lt 3 (by decide) i hi
  refine T.mono (stepsS_ok H.z rfl Comb.maddS (E := ev C.p m) (V := [4, 5, 6, 7] ++ [13, 14]) c ⟨by decide, fun n hn => (List.mem_append.mp hn).elim (l4 n) (hB n), fun _ _ => rfl⟩ I (by decide) (by decide))
    fun m' ⟨q, J, k⟩ => ?_
  have e := maddS_ev (ev C.p m) A hA.x hA.y hA.zz hA.zzz
  refine ⟨⟨(q.el 16 (by decide)).trans e.1, (q.el 17 (by decide)).trans e.2.1, (q.el 18 (by decide)).trans e.2.2.1, (q.el 19 (by decide)).trans e.2.2.2, fun j hj i hi => ?_⟩, J, k⟩
  have := (by decide : ∀ j < 4, 16 + j ∈ outV ([4, 5, 6, 7] ++ [13, 14]) (Comb.maddS.map (·.2)) ∧ 16 + j ≠ 14) j hj
  exact (lm_ne (bne_iff_ne.mpr this.2)) ▸ q.lt _ this.1 i hi

/-! ## Digits -/

def shrW (t : Nat) (w : Nat → Nat) (i : Nat) : Nat := (if i = 8 then 0 else w (i + 1) % 2 ^ t * 2 ^ (64 - t)) + w i / 2 ^ t

theorem shrW_7 (w : Nat → Nat) : wnum (shrW 7 w) = wnum w / 128 := by
  simp only [wnum, sumN, shrW, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
  omega

theorem shr_ok (m : M) {t : Nat} (ht : t < 64) :
    T b (.block (shr t)) m fun m' => (∀ i < 9, (m'.g (A i)).toNat = shrW t (fun i => (m.g (A i)).toNat) i) ∧ Kp (XR A) nW m m' := by
  unfold shr
  rw [List.map_eq_flatMap]
  refine T.app (T.mono (T.each (fun k m' => (∀ j < 9, (m'.g (A j)).toNat = if j < k then shrW t (fun i => (m.g (A i)).toNat) j else (m.g (A j)).toNat) ∧ Kp (XR A) nW m m')
    (fun k hk m1 ⟨a1, k1⟩ => ?_) ⟨fun j hj => by rw [ite_eq_right (Nat.not_lt_zero j)], Kp.refl _ _ _⟩) fun m1 ⟨a1, k1⟩ => ?_)
  · refine T.run (m' := m1.set (A k) ((m1.g (A (k + 1)) ++ m1.g (A k)).extractLsb' t 64)) ?_
      ⟨fun j hj => ?_, k1.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ mem_XR (by omega)) fun _ h => h⟩
    · simp only [run, ex, ht, ite_true, Option.bind_some]
    · simp only [M.set]
      by_cases h : j = k
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self j), extr_val ht, a1 _ (by omega), a1 _ hj, ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl j), shrW, ite_eq_right (by omega)]
      · rw [ite_eq_right (A_ne hj (by omega) h), a1 j hj]
        exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl
  · refine T.run (m' := m1.set (A 8) (m1.g (A 8) >>> t)) (by simp only [run, ex, ht, ite_true, Option.bind_some])
      ⟨fun j hj => ?_, k1.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ mem_XR (by omega)) fun _ h => h⟩
    simp only [M.set]
    by_cases h : j = 8
    · subst h
      rw [ite_eq_left rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, a1 8 hj, ite_eq_right (by omega), shrW, ite_eq_left rfl, Nat.zero_add]
    · rw [ite_eq_right (A_ne hj (by decide) h), a1 j hj, ite_eq_left (by omega)]

abbrev dgW : Nat → Prop := fun j => 180 ≤ j ∧ j < 189 ∨ j = 190

/-- A digit's eight bits. -/
theorem digit_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block Comb.digit) m fun m' => m'.g (B 0) = BitVec.ofNat 64 (wnum (m.sl 20) % 256) ∧ m'.w 190 = BitVec.ofNat 64 (wnum (m.sl 20) % 256) ∧
      wnum (m'.sl 20) = wnum (m.sl 20) / 128 ∧ Kp dgR dgW m m' := by
  unfold Comb.digit
  simp only [List.append_assoc]
  refine T.app (T.mono (lod_ok xA h0 (n := 20) (by decide)) fun m1 ⟨a1, k1⟩ => ?_)
  have eB : m1.g (A 0) &&& 255#64 = BitVec.ofNat 64 (wnum (m.sl 20) % 256) := by
    rw [a1 0 (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wnum _ % 256) (by omega)]
    simp only [wnum, sumN, Nat.reducePow]
    show m.sl 20 0 % _ = _
    omega
  obtain ⟨d, hd⟩ : ∃ d, BitVec.ofNat 64 (wnum (m.sl 20) % 256) = d := ⟨_, rfl⟩
  rw [hd] at eB ⊢
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  obtain ⟨m2, hm⟩ : ∃ m2, ((m1.set T1 255#64).set (B 0) d).put 190 d = m2 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m2) ?_ ?_)
  · rw [← hm]
    refine (Option.bind_some ..).trans ((congrArg (fun x => (some ((m1.set T1 255#64).set (B 0) x)).bind _) eB).trans ?_)
    simp only [Option.bind_some, run, ex, ix_at (b := b) (m := (m1.set T1 255#64).set (B 0) d) (n := .x0) (u := 0) (o := 1520) (x0_at x1) 190 rfl (by decide), Option.map_some]
    rfl
  have k2 : Kp [T1, B 0] (fun j => j = 190) m1 m2 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), rfl, fun i hi => ite_eq_right hi⟩
  have b2 : m2.g (B 0) = d := by rw [← hm]; simp only [M.put, M.set, ite_true]
  have w2 : m2.w 190 = d := by rw [← hm]; simp only [M.put, ite_true]
  clear hm
  refine T.app (T.mono (shr_ok m2 (t := 7) (by decide)) fun m3 ⟨a3, k3⟩ => ?_)
  refine T.mono (sto_ok (n := 20) ((k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans x1)) (by decide)) fun m4 ⟨a4, k4⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [k4.g _ (by decide), k3.g _ (by decide), b2]
  · rw [k4.w _ (by omega), k3.w _ id, w2]
  · refine ((wnum_congr fun i hi => (congrArg BitVec.toNat (a4 i hi)).trans (a3 i hi)).trans (shrW_7 _)).trans (congrArg (· / 128) (wnum_congr fun i hi => ?_))
    rw [k2.g _ ((by decide : ∀ i < 9, A i ∉ [T1, B 0]) i hi), a1 i hi]
  · have f1 := (k1.mono (rs' := dgR) (W' := dgW) (by decide) fun _ h => absurd h id).trans k2 (by decide) fun _ h => .inr h
    exact (f1.trans k3 (by decide) fun _ h => absurd h id).trans k4 (by decide) fun j hj => .inl hj

/-- A digit's magnitude. -/
def mag (d : Nat) : Nat := if 128 ≤ d then (256 - d) / 2 else (d + 1) / 2

theorem index_ok {m : M} {d : Nat} (hd : d < 256) (h : m.g (B 0) = BitVec.ofNat 64 d) :
    T b (.block index) m fun m' => m'.g (B 1) = BitVec.ofNat 64 (mag d) - 1 ∧ Kp [T0, T1, B 1] nW m m' := by
  have e : ∀ d < 256, ((((BitVec.ofNat 64 d ^^^ (0#64 - BitVec.ofNat 64 d >>> 7)) &&& 255#64) + 1#64) >>> 1) - 1#64 = BitVec.ofNat 64 (mag d) - 1 := by decide +kernel
  refine T.run rfl ⟨?_, ?_⟩
  · show ((((m.g (B 0) ^^^ (0#64 - m.g (B 0) >>> 7)) &&& 255#64) + 1#64) >>> 1) - 1#64 = _
    rw [h]; exact e d hd
  · refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, hr.2.2, ite_false]

/-- The table of a digit. -/
theorem table_ok {m : M} {c : Nat} (h : m.ln 0 = BitVec.ofNat 64 c) (hc : 1 ≤ c ∧ c ≤ 76) :
    T b (.block table) m fun m' => m'.g T0 = m.e.sy "VG_P521_COMB" + BitVec.ofNat 64 (9216 * min (76 - c) 74) ∧ Kp [T0, T1] nW m m' := by
  have e : ∀ c < 77, 1 ≤ c → (76#64 - (BitVec.ofNat 64 c + (BitVec.ofNat 64 c - 2#64) >>> 63)) * 9216#64 = BitVec.ofNat 64 (9216 * min (76 - c) 74) := by decide +kernel
  refine T.run rfl ⟨?_, ?_⟩
  · show (76#64 - (m.ln 0 + (m.ln 0 - 2#64) >>> 63)) * 9216#64 + m.e.sy "VG_P521_COMB" = _
    rw [h, e c (by omega) hc.1, BitVec.add_comm]
  · refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2, ite_false]

/-- The first entry. -/
theorem start_ok {m : M} {τ : Addr} {x : BitVec 64} (H : Tn b m.e τ) (hT : m.g T0 = τ) (hx : m.g (B 1) = x) :
    T b (.block start) m fun m' => Sp b τ x 1 m' ∧ Kv [T0, T1] (.v24 :: spV) nW m m' := by
  unfold start
  rw [List.append_assoc]
  have hzx : x.toNat < 1 ↔ 0#64 = x := by rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat]; omega
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) 0 (dup2 x) = if x.toNat < 1 then BitVec.allOnes 128 else 0 :=
    (congrArg (VArr.d2.map2 _ · _) (by decide : (0 : BitVec 128) = dup2 0)).trans ((cmeq_dup2 0 x).trans (ite_congr (propext hzx.symm) (fun _ => rfl) fun _ => rfl))
  obtain ⟨m1, hm⟩ : ∃ m1, (((((m.set T1 1#64).setV .v24 (dup2 x)).setV .v20 (dup2 1)).setV .v19 0).setV .v18 (if x.toNat < 1 then BitVec.allOnes 128 else 0)).setV .v19 (dup2 1) = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) ?_ ?_)
  · rw [← hm, ← e18, ← hx]; rfl
  have k1 : Kv [T0, T1] (.v24 :: spV) nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ?_, fun _ _ => rfl⟩
    simp only [List.cons_append, List.mem_cons, not_or] at hr
    simp only [M.setV, hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, ite_false]
    rfl
  have t1 : m1.g T0 = τ + BitVec.ofNat 64 0 := by rw [← hm, ← hT]; exact (BitVec.add_zero _).symm
  have a1 : m1.v .v24 = dup2 x := by rw [← hm]; rfl
  have b1 : m1.v .v20 = dup2 1 := by rw [← hm]; rfl
  have c1 : m1.v .v19 = dup2 1 := by rw [← hm]; rfl
  have d1 : m1.v .v18 = if x.toNat < 1 then BitVec.allOnes 128 else 0 := by rw [← hm]; rfl
  have e1 : m1.e = m.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.each (fun i m' => (∀ n < i, m'.v (Q n) = tq m.e τ x 1 n) ∧ (∀ r, (∀ n < 9, r ≠ Q n) → m'.v r = m1.v r) ∧ m'.g = m1.g ∧ m'.w = m1.w ∧ m'.e = m.e)
    (fun i hi m2 ⟨q2, v2, g2, w2, e2⟩ => ?_) ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl, rfl, e1⟩) fun m2 ⟨q2, v2, g2, w2, e2⟩ => ?_)
  · have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    refine T.cons (ldq_ok (τ := τ) (u := 0) (by rw [e2]; exact H) (by rw [g2]; exact t1) (by omega) (by omega) _)
      (T.cons (m' := (m2.setV (Q i) (m2.e.o.read (τ + BitVec.ofNat 64 (0 + 16 * i)) 16)).setV (Q i) (tq m.e τ x 1 i)) ?_ (T.nil ⟨fun n hn => ?_, fun r hr => ?_, g2, w2, e2⟩))
    · have e : m2.v .v18 = if x.toNat < 1 then BitVec.allOnes 128 else 0 := (v2 _ fun n hn e => (by decide : ∀ n < 9, VReg.v18 ≠ Q n) n hn e).trans d1
      simp only [ex, VOp.eval, M.st, M.vs, M.vn _ _ (Ne.symm hq.2.1), e, Option.map_some, Option.some.injEq]
      refine congrArg (M.setV _ _) ?_
      unfold tq
      by_cases h : x.toNat < 1
      · rw [ite_eq_left h, ite_eq_left h, e2, show x.toNat = 0 by omega]
        exact BitVec.and_allOnes
      · rw [ite_eq_right h, ite_eq_right h]
        exact BitVec.and_zero
    · by_cases h : n = i
      · subst h; exact M.vs _ _ _
      · exact ((M.vn _ _ (Q_ne n (by omega) i hi h)).trans (M.vn _ _ (Q_ne n (by omega) i hi h))).trans (q2 n (by omega))
    · exact ((M.vn _ _ (hr i hi)).trans (M.vn _ _ (hr i hi))).trans (v2 r hr)
  · have qn : ∀ r, r ∈ [VReg.v24, .v20, .v19] → ∀ n < 9, r ≠ Q n := by decide
    have g0 : m2.g T0 + 144#64 = τ + BitVec.ofNat 64 (144 * 1) := by rw [g2, t1]; exact congrArg (· + _) (BitVec.add_zero _)
    refine T.run (m' := (m2.set T0 (m2.g T0 + 144#64)).setV .v29 (setLane (m2.v .v29) 64 1 (m2.g T0 + 144#64))) rfl
      ⟨⟨⟨((M.vn _ _ (by decide)).trans (v2 _ (qn _ (by decide)))).trans a1, ((M.vn _ _ (by decide)).trans (v2 _ (qn _ (by decide)))).trans c1,
        ((M.vn _ _ (by decide)).trans (v2 _ (qn _ (by decide)))).trans b1, fun i hi => ((M.vn _ _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi)).trans (q2 i hi)).trans (by rw [← e2]; rfl)⟩,
        (congrArg (BitVec.extractLsb' (64 * 1) 64) (M.vs _ _ _)).trans ((ln29 _ _ (by decide) (by decide)).trans ((ite_eq_left rfl).trans g0)), by rw [← e2] at H; exact H⟩, ?_⟩
    refine k1.trans (rs' := [T0]) (vs' := spV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => by show m2.w _ = _; rw [w2]⟩ (by decide) (fun _ h => .tail _ h) fun _ h => h
    · exact (ite_eq_right fun e => hr (by rw [e]; decide)).trans (by rw [g2])
    · exact (M.vn _ _ fun e => hr (by rw [e]; decide)).trans (v2 r fun n hn e => hr (by rw [e]; exact .tail _ (Q_mem hn)))

theorem mag_le {d : Nat} (hd : d < 256) : mag d ≤ 64 := by unfold mag; split <;> omega

/-- The mask for a digit that is zero. -/
theorem zero_ok {m : M} (h0 : m.g .x0 = b) {k : Nat} (hk : k ≤ 64) (h : m.g (B 1) = BitVec.ofNat 64 k - 1) :
    T b (.block zero) m fun m' => m'.w 191 = (if k = 0 then BitVec.allOnes 64 else 0) ∧ Kp [T0, T1] (fun j => j = 191) m m' := by
  have e : ∀ k < 65, 0#64 - (BitVec.ofNat 64 k - 1) >>> 63 = if k = 0 then BitVec.allOnes 64 else 0 := by decide
  obtain ⟨m1, hm⟩ : ∃ m1, (((m.set T0 (m.g (B 1) >>> 63)).set T1 0#64).set T0 (0#64 - m.g (B 1) >>> 63)) = m1 := ⟨_, rfl⟩
  have k1 : Kp [T0, T1] nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2, ite_false]
  have t1 : m1.g T0 = if k = 0 then BitVec.allOnes 64 else 0 := by rw [← hm, ← e k (by omega), ← h]; rfl
  show T b (.block (([.lsr .x T0 (B 1) 63, .movz .x T1 0 0, .sub .x T0 T1 T0] : List Instr) ++ ([.str .x T0 .x0 1528] : List Instr))) m _
  refine T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_)
  clear hm
  refine T.run (m' := m1.put 191 (m1.g T0)) ?_ ⟨?_, fun r hr => k1.g r hr, k1.v, fun i hi => ?_⟩
  · simp only [run, ex, ix_at (b := b) (m := m1) (n := .x0) (u := 0) (o := 1528) (x0_at ((k1.g _ (by decide)).trans h0)) 191 rfl (by decide), Option.map_some, Option.bind_some]
  · rw [← t1]; simp only [M.put, ite_true]
  · rw [← k1.w i (fun h => h)]; simp only [M.put, hi, ite_false]

/-- The entry selected, in slots 13 and 14 as words. -/
theorem ent_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block (([.addImm .x T0 .x0 936] : List Instr) ++ (List.range 9).map fun i => .strq (Q i) T0 (16 * i))) m fun m' =>
      (∀ i < 9, m'.w (117 + 2 * i) = vdword (m.v (Q i)) 0 ∧ m'.w (117 + (2 * i + 1)) = vdword (m.v (Q i)) 1) ∧ Kp [T0] entW m m' := by
  obtain ⟨m4, hm⟩ : ∃ m4 : M, m.set T0 (m.g .x0 + 936#64) = m4 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m4) (by rw [← hm]; rfl) ?_)
  have t4 : m4.g T0 = b + BitVec.ofNat 64 (8 * 117) := by rw [← hm, ← h0]; rfl
  have k4 : Kp [T0] nW m m4 := by rw [← hm]; exact kp_set _ _ _
  clear hm
  refine T.mono (T.eachI (fun i m' => m'.g = m4.g ∧ m'.v = m.v ∧ (∀ j, ¬ entW j → m'.w j = m.w j) ∧
      (∀ n < i, m'.w (117 + 2 * n) = vdword (m.v (Q n)) 0 ∧ m'.w (117 + (2 * n + 1)) = vdword (m.v (Q n)) 1))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (117 + 2 * i) (vdword (m'.v (Q i)) 0)).put (117 + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, k4.v, fun j _ => k4.w _ id, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m5 ⟨g5, v5, w5, q5⟩ => ⟨q5, fun r hr => by rw [g5]; exact k4.g r hr, v5, w5⟩
  · have t := (congrFun g T0).trans t4
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) t (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · rw [v]
    by_cases h : n = i
    · subst h
      exact ⟨(ite_eq_right (by omega)).trans (ite_eq_left rfl), ite_eq_left rfl⟩
    · exact ⟨(ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).1), (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).2)⟩

/-- The number at `u` in the table. -/
abbrev tw (C : Curve) (E : Env) (τ : Addr) (u : Nat) : Fe C := Fin.ofNat C.p (wnum fun i => (E.o.readW (τ + BitVec.ofNat 64 (u + 8 * i)) 64).toNat)

theorem tq_w {E : Env} {τ : Addr} {x : BitVec 64} {e i : Nat} (h : x.toNat < e) :
    vdword (tq E τ x e i) 0 = E.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 8 * (2 * i))) 64 ∧
    vdword (tq E τ x e i) 1 = E.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 8 * (2 * i + 1))) 64 := by
  unfold tq
  rw [ite_eq_left h, read16_dwords, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨by rw [← Nat.mul_assoc], by rw [Nat.mul_add 8, ← Nat.mul_assoc, ← Nat.add_assoc]⟩

/-- The digit's point, from the entry selected. -/
structure Entry (C : Curve) (τ : Addr) (d : Nat) (m m' : M) : Prop where
  bd : Bd [13, 14] m'
  x : mag d ≠ 0 → ev C.p m' 13 * R55 C = tw C m.e τ (144 * (mag d - 1))
  y : mag d ≠ 0 → ∃ y, ev C.p m' 14 = sgn (decide (d / 128 = 1)) y ∧ y * R55 C = tw C m.e τ (144 * (mag d - 1) + 72)
  kp : Kp dgR entW m m'

theorem finish_ok (H : Crv C) {m : M} (c : Cx b m) {τ : Addr} {d : Nat} (hd : d < 256) (hw : m.w 190 = BitVec.ofNat 64 d)
    (hq : ∀ i < 9, m.v (Q i) = tq m.e τ (BitVec.ofNat 64 (mag d) - 1) 64 i) : T b (.block finish) m (Entry C τ d m) := by
  unfold finish
  simp only [List.append_assoc]
  rw [← List.append_assoc]
  refine T.app (T.mono (ent_ok c.x0) fun m1 ⟨q1, k1⟩ => ?_)
  have c1 := c.kp k1 (by decide) (by decide)
  refine T.app (T.mono (limbs_ok c1.x0 c1.msk (n := 13) (o := 13) (by decide) (by decide)) fun m2 ⟨q2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  refine T.app (T.mono (limbs_ok c2.x0 c2.msk (n := 14) (o := 14) (by decide) (by decide)) fun m3 ⟨q3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  have e2 := limbs_ev H q2
  have e3 := limbs_ev H q3
  have l1 (h : mag d ≠ 0) (i : Nat) (hi : i < 18) : m1.w (117 + i) = m.e.o.readW (τ + BitVec.ofNat 64 (144 * (mag d - 1) + 8 * i)) 64 := by
    have hm := mag_le hd
    have hx : (BitVec.ofNat 64 (mag d) - 1).toNat = mag d - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      show (2 ^ 64 - 1 + _) % 2 ^ 64 = _
      omega
    have q := q1 (i / 2) (by omega)
    rw [hq _ (by omega)] at q
    have w := tq_w (E := m.e) (τ := τ) (x := BitVec.ofNat 64 (mag d) - 1) (e := 64) (i := i / 2) (by omega)
    rw [hx] at w
    by_cases h2 : i = 2 * (i / 2)
    · rw [h2]; exact q.1.trans w.1
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact q.2.trans w.2
  have x3 (h : mag d ≠ 0) : ev C.p m3 13 * R55 C = tw C m.e τ (144 * (mag d - 1)) := by
    refine (congrArg (· * R55 C) (k3.sm (n := 13) (by omega)).ev).trans (e2.1.trans (congrArg (Fin.ofNat C.p) (wnum_congr fun i hi => ?_)))
    exact congrArg BitVec.toNat (l1 h i (by omega))
  have y3 (h : mag d ≠ 0) : ev C.p m3 14 * R55 C = tw C m.e τ (144 * (mag d - 1) + 72) := by
    refine e3.1.trans (congrArg (Fin.ofNat C.p) (wnum_congr fun i hi => ?_))
    refine congrArg BitVec.toNat ((k2.w _ (by omega)).trans ((congrArg m1.w (by omega)).trans ((l1 h (9 + i) (by omega)).trans ?_)))
    rw [Nat.add_assoc, Nat.mul_add]
  have l3 : ∀ i < 9, m3.sl 13 i < 2 ^ 59 := fun i hi => (k3.sm (n := 13) (by omega)).lt e2.2 i hi
  have ks : Kp dgR entW m m3 := (((k1.mono (rs' := dgR) (by decide) fun _ h => h).trans k2 (by decide) fun j hj => ⟨hj.1, by omega⟩).trans k3 (by decide) fun j hj => ⟨by omega, hj.2⟩)
  obtain ⟨m4, hm⟩ : ∃ m4, ((((m3.set T0 (BitVec.ofNat 64 d)).set T0 (BitVec.ofNat 64 d >>> 7)).set T1 1#64).set T0 (1#64 - BitVec.ofNat 64 d >>> 7)).set (B 0) ((1#64 - BitVec.ofNat 64 d >>> 7) <<< 3) = m4 := ⟨_, rfl⟩
  have eb : ∀ d < 256, (1#64 - BitVec.ofNat 64 d >>> 7) <<< 3 = BitVec.ofNat 64 (if d / 128 = 1 then 0 else 8) := by decide +kernel
  have w3 : m3.w 190 = BitVec.ofNat 64 d := (ks.w _ (by omega)).trans hw
  refine T.app (T.cons (m' := m3.set T0 (BitVec.ofNat 64 d)) ?_ (T.run (m' := m4) (by rw [← hm]; rfl) ?_))
  · simp only [ex, ix_at (b := b) (m := m3) (n := .x0) (u := 0) (o := 1520) (x0_at c3.x0) 190 rfl (by decide), Option.map_some, w3]
  have k4 : Kp [T0, T1, B 0] nW m3 m4 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, hr.2.2, ite_false]
  have b4 : m4.g (B 0) = BitVec.ofNat 64 (if d / 128 = 1 then 0 else 8) := by
    rw [← hm]
    simp only [M.set, ite_true]
    exact eb d hd
  clear hm
  have c4 := c3.kp k4 (by decide) (by decide)
  have s4 (n : Nat) : Sm m4 n m3 n := fun i _ => k4.w _ id
  refine T.mono (neg_ok H c4.x0 (by split <;> decide) b4 ((s4 14).lt e3.2)) fun m5 ⟨l5, e5, k5⟩ => ?_
  have s5 : Sm m5 13 m3 13 := (k5.sm (n := 13) (by omega)).trans (s4 13)
  refine ⟨fun n hn i hi => ?_, fun h => ?_, fun h => ⟨ev C.p m3 14, ?_, y3 h⟩, (ks.trans k4 (by decide) fun _ h => absurd h id).trans k5 (by decide) fun j hj => ⟨by omega, hj.2⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact s5.lt l3 i hi
    · exact l5 i hi
  · exact (congrArg (· * R55 C) s5.ev).trans (x3 h)
  · refine e5.trans ?_
    rw [(s4 14).ev]
    unfold sgn
    by_cases h1 : d / 128 = 1
    · simp [h1]
    · simp [h1]

theorem bif_mask (d n : BitVec 128) (c : Prop) [Decidable c] : VSelOp.bif.eval d n (if c then BitVec.allOnes 128 else 0) = if c then d else n := by
  by_cases h : c
  · simp [VSelOp.eval, h]
  · simp only [VSelOp.eval, h, ite_false]
    rw [show ~~~(0 : BitVec 128) = BitVec.allOnes 128 from rfl, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

abbrev accW : Nat → Prop := fun j => 36 ≤ j ∧ j < 72

/-- The accumulator taken, unless the digit is zero. -/
theorem take_ok {m : M} (h0 : m.g .x0 = b) (z : Prop) [Decidable z] (hz : m.w 191 = if z then BitVec.allOnes 64 else 0) :
    T b (.block take) m fun m' => (∀ j < 36, m'.w (36 + j) = if z then m.w (36 + j) else m.w (144 + j)) ∧ Kv [T0, T1] [.v17, .v18, .v21] accW m m' := by
  unfold take
  obtain ⟨m1, hm⟩ : ∃ m1 : M, (((m.set T0 (m.w 191)).setV .v18 (if z then BitVec.allOnes 128 else 0)).set T0 (m.g .x0 + 288#64)).set T1 (m.g .x0 + 1152#64) = m1 := ⟨_, rfl⟩
  have ed : dup2 (m.w 191) = if z then BitVec.allOnes 128 else 0 := by rw [hz]; split <;> decide
  refine T.app (T.cons (m' := m.set T0 (m.w 191)) ?_ (T.run (m' := m1) (by rw [← hm, ← ed]; rfl) ?_))
  · simp only [ex, ix_at (b := b) (m := m) (n := .x0) (u := 0) (o := 1528) (x0_at h0) 191 rfl (by decide), Option.map_some]
  have k1 : Kv [T0, T1] [.v17, .v18, .v21] nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, M.setV, hr.1, hr.2, ite_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, M.setV, hr.2.1, ite_false]
  have t0 : m1.g T0 = b + BitVec.ofNat 64 (8 * 36) := by rw [← hm, ← h0]; rfl
  have t1 : m1.g T1 = b + BitVec.ofNat 64 (8 * 144) := by rw [← hm, ← h0]; rfl
  have v1 : m1.v .v18 = if z then BitVec.allOnes 128 else 0 := by rw [← hm]; rfl
  clear hm
  refine T.mono (T.each (fun i m' => (∀ j < 36, m'.w (36 + j) = if j < 2 * i then (if z then m.w (36 + j) else m.w (144 + j)) else m.w (36 + j)) ∧ m'.g = m1.g ∧ m'.v .v18 = m1.v .v18 ∧
      Kv [T0, T1] [.v17, .v18, .v21] accW m m') (fun i hi m' ⟨q, g, v, k⟩ => ?_) ⟨fun j _ => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact k1.w _ id, rfl, rfl, k1.mono' (fun _ h => h) fun _ h => absurd h id⟩)
    fun m' ⟨q, _, _, k⟩ => ⟨fun j hj => (q j hj).trans (ite_eq_left hj), k⟩
  have a0 := (congrFun g T0).trans t0
  have a1 := (congrFun g T1).trans t1
  let x := ofVDwords (m'.w (36 + 2 * i)) (m'.w (36 + (2 * i + 1)))
  let y := ofVDwords (m'.w (144 + 2 * i)) (m'.w (144 + (2 * i + 1)))
  let m2 := ((m'.setV .v21 x).setV .v17 y).setV .v21 (if z then x else y)
  refine T.cons (m' := m'.setV .v21 x) ?_ (T.cons (m' := (m'.setV .v21 x).setV .v17 y) ?_ (T.cons (m' := m2) ?_
    (T.cons (m' := (m2.put (36 + 2 * i) (vdword (if z then x else y) 0)).put (36 + (2 * i + 1)) (vdword (if z then x else y) 1)) ?_ (T.nil ⟨fun j hj => ?_, g, ?_, ?_⟩))))
  · simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0 (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0 (2 * i + 1) (by omega) (by omega)]
    rfl
  · have a1' : (m'.setV .v21 x).g T1 = b + BitVec.ofNat 64 (8 * 144) := a1
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a1' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a1' (2 * i + 1) (by omega) (by omega)]
    rfl
  · have e18 : ((m'.setV .v21 x).setV .v17 y).v .v18 = if z then BitVec.allOnes 128 else 0 := (v.trans v1)
    simp only [ex, VOp.eval, M.st, Option.map_some, e18, M.vs, M.vn _ _ (show VReg.v21 ≠ .v17 by decide), bif_mask]
    rfl
  · have a0' : m2.g T0 = b + BitVec.ofNat 64 (8 * 36) := a0
    have e21 : m2.v .v21 = if z then x else y := M.vs _ _ _
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0' (2 * i + 1) (by omega) (by omega), e21]
  · have o (n : Nat) (hn : 2 * i ≤ n) (hn' : n < 36) : m'.w (36 + n) = m.w (36 + n) := (q n hn').trans (ite_eq_right (by omega))
    have o' (n : Nat) (hn' : n < 36) : m'.w (144 + n) = m.w (144 + n) := k.w _ (by omega)
    by_cases h1 : j = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
      rw [← o _ (by omega) (by omega), ← o' _ (by omega)]
      by_cases hc : z
      · simp only [hc, ite_true]; exact vdword_ofVDwords_1 _ _
      · simp only [hc, ite_false]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : j = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
        rw [← o _ (by omega) (by omega), ← o' _ (by omega)]
        by_cases hc : z
        · simp only [hc, ite_true]; exact vdword_ofVDwords_0 _ _
        · simp only [hc, ite_false]; exact vdword_ofVDwords_0 _ _
      · refine (ite_eq_right (by omega)).trans ((q j hj).trans (ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl))
  · exact Eq.trans rfl v
  · refine ⟨k.g, fun r hr => ?_, fun j hj => (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (k.w j hj))⟩
    have h := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact (((M.vn _ _ h.2.2).trans (M.vn _ _ h.1)).trans (M.vn _ _ h.2.2)).trans (k.v r hr)

/-! ## A digit's point -/

/-- Table `j`. -/
abbrev tau (E : Env) (j : Nat) : Addr := E.sy "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j)

abbrev hdR : List Reg := B 1 :: dgR

/-- The next digit, and its selection started. -/
structure Hd (b : Addr) (S c : Nat) (m m' : M) : Prop where
  sp : Sp b (tau m.e (min (76 - c) 74)) (BitVec.ofNat 64 (mag (S % 256)) - 1) 1 m'
  w : m'.w 190 = BitVec.ofNat 64 (S % 256)
  s : wnum (m'.sl 20) = S / 128
  e : m'.e = m.e
  kp : Kv hdR (.v24 :: spV) dgW m m'

theorem head_ok {m : M} (h0 : m.g .x0 = b) (H : ∀ j < 75, Tn b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 76) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b (.block (Comb.digit ++ index ++ table ++ start)) m (Hd b (wnum (m.sl 20)) c m) := by
  simp only [List.append_assoc]
  have hd : wnum (m.sl 20) % 256 < 256 := Nat.mod_lt _ (by decide)
  refine T.app (T.mono (T.env' (Comb.digit_ok h0)) fun m1 ⟨⟨b1, w1, s1, k1⟩, e1⟩ => ?_)
  refine T.app (T.mono (T.env' (index_ok hd b1)) fun m2 ⟨⟨b2, k2⟩, e2⟩ => ?_)
  have l2 : m2.ln 0 = BitVec.ofNat 64 c := (congrArg (BitVec.extractLsb' (64 * 0) 64) ((congrFun k2.v _).trans (congrFun k1.v _))).trans hl
  refine T.app (T.mono (T.env' (table_ok l2 hc)) fun m3 ⟨⟨t3, k3⟩, e3⟩ => ?_)
  have e3' : m3.e = m.e := e3.trans (e2.trans e1)
  have t3' : m3.g T0 = tau m.e (min (76 - c) 74) := by rw [t3, e2, e1]
  refine T.mono (T.env' (start_ok (by rw [e3']; exact H _ (by omega)) t3' ((k3.g _ (by decide)).trans b2))) fun m4 ⟨⟨I, k4⟩, e4⟩ => ?_
  have f1 := ((k1.mono (rs' := hdR) (by decide) fun _ h => h).trans k2 (by decide) fun _ h => absurd h id).trans k3 (by decide) fun _ h => absurd h id
  exact ⟨I, (k4.w _ id).trans ((k3.w _ id).trans ((k2.w _ id).trans w1)),
    (wnum_congr fun i _ => congrArg BitVec.toNat ((k4.w _ id).trans ((k3.w _ id).trans (k2.w _ id)))).trans s1, e4.trans e3',
    (f1.kv (.v24 :: spV)).trans k4 (by decide) (fun _ h => h) fun _ h => absurd h id⟩

abbrev ptR : List Reg := .x30 :: hdR
abbrev ptW : Nat → Prop := fun j => entW j ∨ dgW j

/-- The digit's point, in slots 13 and 14. -/
structure Pt (b : Addr) (C : Curve) (S c : Nat) (m m' : M) : Prop where
  bd : Bd [13, 14] m'
  x : mag (S % 256) ≠ 0 → ev C.p m' 13 * R55 C = tw C m.e (tau m.e (min (76 - c) 74)) (144 * (mag (S % 256) - 1))
  y : mag (S % 256) ≠ 0 → ∃ y, ev C.p m' 14 = sgn (decide (S % 256 / 128 = 1)) y ∧ y * R55 C = tw C m.e (tau m.e (min (76 - c) 74)) (144 * (mag (S % 256) - 1) + 72)
  w : m'.w 190 = BitVec.ofNat 64 (S % 256)
  s : wnum (m'.sl 20) = S / 128
  e : m'.e = m.e
  kp : Kv ptR (.v24 :: spV) ptW m m'

/-- The other 63 entries. -/
theorem selL_ok {τ : Addr} {x : BitVec 64} {m2 : M} (hTn : Tn b m2.e τ) (t2 : m2.g T1 = BitVec.ofNat 64 7) (p2 : m2.g .x30 = τ + BitVec.ofNat 64 (144 * 1)) (S2 : Se τ x 1 m2) :
    T b (.loop (.block (sel9 ++ ([.addImm .x .x30 .x30 1296, .subImm .x T1 T1 1] : List Instr))) (.nonzero .x T1)) m2 fun m' => Se τ x 64 m' ∧ m'.e = m2.e ∧ Kv [.x30, T1] selV nW m2 m' := by
  refine T.loop (fun i m' => i ≤ 7 ∧ m'.g T1 = BitVec.ofNat 64 i ∧ m'.g .x30 = τ + BitVec.ofNat 64 (144 * (64 - 9 * i)) ∧ Se τ x (64 - 9 * i) m' ∧ m'.e = m2.e ∧ Kv [.x30, T1] selV nW m2 m')
    (n := 6) (fun i m' ⟨hi, t, p, I, e, k⟩ => ?_) (fun m3 ⟨_, _, _, S3, e3, k3⟩ => ⟨S3, e3, k3⟩) ⟨by decide, t2, p2, S2, rfl, Kv.refl _ _ _ _⟩
  · refine T.app (T.mono (sel9_ok (by rw [e]; exact hTn) (by omega) p I) fun m'' ⟨J, v⟩ => ?_)
    have t' : m''.g T1 - 1#64 = BitVec.ofNat 64 i := by
      rw [v.g, t]
      exact (by decide : ∀ i < 7, BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i) i (by omega)
    obtain ⟨m4, hm⟩ : ∃ m4, (m''.set .x30 (m''.g .x30 + 1296#64)).set T1 (m''.g T1 - 1#64) = m4 := ⟨_, rfl⟩
    refine T.run (m' := m4) (by rw [← hm]; rfl) ?_
    have g4 : m4.g T1 = BitVec.ofNat 64 i := by rw [← hm]; exact t'
    have e5 : 64 - 9 * (i + 1) + 9 = 64 - 9 * i := by omega
    rw [e5] at J
    refine ⟨⟨by omega, g4, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hm]
      show m''.g .x30 + BitVec.ofNat 64 (144 * 9) = _
      rw [v.g, p, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, e5]
    · rw [← hm]; exact ⟨J.a, J.c, J.o, J.q⟩
    · rw [← hm]; exact v.e.trans e
    · refine k.trans (rs' := [.x30, T1]) (vs' := selV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun j _ => ?_⟩ (fun _ h => h) (fun _ h => h) fun _ h => h
      · rw [← hm]; exact ((ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide))).trans (congrFun v.g r)
      · rw [← hm]; exact v.v r hr
      · rw [← hm]; exact congrFun v.w j
    · rw [g4]
      exact (by decide : ∀ i < 7, BitVec.ofNat 64 i = 0 ↔ i = 0) i (by omega)

theorem point_ok (H : Crv C) {m : M} (cx : Cx b m) (hT : ∀ j < 75, Tn b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 76) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b point m (Pt b C (wnum (m.sl 20)) c m) := by
  refine T.callE fun n gn vn wn en => ?_
  have k0 : Kp ptR nW m n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), vn, fun _ _ => by rw [wn]⟩
  have en20 : wnum (n.sl 20) = wnum (m.sl 20) := wnum_congr fun i _ => by unfold M.sl M.l; rw [wn]
  refine T.seq ?_
  rw [List.append_assoc, ← en20]
  have hd : wnum (n.sl 20) % 256 < 256 := Nat.mod_lt _ (by decide)
  have ln : n.ln 0 = BitVec.ofNat 64 c := by unfold M.ln; rw [vn]; exact hl
  refine T.app (T.mono (head_ok (c := c) ((k0.g _ (by decide)).trans cx.x0) (by rw [en]; exact hT) hc ln) fun m1 h1 => ?_)
  generalize wnum (n.sl 20) = S at *
  generalize hτ : tau n.e (min (76 - c) 74) = τ at *
  have hm' : tau m.e (min (76 - c) 74) = τ := by rw [← hτ, en]
  have hTn : Tn b n.e τ := by rw [en, ← hm']; exact hT _ (by omega)
  obtain ⟨x, hx⟩ : ∃ x, BitVec.ofNat 64 (mag (S % 256)) - 1 = x := ⟨_, rfl⟩
  obtain ⟨I, w1, s1, e1, k1⟩ := h1
  rw [hτ, hx] at I
  obtain ⟨m2, hm⟩ : ∃ m2, ((m1.setV .v29 (setLane (m1.v .v29) 64 0 (m1.g .x30))).set .x30 ((setLane (m1.v .v29) 64 0 (m1.g .x30)).extractLsb' (64 * 1) 64)).set T1 7#64 = m2 := ⟨_, rfl⟩
  refine T.cons (ins_ex (by decide)) (T.run (m' := m2) (by rw [← hm]; rfl) ?_)
  have p2 : m2.g .x30 = τ + BitVec.ofNat 64 (144 * 1) := by rw [← hm]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans I.p
  have l2 : (m2.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by rw [← hm]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans (k1.g _ (by decide))
  have t2 : m2.g T1 = BitVec.ofNat 64 7 := by rw [← hm]; rfl
  have e2 : m2.e = n.e := by rw [← hm]; exact e1
  have k2 : Kv [.x30, T1] [.v29] nW m1 m2 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  clear hm
  have v2 : ∀ r, r ≠ .v29 → m2.v r = m1.v r := fun r hr => k2.v r (by simp [hr])
  have S2 : Se τ x 1 m2 := ⟨(v2 _ (by decide)).trans I.s.a, (v2 _ (by decide)).trans I.s.c, (v2 _ (by decide)).trans I.s.o,
    fun i hi => by rw [v2 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e2, ← e1]; exact I.s.q i hi⟩
  refine T.seq (T.mono (selL_ok (by rw [e2]; exact hTn) t2 p2 S2) fun m3 ⟨S3, e3', k3⟩ => ?_)
  have e3 := e3'.trans e2
  obtain ⟨m4, hm⟩ : ∃ m4, m3.set .x30 ((m3.v .v29).extractLsb' (64 * 0) 64) = m4 := ⟨_, rfl⟩
  refine T.cons (m' := m4) (by rw [← hm]; rfl) ?_
  have g4 : m4.g .x30 = n.g .x30 := by rw [← hm]; simp only [M.set, ite_true]; exact (congrArg (BitVec.extractLsb' (64 * 0) 64) (k3.v _ (by decide))).trans l2
  have k4 : Kp [.x30] nW m3 m4 := by rw [← hm]; exact kp_set _ _ _
  have e4 : m4.e = n.e := by rw [← hm]; exact e3
  clear hm
  have f1 : Kv ptR (.v24 :: spV) dgW n m2 := (k1.mono' (rs' := ptR) (fun _ h => .tail _ h) fun _ h => h).trans k2 (by decide) (by decide) fun _ h => absurd h id
  have f2 : Kv ptR (.v24 :: spV) dgW n m4 := (f1.trans k3 (by decide) (fun _ h => .tail _ (.tail _ h)) fun _ h => absurd h id).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id
  have w4 (j : Nat) : m4.w j = m1.w j := (k4.w _ id).trans ((k3.w _ id).trans (k2.w _ id))
  refine T.mono (T.env' (finish_ok H (d := S % 256) (τ := τ) ((cx.kp k0 (by decide) (by decide)).kv f2 (by decide) (by decide)) hd ((w4 _).trans w1) fun i hi => ?_)) fun m5 ⟨r, e5⟩ =>
    ⟨(r.kp.g _ (by decide)).trans g4, r.bd, ?_, ?_, (r.kp.w _ (by omega)).trans ((w4 _).trans w1),
    (wnum_congr fun i _ => congrArg BitVec.toNat ((r.kp.w _ (by omega)).trans (w4 _))).trans s1, e5.trans (e4.trans en), ?_⟩
  · rw [k4.v, hx, e4, ← e3]; exact S3.q i hi
  · rw [hm']; intro h; have := r.x h; rwa [e4, en] at this
  · rw [hm']; intro h; have := r.y h; rwa [e4, en] at this
  · exact (((k0.kv (.v24 :: spV)).mono' (W' := ptW) (fun _ h => h) fun _ h => absurd h id).trans f2 (fun _ h => h) (fun _ h => h) fun _ h => .inr h).trans (r.kp.kv []) (by decide) (by simp) fun _ h => .inl h

/-! ## The loop -/

/-- The comb's tables, with the entries `xy`. -/
structure Tbs (b : Addr) (C : Curve) (xy : Nat → Nat → Fe C × Fe C) (E : Env) : Prop where
  tn : ∀ j < 75, Tn b E (tau E j)
  x : ∀ j < 75, ∀ e < 64, tw C E (tau E j) (144 * e) = (xy j e).1 * R55 C
  y : ∀ j < 75, ∀ e < 64, tw C E (tau E j) (144 * e + 72) = (xy j e).2 * R55 C

/-- The bits from digit `j` on. -/
abbrev dS (S j : Nat) : Nat := S / 2 ^ (7 * j)

theorem dS_next (S j : Nat) : dS S j / 128 = dS S (j + 1) := by
  rw [dS, dS, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add]

theorem mag_b (k j : Nat) : mag (dS (2 * k) j % 256) = bmag 7 k j := (dbits_mag k j).symm

/-- A digit's entry is the digit's multiple. -/
theorem ent_r (H : Crv C) {kmax k : Nat} {xy : Nat → Nat → Fe C × Fe C} (h : Hyp C 75 kmax xy k) {E : Env} (t : Tbs b C xy E) {j : Nat} (hj : j < 75) {X Y : Fe C}
    (hX : mag (dS (2 * k) j % 256) ≠ 0 → X * R55 C = tw C E (tau E j) (144 * (mag (dS (2 * k) j % 256) - 1)))
    (hY : mag (dS (2 * k) j % 256) ≠ 0 → ∃ y, Y = sgn (decide (dS (2 * k) j % 256 / 128 = 1)) y ∧ y * R55 C = tw C E (tau E j) (144 * (mag (dS (2 * k) j % 256) - 1) + 72)) :
    bmag 7 k j ≠ 0 → Rep C X Y 1 (bentry C 7 k j) := fun h0 => by
  rw [mag_b] at hX hY
  obtain ⟨y, e1, e2⟩ := hY h0
  have e := h.ent hj h0
  have ee : ei k j = bmag 7 k j - 1 := ite_eq_right h0
  have := ei_lt k j
  rw [ee] at e this
  rw [r55 H ((hX h0).trans (t.x j hj _ this)), e1, r55 H (e2.trans (t.y j hj _ this)), show dS (2 * k) j % 256 / 128 = bcar 7 k (j + 1) from (dbits_car k j).1.symm]
  exact e

theorem Acc.sm {n o : Nat} {A : J3 C.p} {m m' : M} (h : Acc n A m) (s : ∀ t < 4, Sm m' (o + t) m (n + t)) : Acc o A m' :=
  ⟨(s 0 (by decide)).ev.trans h.x, (s 1 (by decide)).ev.trans h.y, (s 2 (by decide)).ev.trans h.zz, (s 3 (by decide)).ev.trans h.zzz, fun j hj => (s j hj).lt (h.lt j hj)⟩

abbrev bdV : List VReg := .v30 :: .v21 :: .v24 :: spV
abbrev bdW : Nat → Prop := fun j => j < 189 ∨ j = 190 ∨ j = 191

/-- With `i` rounds left. -/
structure LI (b : Addr) (C : Curve) (V : Prop) (S k : Nat) (m₀ : M) (i : Nat) (m : M) : Prop where
  cx : Cx b m
  l0 : m.ln 0 = BitVec.ofNat 64 i
  l1 : m.ln 1 = m₀.ln 1
  hi : i ≤ 74
  e : m.e = m₀.e
  a : ∃ A : J3 C.p, Acc 4 A m ∧ (V → InvJ C A.X A.Y A.Z (zmul (bpart 7 k (75 - i)) (G C)))
  bd : Bd [13, 14] m
  r : V → 1 ≤ i → bmag 7 k (75 - i) ≠ 0 → Rep C (ev C.p m 13) (ev C.p m 14) 1 (bentry C 7 k (75 - i))
  z : m.w 191 = if mag (dS S (75 - i) % 256) = 0 then BitVec.allOnes 64 else 0
  s : wnum (m.sl 20) = dS S (76 - i)
  fr : Kv stepR bdV bdW m₀ m

theorem body_ok (H : Crv C) {kmax S k : Nat} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} (hV : V → Hyp C 75 kmax xy k ∧ S = 2 * k) {m₀ m : M} (t : Tbs b C xy m₀.e) {i : Nat} (I : LI b C V S k m₀ (i + 1) m) :
    T b Comb.body m fun m' => LI b C V S k m₀ i m' ∧ (m'.g T0 = 0 ↔ i = 0) := by
  have hi := I.hi
  refine T.seq (T.mono (head_ok (c := i + 1) I.cx.x0 (by rw [I.e]; exact t.tn) (by omega) I.l0) fun m1 h1 => ?_)
  obtain ⟨A, hA, hP⟩ := I.a
  have c1 := I.cx.kv h1.kp (by decide) (by decide)
  have s1 (n : Nat) (hn : n < 20) : Sm m1 n m n := h1.kp.sm fun i hi => by simp only [dgW]; omega
  have hA1 : Acc 4 A m1 := hA.sm fun t _ => s1 _ (by omega)
  have b1 : Bd [13, 14] m1 := fun n hn => (s1 n (by revert n; decide)).lt (I.bd n hn)
  refine T.seq (T.mono (T.env' (madd_ok H c1 h1.sp hA1 b1)) fun m2 ⟨⟨a2, I2, k2⟩, e2⟩ => ?_)
  rw [(s1 13 (by decide)).ev, (s1 14 (by decide)).ev] at a2
  simp only [List.append_assoc]
  have c2 := c1.kv k2 (by decide) (by decide)
  have hz : m2.w 191 = if mag (dS S (75 - (i + 1)) % 256) = 0 then BitVec.allOnes 64 else 0 := (k2.w _ (by omega)).trans ((h1.kp.w _ (by omega)).trans I.z)
  refine T.app (T.mono (T.env' (take_ok c2.x0 _ hz)) fun m3 ⟨⟨a3, k3⟩, e3⟩ => ?_)
  have c3 := c2.kv k3 (by decide) (by decide)
  have w3 (j : Nat) (h1' : 180 ≤ j) : m3.w j = m1.w j := (k3.w _ (by omega)).trans (k2.w _ (by omega))
  have hS : wnum (m.sl 20) = dS S (75 - i) := by rw [I.s]; exact congrArg (dS S) (by omega)
  have hd : dS S (75 - i) % 256 < 256 := Nat.mod_lt _ (by decide)
  have w1 := h1.w
  have q3 := I2.s.q
  rw [hS] at w1 q3
  obtain ⟨m4, hm⟩ : ∃ m4, m3.set (B 0) (BitVec.ofNat 64 (dS S (75 - i) % 256)) = m4 := ⟨_, rfl⟩
  refine T.app (T.cons (m' := m4) ?_ (T.nil ?_))
  · simp only [ex, ix_at (b := b) (m := m3) (n := .x0) (u := 0) (o := 1520) (x0_at c3.x0) 190 rfl (by decide), Option.map_some, w3 190 (by decide), w1, hm]
  have b4 : m4.g (B 0) = BitVec.ofNat 64 (dS S (75 - i) % 256) := by rw [← hm]; simp only [M.set, ite_true]
  have k4 : Kp [B 0] nW m3 m4 := by rw [← hm]; exact kp_set _ _ _
  have e4 : m4.e = m3.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.env' (index_ok hd b4)) fun m5 ⟨⟨b5, k5⟩, e5⟩ => ?_)
  have c5 := (c3.kp k4 (by decide) (by decide)).kp k5 (by decide) (by decide)
  refine T.app (T.mono (T.env' (zero_ok c5.x0 (mag_le hd) b5)) fun m6 ⟨⟨z6, k6⟩, e6⟩ => ?_)
  have c6 := c5.kp k6 (by decide) (by decide)
  have e6' : m6.e = m2.e := e6.trans (e5.trans (e4.trans e3))
  have v6 : m6.v = m3.v := k6.v.trans (k5.v.trans k4.v)
  have w6 (j : Nat) (hj : j ≠ 191) : m6.w j = m3.w j := (k6.w _ hj).trans ((k5.w _ id).trans (k4.w _ id))
  refine T.app (T.mono (T.env' (finish_ok H (τ := tau m.e (min (76 - (i + 1)) 74)) c6 hd ((w6 _ (by decide)).trans ((w3 _ (by decide)).trans w1)) fun n hn => ?_)) fun m7 ⟨F, e7⟩ => ?_)
  · rw [v6, k3.v _ ((by decide : ∀ n < 9, Q n ∉ [VReg.v17, .v18, .v21]) n hn), e6']
    exact q3 n hn
  have c7 := c6.kp F.kp (by decide) (by decide)
  have v7 : m7.v = m3.v := F.kp.v.trans v6
  have v30 : m7.v .v30 = m.v .v30 := (congrFun v7 _).trans ((k3.v _ (by decide)).trans ((k2.v _ (by decide)).trans (h1.kp.v _ (by decide))))
  have l7 : m7.ln 0 = BitVec.ofNat 64 (i + 1) := (congrArg (BitVec.extractLsb' (64 * 0) 64) v30).trans I.l0
  refine T.mono (T.env' (next_ok m7 l7 (by omega))) fun m8 ⟨⟨n0, n1, nz, k8⟩, e8⟩ => ⟨?_, nz⟩
  have s8 (n : Nat) : Sm m8 n m7 n := fun i _ => k8.w _ id
  have w7 (j : Nat) (hj : ¬ entW j) (hj' : j ≠ 191) : m7.w j = m3.w j := (F.kp.w _ hj).trans (w6 _ hj')
  have em : m6.e = m.e := e6'.trans (e2.trans h1.e)
  have sum (v : V) : Sum C k (75 - i) (decide (mag (dS S (75 - (i + 1)) % 256) = 0)) A (A.Z * A.Z * A.Z * ev C.p m 14 - A.Y) (A.Z * A.Z * ev C.p m 13 - A.X) := by
    obtain ⟨h, rfl⟩ := hV v
    obtain ⟨t₀, ht, hn⟩ := h.ord
    have S := sum_next h.law h.am3 h.gen h.booth ht hn h.odd h.lt (j := 75 - (i + 1)) (by omega) (by omega) (hP v) (I.r v (by omega))
    rwa [show 75 - (i + 1) + 1 = 75 - i by omega, ← mag_b] at S
  refine ⟨c7.kv k8 (by decide) (by decide), n0, n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v30).trans I.l1), by omega, e8.trans (e7.trans (em.trans I.e)), ⟨_, ?_, sum⟩,
    fun n hn => (s8 n).lt (F.bd n hn), fun v h1i => ?_, ?_, ?_, ?_⟩
  · have s4 (t : Nat) (ht : t < 4) : Sm m8 (4 + t) m3 (4 + t) := fun i hi => (k8.w _ id).trans (w7 _ (by omega) (by omega))
    by_cases hz0 : mag (dS S (75 - (i + 1)) % 256) = 0
    · simp only [hz0, decide_true, ite_true]
      refine hA1.sm fun t ht => (s4 t ht).trans fun i hi => ?_
      refine (congrArg m3.w (by omega)).trans ((a3 (9 * t + i) (by omega)).trans ((ite_eq_left hz0).trans ((k2.w _ (by omega)).trans (congrArg m1.w (by omega)))))
    · simp only [hz0, decide_false, Bool.false_eq_true, ite_false]
      refine a2.sm fun t ht => (s4 t ht).trans fun i hi => ?_
      exact (congrArg m3.w (by omega)).trans ((a3 (9 * t + i) (by omega)).trans ((ite_eq_right hz0).trans (congrArg m2.w (by omega))))
  · have hj : min (76 - (i + 1)) 74 = 75 - i := by omega
    rw [(s8 13).ev, (s8 14).ev]
    rw [hj] at F
    have F1 := F.x
    have F2 := F.y
    rw [em, I.e] at F1 F2
    obtain ⟨h, rfl⟩ := hV v
    exact ent_r H h t (by omega) F1 F2
  · rw [k8.w _ id, F.kp.w _ (by omega), z6]
  · refine (wnum_congr fun i hi => congrArg BitVec.toNat ((k8.w _ id).trans ((w7 _ (by omega) (by omega)).trans (w3 _ (by omega))))).trans (h1.s.trans ?_)
    rw [hS, dS_next]
    exact congrArg (dS S) (by omega)
  · have f1 := (((I.fr.trans h1.kp (by decide) (by decide) (by omega)).trans k2 (fun _ h => h) (by decide) (by omega)).trans k3 (by decide) (by decide) (by omega)).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact (((f1.trans (k5.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k6.kv []) (by decide) (by simp) (by omega)).trans (F.kp.kv []) (by decide) (by simp) (by omega)).trans k8 (by decide) (by decide) fun _ h => absurd h id

/-! ## The multiplication -/

/-- Twice the odd scalar, and whether the scalar is odd. -/
theorem odd_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block (odd 18 19)) m fun m' => (wnum (m.sl 18) < wnum (m.sl 19) → wnum (m.sl 19) < (2 ^ 64) ^ 8 * 2 ^ 9 → wnum (m'.sl 20) = 2 * OddWin.oddK (wnum (m.sl 19)) (wnum (m.sl 18))) ∧
      m'.w 189 = BitVec.ofNat 64 (wnum (m.sl 18) % 2) ∧ Kp stepR (fun j => 180 ≤ j ∧ j < 190) m m' := by
  unfold odd
  have e : m.w 162 &&& 1#64 = BitVec.ofNat 64 (wnum (m.sl 18) % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wnum _ % 2) (by omega), wnum_odd]
  obtain ⟨d, hd⟩ : ∃ d, BitVec.ofNat 64 (wnum (m.sl 18) % 2) = d := ⟨_, rfl⟩
  rw [hd] at e ⊢
  obtain ⟨m1, hm⟩ : ∃ m1, ((m.set T1 1#64).set T0 d).put 189 d = m1 := ⟨_, rfl⟩
  have k1 : Kp [T0, T1] (fun j => j = 189) m m1 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), rfl, fun i hi => ite_eq_right hi⟩
  have w1 : m1.w 189 = d := by rw [← hm]; simp only [M.put, ite_true]
  refine T.app (T.cons (m' := m.set T0 (m.w 162)) ?_ (T.run (m' := m1) ?_ ?_))
  · simp only [ex, ix_at (b := b) (m := m) (n := .x0) (u := 0) (o := 72 * 18) (x0_at h0) 162 rfl (by decide), Option.map_some]
  · have x2 : ((m.set T1 1#64).set T0 d).g .x0 = b := h0
    have s2 : ((m.set T0 (m.w 162)).set T1 1#64).set T0 (m.w 162 &&& 1#64) = (m.set T1 1#64).set T0 d := by
      rw [e]
      simp only [M.set, M.mk.injEq, and_true]
      funext r
      by_cases h : r = T0 <;> simp [h]
    refine (Option.bind_some ..).trans ((Option.bind_some ..).trans ?_)
    refine (congrArg (run b [.str .x T0 .x0 1512]) s2).trans ?_
    simp only [Option.bind_some, run, ex, ix_at (b := b) (m := (m.set T1 1#64).set T0 d) (n := .x0) (u := 0) (o := 1512) (x0_at x2) 189 rfl (by decide), Option.map_some, ← hm]
    rfl
  · refine T.mono (digits_ok ((k1.g _ (by decide)).trans h0) (k := 18) (n := 19) (o := 20) (by decide) (by decide) (.inl rfl) (by decide)) fun m2 ⟨q, k2⟩ => ⟨?_, ?_, ?_⟩
    · have s (n : Nat) (hn : n < 20) : wnum (m1.sl n) = wnum (m.sl n) := wnum_congr fun i hi => congrArg BitVec.toNat (k1.w _ (by omega))
      rw [s 18 (by decide), s 19 (by decide)] at q
      exact fun h h' => (q h h').trans (Nat.mul_comm _ _)
    · exact (k2.w _ (by simp only [slW]; omega)).trans w1
    · exact (k1.mono (rs' := stepR) (by decide) (by omega)).trans k2 (fun _ h => h) fun j hj => by simp only [slW] at hj; omega

/-- What is before the loop. -/
theorem init_ok (H : Crv C) {kmax k : Nat} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} {m : M} (cx : Cx b m) (hV : V → Hyp C 75 kmax xy k ∧ wnum (m.sl 20) = 2 * k)
    (t : Tbs b C xy m.e) (l0 : m.ln 0 = BitVec.ofNat 64 76) {Q : M → Prop} {c : Prog isa} (hQ : ∀ m', LI b C V (wnum (m.sl 20)) k m 74 m' → T b c m' Q) :
    T b (.seq point <| .seq (.block (cp 13 4 ++ (one 6 ++ one 7))) <| .seq (steps [⟨5, .sc 1 14, some (.sc 1 6), .no⟩]) <| .seq (.block next) <| .seq point <|
      .seq (.block (([.ldr .x (B 0) .x0 1520] : List Instr) ++ (index ++ (zero ++ next)))) c) m Q := by
  refine T.seq (T.mono (point_ok H cx t.tn (c := 76) (by decide) l0) fun m1 p1 => ?_)
  generalize wnum (m.sl 20) = S at *
  have c1 := cx.kv p1.kp (by decide) (by decide)
  refine T.seq (T.app (T.mono (T.env' (cp_ok c1.x0 (n := 13) (o := 4) (by decide) (by decide))) fun m2 ⟨⟨s2, k2⟩, e2⟩ => ?_))
  have c2 := c1.kp k2 (by decide) (by decide)
  refine T.app (T.mono (T.env' (one_ok c2.x0 (n := 6) (by decide))) fun m3 ⟨⟨s3, k3⟩, e3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  refine T.mono (T.env' (one_ok c3.x0 (n := 7) (by decide))) fun m4 ⟨⟨s4, k4⟩, e4⟩ => ?_
  have c4 := c3.kp k4 (by decide) (by decide)
  have a4 : Sm m4 4 m1 13 := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans s2)
  have a6 : Sm m4 6 m3 6 := k4.sm (by intro i hi; simp only [slW]; omega)
  have a14 : Sm m4 14 m1 14 := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans (k2.sm (by intro i hi; simp only [slW]; omega)))
  have l1 {m' : M} {n : Nat} (h : ∀ i < 9, m'.sl n i = if i = 0 then 1 else 0) : ev C.p m' n = 1 ∧ ∀ i < 9, m'.sl n i < 2 ^ 59 :=
    ⟨(congrArg (Fin.ofNat C.p) (num_congr h)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl), fun i hi => by rw [h i hi]; split <;> decide⟩
  refine T.seq (T.mono (T.env' (steps_ev H.z rfl [⟨5, .sc 1 14, some (.sc 1 6), .no⟩] (V := [4, 6, 7, 14]) c4.x0 c4.msk (fun n hn => ?_) (by decide))) fun m5 ⟨⟨b5, v5, k5⟩, e5⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact a4.lt (p1.bd 13 (by decide))
    · exact a6.lt (l1 s3).2
    · exact (l1 s4).2
    · exact a14.lt (p1.bd 14 (by decide))
  have c5 := c4.kp k5 (by decide) (by decide)
  have v5' : m5.v .v30 = m.v .v30 := (congrFun k5.v _).trans ((congrFun k4.v _).trans ((congrFun k3.v _).trans ((congrFun k2.v _).trans (p1.kp.v _ (by decide)))))
  have A5 : Acc 4 ⟨ev C.p m1 13, ev C.p m1 14, 1⟩ m5 := by
    have o1 : Fin.ofNat C.p 1 = 1 := rfl
    have e7 : ev C.p m5 7 = 1 := (v5 7 (by decide)).trans (l1 s4).1
    have e6 : ev C.p m5 6 = 1 := (v5 6 (by decide)).trans (a6.ev.trans (l1 s3).1)
    refine ⟨(v5 4 (by decide)).trans a4.ev, ?_, ?_, ?_, fun j hj => ?_⟩
    · refine (v5 5 (by decide)).trans ?_
      simp only [evs, upd, Step.ev, Fo.ev, Ad.ev, ite_true, o1, a14.ev, a6.ev, (l1 s3).1]
      grind
    · refine e6.trans ?_
      grind
    · refine e7.trans ?_
      grind
    · have := (by decide : ∀ j < 4, 4 + j ∈ outV [4, 6, 7, 14] [⟨5, .sc 1 14, some (.sc 1 6), .no⟩] ∧ 4 + j ≠ 14) j hj
      exact fun i hi => (lm_ne (bne_iff_ne.mpr this.2)) ▸ b5 _ this.1 i hi
  refine T.seq (T.mono (T.env' (next_ok m5 (k := 75) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v5').trans l0) (by decide))) fun m6 ⟨⟨n0, n1, _, k6⟩, e6⟩ => ?_)
  have c6 := c5.kv k6 (by decide) (by decide)
  have em6 : m6.e = m.e := e6.trans (e5.trans (e4.trans (e3.trans (e2.trans p1.e))))
  have s6 : wnum (m6.sl 20) = dS S 1 := (wnum_congr fun i hi => congrArg BitVec.toNat ((k6.w _ id).trans ((k5.w _ (by omega)).trans ((k4.w _ (by simp only [slW]; omega)).trans
    ((k3.w _ (by simp only [slW]; omega)).trans (k2.w _ (by simp only [slW]; omega))))))).trans p1.s
  refine T.seq (T.mono (point_ok H c6 (by rw [em6]; exact t.tn) (c := 75) (by decide) n0) fun m7 p7 => ?_)
  rw [s6] at p7
  have c7 := c6.kv p7.kp (by decide) (by decide)
  have hd : dS S 1 % 256 < 256 := Nat.mod_lt _ (by decide)
  obtain ⟨m8, hm⟩ : ∃ m8, m7.set (B 0) (BitVec.ofNat 64 (dS S 1 % 256)) = m8 := ⟨_, rfl⟩
  refine T.seq (T.app (T.cons (m' := m8) ?_ (T.nil ?_)))
  · simp only [ex, ix_at (b := b) (m := m7) (n := .x0) (u := 0) (o := 1520) (x0_at c7.x0) 190 rfl (by decide), Option.map_some, p7.w, hm]
  have b8 : m8.g (B 0) = BitVec.ofNat 64 (dS S 1 % 256) := by rw [← hm]; simp only [M.set, ite_true]
  have k8 : Kp [B 0] nW m7 m8 := by rw [← hm]; exact kp_set _ _ _
  have e8 : m8.e = m7.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.env' (index_ok hd b8)) fun m9 ⟨⟨b9, k9⟩, e9⟩ => ?_)
  have c9 := (c7.kp k8 (by decide) (by decide)).kp k9 (by decide) (by decide)
  refine T.app (T.mono (T.env' (zero_ok c9.x0 (mag_le hd) b9)) fun m10 ⟨⟨z10, k10⟩, e10⟩ => ?_)
  have c10 := c9.kp k10 (by decide) (by decide)
  have v10 : m10.v .v30 = m6.v .v30 := (congrFun k10.v _).trans ((congrFun k9.v _).trans ((congrFun k8.v _).trans (p7.kp.v _ (by decide))))
  refine T.mono (T.env' (next_ok m10 (k := 74) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v10).trans n0) (by decide))) fun m11 ⟨⟨o0, o1, _, k11⟩, e11⟩ => hQ m11 ?_
  have w11 (j : Nat) (hj : j ≠ 191) : m11.w j = m7.w j := (k11.w _ id).trans ((k10.w _ hj).trans ((k9.w _ id).trans (k8.w _ id)))
  have s11 (n : Nat) (hn : n < 21) : Sm m11 n m7 n := fun i hi => w11 _ (by omega)
  have S6 (n : Nat) (hn : n < 12) : Sm m11 n m5 n := (s11 n (by omega)).trans ((p7.kp.sm fun i hi => by omega).trans (k6.sm fun _ _ => id))
  refine ⟨c10.kv k11 (by decide) (by decide), o0, ?_, by decide, ?_, ⟨_, A5.sm fun t ht => S6 _ (by omega), fun v => ?_⟩, fun n hn => (s11 n (by revert n; decide)).lt (p7.bd n hn), fun v _ => ?_, ?_, ?_, ?_⟩
  · exact o1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v10).trans (n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) v5')))
  · exact e11.trans (e10.trans (e9.trans (e8.trans (p7.e.trans em6))))
  · obtain ⟨h, rfl⟩ := hV v
    exact h.fst' (ent_r H h t (j := 0) (by decide) (by simpa [dS] using p1.x) (by simpa [dS] using p1.y))
  · obtain ⟨h, rfl⟩ := hV v
    have x := p7.x
    have y := p7.y
    rw [em6] at x y
    rw [(s11 13 (by decide)).ev, (s11 14 (by decide)).ev]
    exact ent_r H h t (j := 1) (by decide) x y
  · exact (k11.w _ id).trans z10
  · exact (wnum_congr fun i hi => congrArg BitVec.toNat (s11 20 (by decide) i hi)).trans (p7.s.trans (dS_next S 1))
  · have w4 : ∀ n < 12, ∀ j, slW n j → bdW j := fun n hn j hj => by simp only [slW] at hj; omega
    have f0 : Kv stepR bdV bdW m m1 := ⟨fun r hr => p1.kp.g r fun c => hr ((by decide : ∀ r ∈ ptR, r ∈ stepR) r c), fun r hr => p1.kp.v r fun c => hr (.tail _ (.tail _ c)), fun j hj => p1.kp.w j (by omega)⟩
    have f1 := ((f0.trans (k2.kv []) (by decide) (by simp) (w4 4 (by decide))).trans (k3.kv []) (by decide) (by simp) (w4 6 (by decide))).trans (k4.kv []) (by decide) (by simp) (w4 7 (by decide))
    have f2 := (((f1.trans (k5.kv []) (fun _ h => h) (by simp) (by omega)).trans k6 (by decide) (by decide) fun _ h => absurd h id).trans p7.kp (by decide) (fun _ h => .tail _ (.tail _ h)) (by omega)).trans (k8.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact ((f2.trans (k9.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k10.kv []) (by decide) (by simp) (by omega)).trans k11 (by decide) (by decide) fun _ h => absurd h id

abbrev muR : List Reg := MK :: stepR
abbrev muW : Nat → Prop := fun j => j < 192 ∨ 198 ≤ j ∧ j < 252

/-- What the multiplication leaves: the result's projective coordinates. -/
structure Mu (C : Curve) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  r : ∃ X Y Z, Two C m' 22 X ∧ Two C m' 24 Y ∧ Two C m' 26 Z ∧ (1 ≤ K → K < C.n → Rep C X Y Z (mul K (G C)))
  fr : Kv muR bdV muW m m'

theorem mult_ok (H : Crv C) {kmax : Nat} {xy : Nat → Nat → Fe C × Fe C} (hH : ∀ k, k % 2 = 1 → k < C.n → Hyp C 75 kmax xy k) {m : M} (h0 : m.g .x0 = b) (hn : wnum (m.sl 19) = C.n)
    (t : Tbs b C xy m.e) : T b Comb.mult m (Mu C (wnum (m.sl 18)) m) := by
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (T.env' (mask_ok m)) fun m1 ⟨⟨q1, k1⟩, e1⟩ => ?_)
  have x1 := (k1.g .x0 (by decide)).trans h0
  have s1 (n : Nat) : wnum (m1.sl n) = wnum (m.sl n) := wnum_congr fun i _ => congrArg BitVec.toNat (k1.w _ id)
  refine T.app (T.mono (T.env' (odd_ok x1)) fun m2 ⟨⟨q2, w2, k2⟩, e2⟩ => ?_)
  rw [s1, s1, hn] at q2
  rw [s1] at w2
  generalize wnum (m.sl 18) = K at *
  refine T.mono (T.env' (cnt_ok m2 (n := 76) (by decide))) fun m3 ⟨⟨n0, n1, k3⟩, e3⟩ => ?_
  have c3 : Cx b m3 := ⟨(k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans x1), (congrArg BitVec.toNat ((k3.g _ (by decide)).trans (k2.g _ (by decide)))).trans q1⟩
  have em : m3.e = m.e := e3.trans (e2.trans e1)
  have hV (v : 1 ≤ K ∧ K < C.n) : Hyp C 75 kmax xy (OddWin.oddK C.n K) ∧ wnum (m3.sl 20) = 2 * OddWin.oddK C.n K :=
    ⟨hH _ (OddWin.oddK_odd H.n2 (by omega)) (OddWin.oddK_lt v.1 v.2).2, (wnum_congr fun i _ => congrArg BitVec.toNat (k3.w _ id)).trans (q2 v.2 H.n4)⟩
  refine init_ok H c3 hV (by rw [em]; exact t) n0 fun m4 I4 => ?_
  refine T.seq (T.mono (T.loop (LI b C (1 ≤ K ∧ K < C.n) (wnum (m3.sl 20)) (OddWin.oddK C.n K) m3) (fun i m' I => body_ok H hV (by rw [em]; exact t) I) (fun _ h => h) I4) fun m5 I => ?_)
  have w5 : m5.w 189 = BitVec.ofNat 64 (K % 2) := (I.fr.w _ (by omega)).trans ((k3.w _ id).trans w2)
  obtain ⟨A, hA, hP⟩ := I.a
  have c5 := I.cx
  refine T.seq (T.app (T.mono (cp_ok c5.x0 (n := 5) (o := 14) (by decide) (by decide)) fun m6 ⟨s6, k6⟩ => ?_))
  have c6 := c5.kp k6 (by decide) (by decide)
  have eb : ∀ d < 2, BitVec.ofNat 64 d <<< 3 = BitVec.ofNat 64 (8 * d) := by decide
  have hK : K % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨m7, hm⟩ : ∃ m7, (m6.set T0 (BitVec.ofNat 64 (K % 2))).set (B 0) (BitVec.ofNat 64 (8 * (K % 2))) = m7 := ⟨_, rfl⟩
  refine T.app (T.cons (m' := m6.set T0 (BitVec.ofNat 64 (K % 2))) ?_ (T.run (m' := m7) ?_ ?_))
  · simp only [ex, ix_at (b := b) (m := m6) (n := .x0) (u := 0) (o := 1512) (x0_at c6.x0) 189 rfl (by decide), Option.map_some, show m6.w 189 = _ from (k6.w _ (by simp only [slW]; omega)).trans w5]
  · rw [← hm, ← eb _ hK]; rfl
  have b7 : m7.g (B 0) = BitVec.ofNat 64 (8 * (K % 2)) := by rw [← hm]; simp only [M.set, ite_true]
  have k7 : Kp [T0, B 0] nW m6 m7 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), rfl, fun _ _ => rfl⟩
  clear hm
  have c7 := c6.kp k7 (by decide) (by decide)
  have s7 (n : Nat) : Sm m7 n m6 n := fun i _ => k7.w _ id
  have l7 : ∀ i < 9, m7.sl 14 i < 2 ^ 59 := ((s7 14).trans s6).lt (hA.lt 1 (by decide))
  refine T.mono (neg_ok H c7.x0 (by omega) b7 l7) fun m8 ⟨l8, e8, k8⟩ => ?_
  have c8 := c7.kp k8 (by decide) (by decide)
  have s8 (n : Nat) (h : n < 14) : Sm m8 n m5 n := (k8.sm (by simp only [slW]; omega)).trans ((s7 n).trans (k6.sm (by simp only [slW]; omega)))
  rw [((s7 14).trans s6).ev, hA.y] at e8
  refine T.seq (T.mono (steps_ev H.z rfl proj (V := [4, 6, 7, 14]) c8.x0 c8.msk (fun n hn => ?_) (by decide)) fun m9 ⟨b9, e9, k9⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact (s8 4 (by decide)).lt (hA.lt 0 (by decide))
    · exact (s8 6 (by decide)).lt (hA.lt 2 (by decide))
    · exact (s8 7 (by decide)).lt (hA.lt 3 (by decide))
    · exact l8
  have c9 := c8.kp k9 (by decide) (by decide)
  have o1 : Fin.ofNat C.p 1 = 1 := rfl
  have e4 : ev C.p m8 4 = A.X := (s8 4 (by decide)).ev.trans hA.x
  have e6 : ev C.p m8 6 = A.Z * A.Z := (s8 6 (by decide)).ev.trans hA.zz
  have e7 : ev C.p m8 7 = A.Z * A.Z * A.Z := (s8 7 (by decide)).ev.trans hA.zzz
  refine T.app (T.mono (words_ok c9.x0 (n := 8) (o := 22) (by decide) (by decide)) fun m10 ⟨s10, k10⟩ => ?_)
  have c10 := c9.kp k10 (by decide) (by decide)
  refine T.app (T.mono (words_ok c10.x0 (n := 9) (o := 24) (by decide) (by decide)) fun m11 ⟨s11, k11⟩ => ?_)
  have c11 := c10.kp k11 (by decide) (by decide)
  refine T.mono (words_ok c11.x0 (n := 10) (o := 26) (by decide) (by decide)) fun m12 ⟨s12, k12⟩ => ?_
  have t10 : Sm m10 9 m9 9 := k10.sm fun i hi => by omega
  have t11 : Sm m11 10 m9 10 := (k11.sm fun i hi => by omega).trans (k10.sm fun i hi => by omega)
  have x10 := words_ev H (b9 8 (by decide)) s10
  have x11 := words_ev H (t10.lt (b9 9 (by decide))) s11
  have x12 := words_ev H (t11.lt (b9 10 (by decide))) s12
  rw [e9 8 (by decide)] at x10
  rw [t10.ev, e9 9 (by decide)] at x11
  rw [t11.ev, e9 10 (by decide)] at x12
  refine ⟨?_, ⟨_, _, _, (x10.sm (k11.sm fun i hi => by omega) (k11.sm fun i hi => by omega)).sm (k12.sm fun i hi => by omega) (k12.sm fun i hi => by omega),
    x11.sm (k12.sm fun i hi => by omega) (k12.sm fun i hi => by omega), x12, fun h1 h2 => ?_⟩, ?_⟩
  · have v5 : m12.v = m5.v := k12.v.trans (k11.v.trans (k10.v.trans (k9.v.trans (k8.v.trans (k7.v.trans k6.v)))))
    have v0 : m2.ln 1 = m.ln 1 := congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k2.v _).trans (congrFun k1.v _))
    exact (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun v5 _)).trans (I.l1.trans (n1.trans v0))
  · refine res_rep (hV ⟨h1, h2⟩).1 (c := 1) H.law.one_ne_zero H.n2 h1 h2 rfl (hP ⟨h1, h2⟩) (y := A.Y * (A.Z * A.Z)) ?_ ?_ ?_ ?_
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, e4, e7]
      grind
    · grind
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, e6, e7]
      grind
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, e6, e8]
      by_cases h : K % 2 = 1
      · simp only [h, Nat.mul_one, Nat.le_refl, ite_true]
        grind
      · simp only [h, show ¬ 8 ≤ 8 * (K % 2) by omega, ite_false]
        grind
  · have f1 := (((Kv.refl muR bdV muW m).trans (k1.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k2.kv []) (fun _ h => .tail _ h) (by simp) (by omega)).trans k3 (by decide) (by decide) fun _ h => absurd h id
    have f2 := ((f1.trans I.fr (fun _ h => .tail _ h) (fun _ h => h) (by omega)).trans (k6.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans (k7.kv []) (by decide) (by simp) fun _ h => absurd h id
    have f3 := ((f2.trans (k8.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans (k9.kv []) (fun _ h => .tail _ h) (by simp) (by omega)).trans (k10.kv []) (by decide) (by simp) (by omega)
    exact (f3.trans (k11.kv []) (by decide) (by simp) (by omega)).trans (k12.kv []) (by decide) (by simp) (by omega)

end VG.Proof.Fe58.AArch64.Comb
