module

public import VerifiedGarbage.Proof.Argon2.AArch64.Mix
public import VerifiedGarbage.Proof.Argon2.Contract
public import VerifiedGarbage.Proof.Framework.AArch64.Interleave
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Spec.Argon2.Contract
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Argon2.FinalReduction
import VerifiedGarbage.Proof.Argon2.Permutation
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Argon2.AArch64.Mix
meta import VerifiedGarbage.Proof.Argon2.Contract
meta import VerifiedGarbage.Proof.Argon2.Permutation
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Inline
meta import VerifiedGarbage.Proof.Framework.AArch64.Interleave
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd64
meta import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Spec.Argon2.Contract
meta import VerifiedGarbage.TCB.AArch64.Target

@[expose] public section

/-! # Blocks in memory, by word -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2 VG.Impl.Argon2.AArch64

abbrev off (p : Addr) (d : Nat) : Addr := p + BitVec.ofNat 64 d

/-- Word `w` of the block at `p`. -/
def wd (m : Mem) (p : Addr) (w : Nat) : Word := m.readW (off p (8 * w)) 64

theorem blockAt_get (m : Mem) (p : Addr) (i : Fin 128) :
    (blockAt m p)[i] = m.readW (off p (8 * i.val)) 64 := by
  simp only [blockAt, Fin.getElem_fin, Vector.getElem_ofFn, Mem.readW, BitVec.setWidth_eq]

theorem xorBlock_get (a b : Block) (i : Fin 128) :
    (xorBlock a b)[i] = a[i] ^^^ b[i] := by
  simp only [xorBlock, Fin.getElem_fin, Vector.getElem_zipWith]

/-- An address `k` bytes past a register that is `b` bytes past `p`. -/
theorem past {r p : Addr} {b k e : Nat} (h : r = off p b) (he : b + k = e) :
    r + BitVec.ofNat 64 k = off p e := by
  rw [h, off, Offset.add_add_eq _ he]

theorem wd_write_self (m : Mem) (p : Addr) (w : Nat) (v : Word) : wd (m.writeW (off p (8 * w)) v) p w = v :=
  Mem.readW_writeW_self64 _ _ _

theorem wd_write_ne (m : Mem) (p : Addr) {w i : Nat} (v : Word) (h : i ≠ w) (hi : i < 128) (hw : w < 128) :
    wd (m.writeW (off p (8 * w)) v) p i = wd m p i :=
  Mem.readW_writeW_sep (Offset.sep p (by omega_using [h]) (by omega_using [hi]) (by omega_using [hw])) (by decide)

/-- The words `D` of the block at `b`, and no others, have been written since `m0`: with `res`. -/
structure Filled (b : Addr) (res : Nat → Word) (D : Nat → Prop) (m0 m : Mem) : Prop where
  yes : ∀ w < 128, D w → wd m b w = res w
  no : ∀ w < 128, ¬ D w → wd m b w = wd m0 b w
  frame : Frame [⟨b, 1024⟩] m0 m

theorem Filled.start (b : Addr) (res : Nat → Word) {D : Nat → Prop} (m : Mem) (h : ∀ w < 128, ¬ D w) :
    Filled b res D m m :=
  ⟨fun w hw hd => absurd hd (h w hw), fun _ _ _ => rfl, Frame.refl _ _⟩

theorem Filled.congr {b : Addr} {res : Nat → Word} {D D' : Nat → Prop} {m0 m : Mem} (h : Filled b res D m0 m)
    (e : ∀ w < 128, D' w ↔ D w) : Filled b res D' m0 m :=
  ⟨fun w hw hd => h.yes w hw ((e w hw).mp hd), fun w hw hd => h.no w hw fun h' => hd ((e w hw).mpr h'), h.frame⟩

theorem Filled.one {b : Addr} {res : Nat → Word} {D : Nat → Prop} {m0 m : Mem} (h : Filled b res D m0 m)
    {w : Nat} (hw : w < 128) {v : Word} (hv : v = res w) :
    Filled b res (fun i => D i ∨ i = w) m0 (m.writeW (off b (8 * w)) v) := by
  subst hv
  refine ⟨fun i hi hd => ?_, fun i hi hd => ?_, h.frame.writeW (r := ⟨b, 1024⟩) (by simp) _
    (Offset.contains_base b (by omega_using [hw]) (by omega_using [hw]))⟩
  · by_cases e : i = w
    · subst e; exact wd_write_self _ _ _ _
    · rw [wd_write_ne _ _ _ e hi hw]; exact h.yes i hi (hd.resolve_right e)
  · rw [not_or] at hd
    rw [wd_write_ne _ _ _ hd.2 hi hw]; exact h.no i hi hd.1

theorem Filled.two {b : Addr} {res : Nat → Word} {D : Nat → Prop} {m0 m : Mem} (h : Filled b res D m0 m)
    {w : Nat} (hw : w + 1 < 128) {u v : Word} (hu : u = res w) (hv : v = res (w + 1)) :
    Filled b res (fun i => (D i ∨ i = w) ∨ i = w + 1) m0
      ((m.writeW (off b (8 * w)) u).writeW (off b (8 * (w + 1))) v) :=
  (h.one (by omega_using [hw]) hu).one hw hv

/-- The block at `q` is that at `b`, or apart from it. -/
def Src (b q : Addr) : Prop := q = b ∨ (⟨q, 1024⟩ : Region).Disjoint ⟨b, 1024⟩

theorem frame_wd {m m' : Mem} {b q : Addr} (hf : Frame [⟨b, 1024⟩] m m')
    (hd : (⟨q, 1024⟩ : Region).Disjoint ⟨b, 1024⟩) {w : Nat} (hw : w < 128) : wd m' q w = wd m q w :=
  hf.readW (r := ⟨q, 1024⟩) (Offset.contains_base q (by omega_using [hw]) (by omega_using [hw]))
    (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hd) (by decide)

/-- Words not yet written still read as they were, also at a block that may be the one written. -/
theorem Filled.src {b q : Addr} {res : Nat → Word} {D : Nat → Prop} {m0 m : Mem} (h : Filled b res D m0 m)
    (hs : Src b q) {w : Nat} (hw : w < 128) (hd : ¬ D w) : wd m q w = wd m0 q w := by
  rcases hs with rfl | hs
  · exact h.no w hw hd
  · exact frame_wd h.frame hs hw

/-- The regions `rs` allow every access to the block at `q`. -/
def Allows (rs : List Region) (q : Addr) : Prop := ∀ d n, d + n ≤ 1024 → InRegions rs (off q d) n

theorem Allows.of_mem {rs : List Region} {q p : Addr} {d len : Nat} (h : (⟨p, len⟩ : Region) ∈ rs)
    (hq : q = off p d) (hd : d + 1024 ≤ len) (hl : len < 2 ^ 64) : Allows rs q := by
  intro e n he
  refine ⟨_, h, ?_⟩
  subst hq
  rw [show off (off p d) e = off p (d + e) from Offset.add_add ..]
  exact Offset.contains_base p (by omega_using [he, hd]) (by omega_using [he, hd, hl])

/-! ### One load or store -/

theorem write_two (s : State) (q : Addr) (B : Nat) {k w : Nat} (hw : B + k = w) {n : Reg} (hn : s.gpr n = off q (8 * B)) :
    s.gpr n + BitVec.ofNat 64 (8 * k) = off q (8 * w) := past hn (by omega_using [hw])

theorem next8 (q : Addr) (w : Nat) : off q (8 * w) + 8 = off q (8 * (w + 1)) :=
  (Offset.add_add q (8 * w) 8).trans (congrArg (off q) (by omega_using []))

theorem next16 (q : Addr) (w : Nat) : off q (8 * w) + 16 = off q (8 * (w + 2)) :=
  (Offset.add_add q (8 * w) 16).trans (congrArg (off q) (by omega_using []))

/-- `ldp`: words `w` and `w + 1`. -/
theorem ldp_ok {s : State} {t1 t2 n : Reg} {o w B : Nat} {q : Addr} (ht : t1 ≠ t2) (ho : o % 8 = 0 ∧ o ≤ 504)
    (hn : s.gpr n = off q (8 * B)) (hw : 8 * B + o = 8 * w) (hr : Allows (s.rd ++ s.wr) q) (hl : w + 1 < 128) :
    exec (.ldp t1 t2 n o) s = some ((s.write .x t1 (wd s.mem q w)).write .x t2 (wd s.mem q (w + 1))) := by
  have hc : t1 ≠ t2 ∧ o % 8 = 0 ∧ o ≤ 504 := ⟨ht, ho⟩
  have h1 : InRegions (s.rd ++ s.wr) (off q (8 * w)) 8 := hr _ _ (by omega_using [hl])
  have h2 : InRegions (s.rd ++ s.wr) (off q (8 * (w + 1))) 8 := hr _ _ (by omega_using [hl])
  simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true hc), past hn hw, next8, State.load, h1, h2, ite_true,
    Option.bind_some, Option.map_some, wd, Mem.readW]

theorem stp_ok {s : State} {t1 t2 n : Reg} {o w B : Nat} {q : Addr} (ho : o % 8 = 0 ∧ o ≤ 504)
    (hn : s.gpr n = off q (8 * B)) (hw : 8 * B + o = 8 * w) (hr : Allows s.wr q) (hl : w + 1 < 128) :
    exec (.stp t1 t2 n o) s = some { s with
      mem := (s.mem.writeW (off q (8 * w)) (s.gpr t1)).writeW (off q (8 * (w + 1))) (s.gpr t2) } := by
  have h1 : InRegions s.wr (off q (8 * w)) 8 := hr _ _ (by omega_using [hl])
  have h2 : InRegions s.wr (off q (8 * (w + 1))) 8 := hr _ _ (by omega_using [hl])
  simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true ho), past hn hw, next8, State.store, State.read, h1, h2,
    ite_true, Option.bind_some, Mem.writeW, Size.bits, BitVec.setWidth_eq]

theorem str_ok {s : State} {t n : Reg} {o w B : Nat} {q : Addr} (ho : o % 8 = 0 ∧ o < 32768)
    (hn : s.gpr n = off q (8 * B)) (hw : 8 * B + o = 8 * w) (hr : Allows s.wr q) (hl : w < 128) :
    exec (.str .x t n o) s = some { s with mem := s.mem.writeW (off q (8 * w)) (s.gpr t) } := by
  have h1 : InRegions s.wr (off q (8 * w)) 8 := hr _ _ (by omega_using [hl])
  rw [exec_str_x ho (by rw [past hn hw]; exact h1), past hn hw]

/-- `ldp` of vector registers: words `w` to `w + 3`. -/
theorem ldpq_ok {s : State} {t1 t2 : VReg} {n : Reg} {o w B : Nat} {q : Addr} (ht : t1 ≠ t2)
    (ho : o % 16 = 0 ∧ o ≤ 1008) (hn : s.gpr n = off q (8 * B)) (hw : 8 * B + o = 8 * w)
    (hr : Allows (s.rd ++ s.wr) q) (hl : w + 3 < 128) :
    exec (.ldpq t1 t2 n o) s = some ((s.setV t1 (ofVDwords (wd s.mem q w) (wd s.mem q (w + 1)))).setV t2
      (ofVDwords (wd s.mem q (w + 2)) (wd s.mem q (w + 3)))) := by
  have hc : t1 ≠ t2 ∧ o % 16 = 0 ∧ o ≤ 1008 := ⟨ht, ho⟩
  have h1 : InRegions (s.rd ++ s.wr) (off q (8 * w)) 16 := hr _ _ (by omega_using [hl])
  have h2 : InRegions (s.rd ++ s.wr) (off q (8 * (w + 2))) 16 := hr _ _ (by omega_using [hl])
  simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true hc), past hn hw, next16, State.load, h1, h2, ite_true,
    Option.bind_some, Option.map_some, read16_dwords, wd]
  rw [show off q (8 * w) + BitVec.ofNat 64 8 = off q (8 * (w + 1)) from next8 q w,
    show off q (8 * (w + 2)) + BitVec.ofNat 64 8 = off q (8 * (w + 3)) from next8 q (w + 2)]

theorem stpq_ok {s : State} {t1 t2 : VReg} {n : Reg} {o w B : Nat} {q : Addr} {a b c d : Word}
    (ho : o % 16 = 0 ∧ o ≤ 1008) (hn : s.gpr n = off q (8 * B)) (hw : 8 * B + o = 8 * w)
    (hr : Allows s.wr q) (hl : w + 3 < 128) (h1 : s.v t1 = ofVDwords a b) (h2 : s.v t2 = ofVDwords c d) :
    exec (.stpq t1 t2 n o) s = some { s with
      mem := (((s.mem.writeW (off q (8 * w)) a).writeW (off q (8 * (w + 1))) b).writeW (off q (8 * (w + 2))) c).writeW
        (off q (8 * (w + 3))) d } := by
  have i1 : InRegions s.wr (off q (8 * w)) 16 := hr _ _ (by omega_using [hl])
  have i2 : InRegions s.wr (off q (8 * (w + 2))) 16 := hr _ _ (by omega_using [hl])
  simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true ho), past hn hw, next16, State.store, i1, i2, ite_true,
    Option.bind_some, h1, h2, write16_dwords]
  rw [show off q (8 * w) + BitVec.ofNat 64 8 = off q (8 * (w + 1)) from next8 q w,
    show off q (8 * (w + 2)) + BitVec.ofNat 64 8 = off q (8 * (w + 3)) from next8 q (w + 2)]

theorem Filled.four {b : Addr} {res : Nat → Word} {D : Nat → Prop} {m0 m : Mem} (h : Filled b res D m0 m)
    {w : Nat} (hw : w + 3 < 128) {e f g i : Word} (h0 : e = res w) (h1 : f = res (w + 1)) (h2 : g = res (w + 2))
    (h3 : i = res (w + 3)) :
    Filled b res (fun i => (((D i ∨ i = w) ∨ i = w + 1) ∨ i = w + 2) ∨ i = w + 3) m0
      ((((m.writeW (off b (8 * w)) e).writeW (off b (8 * (w + 1))) f).writeW (off b (8 * (w + 2))) g).writeW
        (off b (8 * (w + 3))) i) :=
  (h.two (by omega_using [hw]) h0 h1).two hw h2 h3

/-- A list of eight like pieces of code, from what holds before each to what holds after. -/
theorem each : ∀ {n : Nat} {c : Fin n → List Instr} {I : Nat → State → Prop},
    (∀ i : Fin n, ∀ t, I i.val t → WP isa (.block (c i)) t (I (i.val + 1))) → ∀ s, I 0 s →
    WP isa (.block ((List.finRange n).flatMap c)) s (I n)
  | 0, _, _, _, _, h0 => WP.block_nil h0
  | n + 1, c, I, h, s, h0 => by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    apply WP.block_append
    refine (each (c := fun i => c i.castSucc) (fun i t => h i.castSucc t) s h0).mono fun t ht => ?_
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last] using h (Fin.last n) t ht

end VG.Proof.Argon2.AArch64

/-! # A step's pieces -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2 VG.Impl.Argon2.AArch64

/-- P on words given by a function. -/
def pw (f : Nat → Word) (j : Nat) : Word :=
  (permute (Vector.ofFn fun i : Fin 16 => f i.val))[j % 16]'(Nat.mod_lt _ (by decide))

/-- The words of a row or column in general registers. -/
def InG (s : State) (f : Nat → Word) : Prop :=
  ∀ i : Fin 8, s.gpr (lane (ev i)) = f (2 * i.val) ∧ s.gpr (lane (od i)) = f (2 * i.val + 1)

/-- The words of a row or column in one P's vector registers. -/
def InV (s : State) (b : Bool) (f : Nat → Word) : Prop :=
  ∀ i : Fin 8, s.v (vlane b i) = ofVDwords (f (2 * i.val)) (f (2 * i.val + 1))

/-- What the code in general registers keeps, but for memory. -/
def KeepsG (s t : State) : Prop :=
  (∀ r, (∀ j, lane j ≠ r) → r ≠ .x17 → r ≠ .x23 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v

theorem KeepsG.refl (s : State) : KeepsG s s := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl⟩

theorem KeepsG.trans {s t u : State} (h : KeepsG s t) (h' : KeepsG t u) : KeepsG s u :=
  ⟨fun r a b c => (h'.1 r a b c).trans (h.1 r a b c), h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    h'.2.2.2.trans h.2.2.2⟩

/-- A register that the code in general registers never writes. -/
def Held (r : Reg) : Prop := (∀ j, lane j ≠ r) ∧ r ≠ .x17 ∧ r ≠ .x23

instance (r : Reg) : Decidable (Held r) := by unfold Held; infer_instance

theorem KeepsG.held {s t : State} (h : KeepsG s t) {r : Reg} (hr : Held r) : t.gpr r = s.gpr r :=
  h.1 r hr.1 hr.2.1 hr.2.2

theorem pair_cases (j : Fin 16) : ∃ i : Fin 8, (j = ev i ∧ j.val = 2 * i.val) ∨ (j = od i ∧ j.val = 2 * i.val + 1) := by
  refine ⟨⟨j.val / 2, by omega_using []⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · exact .inl ⟨Fin.ext (by simp only [ev]; omega_using [h]), by simp only []; omega_using [h]⟩
  · exact .inr ⟨Fin.ext (by simp only [od]; omega_using [h]), by simp only []; omega_using [h]⟩

theorem InG.holds {s : State} {f : Nat → Word} (h : InG s f) :
    Schedule.Holds s.gpr (Vector.ofFn fun i : Fin 16 => f i.val) := by
  intro j
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  obtain ⟨i, ⟨e, e'⟩ | ⟨e, e'⟩⟩ := pair_cases j
  · rw [e', e]; exact (h i).1
  · rw [e', e]; exact (h i).2

theorem pw_ev (f : Nat → Word) (i : Fin 8) :
    (permute (Vector.ofFn fun i : Fin 16 => f i.val))[ev i] = pw f (2 * i.val) := by
  have e : 2 * i.val % 16 = 2 * i.val := Nat.mod_eq_of_lt (by omega_using [])
  simp only [pw, ev, Fin.getElem_fin, e]

theorem pw_od (f : Nat → Word) (i : Fin 8) :
    (permute (Vector.ofFn fun i : Fin 16 => f i.val))[od i] = pw f (2 * i.val + 1) := by
  have e : (2 * i.val + 1) % 16 = 2 * i.val + 1 := Nat.mod_eq_of_lt (by omega_using [])
  simp only [pw, od, Fin.getElem_fin, e]

theorem permuteG_ok (s : State) {f : Nat → Word} (h : InG s f) :
    WP isa (.block Impl.Argon2.AArch64.permute) s fun t => InG t (pw f) ∧ KeepsG s t ∧ t.mem = s.mem := by
  refine (permute_ok s _ h.holds).mono ?_
  rintro t ⟨ht, hk, hm, hr, hw, hv⟩
  exact ⟨fun i => ⟨(ht _).trans (pw_ev f i), (ht _).trans (pw_od f i)⟩, ⟨fun r a b _ => hk r a b, hr, hw, hv⟩, hm⟩

/-! ### General registers -/

theorem pair_ne (i : Fin 8) : lane (ev i) ≠ lane (od i) := by revert i; decide

/-- Different pairs have different registers. -/
theorem pairs_ne : ∀ i k : Fin 8, i ≠ k → (lane (ev k) ≠ lane (ev i) ∧ lane (ev k) ≠ lane (od i)) ∧
    lane (od k) ≠ lane (ev i) ∧ lane (od k) ≠ lane (od i) := by decide

theorem lane_ne_x23 (j : Fin 16) : lane j ≠ .x23 := by revert j; decide

/-- Other pairs than `i` keep their words. -/
def KeepsPairs (i : Fin 8) (s t : State) : Prop :=
  ∀ k, k ≠ i → t.gpr (lane (ev k)) = s.gpr (lane (ev k)) ∧ t.gpr (lane (od k)) = s.gpr (lane (od k))

theorem KeepsPairs.trans {i : Fin 8} {s t u : State} (h : KeepsPairs i s t) (h' : KeepsPairs i t u) :
    KeepsPairs i s u := fun k hk => ⟨(h' k hk).1.trans (h k hk).1, (h' k hk).2.trans (h k hk).2⟩

theorem exec_eor (s : State) (d n m : Reg) :
    exec (.logic .eor .x d n m) s = some (s.write .x d (s.gpr n ^^^ s.gpr m)) := by
  simp only [exec, State.read, BitVec.setWidth_eq]

theorem xorPair_ok (i : Fin 8) {base : Reg} {o w B : Nat} {q : Addr} (s : State)
    (ho : o % 8 = 0 ∧ o ≤ 504) (hn : s.gpr base = off q (8 * B)) (hw : 8 * B + o = 8 * w)
    (hr : Allows (s.rd ++ s.wr) q) (hl : w + 1 < 128) :
    WP isa (.block (xorPair i base o)) s fun t =>
      t.gpr (lane (ev i)) = s.gpr (lane (ev i)) ^^^ wd s.mem q w ∧
      t.gpr (lane (od i)) = s.gpr (lane (od i)) ^^^ wd s.mem q (w + 1) ∧
      KeepsPairs i s t ∧ KeepsG s t ∧ t.mem = s.mem := by
  have ne := pair_ne i
  have a1 := lane_ne_x17 (ev i); have a2 := lane_ne_x17 (od i)
  have b1 := lane_ne_x23 (ev i); have b2 := lane_ne_x23 (od i)
  refine WP.block_cons_iff.mpr ⟨_, ldp_ok (by decide) ho hn hw hr hl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_eor _ _ _ _, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_eor _ _ _ _, WP.block_nil ⟨?_, ?_, ?_, ⟨?_, rfl, rfl, rfl⟩, rfl⟩⟩
  · simp only [RegUpd.gpr_write, BitVec.setWidth_eq, ne, a1, b1, ite_true, ite_false, reduceCtorEq]
  · simp only [RegUpd.gpr_write, BitVec.setWidth_eq, Ne.symm ne, a2, b2, Ne.symm b1, ite_true, ite_false]
  · intro k hk
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pairs_ne i k (Ne.symm hk)
    simp only [RegUpd.gpr_write, h1, h2, h3, h4, lane_ne_x17, lane_ne_x23, ite_false, and_self]
  · intro r h1 h2 h3
    simp only [RegUpd.gpr_write, Ne.symm (h1 (ev i)), Ne.symm (h1 (od i)), h2, h3, ite_false]

/-- The first `n` pairs are loaded. -/
def Loaded (s0 : State) (f : Nat → Word) (n : Nat) (s : State) : Prop :=
  (∀ i : Fin 8, i.val < n → s.gpr (lane (ev i)) = f (2 * i.val) ∧ s.gpr (lane (od i)) = f (2 * i.val + 1)) ∧
  KeepsG s0 s ∧ s.mem = s0.mem

theorem Loaded.step {s0 s t : State} {f : Nat → Word} {i : Fin 8} (h : Loaded s0 f i.val s)
    (h1 : t.gpr (lane (ev i)) = f (2 * i.val)) (h2 : t.gpr (lane (od i)) = f (2 * i.val + 1))
    (hp : KeepsPairs i s t) (hk : KeepsG s t) (hm : t.mem = s.mem) : Loaded s0 f (i.val + 1) t := by
  refine ⟨fun k hk' => ?_, h.2.1.trans hk, hm.trans h.2.2⟩
  by_cases e : k = i
  · subst e; exact ⟨h1, h2⟩
  · have hv : k.val ≠ i.val := fun h => e (Fin.ext h)
    have := h.1 k (by omega_using [hk', hv])
    exact ⟨(hp k e).1.trans this.1, (hp k e).2.trans this.2⟩

/-- One pair loaded. -/
theorem loadPair_ok (i : Fin 8) {base : Reg} {o w B : Nat} {q : Addr} (s : State)
    (ho : o % 8 = 0 ∧ o ≤ 504) (hn : s.gpr base = off q (8 * B)) (hw : 8 * B + o = 8 * w)
    (hr : Allows (s.rd ++ s.wr) q) (hl : w + 1 < 128) :
    ∃ t, exec (.ldp (lane (ev i)) (lane (od i)) base o) s = some t ∧
      t.gpr (lane (ev i)) = wd s.mem q w ∧ t.gpr (lane (od i)) = wd s.mem q (w + 1) ∧
      KeepsPairs i s t ∧ KeepsG s t ∧ t.mem = s.mem := by
  refine ⟨_, ldp_ok (pair_ne i) ho hn hw hr hl, ?_, ?_, ?_, ⟨?_, rfl, rfl, rfl⟩, rfl⟩
  · simp only [RegUpd.gpr_write, pair_ne i, BitVec.setWidth_eq, ite_true, ite_false]
  · simp only [RegUpd.gpr_write, BitVec.setWidth_eq, ite_true]
  · intro k hk
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pairs_ne i k (Ne.symm hk)
    simp only [RegUpd.gpr_write, h1, h2, h3, h4, ite_false, and_self]
  · intro r h1 _ _
    simp only [RegUpd.gpr_write, Ne.symm (h1 (ev i)), Ne.symm (h1 (od i)), ite_false]

theorem loadRow_ok (s : State) {x y : Addr} {B r : Nat} (hr : r < 2) (hB : B + 16 * r + 16 ≤ 128)
    (hx : s.gpr .x20 = off x (8 * B)) (hy : s.gpr .x21 = off y (8 * B))
    (ax : Allows (s.rd ++ s.wr) x) (ay : Allows (s.rd ++ s.wr) y) :
    WP isa (.block (loadRow r)) s fun t =>
      InG t (fun j => wd s.mem x (B + 16 * r + j) ^^^ wd s.mem y (B + 16 * r + j)) ∧ KeepsG s t ∧ t.mem = s.mem := by
  refine (each (I := Loaded s fun j => wd s.mem x (B + 16 * r + j) ^^^ wd s.mem y (B + 16 * r + j)) (fun i t ht => ?_) s ⟨fun i hi => absurd hi (Nat.not_lt_zero _), KeepsG.refl s, rfl⟩).mono
    fun t ht => ⟨fun i => ht.1 i i.isLt, ht.2⟩
  have hi := i.isLt
  have e : t.rd ++ t.wr = s.rd ++ s.wr := by rw [ht.2.1.2.1, ht.2.1.2.2.1]
  have ho : (128 * r + 16 * i.val) % 8 = 0 ∧ 128 * r + 16 * i.val ≤ 504 := by omega_using [hr, hi]
  have hw : 8 * B + (128 * r + 16 * i.val) = 8 * (B + 16 * r + 2 * i.val) := by omega_using []
  have hl : B + 16 * r + 2 * i.val + 1 < 128 := by omega_using [hB, hi]
  obtain ⟨u, hu, u1, u2, up, uk, um⟩ := loadPair_ok i t ho ((ht.2.1.held (by decide)).trans hx) hw (by rw [e]; exact ax) hl
  refine WP.block_cons_iff.mpr ⟨u, hu, ?_⟩
  have e' : u.rd ++ u.wr = s.rd ++ s.wr := by rw [uk.2.1, uk.2.2.1, e]
  refine (xorPair_ok i u ho (((ht.2.1.trans uk).held (by decide)).trans hy) hw (by rw [e']; exact ay) hl).mono ?_
  rintro v ⟨v1, v2, vp, vk, vm⟩
  refine ht.step ?_ ?_ (up.trans vp) (uk.trans vk) (vm.trans um)
  · rw [v1, u1, um, ht.2.2]
  · rw [v2, u2, um, ht.2.2]; rfl

theorem storeRow_ok (s : State) {p : Addr} {B r : Nat} {res : Nat → Word} {D : Nat → Prop} {m0 : Mem}
    (hr : r < 2) (hB : B + 16 * r + 16 ≤ 128) (hp : s.gpr .x3 = off p (8 * B)) (ap : Allows s.wr p)
    (hf : Filled p res D m0 s.mem) (hg : InG s fun j => res (B + 16 * r + j)) :
    WP isa (.block (storeRow r)) s fun t =>
      Filled p res (fun w => D w ∨ (B + 16 * r ≤ w ∧ w < B + 16 * r + 16)) m0 t.mem ∧ t.gpr = s.gpr ∧ KeepsG s t := by
  rw [storeRow, ← List.flatMap_singleton' ((List.finRange 8).map _), List.flatMap_map]
  refine (each (I := fun n t => Filled p res (fun w => D w ∨ (B + 16 * r ≤ w ∧ w < B + 16 * r + 2 * n)) m0 t.mem ∧
    t.gpr = s.gpr ∧ KeepsG s t) (fun i t ht => ?_) s ⟨hf.congr fun w _ => ?_, rfl, KeepsG.refl s⟩)
  · obtain ⟨h1, h2, h3⟩ := ht
    have hi := i.isLt
    refine WP.block_cons_iff.mpr ⟨_, stp_ok (w := B + 16 * r + 2 * i.val) (by omega_using [hr, hi])
      ((congrFun h2 _).trans hp) (by omega_using []) (by rw [h3.2.2.1]; exact ap) (by omega_using [hB, hi]), WP.block_nil
      ⟨(h1.two (by omega_using [hB, hi]) ((congrFun h2 _).trans (hg i).1) ((congrFun h2 _).trans (hg i).2)).congr
        fun w _ => ?_, h2, h3.trans ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl⟩⟩⟩
    constructor
    · rintro (h | h)
      · exact .inl (.inl (.inl h))
      · by_cases e : w < B + 16 * r + 2 * i.val
        · exact .inl (.inl (.inr ⟨h.1, e⟩))
        · by_cases e' : w = B + 16 * r + 2 * i.val
          · exact .inl (.inr e')
          · exact .inr (by omega_using [h, e, e'])
    · rintro (((h | h) | h) | h)
      · exact .inl h
      · exact .inr (by omega_using [h])
      · exact .inr (by omega_using [h])
      · exact .inr (by omega_using [h])
  · constructor
    · rintro (h | h)
      · exact h
      · omega_using [h]
    · exact .inl

/-- Word `j` of column `c` of a block. -/
def colWord (c j : Nat) : Nat := 16 * (j / 2) + 2 * c + j % 2

theorem colWord_ev (c i : Nat) : colWord c (2 * i) = 16 * i + 2 * c := by unfold colWord; omega_using []
theorem colWord_od (c i : Nat) : colWord c (2 * i + 1) = 16 * i + 2 * c + 1 := by unfold colWord; omega_using []

/-- The registers of the two halves of a block's columns, from column `C`. -/
def Halves (s : State) (lo hi : Reg) (q : Addr) (C : Nat) : Prop :=
  s.gpr lo = off q (8 * (2 * C)) ∧ s.gpr hi = off q (8 * (2 * C + 64))

/-- Pair `i` of column `c` of a step. -/
theorem Halves.at {s : State} {lo hi : Reg} {q : Addr} {C : Nat} (h : Halves s lo hi q C) (c : Nat) (hc : c < 2)
    (i : Fin 8) : (colOff c i % 8 = 0 ∧ colOff c i ≤ 504) ∧ ∃ B, s.gpr (near i lo hi) = off q (8 * B) ∧
      8 * B + colOff c i = 8 * (16 * i.val + 2 * (C + c)) := by
  have hi' := i.isLt
  refine ⟨by unfold colOff; omega_using [hc], ?_⟩
  unfold near colOff
  by_cases e : i.val < 4
  · simp only [e, ite_true]; exact ⟨_, h.1, by omega_using [e]⟩
  · simp only [e, ite_false]; exact ⟨_, h.2, by omega_using [e, hi']⟩

theorem loadColumn_ok (s : State) {p : Addr} {C c : Nat} (hc : c < 2) (hC : C + c < 8)
    (hp : s.gpr .x3 = off p (8 * (2 * C))) (ap : Allows (s.rd ++ s.wr) p) :
    WP isa (.block (loadColumn c)) s fun t =>
      InG t (fun j => wd s.mem p (colWord (C + c) j)) ∧ KeepsG s t ∧ t.mem = s.mem := by
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 512) (by decide), ?_⟩
  generalize hs0 : s.write .x .x17 (s.read .x .x3 + BitVec.ofNat 64 512) = s0
  have k0 : KeepsG s s0 := by
    subst hs0; exact ⟨fun r _ h _ => RegUpd.gpr_write_of_ne _ _ _ h, rfl, rfl, rfl⟩
  have m0 : s0.mem = s.mem := by subst hs0; rfl
  have g17 : s0.gpr .x17 = off p (8 * (2 * C + 64)) := by
    subst hs0
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    simp only [State.read, BitVec.setWidth_eq]
    exact past hp (by omega_using [])
  rw [← List.flatMap_singleton' ((List.finRange 8).map _), List.flatMap_map]
  refine (each (I := fun n t => Loaded s (fun j => wd s.mem p (colWord (C + c) j)) n t ∧ t.gpr .x17 = s0.gpr .x17)
    (fun i t ht => ?_) s0 ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _), k0, m0⟩, rfl⟩).mono
    fun t ht => ⟨fun i => ht.1.1 i i.isLt, ht.1.2⟩
  obtain ⟨ht, h17⟩ := ht
  have hi := i.isLt
  have e : t.rd ++ t.wr = s.rd ++ s.wr := by rw [ht.2.1.2.1, ht.2.1.2.2.1]
  have hh : Halves t .x3 .x17 p C := ⟨(ht.2.1.held (by decide)).trans hp, h17.trans g17⟩
  obtain ⟨ho, B, hb, hw⟩ := hh.at c hc i
  have he := loadPair_ok i t ho hb hw (by rw [e]; exact ap) (by omega_using [hi, hC])
  obtain ⟨u, hu, u1, u2, up, uk, um⟩ := he
  refine WP.block_cons_iff.mpr ⟨u, hu, WP.block_nil ⟨ht.step ?_ ?_ up uk um, ?_⟩⟩
  · rw [u1, ht.2.2, colWord_ev]
  · rw [u2, ht.2.2, colWord_od]
  · have hx := congrArg (fun o => o.map fun v : State => v.gpr .x17) (hu.symm.trans
      (ldp_ok (pair_ne i) ho hb hw (by rw [e]; exact ap) (by omega_using [hi, hC])))
    simp only [Option.map_some, Option.some.injEq] at hx
    rw [hx, RegUpd.gpr_write_of_ne _ _ _ (Ne.symm (lane_ne_x17 _)), RegUpd.gpr_write_of_ne _ _ _ (Ne.symm (lane_ne_x17 _))]
    exact h17

end VG.Proof.Argon2.AArch64

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2 VG.Impl.Argon2.AArch64

/-- The inputs and the block to XOR, from column `C`. -/
structure Sources (s : State) (x y z : Addr) (C : Nat) : Prop where
  hx : Halves s .x20 .x24 x C
  hy : Halves s .x21 .x25 y C
  hz : Halves s .x27 .x26 z C
  rx : Allows (s.rd ++ s.wr) x
  ry : Allows (s.rd ++ s.wr) y
  rz : Allows (s.rd ++ s.wr) z

theorem Halves.keep {s t : State} {lo hi : Reg} {q : Addr} {C : Nat} (h : Halves s lo hi q C)
    (h1 : t.gpr lo = s.gpr lo) (h2 : t.gpr hi = s.gpr hi) : Halves t lo hi q C := ⟨h1.trans h.1, h2.trans h.2⟩

theorem Sources.keep {s t : State} {x y z : Addr} {C : Nat} (h : Sources s x y z C)
    (hg : ∀ r, Held r → t.gpr r = s.gpr r) (hr : t.rd = s.rd) (hw : t.wr = s.wr) : Sources t x y z C :=
  ⟨h.hx.keep (hg _ (by decide)) (hg _ (by decide)), h.hy.keep (hg _ (by decide)) (hg _ (by decide)),
    h.hz.keep (hg _ (by decide)) (hg _ (by decide)), by rw [hr, hw]; exact h.rx, by rw [hr, hw]; exact h.ry,
    by rw [hr, hw]; exact h.rz⟩

/-- What a column's words become. -/
def Out (m0 : Mem) (x y z : Addr) (P : Nat → Word) (res : Nat → Word) (c : Nat) : Prop :=
  ∀ j < 16, res (colWord c j) = P j ^^^ wd m0 x (colWord c j) ^^^ wd m0 y (colWord c j) ^^^ wd m0 z (colWord c j)

theorem storePair_ok (i : Fin 8) (s : State) {out : Addr} {C c : Nat} (hc : c < 2) (hC : C + c < 8)
    (ho : s.gpr .x22 = off out (8 * (2 * C))) (aw : Allows s.wr out) :
    WP isa (.block (storePair c i)) s fun t => t = { s with
      mem := (s.mem.writeW (off out (8 * (16 * i.val + 2 * (C + c)))) (s.gpr (lane (ev i)))).writeW
        (off out (8 * (16 * i.val + 2 * (C + c) + 1))) (s.gpr (lane (od i))) } := by
  have hi := i.isLt
  unfold storePair colOff
  by_cases e : i.val < 4
  · simp only [e, ite_true]
    exact WP.block_cons_iff.mpr ⟨_, stp_ok (by omega_using [e, hc]) ho (by omega_using [e]) aw (by omega_using [hi, hC]),
      WP.block_nil rfl⟩
  · simp only [e, ite_false]
    refine WP.block_cons_iff.mpr ⟨_, str_ok (w := 16 * i.val + 2 * (C + c)) (by omega_using [hi, hc]) ho
      (by omega_using [e, hi]) aw (by omega_using [hi, hC]), ?_⟩
    exact WP.block_cons_iff.mpr ⟨_, str_ok (by omega_using [hi, hc]) ho (by omega_using [e, hi]) aw
      (by omega_using [hi, hC]), WP.block_nil rfl⟩

theorem storeColumn_ok (s : State) {x y z out : Addr} {C c : Nat} {P res : Nat → Word} {D : Nat → Prop} {m0 : Mem}
    (hc : c < 2) (hC : C + c < 8) (hs : Sources s x y z C) (ho : s.gpr .x22 = off out (8 * (2 * C)))
    (aw : Allows s.wr out) (sx : Src out x) (sy : Src out y) (sz : Src out z) (hf : Filled out res D m0 s.mem)
    (hD : ∀ w < 128, D w → w % 16 / 2 ≠ C + c) (hres : Out m0 x y z P res (C + c)) (hg : InG s P) :
    WP isa (.block (storeColumn c)) s fun t =>
      Filled out res (fun w => D w ∨ w % 16 / 2 = C + c) m0 t.mem ∧ KeepsG s t := by
  refine (each (I := fun n t => Filled out res (fun w => D w ∨ (w % 16 / 2 = C + c ∧ w / 16 < n)) m0 t.mem ∧
    (∀ k : Fin 8, n ≤ k.val → t.gpr (lane (ev k)) = P (2 * k.val) ∧ t.gpr (lane (od k)) = P (2 * k.val + 1)) ∧
    KeepsG s t) (fun i t ht => ?_) s ⟨hf.congr fun w _ => ?_, fun k _ => hg k, KeepsG.refl s⟩).mono
    fun t ht => ⟨ht.1.congr fun w hw => ?_, ht.2.2⟩
  · obtain ⟨h1, h2, h3⟩ := ht
    have hi := i.isLt
    have hs' : ∀ {u}, KeepsG t u → Sources u x y z C := fun hu =>
      hs.keep (fun r hr => (h3.trans hu).held hr) (h3.trans hu).2.1 (h3.trans hu).2.2.1
    have l : 16 * i.val + 2 * (C + c) + 1 < 128 := by omega_using [hi, hC]
    have rd {q : Addr} (sq : Src out q) (e : Nat) (he : e < 2) :
        wd t.mem q (16 * i.val + 2 * (C + c) + e) = wd m0 q (colWord (C + c) (2 * i.val + e)) := by
      have e' : colWord (C + c) (2 * i.val + e) = 16 * i.val + 2 * (C + c) + e := by unfold colWord; omega_using [he]
      rw [e']
      refine h1.src sq (by omega_using [l, he]) ?_
      rintro (h | h)
      · exact hD _ (by omega_using [l, he]) h (by omega_using [he, hC])
      · omega_using [h, he]
    simp only [List.append_assoc]
    apply WP.block_append
    obtain ⟨o1, B1, b1, w1⟩ := (hs' (KeepsG.refl t)).hx.at c hc i
    refine (xorPair_ok i t o1 b1 w1 (hs' (KeepsG.refl t)).rx l).mono ?_
    rintro t1 ⟨e1, f1, p1, k1, m1⟩
    apply WP.block_append
    obtain ⟨o2, B2, b2, w2⟩ := (hs' k1).hy.at c hc i
    refine (xorPair_ok i t1 o2 b2 w2 (hs' k1).ry l).mono ?_
    rintro t2 ⟨e2, f2, p2, k2, m2⟩
    apply WP.block_append
    obtain ⟨o3, B3, b3, w3⟩ := (hs' (k1.trans k2)).hz.at c hc i
    refine (xorPair_ok i t2 o3 b3 w3 (hs' (k1.trans k2)).rz l).mono ?_
    rintro t3 ⟨e3, f3, p3, k3, m3⟩
    have k := (k1.trans k2).trans k3
    have hm : t3.mem = t.mem := m3.trans (m2.trans m1)
    refine (storePair_ok i t3 hc hC (((h3.trans k).held (by decide)).trans ho)
      (by rw [(h3.trans k).2.2.1]; exact aw)).mono ?_
    rintro u rfl
    have v1 : t3.gpr (lane (ev i)) = res (16 * i.val + 2 * (C + c)) := by
      have := hres (2 * i.val) (by omega_using [hi])
      rw [colWord_ev] at this
      rw [e3, e2, e1, m2, m1, (h2 i (Nat.le_refl _)).1, this]
      have r1 := rd sx 0 (by decide); have r2 := rd sy 0 (by decide); have r3 := rd sz 0 (by decide)
      simp only [Nat.add_zero, colWord_ev] at r1 r2 r3
      rw [r1, r2, r3]
    have v2 : t3.gpr (lane (od i)) = res (16 * i.val + 2 * (C + c) + 1) := by
      have := hres (2 * i.val + 1) (by omega_using [hi])
      rw [colWord_od] at this
      rw [f3, f2, f1, m2, m1, (h2 i (Nat.le_refl _)).2, this]
      have r1 := rd sx 1 (by decide); have r2 := rd sy 1 (by decide); have r3 := rd sz 1 (by decide)
      simp only [colWord_od] at r1 r2 r3
      rw [r1, r2, r3]
    refine ⟨?_, fun k' hk' => ?_, h3.trans k⟩
    · simp only [hm]
      refine (h1.two l v1 v2).congr fun w _ => ⟨?_, ?_⟩
      · rintro (h | h)
        · exact .inl (.inl (.inl h))
        · by_cases e : w / 16 < i.val
          · exact .inl (.inl (.inr ⟨h.1, e⟩))
          · by_cases e' : w % 2 = 0
            · exact .inl (.inr (by omega_using [h, e, e']))
            · exact .inr (by omega_using [h, e, e'])
      · rintro (((h | h) | h) | h)
        · exact .inl h
        · exact .inr ⟨h.1, by omega_using [h]⟩
        · exact .inr (by omega_using [h, hC])
        · exact .inr (by omega_using [h, hC])
    · have ne : k' ≠ i := fun e => by subst e; omega_using [hk']
      have := h2 k' (by omega_using [hk'])
      exact ⟨((p1.trans p2).trans p3 k' ne).1.trans this.1, ((p1.trans p2).trans p3 k' ne).2.trans this.2⟩
  · constructor
    · rintro (h | h)
      · exact h
      · omega_using [h]
    · exact .inl
  · constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨h, by omega_using [hw]⟩
    · rintro (h | h)
      · exact .inl h
      · exact .inr h.1

/-! ### Vector registers -/

/-- What the vector code keeps, but for memory. -/
def KeepsV (s t : State) : Prop :=
  t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v .v30 = s.v .v30 ∧ t.v .v31 = s.v .v31

theorem KeepsV.refl (s : State) : KeepsV s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem KeepsV.trans {s t u : State} (h : KeepsV s t) (h' : KeepsV t u) : KeepsV s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

theorem ofVDwords_xor (a b c d : BitVec 64) :
    ofVDwords a b ^^^ ofVDwords c d = ofVDwords (a ^^^ c) (b ^^^ d) := by
  rw [ofVDwords, ofVDwords, ofVDwords, BitVec.xor_append]

/-- Only the vector registers `rs` change. -/
def OnlyV (rs : List VReg) (s t : State) : Prop :=
  (∀ r, r ∉ rs → t.v r = s.v r) ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr

theorem OnlyV.keeps {rs : List VReg} {s t : State} (h : OnlyV rs s t) (h1 : VReg.v30 ∉ rs) (h2 : VReg.v31 ∉ rs) :
    KeepsV s t := ⟨h.2.1, h.2.2.2.1, h.2.2.2.2, h.1 _ h1, h.1 _ h2⟩

theorem vloadPair_ok {a b : VReg} (hab : a ≠ b) {base : Reg} {o w B : Nat} {q : Addr} (s : State)
    (ho : o % 16 = 0 ∧ o ≤ 1008) (hn : s.gpr base = off q (8 * B)) (hw : 8 * B + o = 8 * w)
    (hr : Allows (s.rd ++ s.wr) q) (hl : w + 3 < 128) :
    ∃ t, exec (.ldpq a b base o) s = some t ∧ t.v a = ofVDwords (wd s.mem q w) (wd s.mem q (w + 1)) ∧
      t.v b = ofVDwords (wd s.mem q (w + 2)) (wd s.mem q (w + 3)) ∧ OnlyV [a, b] s t := by
  refine ⟨_, ldpq_ok hab ho hn hw hr hl, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [RegUpd.v_setV, hab, ite_true, ite_false]
  · simp only [RegUpd.v_setV, ite_true]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.v_setV, hr, ite_false]

theorem vxorPair_ok {a b t0 t1 : VReg} (hd : [a, b, t0, t1].Nodup) {base : Reg} {o w B : Nat} {q : Addr} (s : State)
    (ho : o % 16 = 0 ∧ o ≤ 1008) (hn : s.gpr base = off q (8 * B)) (hw : 8 * B + o = 8 * w)
    (hr : Allows (s.rd ++ s.wr) q) (hl : w + 3 < 128) :
    WP isa (.block (vxorPair a b t0 t1 base o)) s fun t =>
      t.v a = s.v a ^^^ ofVDwords (wd s.mem q w) (wd s.mem q (w + 1)) ∧
      t.v b = s.v b ^^^ ofVDwords (wd s.mem q (w + 2)) (wd s.mem q (w + 3)) ∧ OnlyV [a, b, t0, t1] s t := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hd
  obtain ⟨u, hu, u1, u2, uk, um⟩ := vloadPair_ok h6 s ho hn hw hr hl
  refine WP.block_cons_iff.mpr ⟨u, hu, ?_⟩
  refine Vector.vop_cons (Vector.eval_eor _ _ _ _) fun v e1 k1 m1 => ?_
  refine Vector.vop_cons (Vector.eval_eor _ _ _ _) fun t e2 k2 m2 => ?_
  have m := m1.trans m2
  refine WP.block_nil ⟨?_, ?_, fun r hr => ?_, m.1.trans um.1, m.2.1.trans um.2.1, m.2.2.1.trans um.2.2.1,
    m.2.2.2.trans um.2.2.2⟩
  · rw [k2 _ h1, e1, u1, uk _ (by simp [h2, h3])]
  · rw [e2, k1 _ (Ne.symm h1), k1 _ (Ne.symm h3), u2, uk _ (by simp [h4, h5])]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k2 _ hr.2.1, k1 _ hr.1, uk _ (by simp [hr])]

/-- The registers of pair `k` of the two rows in vector registers. -/
def rowA (k : Fin 8) : VReg := vlane (decide (4 ≤ k.val)) ⟨2 * (k.val % 4), by omega⟩
def rowB (k : Fin 8) : VReg := vlane (decide (4 ≤ k.val)) ⟨2 * (k.val % 4) + 1, by omega⟩

theorem row_ne : ∀ i k : Fin 8, i ≠ k → rowA k ∉ [rowA i, rowB i, .v24, .v25] ∧ rowB k ∉ [rowA i, rowB i, .v24, .v25] := by
  decide
theorem row_nodup : ∀ i, [rowA i, rowB i, .v24, .v25].Nodup := by decide
theorem row_masks : ∀ i, VReg.v30 ∉ [rowA i, rowB i, .v24, .v25] ∧ VReg.v31 ∉ [rowA i, rowB i, .v24, .v25] := by decide

/-- Where register `i` of P `b` is among the pairs. -/
theorem row_lane : ∀ (b : Bool) (i : Fin 8), ∃ k : Fin 8, (vlane b i = rowA k ∧ 16 * b.toNat + 2 * i.val = 4 * k.val) ∨
    (vlane b i = rowB k ∧ 16 * b.toNat + 2 * i.val = 4 * k.val + 2) := by decide
theorem row_A : ∀ k : Fin 8, ∃ (b : Bool) (i : Fin 8), rowA k = vlane b i ∧ 16 * b.toNat + 2 * i.val = 4 * k.val := by decide
theorem row_B : ∀ k : Fin 8, ∃ (b : Bool) (i : Fin 8), rowB k = vlane b i ∧ 16 * b.toNat + 2 * i.val = 4 * k.val + 2 := by decide

theorem vloadRows_ok (s : State) {x y : Addr} {B : Nat} (hB : B + 64 ≤ 128)
    (hx : s.gpr .x20 = off x (8 * B)) (hy : s.gpr .x21 = off y (8 * B))
    (ax : Allows (s.rd ++ s.wr) x) (ay : Allows (s.rd ++ s.wr) y) :
    WP isa (.block vloadRows) s fun t =>
      (∀ b, InV t b fun j => wd s.mem x (B + 32 + (16 * b.toNat + j)) ^^^ wd s.mem y (B + 32 + (16 * b.toNat + j))) ∧
      KeepsV s t ∧ t.mem = s.mem := by
  obtain ⟨F, hF⟩ : ∃ F : Nat → Word, F = fun j => wd s.mem x (B + 32 + j) ^^^ wd s.mem y (B + 32 + j) := ⟨_, rfl⟩
  refine (each (I := fun n t => (∀ k : Fin 8, k.val < n → t.v (rowA k) = ofVDwords (F (4 * k.val)) (F (4 * k.val + 1)) ∧
    t.v (rowB k) = ofVDwords (F (4 * k.val + 2)) (F (4 * k.val + 3))) ∧ KeepsV s t ∧ t.mem = s.mem)
    (fun i t ht => ?_) s ⟨fun i hi => absurd hi (Nat.not_lt_zero _), KeepsV.refl s, rfl⟩).mono
    fun t ht => ⟨fun b i => ?_, ht.2⟩
  · obtain ⟨h1, h2, h3⟩ := ht
    have hi := i.isLt
    have e : t.rd ++ t.wr = s.rd ++ s.wr := by rw [h2.2.1, h2.2.2.1]
    have ho : (256 + 32 * i.val) % 16 = 0 ∧ 256 + 32 * i.val ≤ 1008 := by omega_using [hi]
    have hw : 8 * B + (256 + 32 * i.val) = 8 * (B + 32 + 4 * i.val) := by omega_using []
    have hl : B + 32 + 4 * i.val + 3 < 128 := by omega_using [hB, hi]
    have nd := row_nodup i
    have hab : rowA i ≠ rowB i := by simp only [List.nodup_cons, List.mem_cons, not_or] at nd; exact nd.1.1
    obtain ⟨u, hu, u1, u2, uk⟩ := vloadPair_ok hab t ho ((congrFun h2.1 _).trans hx) hw (by rw [e]; exact ax) hl
    refine WP.block_cons_iff.mpr ⟨u, hu, ?_⟩
    have e' : u.rd ++ u.wr = s.rd ++ s.wr := by rw [uk.2.2.2.1, uk.2.2.2.2, e]
    refine (vxorPair_ok nd u ho ((congrFun uk.2.1 _).trans ((congrFun h2.1 _).trans hy)) hw (by rw [e']; exact ay) hl).mono ?_
    rintro v ⟨v1, v2, vk⟩
    have mm := row_masks i
    have sub {r : VReg} (h : r ∉ [rowA i, rowB i, .v24, .v25]) : r ∉ [rowA i, rowB i] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; exact ⟨h.1, h.2.1⟩
    refine ⟨fun k hk => ?_, (h2.trans (uk.keeps (sub mm.1) (sub mm.2))).trans (vk.keeps mm.1 mm.2),
      vk.2.2.1.trans (uk.2.2.1.trans h3)⟩
    by_cases ek : k = i
    · subst ek
      rw [v1, v2, u1, u2, uk.2.2.1, h3, ofVDwords_xor, ofVDwords_xor, hF]
      exact ⟨rfl, rfl⟩
    · have hv : k.val ≠ i.val := fun h => ek (Fin.ext h)
      obtain ⟨n1, n2⟩ := row_ne i k (Ne.symm ek)
      rw [vk.1 _ n1, vk.1 _ n2, uk.1 _ (sub n1), uk.1 _ (sub n2)]
      exact h1 k (by omega_using [hk, hv])
  · obtain ⟨k, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := row_lane b i
    · rw [e1, (ht.1 k k.isLt).1, hF, ← e2]; rfl
    · rw [e1, (ht.1 k k.isLt).2, hF, ← e2, show 4 * k.val + 3 = 4 * k.val + 2 + 1 from rfl, ← e2]; rfl

/-- Everything but memory. -/
theorem vstoreRows_ok (s : State) {p : Addr} {B : Nat} {res : Nat → Word} {D : Nat → Prop} {m0 : Mem}
    (hB : B + 64 ≤ 128) (hp : s.gpr .x3 = off p (8 * B)) (ap : Allows s.wr p) (hf : Filled p res D m0 s.mem)
    (hg : ∀ b, InV s b fun j => res (B + 32 + (16 * b.toNat + j))) :
    WP isa (.block vstoreRows) s fun t =>
      Filled p res (fun w => D w ∨ (B + 32 ≤ w ∧ w < B + 64)) m0 t.mem ∧ KeepsV s t := by
  rw [vstoreRows, ← List.flatMap_singleton' ((List.finRange 8).map _), List.flatMap_map]
  refine (each (I := fun n t => Filled p res (fun w => D w ∨ (B + 32 ≤ w ∧ w < B + 32 + 4 * n)) m0 t.mem ∧
    t.v = s.v ∧ KeepsV s t) (fun i t ht => ?_) s ⟨hf.congr fun w _ => ?_, rfl, KeepsV.refl s⟩).mono
    fun t ht => ⟨ht.1, ht.2.2⟩
  · obtain ⟨h1, h2, h3⟩ := ht
    have hi := i.isLt
    obtain ⟨b, j, a1, a2⟩ := row_A i
    obtain ⟨b', j', b1, b2⟩ := row_B i
    have v1 : t.v (rowA i) = ofVDwords (res (B + 32 + 4 * i.val)) (res (B + 32 + 4 * i.val + 1)) := by
      rw [h2, a1, hg b j, ← a2]; rfl
    have v2 : t.v (rowB i) = ofVDwords (res (B + 32 + 4 * i.val + 2)) (res (B + 32 + 4 * i.val + 3)) := by
      rw [h2, b1, hg b' j']
      exact congr (congrArg ofVDwords (congrArg res (by omega_using [b2]))) (congrArg res (by omega_using [b2]))
    refine WP.block_cons_iff.mpr ⟨_, stpq_ok (w := B + 32 + 4 * i.val) (by omega_using [hi])
      ((congrFun h3.1 _).trans hp) (by omega_using []) (by rw [h3.2.2.1]; exact ap) (by omega_using [hB, hi]) v1 v2,
      WP.block_nil ⟨(h1.four (by omega_using [hB, hi]) rfl rfl rfl rfl).congr fun w _ => ?_, h2, h3⟩⟩
    constructor
    · rintro (h | h)
      · exact .inl (.inl (.inl (.inl (.inl h))))
      · by_cases e : w < B + 32 + 4 * i.val
        · exact .inl (.inl (.inl (.inl (.inr ⟨h.1, e⟩))))
        · have : w = B + 32 + 4 * i.val ∨ w = B + 32 + 4 * i.val + 1 ∨ w = B + 32 + 4 * i.val + 2 ∨
            w = B + 32 + 4 * i.val + 3 := by omega_using [h, e]
          rcases this with h | h | h | h
          · exact .inl (.inl (.inl (.inr h)))
          · exact .inl (.inl (.inr h))
          · exact .inl (.inr h)
          · exact .inr h
    · rintro (((((h | h) | h) | h) | h) | h)
      · exact .inl h
      all_goals exact .inr (by omega_using [h])
  · constructor
    · rintro (h | h)
      · exact h
      · omega_using [h]
    · exact .inl

theorem col_ne : ∀ i k : Fin 8, i ≠ k → ∀ b, vlane b k ≠ vlane false i ∧ vlane b k ≠ vlane true i := by decide
theorem col_temps : ∀ (b : Bool) (i : Fin 8), vlane b i ≠ .v24 ∧ vlane b i ≠ .v25 ∧ vlane b i ≠ .v26 ∧ vlane b i ≠ .v27 ∧
    vlane b i ≠ .v28 ∧ vlane b i ≠ .v29 ∧ vlane b i ≠ .v30 ∧ vlane b i ≠ .v31 := by decide
theorem col_two : ∀ i : Fin 8, vlane false i ≠ vlane true i := by decide

theorem vloadColumns_ok (s : State) {p : Addr} {C : Nat} (hC : C + 4 ≤ 8)
    (hp : s.gpr .x3 = off p (8 * (2 * C))) (ap : Allows (s.rd ++ s.wr) p) :
    WP isa (.block vloadColumns) s fun t =>
      (∀ b, InV t b fun j => wd s.mem p (colWord (C + 2 + b.toNat) j)) ∧ KeepsV s t ∧ t.mem = s.mem := by
  rw [vloadColumns, ← List.flatMap_singleton' ((List.finRange 8).map _), List.flatMap_map]
  refine (each (I := fun n t => (∀ i : Fin 8, i.val < n → ∀ b, t.v (vlane b i) =
      ofVDwords (wd s.mem p (colWord (C + 2 + b.toNat) (2 * i.val))) (wd s.mem p (colWord (C + 2 + b.toNat) (2 * i.val + 1)))) ∧
      KeepsV s t ∧ t.mem = s.mem)
    (fun i t ht => ?_) s ⟨fun i hi => absurd hi (Nat.not_lt_zero _), KeepsV.refl s, rfl⟩).mono
    fun t ht => ⟨fun b i => ht.1 i i.isLt b, ht.2⟩
  obtain ⟨h1, h2, h3⟩ := ht
  have hi := i.isLt
  have e : t.rd ++ t.wr = s.rd ++ s.wr := by rw [h2.2.1, h2.2.2.1]
  obtain ⟨u, hu, u1, u2, uk⟩ := vloadPair_ok (w := 16 * i.val + 2 * (C + 2)) (col_two i) t (o := 32 + 128 * i.val)
    (by omega_using [hi]) ((congrFun h2.1 _).trans hp) (by omega_using []) (by rw [e]; exact ap) (by omega_using [hC, hi])
  have c1 := col_temps false i; have c2 := col_temps true i
  refine WP.block_cons_iff.mpr ⟨u, hu, WP.block_nil ⟨fun k hk b => ?_, h2.trans (uk.keeps
    (by simp [Ne.symm c1.2.2.2.2.2.2.1, Ne.symm c2.2.2.2.2.2.2.1])
    (by simp [Ne.symm c1.2.2.2.2.2.2.2, Ne.symm c2.2.2.2.2.2.2.2])), uk.2.2.1.trans h3⟩⟩
  by_cases ek : k = i
  · subst ek
    rw [colWord_ev, colWord_od]
    cases b
    · rw [u1, h3]; rfl
    · rw [u2, h3]; rfl
  · have hv : k.val ≠ i.val := fun h => ek (Fin.ext h)
    obtain ⟨n1, n2⟩ := col_ne i k (Ne.symm ek) b
    rw [uk.1 _ (by simp [n1, n2])]
    exact h1 k (by omega_using [hk, hv]) b

theorem vstoreColumns_ok (s : State) {x y z out : Addr} {C : Nat} {P : Bool → Nat → Word} {res : Nat → Word}
    {D : Nat → Prop} {m0 : Mem} (hC : C + 4 ≤ 8) (hs : Sources s x y z C) (ho : s.gpr .x22 = off out (8 * (2 * C)))
    (aw : Allows s.wr out) (sx : Src out x) (sy : Src out y) (sz : Src out z) (hf : Filled out res D m0 s.mem)
    (hD : ∀ w < 128, D w → w % 16 / 2 < C + 2) (hres : ∀ b, Out m0 x y z (P b) res (C + 2 + b.toNat))
    (hg : ∀ b, InV s b (P b)) :
    WP isa (.block vstoreColumns) s fun t =>
      Filled out res (fun w => D w ∨ (C + 2 ≤ w % 16 / 2 ∧ w % 16 / 2 < C + 4)) m0 t.mem ∧ KeepsV s t := by
  refine (each (I := fun n t => Filled out res (fun w => D w ∨ ((C + 2 ≤ w % 16 / 2 ∧ w % 16 / 2 < C + 4) ∧ w / 16 < n)) m0 t.mem ∧
    (∀ k : Fin 8, n ≤ k.val → ∀ b, t.v (vlane b k) = ofVDwords (P b (2 * k.val)) (P b (2 * k.val + 1))) ∧
    KeepsV s t) (fun i t ht => ?_) s ⟨hf.congr fun w _ => ?_, fun k _ b => hg b k, KeepsV.refl s⟩).mono
    fun t ht => ⟨ht.1.congr fun w hw => ?_, ht.2.2⟩
  · obtain ⟨h1, h2, h3⟩ := ht
    have hi := i.isLt
    have hs' : ∀ {u}, KeepsV t u → Sources u x y z C := fun hu =>
      hs.keep (fun r _ => congrFun (h3.trans hu).1 r) (h3.trans hu).2.1 (h3.trans hu).2.2.1
    have l : 16 * i.val + 2 * (C + 2) + 3 < 128 := by omega_using [hi, hC]
    have rd {q : Addr} (sq : Src out q) (b : Bool) (e : Nat) (he : e < 2) :
        wd t.mem q (16 * i.val + 2 * (C + 2) + (2 * b.toNat + e)) = wd m0 q (colWord (C + 2 + b.toNat) (2 * i.val + e)) := by
      have hb : b.toNat < 2 := by cases b <;> decide
      have e' : colWord (C + 2 + b.toNat) (2 * i.val + e) = 16 * i.val + 2 * (C + 2) + (2 * b.toNat + e) := by
        unfold colWord; omega_using [he]
      rw [e']
      refine h1.src sq (by omega_using [l, he, hb]) ?_
      rintro (h | h)
      · have := hD _ (by omega_using [l, he, hb]) h
        omega_using [this, he, hb, hC]
      · omega_using [h, he, hb, hC]
    have ho' : (32 + 128 * i.val) % 16 = 0 ∧ 32 + 128 * i.val ≤ 1008 := by omega_using [hi]
    have hw' : 8 * (2 * C) + (32 + 128 * i.val) = 8 * (16 * i.val + 2 * (C + 2)) := by omega_using []
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := col_temps false i
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := col_temps true i
    have hab := col_two i
    show WP isa (.block (vxorPair (vlane false i) (vlane true i) .v24 .v25 .x20 (32 + 128 * i.val) ++
      vxorPair (vlane false i) (vlane true i) .v26 .v27 .x21 (32 + 128 * i.val) ++
      vxorPair (vlane false i) (vlane true i) .v28 .v29 .x27 (32 + 128 * i.val) ++
      [.stpq (vlane false i) (vlane true i) .x22 (32 + 128 * i.val)])) t _
    simp only [List.append_assoc]
    apply WP.block_append
    refine (vxorPair_ok (by simp [hab, a1, a2, b1, b2]) t ho' (hs' (KeepsV.refl t)).hx.1 hw' (hs' (KeepsV.refl t)).rx l).mono ?_
    rintro t1 ⟨e1, f1, k1⟩
    have q1 := k1.keeps (by simp [Ne.symm a7, Ne.symm b7]) (by simp [Ne.symm a8, Ne.symm b8])
    apply WP.block_append
    refine (vxorPair_ok (by simp [hab, a3, a4, b3, b4]) t1 ho' (hs' q1).hy.1 hw' (hs' q1).ry l).mono ?_
    rintro t2 ⟨e2, f2, k2⟩
    have q2 := q1.trans (k2.keeps (by simp [Ne.symm a7, Ne.symm b7]) (by simp [Ne.symm a8, Ne.symm b8]))
    apply WP.block_append
    refine (vxorPair_ok (by simp [hab, a5, a6, b5, b6]) t2 ho' (hs' q2).hz.1 hw' (hs' q2).rz l).mono ?_
    rintro t3 ⟨e3, f3, k3⟩
    have q3 := q2.trans (k3.keeps (by simp [Ne.symm a7, Ne.symm b7]) (by simp [Ne.symm a8, Ne.symm b8]))
    have hm2 : t2.mem = t.mem := k2.2.2.1.trans k1.2.2.1
    have hm : t3.mem = t.mem := k3.2.2.1.trans hm2
    have val (b : Bool) (e : Nat) (he : e < 2) : res (16 * i.val + 2 * (C + 2) + (2 * b.toNat + e)) =
        P b (2 * i.val + e) ^^^ wd t.mem x (16 * i.val + 2 * (C + 2) + (2 * b.toNat + e)) ^^^
          wd t.mem y (16 * i.val + 2 * (C + 2) + (2 * b.toNat + e)) ^^^
          wd t.mem z (16 * i.val + 2 * (C + 2) + (2 * b.toNat + e)) := by
      rw [rd sx b e he, rd sy b e he, rd sz b e he, ← hres b _ (by omega_using [hi, he])]
      exact congrArg res (by unfold colWord; omega_using [he])
    have v1 : t3.v (vlane false i) = ofVDwords (res (16 * i.val + 2 * (C + 2))) (res (16 * i.val + 2 * (C + 2) + 1)) := by
      rw [e3, e2, e1, hm2, k1.2.2.1, h2 i (Nat.le_refl _) false, ofVDwords_xor, ofVDwords_xor, ofVDwords_xor]
      exact congr (congrArg ofVDwords (val false 0 (by decide)).symm) (val false 1 (by decide)).symm
    have v2 : t3.v (vlane true i) = ofVDwords (res (16 * i.val + 2 * (C + 2) + 2)) (res (16 * i.val + 2 * (C + 2) + 3)) := by
      rw [f3, f2, f1, hm2, k1.2.2.1, h2 i (Nat.le_refl _) true, ofVDwords_xor, ofVDwords_xor, ofVDwords_xor]
      exact congr (congrArg ofVDwords (val true 0 (by decide)).symm) (val true 1 (by decide)).symm
    refine WP.block_cons_iff.mpr ⟨_, stpq_ok ho' ((congrFun (h3.trans q3).1 _).trans ho) hw'
      (by rw [(h3.trans q3).2.2.1]; exact aw) l v1 v2, WP.block_nil ⟨?_, fun k hk b => ?_, h3.trans q3⟩⟩
    · simp only [hm]
      refine (h1.four l rfl rfl rfl rfl).congr fun w _ => ⟨?_, ?_⟩
      · rintro (h | h)
        · exact .inl (.inl (.inl (.inl (.inl h))))
        · by_cases e : w / 16 < i.val
          · exact .inl (.inl (.inl (.inl (.inr ⟨h.1, e⟩))))
          · have : w = 16 * i.val + 2 * (C + 2) ∨ w = 16 * i.val + 2 * (C + 2) + 1 ∨ w = 16 * i.val + 2 * (C + 2) + 2 ∨
              w = 16 * i.val + 2 * (C + 2) + 3 := by omega_using [h, e]
            rcases this with h | h | h | h
            · exact .inl (.inl (.inl (.inr h)))
            · exact .inl (.inl (.inr h))
            · exact .inl (.inr h)
            · exact .inr h
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact .inl h
        · exact .inr ⟨h.1, by omega_using [h]⟩
        all_goals exact .inr (by omega_using [h, hC])
    · have ek : k ≠ i := fun e => by subst e; omega_using [hk]
      obtain ⟨n1, n2⟩ := col_ne i k (Ne.symm ek) b
      obtain ⟨d1, d2, d3, d4, d5, d6, -, -⟩ := col_temps b k
      show t3.v _ = _
      rw [k3.1 _ (by simp [n1, n2, d5, d6]), k2.1 _ (by simp [n1, n2, d3, d4]), k1.1 _ (by simp [n1, n2, d1, d2])]
      exact h2 k (by omega_using [hk]) b
  · constructor
    · rintro (h | h)
      · exact h
      · omega_using [h]
    · exact .inl
  · constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨h, by omega_using [hw]⟩
    · rintro (h | h)
      · exact .inl h
      · exact .inr h.1

end VG.Proof.Argon2.AArch64

/-! # The specification's rows and columns, one after another or together -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2 VG.Impl.Argon2.AArch64

/-- Different `i` select different words. -/
def Apart (index : Fin 8 → Fin 16 → Fin 128) : Prop :=
  ∀ i j i' j', (index i j).val = (index i' j').val → i = i' ∧ j = j'

theorem rows_apart : Apart rowIndex := by
  intro i j i' j' h
  simp only [rowIndex] at h
  exact ⟨Fin.ext (by omega_using [h]), Fin.ext (by omega_using [h])⟩

theorem columns_apart : Apart colIndex := by
  intro i j i' j' h
  simp only [colIndex] at h
  exact ⟨Fin.ext (by omega_using [h]), Fin.ext (by omega_using [h])⟩

theorem permuteAt_in {index : Fin 8 → Fin 16 → Fin 128} (h : Apart index) (b : Block) (i : Fin 8) (j : Fin 16) :
    (Spec.Argon2.permuteAt (index i) b)[index i j] = (permute (gather (index i) b))[j] :=
  scatter_at (index i) (fun a c e => (h i a i c (congrArg Fin.val e)).2) (List.finRange 16) b _ j (List.mem_finRange j)

theorem permuteAt_out {index : Fin 8 → Fin 16 → Fin 128} (h : Apart index) (b : Block) {i i' : Fin 8} (hi : i ≠ i')
    (j : Fin 16) : (Spec.Argon2.permuteAt (index i) b)[index i' j] = b[index i' j] :=
  scatter_outside (index i) (List.finRange 16) b _ _ fun k _ e => hi (h i k i' j (congrArg Fin.val e)).1

theorem permuteAt_all {index : Fin 8 → Fin 16 → Fin 128} (h : Apart index) (is : List (Fin 8)) (hn : is.Nodup)
    (b : Block) (i : Fin 8) (j : Fin 16) :
    (is.foldl (fun b i => Spec.Argon2.permuteAt (index i) b) b)[index i j] =
      if i ∈ is then (permute (gather (index i) b))[j] else b[index i j] := by
  induction is generalizing b with
  | nil => simp
  | cons a is ih =>
    obtain ⟨ha, hn'⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons, ih hn']
    by_cases e : a = i
    · subst e
      simp only [ha, ite_false, List.mem_cons, true_or, ite_true]
      exact permuteAt_in h b a j
    · have g : gather (index i) (Spec.Argon2.permuteAt (index a) b) = gather (index i) b := by
        refine Vector.ext fun k hk => ?_
        exact (gather_get (index i) _ ⟨k, hk⟩).trans ((permuteAt_out h b e ⟨k, hk⟩).trans (gather_get (index i) b ⟨k, hk⟩).symm)
      simp only [g, permuteAt_out h b e, List.mem_cons, Ne.symm e, false_or]

theorem pw_congr {f g : Nat → Word} (h : ∀ j < 16, f j = g j) (j : Nat) : pw f j = pw g j := by
  have e : (Vector.ofFn fun i : Fin 16 => f i.val) = Vector.ofFn fun i : Fin 16 => g i.val :=
    congrArg Vector.ofFn (funext fun i => h i.val i.isLt)
  simp only [pw, e]

/-- The rows' permutations. -/
def rowRes (R : Nat → Word) (w : Nat) : Word := pw (fun j => R (16 * (w / 16) + j)) (w % 16)

/-- The columns'. -/
def colRes (Q : Nat → Word) (w : Nat) : Word := pw (fun j => Q (colWord (w % 16 / 2) j)) (2 * (w / 16) + w % 2)

theorem pw_eq (f : Nat → Word) (j : Fin 16) : pw f j.val = (permute (Vector.ofFn fun i : Fin 16 => f i.val))[j] := by
  simp only [pw, Nat.mod_eq_of_lt j.isLt, Fin.getElem_fin]

theorem block_at (b : Block) {k k' : Fin 128} (h : k = k') : b[k] = b[k'] := by rw [h]

/-- P of the words that `index` selects. -/
theorem permute_gather {index : Fin 16 → Fin 128} {b : Block} {F f : Nat → Word} (hb : ∀ k : Fin 128, b[k] = F k.val)
    (hf : ∀ j : Fin 16, F (index j).val = f j.val) (j : Fin 16) : (permute (gather index b))[j] = pw f j.val := by
  rw [pw_eq]
  refine congrArg (fun v => (permute v)[j]) (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn]
  exact (gather_get index b ⟨i, hi⟩).trans ((hb _).trans (hf ⟨i, hi⟩))

theorem compress_word {x y : Block} {R Q : Nat → Word} (hR : ∀ w : Fin 128, R w.val = x[w] ^^^ y[w])
    (hQ : ∀ w < 128, Q w = rowRes R w) (w : Fin 128) :
    (Spec.Argon2.compress x y)[w] = colRes Q w.val ^^^ x[w] ^^^ y[w] := by
  have hw := w.isLt
  obtain ⟨r, hr⟩ : ∃ r, r = xorBlock x y := ⟨_, rfl⟩
  have hr' (k : Fin 128) : r[k] = R k.val := by rw [hr, xorBlock_get, hR]
  obtain ⟨q, hq⟩ : ∃ q, q = (List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (rowIndex i) b) r := ⟨_, rfl⟩
  have hq' (k : Fin 128) : q[k] = Q k.val := by
    have hk := k.isLt
    have e : k = rowIndex ⟨k.val / 16, by omega_using [hk]⟩ ⟨k.val % 16, by omega_using []⟩ :=
      Fin.ext (by simp only [rowIndex]; omega_using [])
    rw [hQ k.val hk, block_at q e, hq, permuteAt_all rows_apart _ (List.nodup_finRange 8)]
    simp only [List.mem_finRange, ite_true]
    exact permute_gather hr' (fun j => rfl) _
  have hz : ((List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (colIndex i) b) q)[w] = colRes Q w.val := by
    have e : w = colIndex ⟨w.val % 16 / 2, by omega_using []⟩ ⟨2 * (w.val / 16) + w.val % 2, by omega_using [hw]⟩ :=
      Fin.ext (by simp only [colIndex]; omega_using [])
    rw [block_at _ e, permuteAt_all columns_apart _ (List.nodup_finRange 8)]
    simp only [List.mem_finRange, ite_true]
    exact permute_gather hq' (fun j => rfl) _
  show (xorBlock ((List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (colIndex i) b)
    ((List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (rowIndex i) b) (xorBlock x y))) (xorBlock x y))[w] = _
  rw [← hr, ← hq, xorBlock_get, hz, hr, xorBlock_get, BitVec.xor_assoc]

/-! # Four permutations -/

/-- `f`'s words, as contents of the registers of a row or column. -/
def ofWords (f : Nat → Word) (r : Reg) : Word := (((List.finRange 16).find? fun i => lane i = r).map fun i => f i.val).getD 0

theorem ofWords_lane (f : Nat → Word) (j : Fin 16) : ofWords f (lane j) = f j.val := by
  have h : ∀ j : Fin 16, ((List.finRange 16).find? fun i => lane i = lane j) = some j := by decide
  rw [ofWords, h j]; rfl

/-- Half of P is done on the words `f`. -/
def Mid (s : State) (b : Bool) (f : Nat → Word) : Prop :=
  Vector.Holds s b (Schedule.run (columns.flatMap Schedule.gbOps) (ofWords f))

theorem vlane_apart : ∀ (b : Bool) (i : Fin 8), (∀ k, vlane (!b) k ≠ vlane b i) ∧ (∀ k, vtemp (!b) k ≠ vlane b i) := by decide
theorem masks_apart : ∀ b : Bool, ((∀ k, vlane b k ≠ .v30) ∧ (∀ k, vtemp b k ≠ .v30)) ∧
    ((∀ k, vlane b k ≠ .v31) ∧ (∀ k, vtemp b k ≠ .v31)) := by decide

theorem Vector.Keeps.keepsV {b : Bool} {s t : State} (h : Vector.Keeps b s t) : KeepsV s t :=
  ⟨h.2.1, h.2.2.2.1, h.2.2.2.2, h.1 _ (masks_apart b).1.1 (masks_apart b).1.2, h.1 _ (masks_apart b).2.1 (masks_apart b).2.2⟩

theorem KeepsV.masks {s t : State} (h : KeepsV s t) (hm : Vector.Masks s) : Vector.Masks t :=
  ⟨h.2.2.2.1.trans hm.1, h.2.2.2.2.trans hm.2⟩

/-- Both P's take the same half. -/
theorem vboth_ok {steps : Bool → List VStep} {qs : List (Reg × Reg × Reg × Reg)}
    (hc : ∀ b, Vector.check b (steps b) qs = true)
    (hi : Interleave.Indeps .x3 (vcode (steps false)) (vcode (steps true))) (s : State) (hm : Vector.Masks s)
    {g : Bool → Reg → BitVec 64} (h : ∀ b, Vector.Holds s b (g b)) :
    WP isa (.block (vboth steps)) s fun t =>
      (∀ b, Vector.Holds t b (Schedule.run (qs.flatMap Schedule.gbOps) (g b))) ∧ KeepsV s t ∧ t.mem = s.mem := by
  refine Interleave.WP.weave hi ?_
  refine (Vector.check_ok (hc false) s hm (h false)).mono ?_
  rintro t ⟨ht, hk⟩
  refine (Vector.check_ok (hc true) t (hk.keepsV.masks hm)
    (fun i => (hk.1 _ (vlane_apart true i).1 (vlane_apart true i).2).trans (h true i))).mono ?_
  rintro u ⟨hu, hk'⟩
  refine ⟨fun b => ?_, hk.keepsV.trans hk'.keepsV, hk'.2.2.1.trans hk.2.2.1⟩
  cases b
  · exact fun i => (hk'.1 _ (vlane_apart false i).1 (vlane_apart false i).2).trans (ht i)
  · exact hu

theorem indeps_columns : Interleave.Indeps .x3 (vcode (vcolumns false)) (vcode (vcolumns true)) :=
  Interleave.indeps_of_check (by decide +kernel)
theorem indeps_diagonals : Interleave.Indeps .x3 (vcode (vdiagonals false)) (vcode (vdiagonals true)) :=
  Interleave.indeps_of_check (by decide +kernel)

theorem vcolumns_ok (s : State) (hm : Vector.Masks s) {f : Bool → Nat → Word} (h : ∀ b, InV s b (f b)) :
    WP isa (.block (vboth vcolumns)) s fun t => (∀ b, Mid t b (f b)) ∧ KeepsV s t ∧ t.mem = s.mem :=
  vboth_ok Vector.check_columns indeps_columns s hm fun b i => by
    rw [ofWords_lane, ofWords_lane]; exact h b i

theorem vdiagonals_ok (s : State) (hm : Vector.Masks s) {f : Bool → Nat → Word} (h : ∀ b, Mid s b (f b)) :
    WP isa (.block (vboth vdiagonals)) s fun t => (∀ b, InV t b (pw (f b))) ∧ KeepsV s t ∧ t.mem = s.mem := by
  refine (vboth_ok Vector.check_diagonals indeps_diagonals s hm h).mono ?_
  rintro t ⟨ht, hk⟩
  refine ⟨fun b i => ?_, hk⟩
  have hp := Schedule.Holds.permute (f := ofWords (f b)) (v := Vector.ofFn fun i : Fin 16 => f b i.val)
    (fun j => by rw [ofWords_lane, Fin.getElem_fin, Vector.getElem_ofFn])
  rw [ht b i, hp, hp, pw_ev, pw_od]

/-- The order in which the interleaved pieces run. -/
theorem four_ok {xb : Reg} {load store : Nat → List Instr} {vload vstore : List Instr}
    (h1 : Interleave.Indeps xb (load 0 ++ Impl.Argon2.AArch64.permute) (vload ++ vboth vcolumns))
    (h2 : Interleave.Indeps xb (store 0 ++ (load 1 ++ (Impl.Argon2.AArch64.permute ++ store 1))) (vboth vdiagonals))
    {s : State} {Q : State → Prop}
    (h : WP isa (.block (load 0)) s fun t => WP isa (.block Impl.Argon2.AArch64.permute) t fun t =>
      WP isa (.block vload) t fun t => WP isa (.block (vboth vcolumns)) t fun t =>
      WP isa (.block (store 0)) t fun t => WP isa (.block (load 1)) t fun t =>
      WP isa (.block Impl.Argon2.AArch64.permute) t fun t => WP isa (.block (store 1)) t fun t =>
      WP isa (.block (vboth vdiagonals)) t fun t => WP isa (.block vstore) t Q) :
    WP isa (.block (four load store vload vstore)) s Q := by
  unfold four
  rw [List.append_assoc]
  refine WP.block_append (Interleave.WP.weave h1 (WP.block_append (h.mono fun t ht => ht.mono fun t ht =>
    WP.block_append (ht.mono fun t ht => ht.mono fun t ht => ?_))))
  refine WP.block_append (Interleave.WP.weave h2 (WP.block_append (ht.mono fun t ht =>
    WP.block_append (ht.mono fun t ht => WP.block_append (ht.mono fun t ht => ht.mono fun t ht => ?_)))))
  exact ht

theorem indeps_row1 : Interleave.Indeps .x3 (loadRow 0 ++ Impl.Argon2.AArch64.permute) (vloadRows ++ vboth vcolumns) :=
  Interleave.indeps_of_check (by decide +kernel)
theorem indeps_row2 : Interleave.Indeps .x3
    (storeRow 0 ++ (loadRow 1 ++ (Impl.Argon2.AArch64.permute ++ storeRow 1))) (vboth vdiagonals) :=
  Interleave.indeps_of_check (by decide +kernel)
theorem indeps_column1 : Interleave.Indeps .x22 (loadColumn 0 ++ Impl.Argon2.AArch64.permute)
    (vloadColumns ++ vboth vcolumns) :=
  Interleave.indeps_of_check (by decide +kernel)
theorem indeps_column2 : Interleave.Indeps .x22
    (storeColumn 0 ++ (loadColumn 1 ++ (Impl.Argon2.AArch64.permute ++ storeColumn 1))) (vboth vdiagonals) :=
  Interleave.indeps_of_check (by decide +kernel)

end VG.Proof.Argon2.AArch64

/-! # The loops -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2 VG.Impl.Argon2.AArch64

theorem InG.congr {s : State} {f g : Nat → Word} (h : InG s f) (e : ∀ j < 16, f j = g j) : InG s g :=
  fun i => ⟨(h i).1.trans (e _ (by omega_using [])), (h i).2.trans (e _ (by omega_using []))⟩

theorem InV.congr {s : State} {b : Bool} {f g : Nat → Word} (h : InV s b f) (e : ∀ j < 16, f j = g j) : InV s b g :=
  fun i => (h i).trans (_root_.congr (congrArg ofVDwords (e _ (by omega_using []))) (e _ (by omega_using [])))

theorem InG.keepV {s t : State} {f : Nat → Word} (h : InG s f) (hk : KeepsV s t) : InG t f :=
  fun i => ⟨(congrFun hk.1 _).trans (h i).1, (congrFun hk.1 _).trans (h i).2⟩

theorem Mid.keepG {s t : State} {b : Bool} {f : Nat → Word} (h : Mid s b f) (hk : KeepsG s t) : Mid t b f :=
  fun i => (congrFun hk.2.2.2 _).trans (h i)

/-- What every piece keeps, but for memory: the registers that none writes, and the masks. -/
def KeepsA (s t : State) : Prop :=
  (∀ r, Held r → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v .v30 = s.v .v30 ∧ t.v .v31 = s.v .v31

theorem KeepsG.all {s t : State} (h : KeepsG s t) : KeepsA s t :=
  ⟨fun _ hr => h.held hr, h.2.1, h.2.2.1, congrFun h.2.2.2 _, congrFun h.2.2.2 _⟩

theorem KeepsV.all {s t : State} (h : KeepsV s t) : KeepsA s t :=
  ⟨fun r _ => congrFun h.1 r, h.2⟩

theorem KeepsA.trans {s t u : State} (h : KeepsA s t) (h' : KeepsA t u) : KeepsA s u :=
  ⟨fun r hr => (h'.1 r hr).trans (h.1 r hr), h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩

theorem KeepsA.masks {s t : State} (h : KeepsA s t) (hm : Vector.Masks s) : Vector.Masks t :=
  ⟨h.2.2.2.1.trans hm.1, h.2.2.2.2.trans hm.2⟩

/-- Everything but general registers. -/
def SameG (s t : State) : Prop := t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v

theorem endStep_ok (n : Nat) (hn : n < 4096) : ∀ (rs : List Reg), .x19 ∉ rs → rs.Nodup → ∀ s : State,
    WP isa (.block (endStep rs n)) s fun t =>
      (∀ r ∈ rs, t.gpr r = s.gpr r + BitVec.ofNat 64 n) ∧ t.gpr .x19 = s.gpr .x19 - BitVec.ofNat 64 1 ∧
      (∀ r, r ∉ rs → r ≠ .x19 → t.gpr r = s.gpr r) ∧ SameG s t
  | [], _, _, s => by
    refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1) (by decide), WP.block_nil
      ⟨fun r h => absurd h List.not_mem_nil, ?_, fun r _ hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl, rfl⟩⟩
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    simp only [State.read, BitVec.setWidth_eq]
  | a :: rs, h19, hd, s => by
    simp only [List.mem_cons, not_or] at h19
    obtain ⟨ha, hd'⟩ := List.nodup_cons.mp hd
    refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x hn, ?_⟩
    refine (endStep_ok n hn rs h19.2 hd' _).mono ?_
    rintro t ⟨h1, h2, h3, h4⟩
    have ne {r : Reg} (hr : r ≠ a) := RegUpd.gpr_write_of_ne (s := s) .x (s.read .x a + BitVec.ofNat 64 n) hr
    refine ⟨fun r hr => ?_, h2.trans (congrArg (· - _) (ne h19.1)), fun r hr hr' => ?_, h4⟩
    · by_cases e : r = a
      · subst e
        rw [h3 r ha (Ne.symm h19.1), RegUpd.gpr_write_self, BitVec.setWidth_eq]
        simp only [State.read, BitVec.setWidth_eq]
      · rw [h1 r ((List.mem_cons.mp hr).resolve_left e)]; exact congrArg (· + _) (ne e)
    · simp only [List.mem_cons, not_or] at hr
      exact (h3 r hr.2 hr').trans (ne hr.1)

/-- Two steps. -/
theorem twice_ok {I : Nat → State → Prop} {body : List Instr}
    (hx : ∀ s t, SameG s t → (∀ r, r ≠ .x19 → t.gpr r = s.gpr r) → I 0 s → I 0 t)
    (step : ∀ g < 2, ∀ t, I g t → WP isa (.block body) t fun u =>
      I (g + 1) u ∧ u.gpr .x19 = t.gpr .x19 - BitVec.ofNat 64 1)
    (s : State) (hs : I 0 s) : WP isa (twice body) s (I 2) := by
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨s.write .x .x19 2, rfl, WP.block_nil ?_⟩
  refine VG.WP.loop (M := isa) (fun (m : Nat) (u : State) => ∃ g < 2, m = 2 - g ∧ I g u ∧
    u.gpr .x19 = BitVec.ofNat 64 (2 - g)) ?_ 2 _ ⟨0, by decide, rfl,
      hx s _ ⟨rfl, rfl, rfl, rfl⟩ (fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr) hs,
      (RegUpd.gpr_write_self ..).trans (BitVec.setWidth_eq _)⟩
  rintro m t ⟨g, hg, rfl, ht, h19⟩
  refine (step g hg t ht).mono ?_
  rintro u ⟨hu, hc⟩
  have hx' : u.gpr .x19 = BitVec.ofNat 64 (2 - (g + 1)) := by
    rw [hc, h19]; exact (by decide : ∀ g < 2, BitVec.ofNat 64 (2 - g) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (2 - (g + 1))) g hg
  have he : isa.eval (.nonzero .x .x19) u = some (decide (g + 1 ≠ 2)) := by
    show some ((u.gpr .x19).setWidth 64 != 0) = _
    rw [hx', BitVec.setWidth_eq]
    exact congrArg some ((by decide : ∀ g < 2, (BitVec.ofNat 64 (2 - (g + 1)) != 0) = decide (g + 1 ≠ 2)) g hg)
  by_cases hz : g + 1 = 2
  · rw [hz] at hu
    exact .inl ⟨by rw [he, hz]; rfl, hu⟩
  · exact .inr ⟨by rw [he]; simp only [ne_eq, hz, not_false_eq_true, decide_true],
      2 - (g + 1), by omega_using [hg], g + 1, by omega_using [hg, hz], rfl, hu, hx'⟩

/-- The registers that a loop does not move keep their values. -/
def Rest (rs : List Reg) (s t : State) : Prop :=
  (∀ r, Held r → r ∉ rs → r ≠ .x19 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Vector.Masks t

theorem Rest.step {rs rs' : List Reg} {s t u : State} (h : Rest rs s t) (ha : KeepsA t u) {v : State}
    (hg : ∀ r, r ∉ rs' → r ≠ .x19 → v.gpr r = u.gpr r) (hs : SameG u v) (hr : ∀ r ∈ rs', r ∈ rs) : Rest rs s v :=
  ⟨fun r h1 h2 h3 => (hg r (fun h => h2 (hr r h)) h3).trans ((ha.1 r h1).trans (h.1 r h1 h2 h3)),
    hs.2.1.trans (ha.2.1.trans h.2.1), hs.2.2.1.trans (ha.2.2.1.trans h.2.2.1),
    (congrFun hs.2.2.2 _).trans (ha.masks h.2.2.2).1, (congrFun hs.2.2.2 _).trans (ha.masks h.2.2.2).2⟩

theorem Rest.x19 {rs : List Reg} {s t u : State} (h : Rest rs s t) (hs : SameG t u)
    (hg : ∀ r, r ≠ .x19 → u.gpr r = t.gpr r) : Rest rs s u :=
  ⟨fun r h1 h2 h3 => (hg r h3).trans (h.1 r h1 h2 h3), hs.2.1.trans h.2.1, hs.2.2.1.trans h.2.2.1,
    (congrFun hs.2.2.2 _).trans h.2.2.2.1, (congrFun hs.2.2.2 _).trans h.2.2.2.2⟩

/-- After `n` steps of the rows. -/
structure RowInv (x y p : Addr) (R : Nat → Word) (s : State) (n : Nat) (t : State) : Prop where
  hx : t.gpr .x20 = off x (8 * (64 * n))
  hy : t.gpr .x21 = off y (8 * (64 * n))
  hp : t.gpr .x3 = off p (8 * (64 * n))
  rest : Rest [.x3, .x20, .x21] s t
  filled : Filled p (rowRes R) (fun w => w < 64 * n) s.mem t.mem

theorem rows_ok {s : State} {x y p : Addr} {R : Nat → Word}
    (hR : ∀ w < 128, wd s.mem x w ^^^ wd s.mem y w = R w) (ax : Allows (s.rd ++ s.wr) x) (ay : Allows (s.rd ++ s.wr) y)
    (ap : Allows s.wr p) (dx : (⟨x, 1024⟩ : Region).Disjoint ⟨p, 1024⟩) (dy : (⟨y, 1024⟩ : Region).Disjoint ⟨p, 1024⟩)
    (h0 : RowInv x y p R s 0 s) : WP isa (twice rowStep) s (RowInv x y p R s 2) := by
  refine twice_ok (I := RowInv x y p R s) (fun u t hs hg h => ⟨(hg _ (by decide)).trans h.hx, (hg _ (by decide)).trans h.hy,
    (hg _ (by decide)).trans h.hp, h.rest.x19 hs hg, by rw [hs.1]; exact h.filled⟩) ?_ s h0
  intro n hn t ht
  obtain ⟨B, hB⟩ : ∃ B, B = 64 * n := ⟨_, rfl⟩
  have hB' : B + 64 ≤ 128 := by omega_using [hB, hn]
  have hB4 : B % 16 = 0 := by omega_using [hB]
  -- What every state of the step gives.
  have acc {u : State} (k : KeepsA t u) : Allows (u.rd ++ u.wr) x ∧ Allows (u.rd ++ u.wr) y ∧ Allows u.wr p := by
    rw [k.2.1, k.2.2.1, ht.rest.2.1, ht.rest.2.2.1]; exact ⟨ax, ay, ap⟩
  have src {D : Nat → Prop} {m : Mem} (hf : Filled p (rowRes R) D s.mem m) (w : Nat) (hw : w < 128) :
      wd m x w ^^^ wd m y w = R w := by
    rw [frame_wd hf.frame dx hw, frame_wd hf.frame dy hw]; exact hR w hw
  have res (r j : Nat) (hr : B + r * 16 + 16 ≤ 128) (hj : j < 16) :
      pw (fun i => R (B + r * 16 + i)) j = rowRes R (B + r * 16 + j) := by
    unfold rowRes
    rw [show 16 * ((B + r * 16 + j) / 16) = B + r * 16 by omega_using [hB4, hj],
      show (B + r * 16 + j) % 16 = j by omega_using [hB4, hj]]
  have ptr {u : State} (k : KeepsA t u) : u.gpr .x20 = off x (8 * B) ∧ u.gpr .x21 = off y (8 * B) ∧ u.gpr .x3 = off p (8 * B) := by
    rw [hB]; exact ⟨(k.1 _ (by decide)).trans ht.hx, (k.1 _ (by decide)).trans ht.hy, (k.1 _ (by decide)).trans ht.hp⟩
  have f0 := ht.filled
  rw [← hB] at f0
  apply WP.block_append
  refine four_ok indeps_row1 indeps_row2 ?_
  have k0 : KeepsA t t := (KeepsG.refl t).all
  refine (loadRow_ok t (r := 0) (by decide) (by omega_using [hB']) (ptr k0).1 (ptr k0).2.1 (acc k0).1 (acc k0).2.1).mono ?_
  rintro t1 ⟨g1, k1, m1⟩
  refine (permuteG_ok t1 (g1.congr fun j hj => src f0 _ (by omega_using [hB', hj]))).mono ?_
  rintro t2 ⟨g2, k2, m2⟩
  have k2' := k1.all.trans k2.all
  refine (vloadRows_ok t2 hB' (ptr k2').1 (ptr k2').2.1 (acc k2').1 (acc k2').2.1).mono ?_
  rintro t3 ⟨v3, k3, m3⟩
  have e2 : t2.mem = t.mem := m2.trans m1
  have k3' := k2'.trans k3.all
  refine (vcolumns_ok t3 (k3'.masks ht.rest.2.2.2) (f := fun b j => R (B + 32 + (16 * b.toNat + j))) fun b => (v3 b).congr fun j hj =>
    (by rw [e2]; exact src f0 _ (by have : b.toNat < 2 := by cases b <;> decide
                                    omega_using [hB', hj, this]))).mono ?_
  rintro t4 ⟨v4, k4, m4⟩
  have k4' := k3'.trans k4.all
  have e4 : t4.mem = t.mem := m4.trans (m3.trans e2)
  refine (storeRow_ok t4 (r := 0) (by decide) (by omega_using [hB']) (ptr k4').2.2 (acc k4').2.2 (by rw [e4]; exact f0)
    (((g2.keepV k3).keepV k4).congr fun j hj => res 0 j (by omega_using [hB']) hj)).mono ?_
  rintro t5 ⟨f5, -, k5⟩
  have k5' := k4'.trans k5.all
  refine (loadRow_ok t5 (r := 1) (by decide) (by omega_using [hB']) (ptr k5').1 (ptr k5').2.1 (acc k5').1 (acc k5').2.1).mono ?_
  rintro t6 ⟨g6, k6, m6⟩
  refine (permuteG_ok t6 (g6.congr fun j hj => src f5 _ (by omega_using [hB', hj]))).mono ?_
  rintro t7 ⟨g7, k7, m7⟩
  have k7' := (k5'.trans k6.all).trans k7.all
  refine (storeRow_ok t7 (r := 1) (by decide) (by omega_using [hB']) (ptr k7').2.2 (acc k7').2.2
    (by rw [m7, m6]; exact f5) (g7.congr fun j hj => res 1 j (by omega_using [hB']) hj)).mono ?_
  rintro t8 ⟨f8, -, k8⟩
  have k8' := k7'.trans k8.all
  refine (vdiagonals_ok t8 (k8'.masks ht.rest.2.2.2)
    fun b => (((v4 b).keepG k5).keepG (k6.trans k7)).keepG k8).mono ?_
  rintro t9 ⟨v9, k9, m9⟩
  have k9' := k8'.trans k9.all
  refine (vstoreRows_ok t9 hB' (ptr k9').2.2 (acc k9').2.2 (by rw [m9]; exact f8) fun b => (v9 b).congr fun j hj => ?_).mono ?_
  · have hb : b.toNat < 2 := by cases b <;> decide
    have := res (2 + b.toNat) j (by omega_using [hB', hb]) hj
    rw [show B + (2 + b.toNat) * 16 + j = B + 32 + (16 * b.toNat + j) by omega_using []] at this
    rw [← this]
    exact pw_congr (fun i _ => congrArg R (by omega_using [])) j
  rintro ta ⟨fa, ka⟩
  have ka' := k9'.trans ka.all
  refine (endStep_ok 512 (by decide) [.x3, .x20, .x21] (by decide) (by decide) ta).mono ?_
  rintro u ⟨h1, h2, h3, h4⟩
  have e : 8 * B + 512 = 8 * (64 * (n + 1)) := by omega_using [hB]
  refine ⟨⟨(h1 _ (by decide)).trans (past (ptr ka').1 e), (h1 _ (by decide)).trans (past (ptr ka').2.1 e),
    (h1 _ (by decide)).trans (past (ptr ka').2.2 e), ht.rest.step ka' h3 h4 fun _ h => h, ?_⟩,
    h2.trans (congrArg (· - _) (ka'.1 _ (by decide)))⟩
  rw [h4.1]
  refine fa.congr fun w _ => ⟨fun h => ?_, ?_⟩
  · by_cases c0 : w < B
    · exact .inl (.inl (.inl c0))
    by_cases c1 : w < B + 16
    · exact .inl (.inl (.inr (by omega_using [c0, c1])))
    by_cases c2 : w < B + 32
    · exact .inl (.inr (by omega_using [c1, c2]))
    · exact .inr (by omega_using [c2, h, hB])
  · rintro (((h | h) | h) | h) <;> omega_using [h, hB]

/-- What a block becomes: the columns' permutations of `Q`, with the words of `x`, `y` and `z` XORed in. -/
def outRes (Q X Y Z : Nat → Word) (w : Nat) : Word := colRes Q w ^^^ X w ^^^ Y w ^^^ Z w

/-- After `n` steps of the columns. -/
structure ColumnInv (x y z out p : Addr) (res : Nat → Word) (s : State) (n : Nat) (t : State) : Prop where
  hx : t.gpr .x20 = off x (8 * (8 * n))
  hy : t.gpr .x21 = off y (8 * (8 * n))
  hz : t.gpr .x27 = off z (8 * (8 * n))
  ho : t.gpr .x22 = off out (8 * (8 * n))
  hp : t.gpr .x3 = off p (8 * (8 * n))
  rest : Rest [.x3, .x20, .x21, .x22, .x27, .x24, .x25, .x26] s t
  filled : Filled out res (fun w => w % 16 / 2 < 4 * n) s.mem t.mem

theorem halves_ok (s : State) {x y z : Addr} {C : Nat} (hx : s.gpr .x20 = off x (8 * (2 * C)))
    (hy : s.gpr .x21 = off y (8 * (2 * C))) (hz : s.gpr .x27 = off z (8 * (2 * C)))
    (ax : Allows (s.rd ++ s.wr) x) (ay : Allows (s.rd ++ s.wr) y) (az : Allows (s.rd ++ s.wr) z) :
    WP isa (.block halves) s fun t => Sources t x y z C ∧ (∀ r, r ∉ [Reg.x24, .x25, .x26] → t.gpr r = s.gpr r) ∧
      SameG s t := by
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 512) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 512) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 512) (by decide), WP.block_nil
    ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ax, ay, az⟩, fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  all_goals try simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_true, ite_false]
  · exact hx
  · exact past hx (by omega_using [])
  · exact hy
  · exact past hy (by omega_using [])
  · exact hz
  · exact past hz (by omega_using [])
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]

theorem columns_ok {s : State} {x y z out p : Addr} {Q : Nat → Word}
    (hQ : ∀ w < 128, wd s.mem p w = Q w) (ax : Allows (s.rd ++ s.wr) x) (ay : Allows (s.rd ++ s.wr) y)
    (az : Allows (s.rd ++ s.wr) z) (ap : Allows (s.rd ++ s.wr) p) (ao : Allows s.wr out)
    (sx : Src out x) (sy : Src out y) (sz : Src out z) (dp : (⟨p, 1024⟩ : Region).Disjoint ⟨out, 1024⟩)
    (h0 : ColumnInv x y z out p (outRes Q (wd s.mem x) (wd s.mem y) (wd s.mem z)) s 0 s) :
    WP isa (twice columnStep) s (ColumnInv x y z out p (outRes Q (wd s.mem x) (wd s.mem y) (wd s.mem z)) s 2) := by
  obtain ⟨res, hres⟩ : ∃ res, res = outRes Q (wd s.mem x) (wd s.mem y) (wd s.mem z) := ⟨_, rfl⟩
  rw [← hres] at h0 ⊢
  refine twice_ok (I := ColumnInv x y z out p res s) (fun u t hs hg h => ⟨(hg _ (by decide)).trans h.hx,
    (hg _ (by decide)).trans h.hy, (hg _ (by decide)).trans h.hz, (hg _ (by decide)).trans h.ho,
    (hg _ (by decide)).trans h.hp, h.rest.x19 hs hg, by rw [hs.1]; exact h.filled⟩) ?_ s h0
  intro n hn t ht
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * n := ⟨_, rfl⟩
  have hC' : C + 4 ≤ 8 := by omega_using [hC, hn]
  have eC : 8 * n = 2 * C := by omega_using [hC]
  have acc {u : State} (hr : u.rd = t.rd) (hw : u.wr = t.wr) : Allows (u.rd ++ u.wr) x ∧ Allows (u.rd ++ u.wr) y ∧
      Allows (u.rd ++ u.wr) z ∧ Allows (u.rd ++ u.wr) p ∧ Allows u.wr out := by
    rw [hr, hw, ht.rest.2.1, ht.rest.2.2.1]; exact ⟨ax, ay, az, ap, ao⟩
  have src {D : Nat → Prop} {m : Mem} (hf : Filled out res D s.mem m) (c j : Nat) (hc : c < 8) (hj : j < 16) :
      wd m p (colWord c j) = Q (colWord c j) := by
    have hw : colWord c j < 128 := by unfold colWord; omega_using [hc, hj]
    rw [frame_wd hf.frame dp hw]; exact hQ _ hw
  have fin (c : Nat) (hc : c < 8) : Out s.mem x y z (pw fun j => Q (colWord c j)) res c := by
    intro j hj
    rw [hres, outRes, colRes, show colWord c j % 16 / 2 = c by unfold colWord; omega_using [hc, hj],
      show 2 * (colWord c j / 16) + colWord c j % 2 = j by unfold colWord; omega_using [hc, hj]]
  apply WP.block_append
  refine (halves_ok t (C := C) (by rw [← eC]; exact ht.hx) (by rw [← eC]; exact ht.hy) (by rw [← eC]; exact ht.hz)
    (acc rfl rfl).1 (acc rfl rfl).2.1 (acc rfl rfl).2.2.1).mono ?_
  rintro a ⟨sa, ga, ma⟩
  have acc' {u : State} (k : KeepsA a u) := acc (k.2.1.trans ma.2.1) (k.2.2.1.trans ma.2.2.1)
  have srcs {u : State} (k : KeepsA a u) : Sources u x y z C := sa.keep k.1 k.2.1 k.2.2.1
  have ptr {u : State} (k : KeepsA a u) : u.gpr .x3 = off p (8 * (2 * C)) ∧ u.gpr .x22 = off out (8 * (2 * C)) := by
    rw [← eC]
    exact ⟨(k.1 _ (by decide)).trans ((ga _ (by decide)).trans ht.hp),
      (k.1 _ (by decide)).trans ((ga _ (by decide)).trans ht.ho)⟩
  have mk {u : State} (k : KeepsA a u) : Vector.Masks u :=
    k.masks ⟨(congrFun ma.2.2.2 _).trans ht.rest.2.2.2.1, (congrFun ma.2.2.2 _).trans ht.rest.2.2.2.2⟩
  have f0 := ht.filled
  rw [← hC, ← ma.1] at f0
  apply WP.block_append
  refine four_ok indeps_column1 indeps_column2 ?_
  have k0 : KeepsA a a := (KeepsG.refl a).all
  refine (loadColumn_ok a (c := 0) (by decide) (by omega_using [hC']) (ptr k0).1 (acc' k0).2.2.2.1).mono ?_
  rintro t1 ⟨g1, k1, m1⟩
  refine (permuteG_ok t1 (g1.congr fun j hj => src f0 _ _ (by omega_using [hC']) hj)).mono ?_
  rintro t2 ⟨g2, k2, m2⟩
  have k2' := k1.all.trans k2.all
  refine (vloadColumns_ok t2 hC' (ptr k2').1 (acc' k2').2.2.2.1).mono ?_
  rintro t3 ⟨v3, k3, m3⟩
  have e2 : t2.mem = a.mem := m2.trans m1
  have k3' := k2'.trans k3.all
  refine (vcolumns_ok t3 (mk k3') (f := fun b j => Q (colWord (C + 2 + b.toNat) j)) fun b => (v3 b).congr fun j hj =>
    (by rw [e2]; exact src f0 _ _ (by have : b.toNat < 2 := by cases b <;> decide
                                      omega_using [hC', this]) hj)).mono ?_
  rintro t4 ⟨v4, k4, m4⟩
  have k4' := k3'.trans k4.all
  have e4 : t4.mem = a.mem := m4.trans (m3.trans e2)
  refine (storeColumn_ok t4 (c := 0) (by decide) (by omega_using [hC']) (srcs k4') (ptr k4').2 (acc' k4').2.2.2.2
    sx sy sz (by rw [e4]; exact f0) (fun w _ h => by omega_using [h]) (fin _ (by omega_using [hC'])) ((g2.keepV k3).keepV k4)).mono ?_
  rintro t5 ⟨f5, k5⟩
  have k5' := k4'.trans k5.all
  refine (loadColumn_ok t5 (c := 1) (by decide) (by omega_using [hC']) (ptr k5').1 (acc' k5').2.2.2.1).mono ?_
  rintro t6 ⟨g6, k6, m6⟩
  refine (permuteG_ok t6 (g6.congr fun j hj => src f5 _ _ (by omega_using [hC']) hj)).mono ?_
  rintro t7 ⟨g7, k7, m7⟩
  have k7' := (k5'.trans k6.all).trans k7.all
  refine (storeColumn_ok t7 (c := 1) (by decide) (by omega_using [hC']) (srcs k7') (ptr k7').2 (acc' k7').2.2.2.2
    sx sy sz (by rw [m7, m6]; exact f5) (fun w _ h => by rcases h with h | h <;> omega_using [h])
    (fin _ (by omega_using [hC'])) g7).mono ?_
  rintro t8 ⟨f8, k8⟩
  have k8' := k7'.trans k8.all
  refine (vdiagonals_ok t8 (mk k8') fun b => (((v4 b).keepG k5).keepG (k6.trans k7)).keepG k8).mono ?_
  rintro t9 ⟨v9, k9, m9⟩
  have k9' := k8'.trans k9.all
  refine (vstoreColumns_ok t9 hC' (srcs k9') (ptr k9').2 (acc' k9').2.2.2.2 sx sy sz (by rw [m9]; exact f8)
    (fun w _ h => by rcases h with (h | h) | h <;> omega_using [h])
    (fun b => fin _ (by have : b.toNat < 2 := by cases b <;> decide
                        omega_using [hC', this])) v9).mono ?_
  rintro ta ⟨fa, ka⟩
  have ka' := k9'.trans ka.all
  refine (endStep_ok 64 (by decide) [.x3, .x20, .x21, .x22, .x27] (by decide) (by decide) ta).mono ?_
  rintro u ⟨h1, h2, h3, h4⟩
  have e : 8 * (2 * C) + 64 = 8 * (8 * (n + 1)) := by omega_using [hC]
  have sa' := srcs ka'
  refine ⟨⟨(h1 _ (by decide)).trans (past sa'.hx.1 e), (h1 _ (by decide)).trans (past sa'.hy.1 e),
    (h1 _ (by decide)).trans (past sa'.hz.1 e), (h1 _ (by decide)).trans (past (ptr ka').2 e),
    (h1 _ (by decide)).trans (past (ptr ka').1 e), ?_, ?_⟩,
    h2.trans (congrArg (· - _) ((ka'.1 _ (by decide)).trans (ga _ (by decide))))⟩
  · refine ⟨fun r hr hn h19 => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact (h3 r (by simp [hn]) h19).trans ((ka'.1 r hr).trans ((ga r (by simp [hn])).trans
        (ht.rest.1 r hr (by simp [hn]) h19)))
    · exact h4.2.1.trans (ka'.2.1.trans (ma.2.1.trans ht.rest.2.1))
    · exact h4.2.2.1.trans (ka'.2.2.1.trans (ma.2.2.1.trans ht.rest.2.2.1))
    · exact ⟨(congrFun h4.2.2.2 _).trans (mk ka').1, (congrFun h4.2.2.2 _).trans (mk ka').2⟩
  · rw [h4.1]
    refine fa.congr fun w _ => ⟨fun h => ?_, ?_⟩
    · by_cases c0 : w % 16 / 2 < C
      · exact .inl (.inl (.inl c0))
      by_cases c1 : w % 16 / 2 = C + 0
      · exact .inl (.inl (.inr c1))
      by_cases c2 : w % 16 / 2 = C + 1
      · exact .inl (.inr c2)
      · exact .inr (by omega_using [c0, c1, c2, h, hC])
    · rintro (((h | h) | h) | h) <;> omega_using [h, hC]

end VG.Proof.Argon2.AArch64

/-! # The whole function -/

section

/-! ## Argon2 compression as a checked instruction literal -/

namespace VG.Proof.Argon2.AArch64

materialize_code compress := Impl.Argon2.AArch64.compress

end VG.Proof.Argon2.AArch64
end

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2 VG.Impl.Argon2.AArch64

/-- What replaces the block `old`: `next` in the first pass, and their XOR in later ones. -/
def update (pass : BitVec 64) (next old : Block) : Block := if pass = 0 then next else xorBlock next old

/-- The block that G is XORed into: zeros if the output is only written. -/
def oldBlock (pass : BitVec 64) (old : Block) : Block := if pass = 0 then Vector.replicate 128 0 else old

theorem xor_oldBlock (pass : BitVec 64) (next old : Block) :
    xorBlock (oldBlock pass old) next = update pass next old := by
  unfold oldBlock update
  split
  · apply Vector.ext
    intro i hi
    refine (xorBlock_get _ _ ⟨i, hi⟩).trans ?_
    rw [Fin.getElem_fin, Vector.getElem_replicate]
    exact BitVec.zero_xor
  · exact Proof.Argon2.xorBlock_comm _ _

/-- G, XORed into the output unless `x4` is zero. Either input may be the output. -/
def compressLocal : Contract isa where
  pre s :=
    let x : Region := ⟨s.gpr .x0, 1024⟩
    let y : Region := ⟨s.gpr .x1, 1024⟩
    let out : Region := ⟨s.gpr .x2, 1024⟩
    let scratch : Region := ⟨s.gpr .x3, 4096⟩
    s.rd = [x, y] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ x.Disjoint scratch ∧ y.Disjoint scratch ∧
      (s.gpr .x0 = s.gpr .x2 ∨ x.Disjoint out) ∧ (s.gpr .x1 = s.gpr .x2 ∨ y.Disjoint out)
  post s t := blockAt t.mem (s.gpr .x2) = update (s.gpr .x4)
    (Spec.Argon2.compress (blockAt s.mem (s.gpr .x0)) (blockAt s.mem (s.gpr .x1)))
    (blockAt s.mem (s.gpr .x2))
  pub s t := s.gpr .x0 = t.gpr .x0 ∧ s.gpr .x1 = t.gpr .x1 ∧
    s.gpr .x2 = t.gpr .x2 ∧ s.gpr .x3 = t.gpr .x3 ∧ s.gpr .x4 = t.gpr .x4 ∧ s.sp = t.sp

/-! ## Constant time: memory contents never determine an address or branch -/

def initialTaint : AArch64.Taint.T := Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]

theorem initial_agree {s t : State} (hp : compressLocal.pub s t) :
    AArch64.Taint.Agree initialTaint s t := by
  obtain ⟨h0, h1, h2, h3, h4, hsp⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [initialTaint, Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem compress_ct : ConstantTime isa compressLocal.pre compressLocal.pub
    Impl.Argon2.AArch64.compress :=
  VG.Taint.constantTime (A := VectorTaint.taint) (initialTaint, RegSet.ofList [])
    (fun _ _ _ _ hp => ⟨initial_agree hp, fun _ hv => absurd hv (by simp [RegSet.mem_ofList])⟩)
    (by taint_decide)

/-! ## Correctness -/

/-- The registers that the function saves. -/
def saved : Fin 9 → Reg := fun i => #v[.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27][i]

theorem off_zero (p : Addr) : p = off p 0 := (BitVec.add_zero p).symm

theorem save_ok (s : State) {p : Addr} (hp : s.gpr .x3 = off p 0) (ap : Allows s.wr (off p 1024)) :
    WP isa (.block save) s fun t =>
      (∀ i : Fin 9, wd t.mem (off p 1024) i.val = s.gpr (saved i)) ∧ Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧
      t.gpr .x20 = s.gpr .x0 ∧ t.gpr .x21 = s.gpr .x1 ∧ t.gpr .x22 = s.gpr .x2 ∧ t.gpr .x27 = s.gpr .x2 ∧
      t.gpr .x3 = s.gpr .x3 ∧ t.gpr .x4 = s.gpr .x4 ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  obtain ⟨res, hres⟩ : ∃ res : Nat → Word, res = fun i => if h : i < 9 then s.gpr (saved ⟨i, h⟩) else 0 := ⟨_, rfl⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 1024) (by decide), ?_⟩
  generalize hu : s.write .x .x17 (s.read .x .x3 + BitVec.ofNat 64 1024) = u
  have h17 : u.gpr .x17 = off (off p 1024) (8 * 0) := by
    subst hu
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    simp only [State.read, BitVec.setWidth_eq]
    exact (past hp rfl).trans (off_zero _)
  have hg (r : Reg) (hr : r ≠ .x17) : u.gpr r = s.gpr r := by subst hu; exact RegUpd.gpr_write_of_ne _ _ _ hr
  have hw : u.wr = s.wr := by subst hu; rfl
  have hrd : u.rd = s.rd := by subst hu; rfl
  have hm : u.mem = s.mem := by subst hu; rfl
  have f0 : Filled (off p 1024) res (fun _ => False) s.mem u.mem := by
    rw [hm]; exact Filled.start _ _ _ fun _ _ => not_false
  have val (i : Fin 9) (h : saved i ≠ .x17) : u.gpr (saved i) = res i.val := by
    rw [hg _ h, hres]; simp only [i.isLt, dite_true]
  refine WP.block_cons_iff.mpr ⟨_, stp_ok (o := 0) (w := 0) (by decide) h17 rfl (by rw [hw]; exact ap) (by decide), ?_⟩
  have f1 := f0.two (w := 0) (by decide) (val 0 (by decide)) (val 1 (by decide))
  refine WP.block_cons_iff.mpr ⟨_, stp_ok (o := 16) (w := 2) (by decide) h17 rfl (by rw [hw]; exact ap) (by decide), ?_⟩
  have f2 := f1.two (w := 2) (by decide) (val 2 (by decide)) (val 3 (by decide))
  refine WP.block_cons_iff.mpr ⟨_, stp_ok (o := 32) (w := 4) (by decide) h17 rfl (by rw [hw]; exact ap) (by decide), ?_⟩
  have f3 := f2.two (w := 4) (by decide) (val 4 (by decide)) (val 5 (by decide))
  refine WP.block_cons_iff.mpr ⟨_, stp_ok (o := 48) (w := 6) (by decide) h17 rfl (by rw [hw]; exact ap) (by decide), ?_⟩
  have f4 := f3.two (w := 6) (by decide) (val 6 (by decide)) (val 7 (by decide))
  refine WP.block_cons_iff.mpr ⟨_, str_ok (o := 64) (w := 8) (by decide) h17 rfl (by rw [hw]; exact ap) (by decide), ?_⟩
  have f5 := f4.one (w := 8) (by decide) (val 8 (by decide))
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 0) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 0) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 0) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 0) (by decide), WP.block_nil
    ⟨fun i => ?_, f5.frame, ?_, ?_, ?_, ?_, ?_, ?_, hrd, hw⟩⟩
  · refine (f5.yes i.val (by omega_using []) ?_).trans (by rw [hres]; simp only [i.isLt, dite_true])
    have hi := i.isLt
    simp only [false_or]
    omega_using [hi]
  all_goals simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, BitVec.add_zero, reduceCtorEq, ite_true, ite_false]
  · exact hg _ (by decide)
  · exact hg _ (by decide)
  · exact hg _ (by decide)
  · exact hg _ (by decide)
  · exact hg _ (by decide)
  · exact hg _ (by decide)

theorem zeros_ok (s : State) {p : Addr} (hp : s.gpr .x3 = off p 0) (ap : Allows s.wr (off p 2048)) :
    WP isa (.block zeros) s fun t =>
      (∀ w < 128, wd t.mem (off p 2048) w = 0) ∧ Frame [⟨off p 2048, 1024⟩] s.mem t.mem ∧
      t.gpr .x27 = off p 2048 ∧ (∀ r, r ≠ .x27 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  rw [zeros]
  apply WP.block_append
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 2048) (by decide), ?_⟩
  refine Vector.vop_cons rfl fun u hv _ hu => WP.block_nil ?_
  have h27 : u.gpr .x27 = off p 2048 := by
    rw [hu.1, RegUpd.gpr_write_self, BitVec.setWidth_eq]
    simp only [State.read, BitVec.setWidth_eq]
    exact past hp rfl
  have hg (r : Reg) (hr : r ≠ .x27) : u.gpr r = s.gpr r := by rw [hu.1]; exact RegUpd.gpr_write_of_ne _ _ _ hr
  have hv' : u.v .v0 = ofVDwords 0 0 := hv.trans (by decide)
  rw [← List.flatMap_singleton' ((List.finRange 32).map _), List.flatMap_map]
  refine (each (I := fun n t => Filled (off p 2048) (fun _ => 0) (fun w => w < 4 * n) s.mem t.mem ∧ t.gpr = u.gpr ∧
    t.v = u.v ∧ t.rd = s.rd ∧ t.wr = s.wr) (fun i t ht => ?_) u ⟨?_, rfl, rfl, hu.2.2.1, hu.2.2.2⟩).mono
    fun t ht => ⟨fun w hw => ht.1.yes w hw (by omega_using [hw]), ht.1.frame, by rw [ht.2.1]; exact h27,
      fun r hr => by rw [ht.2.1]; exact hg r hr, ht.2.2.2⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    have hi := i.isLt
    refine WP.block_cons_iff.mpr ⟨_, stpq_ok (w := 4 * i.val) (B := 0) (by omega_using [hi])
      ((congrFun h2 _).trans (h27.trans (off_zero _))) (by omega_using []) (by rw [h5]; exact ap) (by omega_using [hi])
      ((congrFun h3 _).trans hv') ((congrFun h3 _).trans hv'), WP.block_nil
      ⟨(h1.four (by omega_using [hi]) rfl rfl rfl rfl).congr fun w _ => ?_, h2, h3, h4, h5⟩⟩
    constructor
    · intro h
      have : w < 4 * i.val ∨ w = 4 * i.val ∨ w = 4 * i.val + 1 ∨ w = 4 * i.val + 2 ∨ w = 4 * i.val + 3 := by
        omega_using [h]
      rcases this with h | h | h | h | h
      · exact .inl (.inl (.inl (.inl h)))
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h
    · rintro ((((h | h) | h) | h) | h) <;> omega_using [h]
  · have : u.mem = s.mem := hu.2.1
    rw [this]
    exact Filled.start _ _ _ fun w _ => by omega_using []

theorem const64_ok (w : BitVec 64) (s : State) :
    WP isa (.block (const64 w)) s fun t => t.gpr .x17 = w ∧ (∀ r, r ≠ .x17 → t.gpr r = s.gpr r) ∧ SameG s t := by
  refine WP.of_runBlock ⟨_, rfl, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [RegUpd.gpr_write_self, State.read, BitVec.setWidth_eq]
    exact movz_movk64' w
  · simp only [RegUpd.gpr_write, hr, ite_false]

theorem masks_ok (s : State) : WP isa (.block masks) s fun t =>
    Vector.Masks t ∧ (∀ r, r ≠ .x17 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have one {w : BitVec 64} {is : List Instr} {s : State} {op : VOp} {d : VReg} {x : BitVec 128} {Q : State → Prop}
      (h : ∀ t : State, t.gpr .x17 = w → t.v = s.v → op.eval t = some (d, x))
      (k : ∀ t : State, t.v d = x → (∀ r, r ≠ d → t.v r = s.v r) → (∀ r, r ≠ .x17 → t.gpr r = s.gpr r) → t.mem = s.mem →
        t.rd = s.rd → t.wr = s.wr → WP isa (.block is) t Q) : WP isa (.block (const64 w ++ .vop op :: is)) s Q := by
    apply WP.block_append
    refine (const64_ok w s).mono ?_
    rintro t ⟨h1, h2, h3⟩
    refine Vector.vop_cons (h t h1 h3.2.2.2) fun u e hk hs => k u e (fun r hr => (hk r hr).trans (congrFun h3.2.2.2 r))
      (fun r hr => (congrFun hs.1 r).trans (h2 r hr)) (hs.2.1.trans h3.1) (hs.2.2.1.trans h3.2.1) (hs.2.2.2.trans h3.2.2.1)
  unfold masks
  simp only [List.append_assoc, List.cons_append]
  refine one (d := .v30) (x := ofVDwords 0x0201000706050403 0x0201000706050403) (fun t h _ => by simp only [VOp.eval, h]) fun t1 e1 k1 g1 m1 r1 w1 => ?_
  refine one (d := .v30) (x := Vector.mask24) (fun t h hv => ?_) fun t2 e2 k2 g2 m2 r2 w2 => ?_
  · simp only [VOp.eval, h, hv, e1]; decide +kernel
  refine one (d := .v31) (x := ofVDwords 0x0100070605040302 0x0100070605040302) (fun t h _ => by simp only [VOp.eval, h]) fun t3 e3 k3 g3 m3 r3 w3 => ?_
  refine one (d := .v31) (x := Vector.mask16) (fun t h hv => ?_) fun t4 e4 k4 g4 m4 r4 w4 => ?_
  · simp only [VOp.eval, h, hv, e3]; decide +kernel
  exact WP.block_nil ⟨⟨(k4 _ (by decide)).trans ((k3 _ (by decide)).trans e2), e4⟩,
    fun r hr => (g4 r hr).trans ((g3 r hr).trans ((g2 r hr).trans (g1 r hr))),
    m4.trans (m3.trans (m2.trans m1)), r4.trans (r3.trans (r2.trans r1)), w4.trans (w3.trans (w2.trans w1))⟩

theorem back_ok (s : State) :
    WP isa (.block ([Reg.x3, .x20, .x21].map fun r => .subImm .x r r 1024)) s fun t =>
      (∀ r ∈ [Reg.x3, .x20, .x21], t.gpr r = s.gpr r - BitVec.ofNat 64 1024) ∧
      (∀ r, r ∉ [Reg.x3, .x20, .x21] → t.gpr r = s.gpr r) ∧ SameG s t := by
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1024) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1024) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1024) (by decide), WP.block_nil
    ⟨fun r hr => ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_true, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

/-- A pointer moved back. -/
theorem back {r p : Addr} {d e k : Nat} (h : r = off p d) (he : e + k = d) :
    r - BitVec.ofNat 64 k = off p e := by
  rw [h, ← he, off, off, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem restore_ok (s : State) {p : Addr} (hp : s.gpr .x3 = off p 128) (ap : Allows (s.rd ++ s.wr) (off p 1024)) :
    WP isa (.block restore) s fun t =>
      (∀ i : Fin 9, t.gpr (saved i) = wd s.mem (off p 1024) i.val) ∧ t.mem = s.mem := by
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 896) (by decide), ?_⟩
  generalize hu : s.write .x .x17 (s.read .x .x3 + BitVec.ofNat 64 896) = u
  have h17 : u.gpr .x17 = off (off p 1024) (8 * 0) := by
    subst hu
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    simp only [State.read, BitVec.setWidth_eq]
    exact (past hp rfl).trans (off_zero _)
  have hm : u.mem = s.mem := by subst hu; rfl
  have ap' : Allows (u.rd ++ u.wr) (off p 1024) := by subst hu; exact ap
  rw [← hm]
  refine WP.block_cons_iff.mpr ⟨_, ldp_ok (t1 := .x19) (t2 := .x20) (o := 0) (w := 0) (by decide) (by decide) h17 rfl ap' (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, ldp_ok (t1 := .x21) (t2 := .x22) (o := 16) (w := 2) (by decide) (by decide) h17 rfl ap' (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, ldp_ok (t1 := .x23) (t2 := .x24) (o := 32) (w := 4) (by decide) (by decide) h17 rfl ap' (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, ldp_ok (t1 := .x25) (t2 := .x26) (o := 48) (w := 6) (by decide) (by decide) h17 rfl ap' (by decide), ?_⟩
  have a8 : InRegions (u.rd ++ u.wr) (off (off p 1024) (8 * 8)) 8 := ap' _ _ (by decide)
  have h17' : u.gpr .x17 + BitVec.ofNat 64 64 = off (off p 1024) (8 * 8) := past h17 rfl
  refine WP.block_cons_iff.mpr ⟨_, exec_ldr_x (t := .x27) (n := .x17) (off := 64) (by decide)
    (show InRegions (u.rd ++ u.wr) (u.gpr .x17 + BitVec.ofNat 64 64) 8 from h17' ▸ a8), WP.block_nil ⟨?_, rfl⟩⟩
  simp only [RegUpd.gpr_write, RegUpd.mem_write, BitVec.setWidth_eq, reduceCtorEq, ite_false, h17']
  intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

theorem compress_wp (s : State) (hs : compressLocal.pre s) :
    WP isa Impl.Argon2.AArch64.compress s fun t =>
      compressLocal.post s t ∧ ∀ i, t.gpr (saved i) = s.gpr (saved i) := by
  obtain ⟨hrd, hwr, hout, hx, hy, hxo, hyo⟩ := hs
  obtain ⟨x, ex⟩ : ∃ x, x = s.gpr .x0 := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, y = s.gpr .x1 := ⟨_, rfl⟩
  obtain ⟨out, eo⟩ : ∃ out, out = s.gpr .x2 := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = s.gpr .x3 := ⟨_, rfl⟩
  simp only [← ex, ← ey, ← eo, ← ep] at hrd hwr hout hx hy hxo hyo
  -- Scratch's three blocks: apart from each other, and from the others.
  have sub (d : Nat) (hd : d + 1024 ≤ 4096) : Region.Sub ⟨off p d, 1024⟩ ⟨p, 4096⟩ := Offset.sub_base p hd
  have apart {q : Addr} (h : (⟨q, 1024⟩ : Region).Disjoint ⟨p, 4096⟩) (d : Nat) (hd : d + 1024 ≤ 4096) :
      (⟨q, 1024⟩ : Region).Disjoint ⟨off p d, 1024⟩ := h.sub_right (sub d hd)
  have own (d e : Nat) (hd : d + 1024 ≤ 4096) (he : e + 1024 ≤ 4096) (h : d + 1024 ≤ e ∨ e + 1024 ≤ d) :
      (⟨off p d, 1024⟩ : Region).Disjoint ⟨off p e, 1024⟩ :=
    Offset.disjoint p h (by omega_using [hd]) (by omega_using [he])
  have p0 : off p 0 = p := (off_zero p).symm
  have aw (d : Nat) (hd : d + 1024 ≤ 4096) : Allows s.wr (off p d) := by
    rw [hwr]; exact Allows.of_mem (p := p) (len := 4096) (by simp) rfl hd (by decide)
  have right {rs rs' : List Region} {q : Addr} (h : Allows rs' q) : Allows (rs ++ rs') q := fun d n hd => by
    obtain ⟨r, hr, hc⟩ := h d n hd
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  have ax : Allows (s.rd ++ s.wr) x := by
    rw [hrd]; exact Allows.of_mem (p := x) (len := 1024) (by simp) (off_zero x) (by decide) (by decide)
  have ay : Allows (s.rd ++ s.wr) y := by
    rw [hrd]; exact Allows.of_mem (p := y) (len := 1024) (by simp) (off_zero y) (by decide) (by decide)
  have ao : Allows s.wr out := by
    rw [hwr]; exact Allows.of_mem (p := out) (len := 1024) (by simp) (off_zero out) (by decide) (by decide)
  obtain ⟨old, hold⟩ : ∃ old, old = oldBlock (s.gpr .x4) (blockAt s.mem out) := ⟨_, rfl⟩
  unfold Impl.Argon2.AArch64.compress
  apply WP.seq
  refine (save_ok s (p := p) (by rw [p0, ep]) (aw 1024 (by decide))).mono ?_
  rintro s1 ⟨v1, f1, x1, y1, o1, z1, p1, q1, r1, w1⟩
  apply WP.seq
  -- The block to XOR.
  have hsel : WP isa (.ite (.zero .x .x4) (.block zeros) (.block [])) s1 fun t => ∃ z,
      t.gpr .x27 = z ∧ Allows (s.rd ++ s.wr) z ∧ Src out z ∧ (⟨z, 1024⟩ : Region).Disjoint ⟨off p 0, 1024⟩ ∧
      (∀ w : Fin 128, wd t.mem z w.val = old[w]) ∧ Frame [⟨off p 2048, 1024⟩] s1.mem t.mem ∧
      (∀ r, r ≠ .x27 → t.gpr r = s1.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
    refine WP.ite (decide (s.gpr .x4 = 0)) (by
      simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, q1, Bool.beq_eq_decide_eq]) (fun h => ?_) fun h => ?_
    · have h4 := of_decide_eq_true h
      refine (zeros_ok s1 (p := p) (by rw [p1, p0, ep]) (by rw [w1]; exact aw 2048 (by decide))).mono ?_
      rintro t ⟨t1, t2, t3, t4, t5, t6⟩
      refine ⟨_, t3, right (aw 2048 (by decide)), .inr (apart hout 2048 (by decide)).symm,
        own 2048 0 (by decide) (by decide) (by decide), fun w => ?_, t2, t4, t5.trans r1, t6.trans w1⟩
      rw [t1 _ w.isLt, hold, oldBlock]
      simp only [h4, ite_true, Fin.getElem_fin, Vector.getElem_replicate]
    · have h4 := of_decide_eq_false h
      refine WP.block_nil ⟨out, z1.trans eo.symm, right ao, .inl rfl,
        apart hout 0 (by decide), fun w => ?_, Frame.refl _ _, fun _ _ => rfl, r1, w1⟩
      · rw [frame_wd f1 (apart hout 1024 (by decide)) w.isLt, hold, oldBlock]
        simp only [h4, ite_false]
        exact (blockAt_get _ _ w).symm
  refine hsel.mono ?_
  rintro s2 ⟨z, z2, az, sz, dz, hz, f2, g2, r2, w2⟩
  apply WP.seq
  refine (masks_ok s2).mono ?_
  rintro s3 ⟨mk3, g3, m3, r3, w3⟩
  have r3' : s3.rd = s.rd := r3.trans r2
  have w3' : s3.wr = s.wr := w3.trans w2
  have g3' (r : Reg) (h : r ≠ .x17) (h' : r ≠ .x27) : s3.gpr r = s1.gpr r := (g3 r h).trans (g2 r h')
  have src3 {q : Addr} (hd : (⟨q, 1024⟩ : Region).Disjoint ⟨p, 4096⟩) {w : Nat} (hw : w < 128) : wd s3.mem q w = wd s.mem q w := by
    rw [m3, frame_wd f2 (apart hd 2048 (by decide)) hw, frame_wd f1 (apart hd 1024 (by decide)) hw]
  obtain ⟨R, hR⟩ : ∃ R, R = fun w => wd s3.mem x w ^^^ wd s3.mem y w := ⟨_, rfl⟩
  apply WP.seq
  refine (rows_ok (s := s3) (x := x) (y := y) (p := off p 0) (R := R) (fun w _ => by rw [hR]) (by rw [r3', w3']; exact ax)
    (by rw [r3', w3']; exact ay) (by rw [w3']; exact aw 0 (by decide)) (apart hx 0 (by decide)) (apart hy 0 (by decide))
    ⟨(g3' _ (by decide) (by decide)).trans (x1.trans (ex.symm.trans (off_zero x))),
      (g3' _ (by decide) (by decide)).trans (y1.trans (ey.symm.trans (off_zero y))),
      (g3' _ (by decide) (by decide)).trans (p1.trans (by rw [p0, ← ep]; exact off_zero p)),
      ⟨fun _ _ _ _ => rfl, rfl, rfl, mk3⟩, Filled.start _ _ _ fun w _ => by omega_using []⟩).mono ?_
  intro s4 h4
  apply WP.seq
  refine (back_ok s4).mono ?_
  rintro s5 ⟨b5, g5, m5⟩
  have r5 : s5.rd = s.rd := m5.2.1.trans (h4.rest.2.1.trans r3')
  have w5 : s5.wr = s.wr := m5.2.2.1.trans (h4.rest.2.2.1.trans w3')
  have keep5 {q : Addr} (hd : (⟨q, 1024⟩ : Region).Disjoint ⟨off p 0, 1024⟩) {w : Nat} (hw : w < 128) :
      wd s5.mem q w = wd s3.mem q w := by rw [m5.1]; exact frame_wd h4.filled.frame hd hw
  have mk5 : Vector.Masks s5 := ⟨(congrFun m5.2.2.2 _).trans h4.rest.2.2.2.1, (congrFun m5.2.2.2 _).trans h4.rest.2.2.2.2⟩
  apply WP.seq
  refine (columns_ok (s := s5) (x := x) (y := y) (z := z) (out := out) (p := off p 0) (Q := rowRes R)
    (fun w hw => by rw [m5.1]; exact h4.filled.yes w hw (by omega_using [hw])) (by rw [r5, w5]; exact ax)
    (by rw [r5, w5]; exact ay) (by rw [r5, w5]; exact az) (by rw [r5, w5]; exact right (aw 0 (by decide)))
    (by rw [w5]; exact ao) hxo hyo sz (apart hout 0 (by decide)).symm
    ⟨(b5 _ (by decide)).trans (back h4.hx rfl), (b5 _ (by decide)).trans (back h4.hy rfl),
      (g5 _ (by decide)).trans ((h4.rest.1 _ (by decide) (by decide) (by decide)).trans ((g3 _ (by decide)).trans
        (z2.trans (off_zero z)))),
      (g5 _ (by decide)).trans ((h4.rest.1 _ (by decide) (by decide) (by decide)).trans
        ((g3' _ (by decide) (by decide)).trans (o1.trans (eo.symm.trans (off_zero out))))),
      (b5 _ (by decide)).trans (back h4.hp rfl),
      ⟨fun _ _ _ _ => rfl, rfl, rfl, mk5⟩, Filled.start _ _ _ fun w _ => by omega_using []⟩).mono ?_
  intro s6 h6
  have p6 : s6.gpr .x3 = off p 128 := by rw [h6.hp, p0]
  refine (restore_ok s6 p6 (by rw [h6.rest.2.1, h6.rest.2.2.1, r5, w5]; exact right (aw 1024 (by decide)))).mono ?_
  rintro t ⟨ht, hm⟩
  refine ⟨?_, fun i => ?_⟩
  · show blockAt t.mem (s.gpr .x2) = update (s.gpr .x4)
      (Spec.Argon2.compress (blockAt s.mem (s.gpr .x0)) (blockAt s.mem (s.gpr .x1))) (blockAt s.mem (s.gpr .x2))
    rw [← xor_oldBlock, ← ex, ← ey, ← eo, ← hold]
    apply Vector.ext
    intro i hi
    have hc := compress_word (x := blockAt s.mem x) (y := blockAt s.mem y) (R := R) (Q := rowRes R)
      (fun w => by rw [hR, blockAt_get, blockAt_get]; exact congr (congrArg _ (src3 hx w.isLt)) (src3 hy w.isLt))
      (fun _ _ => rfl) ⟨i, hi⟩
    have ho := h6.filled.yes i hi (by omega_using [])
    have e1 : (blockAt t.mem out)[(⟨i, hi⟩ : Fin 128)] = wd s6.mem out i := by rw [blockAt_get, hm]; rfl
    have e2 := xorBlock_get old (Spec.Argon2.compress (blockAt s.mem x) (blockAt s.mem y)) ⟨i, hi⟩
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [ho, hc, outRes, keep5 (apart hx 0 (by decide)) hi, keep5 (apart hy 0 (by decide)) hi, keep5 dz hi,
      src3 hx hi, src3 hy hi, m3, hz ⟨i, hi⟩, blockAt_get, blockAt_get, BitVec.xor_comm old[(⟨i, hi⟩ : Fin 128)]]
    rfl
  · have hi := i.isLt
    have l : i.val < 128 := by omega_using [hi]
    rw [ht i, frame_wd h6.filled.frame (apart hout 1024 (by decide)).symm l,
      keep5 (own 1024 0 (by decide) (by decide) (by decide)) l, m3,
      frame_wd f2 (own 1024 2048 (by decide) (by decide) (by decide)) l, v1 i]

theorem compress_correct (s : State) (hs : compressLocal.pre s) :
    ∃ tr t, Exec isa Impl.Argon2.AArch64.compress s tr t ∧ abiPreserved s t ∧
      compressLocal.post s t := by
  obtain ⟨tr, t, he, hp, hr⟩ := compress_wp s hs
  refine ⟨tr, t, he, ⟨?_, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, hp⟩
  intro r hr'
  by_cases h : ∃ i, saved i = r
  · obtain ⟨i, rfl⟩ := h; exact hr i
  apply Exec.gpr (c := Impl.Argon2.AArch64.compress) (hn := .inl (by decide +kernel)) _ he
  have hk : Impl.Argon2.AArch64.compress.allInstrs
      (keeps (RegSet.ofList (preserved.filter fun r => decide (¬ ∃ i, saved i = r)))) = true := by
    lit_decide
  intro i hi
  have h := List.all_eq_true.mp (List.all_eq_true.mp (instrs_keeps hk) i hi) r
    (List.mem_filter.mpr ⟨hr', by simpa using h⟩)
  simpa using h

end VG.Proof.Argon2.AArch64
