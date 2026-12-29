module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Vec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the vector code as a function of one lane, which is the same for both instruction sets.

/-!
# SLH-DSA (SHA2) on x86-64: the vector code, one lane at a time

The vector code of a step of the chains is a list of operations (`VOp`), each
a function of one lane's registers and rows (`VOp.sem`). `run_ok` says that
the code computes that function in every lane; what the function is (`step_*`)
is a statement about words only.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word HashValue Block bsig0 bsig1 ssig0 ssig1 ch maj K W)
open VG.Proof.Sha256 (roundKW)

/-! ## The state -/

/-- Lane `j` of row `r` of the rows at `b`. -/
def rowW (V : Vec) (b : Addr) (m : Mem) (r j : Nat) : Word := m.readW (b + BitVec.ofNat 64 (V.at r j)) 32

/-- The registers and memory that the vector code relies on: the rows are
`δ` bytes into the scratch space. -/
structure Rdy (V : Vec) (δ : Nat) (s : State) : Prop where
  hδ : δ < 64
  r8 : s.gpr .r8 = s.gpr .rbx + BitVec.ofNat 64 δ
  r9 : s.gpr .r9 = s.syms Impl.Sha256.X86_64.ShaNi.kName
  scr : InRegions s.wr (s.gpr .rbx) 1632

theorem Rdy.of {V : Vec} {δ : Nat} {s s' : State} (h : Rdy V δ s) (hg : s'.gpr = s.gpr) (hy : s'.syms = s.syms) (hw : s'.wr = s.wr) :
    Rdy V δ s' := ⟨h.hδ, by rw [hg]; exact h.r8, by rw [hg, hy]; exact h.r9, by rw [hg, hw]; exact h.scr⟩

theorem inRegions_sub {rs : List Region} {a : Addr} {n o k : Nat} (h : InRegions rs a n) (ho : o + k ≤ n) (hn : n < 2 ^ 64) :
    InRegions rs (a + BitVec.ofNat 64 o) k := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨r, hr, ?_⟩
  simp only [Region.Contains] at hc ⊢
  rw [Offset.add_sub_comm, Offset.toNat_add_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [ho, hn])]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega_using [hc, ho])

theorem inRegions_rw {s : State} {a : Addr} {n : Nat} (h : InRegions s.wr a n) : InRegions (s.rd ++ s.wr) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

/-- The size of the rows: row 23 has 16 words, also where there are 8 lanes. -/
def _root_.VG.Impl.SlhDsa.X86_64.WotsSha2.Vec.sz (V : Vec) : Nat := 23 * V.rb + 64

theorem rowsLen {V : Vec} (H : Ok V) : V.rb = 16 * V.G ∧ (V.G = 4 ∨ V.G = 2) ∧ V.sz = 23 * V.rb + 64 := ⟨rfl, H.hG, rfl⟩

theorem Rdy.row {V : Vec} (H : Ok V) {δ : Nat} {s : State} (h : Rdy V δ s) {r j k : Nat} (hr : V.rb * r + 4 * j + k ≤ V.sz) :
    InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 (V.at r j)) k := by
  have := rowsLen H; have := h.hδ
  rw [h.r8, Offset.add_add]
  exact inRegions_sub h.scr (by unfold Vec.at; omega) (by decide)

/-- Everything but the vector registers, the flags and the rows. -/
structure Same (V : Vec) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  frame : Frame [⟨s.gpr .r8, V.sz⟩] s.mem s'.mem

theorem Same.refl (V : Vec) (s : State) : Same V s s := ⟨rfl, rfl, rfl, rfl, Frame.refl _ _⟩

theorem Same.trans {V : Vec} {s s' s'' : State} (h : Same V s s') (h' : Same V s' s'') : Same V s s'' :=
  ⟨h'.gpr.trans h.gpr, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.syms.trans h.syms,
    h.frame.trans (by have := h'.frame; rwa [h.gpr] at this)⟩

theorem Rdy.same {V : Vec} {δ : Nat} {s s' : State} (h : Rdy V δ s) (e : Same V s s') : Rdy V δ s' := h.of e.gpr e.syms e.wr

/-! ## One lane -/

/-- A lane: its doubleword of each register and row. -/
structure Lane where
  x : XReg → Word
  m : Nat → Word

def upd {α : Type} [DecidableEq α] (f : α → Word) (a : α) (v : Word) : α → Word := fun b => if b = a then v else f b

/-- What the lanes share: the words of row 23, and the hash value after
`PK.seed`'s block. -/
structure Env where
  sh : Nat → Word
  mid : Nat → Word

inductive VOp where
  | load (d : XReg) (r : Nat)
  | store (r : Nat) (x : XReg)
  | shared (d : XReg) (u : Nat)
  | midw (d : XReg) (k : Nat)
  | loadw (d : XReg) (r : Nat)
  | storew (r : Nat) (x : XReg)
  | add (d a b : XReg)
  | xor (d a b : XReg)
  | and (d a b : XReg)
  | or (d a b : XReg)
  | shl (d a : XReg)
  | shr (d a : XReg)
  | sar (d a : XReg)
  | bsig0 (d a : XReg)
  | bsig1 (d a : XReg)
  | ssig0 (d a : XReg)
  | ssig1 (d a : XReg)
  | ch (d e f g : XReg)
  | maj (d a b c : XReg)

/-- The code of an operation in the eight rounds from `8 j` on: `loadw` and
`storew` count a row from the half of those rounds. -/
def VOp.code (V : Vec) (j : Nat) : VOp → List Instr
  | .load d r => [V.load d (V.row r)]
  | .store r x => [V.store (V.row r) x]
  | .shared d u => [V.bcst d (V.shared u)]
  | .midw d k => [V.bcst d (Impl.SlhDsa.X86_64.WotsSha2.mid k)]
  | .loadw d r => [V.load d (V.wrow (r + 8 * j))]
  | .storew r x => [V.store (V.wrow (r + 8 * j)) x]
  | .add d a b => [V.add d a b]
  | .xor d a b => [V.xor d a b]
  | .and d a b => [V.and d a b]
  | .or d a b => [V.or d a b]
  | .shl d a => [V.shl d a 16]
  | .shr d a => [V.shr d a 16]
  | .sar d a => [V.sar d a 31]
  | .bsig0 d a => V.bsig0 d a
  | .bsig1 d a => V.bsig1 d a
  | .ssig0 d a => V.ssig0 d a
  | .ssig1 d a => V.ssig1 d a
  | .ch d e f g => V.ch d e f g
  | .maj d a b c => V.maj d a b c

/-- What an operation does to a lane. -/
def VOp.sem (E : Env) (L : Lane) : VOp → Lane
  | .load d r | .loadw d r => ⟨upd L.x d (L.m r), L.m⟩
  | .store r x | .storew r x => ⟨L.x, upd L.m r (L.x x)⟩
  | .shared d u => ⟨upd L.x d (E.sh u), L.m⟩
  | .midw d k => ⟨upd L.x d (E.mid k), L.m⟩
  | .add d a b => ⟨upd L.x d (L.x a + L.x b), L.m⟩
  | .xor d a b => ⟨upd L.x d (L.x a ^^^ L.x b), L.m⟩
  | .and d a b => ⟨upd L.x d (L.x a &&& L.x b), L.m⟩
  | .or d a b => ⟨upd L.x d (L.x a ||| L.x b), L.m⟩
  | .shl d a => ⟨upd L.x d (L.x a <<< 16), L.m⟩
  | .shr d a => ⟨upd L.x d (L.x a >>> 16), L.m⟩
  | .sar d a => ⟨upd L.x d ((L.x a).sshiftRight 31), L.m⟩
  | .bsig0 d a => ⟨upd L.x d (Spec.Sha256.bsig0 (L.x a)), L.m⟩
  | .bsig1 d a => ⟨upd L.x d (Spec.Sha256.bsig1 (L.x a)), L.m⟩
  | .ssig0 d a => ⟨upd L.x d (Spec.Sha256.ssig0 (L.x a)), L.m⟩
  | .ssig1 d a => ⟨upd L.x d (Spec.Sha256.ssig1 (L.x a)), L.m⟩
  | .ch d e f g => ⟨upd L.x d (Spec.Sha256.ch (L.x e) (L.x f) (L.x g)), L.m⟩
  | .maj d a b c => ⟨upd L.x d (Spec.Sha256.maj (L.x a) (L.x b) (L.x c)), L.m⟩

/-- The registers are not the temporaries, and the rows and words exist. -/
def VOp.Wf : VOp → Prop
  | .load d r => Nt d ∧ r < 23
  | .store r x => Nt x ∧ r < 23
  | .loadw d r => Nt d ∧ r < 16
  | .storew r x => Nt x ∧ r < 16
  | .shared d u => Nt d ∧ u < 16
  | .midw d k => Nt d ∧ k < 8
  | .add d a b | .xor d a b | .and d a b | .or d a b => Nt d ∧ Nt a ∧ Nt b
  | .shl d a | .shr d a | .sar d a | .bsig0 d a | .bsig1 d a | .ssig0 d a | .ssig1 d a => Nt d ∧ Nt a
  | .ch d e f g | .maj d e f g => (Nt d ∧ Nt e ∧ Nt f ∧ Nt g) ∧ d ≠ f ∧ d ≠ g

/-- An operation that does not use the halves of the rows. -/
def VOp.abs : VOp → Bool
  | .loadw .. | .storew .. => false
  | _ => true

/-- The halves of the rows in the eight rounds from `8 j` on. -/
def Half (V : Vec) (j : Nat) (s : State) : Prop :=
  s.gpr .rcx = BitVec.ofNat 64 (8 * V.rb * (j % 2)) ∧ s.gpr .rdx = BitVec.ofNat 64 (8 * V.rb * ((j + 1) % 2))

instance (o : VOp) : Decidable o.Wf := by cases o <;> (simp only [VOp.Wf]; infer_instance)

def sem (E : Env) (os : List VOp) (L : Lane) : Lane := os.foldl (VOp.sem E) L

theorem sem_append (E : Env) (os os' : List VOp) (L : Lane) : sem E (os ++ os') L = sem E os' (sem E os L) :=
  List.foldl_append ..

/-- The lanes are `L`, and the shared words are `E`. -/
structure St (V : Vec) (E : Env) (δ : Nat) (s : State) (L : Nat → Lane) : Prop extends Rdy V δ s where
  x : ∀ r, Nt r → ∀ j < 4 * V.G, s.zdword r j = (L j).x r
  m : ∀ r < 23, ∀ j < 4 * V.G, rowW V (s.gpr .r8) s.mem r j = (L j).m r
  sh : ∀ u < 16, rowW V (s.gpr .r8) s.mem 23 u = E.sh u
  mid : ∀ k < 8, s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 (1600 + 4 * k)) 32 = E.mid k

theorem St.reg {V : Vec} {E : Env} {δ : Nat} {s s' : State} {L : Nat → Lane} (h : St V E δ s L) {d : XReg} {f g : Nat → Word}
    (u : VU (4 * V.G) s s' d f) (e : ∀ j < 4 * V.G, f j = g j) :
    Same V s s' ∧ St V E δ s' fun j => ⟨upd (L j).x d (g j), (L j).m⟩ := by
  refine ⟨⟨u.gpr, u.rd, u.wr, u.syms, by rw [u.mem]; exact Frame.refl _ _⟩, h.toRdy.of u.gpr u.syms u.wr, fun r hr j hj => ?_,
    by rw [u.gpr, u.mem]; exact h.m, by rw [u.gpr, u.mem]; exact h.sh, by rw [u.gpr, u.mem]; exact h.mid⟩
  by_cases c : r = d
  · subst c; rw [u.val j hj, e j hj]; exact (ite_eq_left rfl).symm
  · rw [u.other r c hr.1 hr.2 j hj, h.x r hr j hj]; exact (ite_eq_right c).symm

theorem row_ea (V : Vec) (s : State) (r : Nat) : s.ea (V.row r) = s.gpr .r8 + BitVec.ofNat 64 (V.at r 0) := at_off ..

theorem row_lane (V : Vec) (b : Addr) (r j : Nat) :
    b + BitVec.ofNat 64 (V.at r 0) + BitVec.ofNat 64 (4 * j) = b + BitVec.ofNat 64 (V.at r j) := by
  rw [Offset.add_add]; exact congrArg _ (congrArg _ (by unfold Vec.at; omega_using []))

/-- Row `r`, counted from the half of the eight rounds. -/
theorem wrow_ea {V : Vec} (H : Ok V) {j : Nat} {s : State} (h : Half V j s) {r : Nat} (hr : r < 16) :
    s.ea (V.wrow (r + 8 * j)) = s.gpr .r8 + BitVec.ofNat 64 (V.at r 0) := by
  have e : BitVec.ofInt 64 ((V.rb * ((r + 8 * j) % 8) : Nat) : Int) = BitVec.ofNat 64 (V.rb * ((r + 8 * j) % 8)) := BitVec.ofInt_natCast ..
  have hb : V.rb = 64 ∨ V.rb = 32 := by have := rowsLen H; omega_using [this]
  by_cases c : (r + 8 * j) % 16 < 8
  · simp only [State.ea, Vec.wrow, ite_eq_left c, h.1, e, BitVec.mul_one]
    rw [Offset.add_add]
    refine congrArg _ (congrArg _ ?_)
    unfold Vec.at; rcases hb with hb | hb <;> rw [hb] <;> omega_using [c, hr]
  · simp only [State.ea, Vec.wrow, ite_eq_right c, h.2, e, BitVec.mul_one]
    rw [Offset.add_add]
    refine congrArg _ (congrArg _ ?_)
    unfold Vec.at; rcases hb with hb | hb <;> rw [hb] <;> omega_using [c, hr]

theorem St.store {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane} (h : St V E δ s L) {r : Nat} (hr : r < 23)
    {x : XReg} (hx : Nt x) {o : MemOp} (ho : s.ea o = s.gpr .r8 + BitVec.ofNat 64 (V.at r 0)) :
    WP isa (.block [V.store o x]) s fun s' => Same V s s' ∧ St V E δ s' fun j => ⟨(L j).x, upd (L j).m r ((L j).x x)⟩ := by
  have hb := rowsLen H
  have hG : V.at r 0 + V.rb ≤ 23 * V.rb := by
    have := Nat.mul_le_mul_left V.rb (show r + 1 ≤ 23 by omega_using [hr])
    unfold Vec.at; rw [Nat.mul_add] at this; omega_using [this]
  refine WP.mono (H.store ho (h.row H (by unfold Vec.at at hG; omega_using [hG, hb]))) fun s' ⟨u, hf, hv⟩ => ?_
  have hd := h.hδ
  have hf' : Frame [⟨s.gpr .r8, V.sz⟩] s.mem s'.mem := hf.sub fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega_using [hG, hb])⟩
  -- a doubleword outside the row
  have keep : ∀ o, o + 4 ≤ 4096 → (V.at r 0 + V.rb ≤ o ∨ o + 4 ≤ V.at r 0) →
      s'.mem.readW (s.gpr .r8 + BitVec.ofNat 64 o) 32 = s.mem.readW (s.gpr .r8 + BitVec.ofNat 64 o) 32 := fun o ho hs =>
    Mem.readW_congr fun i hi => hf _ fun q hq => by
      rw [List.mem_singleton.mp hq]
      intro hc
      exact Offset.sep (s.gpr .r8) (d := V.at r 0) (n := V.rb) (e := o) (k := 4) (by omega_using [hs]) (by omega_using [hG, hb])
        (by omega_using [ho]) _ (by simp only [Region.Contains] at hc; exact hc) (by
          rw [Mem.sub_ofNat_toNat _ (by omega_using [hi])]; exact hi)
  refine ⟨⟨u.gpr, u.rd, u.wr, u.syms, hf'⟩, h.toRdy.of u.gpr u.syms u.wr, fun q hq j hj => by rw [u.vec q j hj]; exact h.x q hq j hj,
    fun q hq j hj => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [u.gpr]
    show _ = if q = r then _ else _
    by_cases c : q = r
    · subst c; rw [ite_eq_left rfl, ← h.x x hx j hj, ← hv j hj, row_lane]; rfl
    · rw [ite_eq_right c, ← h.m q hq j hj]
      have hq' : V.at q j + 4 ≤ V.rb * (q + 1) := by unfold Vec.at; rw [Nat.mul_add]; omega_using [hj, hb]
      have := Nat.mul_le_mul_left V.rb (show q + 1 ≤ 23 by omega_using [hq])
      refine keep _ (by omega_using [this, hq', hb]) ?_
      rcases Nat.lt_or_gt_of_ne c with c | c
      · have := Nat.mul_le_mul_left V.rb (show q + 1 ≤ r from c)
        exact Or.inr (by unfold Vec.at at hq' ⊢; omega_using [this, hq'])
      · have := Nat.mul_le_mul_left V.rb (show r + 1 ≤ q from c)
        exact Or.inl (by unfold Vec.at; rw [Nat.mul_add] at this; omega_using [this])
  · rw [u.gpr, ← h.sh k hk]
    exact keep _ (by unfold Vec.at; omega_using [hk, hb]) (Or.inl (by unfold Vec.at at hG ⊢; omega_using [hG]))
  · rw [u.gpr, ← h.mid k hk]
    have e : s.gpr .rbx + BitVec.ofNat 64 (1600 + 4 * k) = s.gpr .r8 + BitVec.ofNat 64 (1600 + 4 * k - δ) := by
      rw [h.r8, Offset.add_add]; exact congrArg _ (congrArg _ (by omega_using [hd]))
    rw [e]; exact keep _ (by omega_using [hk]) (Or.inl (by omega_using [hG, hb, hd]))

theorem op_ok {V : Vec} (H : Ok V) {E : Env} {δ : Nat} {s : State} {L : Nat → Lane} (h : St V E δ s L) {o : VOp} (w : o.Wf)
    {n : Nat} (hk : Half V n s ∨ o.abs = true) : WP isa (.block (o.code V n)) s fun s' => Same V s s' ∧ St V E δ s' fun j => o.sem E (L j) := by
  have hb := rowsLen H
  cases o with
  | load d r =>
    have hr := Nat.mul_le_mul_left V.rb (show r + 1 ≤ 23 by omega_using [w.2])
    rw [Nat.mul_add] at hr
    exact WP.mono (H.load (row_ea V s r) (inRegions_rw (h.row H (by omega_using [hr, hb])))) fun s' u =>
      h.reg u fun j hj => by rw [row_lane]; exact h.m r w.2 j hj
  | store r x => exact h.store H w.2 w.1 (row_ea V s r)
  | loadw d r =>
    have hr := Nat.mul_le_mul_left V.rb (show r + 1 ≤ 23 by omega_using [w.2])
    rw [Nat.mul_add] at hr
    have hh := hk.resolve_right Bool.false_ne_true
    exact WP.mono (H.load (wrow_ea H hh w.2) (inRegions_rw (h.row H (by omega_using [hr, hb])))) fun s' u =>
      h.reg u fun j hj => by rw [row_lane]; exact h.m r (by omega_using [w.2]) j hj
  | storew r x => exact h.store H (by omega_using [w.2]) w.1 (wrow_ea H (hk.resolve_right Bool.false_ne_true) w.2)
  | shared d k =>
    exact WP.mono (H.bcst (at_off ..) (inRegions_rw (h.row H (by omega_using [w.2, hb])))) fun s' u => h.reg u fun j _ => h.sh k w.2
  | midw d k =>
    exact WP.mono (H.bcst (at_off ..) (inRegions_rw (inRegions_sub h.scr (by omega_using [w.2]) (by decide)))) fun s' u =>
      h.reg u fun j _ => h.mid k w.2
  | add d a b => exact WP.mono H.add fun s' u => h.reg u fun j hj => by rw [h.x a w.2.1 j hj, h.x b w.2.2 j hj]
  | xor d a b => exact WP.mono H.xor fun s' u => h.reg u fun j hj => by rw [h.x a w.2.1 j hj, h.x b w.2.2 j hj]
  | and d a b => exact WP.mono H.and fun s' u => h.reg u fun j hj => by rw [h.x a w.2.1 j hj, h.x b w.2.2 j hj]
  | or d a b => exact WP.mono H.or fun s' u => h.reg u fun j hj => by rw [h.x a w.2.1 j hj, h.x b w.2.2 j hj]
  | shl d a => exact WP.mono H.shl fun s' u => h.reg u fun j hj => by rw [h.x a w.2 j hj]
  | shr d a => exact WP.mono H.shr fun s' u => h.reg u fun j hj => by rw [h.x a w.2 j hj]
  | sar d a => exact WP.mono H.sar fun s' u => h.reg u fun j hj => by rw [h.x a w.2 j hj]
  | bsig0 d a => exact WP.mono (H.bsig0 w.1 w.2) fun s' u => h.reg u fun j hj => by rw [h.x a w.2 j hj]
  | bsig1 d a => exact WP.mono (H.bsig1 w.1 w.2) fun s' u => h.reg u fun j hj => by rw [h.x a w.2 j hj]
  | ssig0 d a => exact WP.mono (H.ssig0 w.1 w.2) fun s' u => h.reg u fun j hj => by rw [h.x a w.2 j hj]
  | ssig1 d a => exact WP.mono (H.ssig1 w.1 w.2) fun s' u => h.reg u fun j hj => by rw [h.x a w.2 j hj]
  | ch d e f g =>
    obtain ⟨⟨hd, he, hf, hg⟩, h₁, h₂⟩ := w
    exact WP.mono (H.ch hd he hf hg h₁ h₂) fun s' u => h.reg u fun j hj => by rw [h.x e he j hj, h.x f hf j hj, h.x g hg j hj]
  | maj d e f g =>
    obtain ⟨⟨hd, he, hf, hg⟩, h₁, h₂⟩ := w
    exact WP.mono (H.maj hd he hf hg h₁ h₂) fun s' u => h.reg u fun j hj => by rw [h.x e he j hj, h.x f hf j hj, h.x g hg j hj]

/-- The code of a list of operations computes them in every lane. -/
theorem run_ok {V : Vec} (H : Ok V) {E : Env} {δ n : Nat} (os : List VOp) :
    ∀ {s : State} {L : Nat → Lane}, St V E δ s L → (∀ o ∈ os, o.Wf) → (Half V n s ∨ os.all VOp.abs = true) →
      WP isa (.block (os.flatMap (VOp.code V n))) s fun s' => Same V s s' ∧ St V E δ s' fun j => sem E os (L j) := by
  induction os with
  | nil => exact fun h _ _ => WP.block_nil ⟨Same.refl _ _, h⟩
  | cons o os ih =>
    intro s L h w hk
    rw [List.all_cons, Bool.and_eq_true] at hk
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (op_ok H h (w o (List.mem_cons_self ..)) (hk.imp id And.left)) fun s₁ ⟨e₁, h₁⟩ => ?_
    exact WP.mono (ih h₁ (fun o ho => w o (List.mem_cons_of_mem _ ho)) (hk.imp
      (fun k => ⟨by rw [e₁.gpr]; exact k.1, by rw [e₁.gpr]; exact k.2⟩) And.right)) fun s₂ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, h₂⟩

end VG.Proof.SlhDsa.X86_64.WotsSha2
