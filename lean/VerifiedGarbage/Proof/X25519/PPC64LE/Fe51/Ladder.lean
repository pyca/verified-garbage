module
-- separate module: the five-limb field's proof is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Proof.X25519.PPC64LE.Fe51.Ops
public import VerifiedGarbage.Proof.X25519.Ladder
public import VerifiedGarbage.Proof.X25519.PPC64LE.Bits
public import VerifiedGarbage.Proof.X25519.Chain250
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.X25519.Invert
import VerifiedGarbage.Proof.X25519.PPC64LE.Cswap
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega

/-!
# X25519 on PPC64LE, five 51-bit limbs: the ladder and the inversion

The elements are sixteen slots of 40 bytes (`isSlot`), each reduced, with the
element `v q` at `q` for the slots `qs` known (`SlotsOk`); a field operation
adds its result to them (`Cur.op`). An iteration (`step_ok`) is RFC 7748's
(`Spec.X25519.ladderStep`), whose swap of the two points the code takes as a
selection in `AA` and `BB` (`ladder_vals`): the other products are the same
for the two orders. The inversion is ref10's chain (`invert_ok`).
-/

@[expose] public section

namespace VG.Proof.X25519.PPC64LE.Fe51

open VG VG.PPC64LE VG.Impl.X25519.PPC64LE.Fe51
open VG.Spec.X25519 (P Fe a24 Ladder ladderStep)
open VG.Proof.X25519 (toFe ladderAfter ladderAfter_step ladderAfter_swap_le ladderStep_eq bit bit_le)

/-! ## Slots -/

/-- The area of the elements: sixteen of 40 bytes. -/
abbrev FB (b : Addr) : Region := ⟨b + BitVec.ofNat 64 1088, 640⟩

/-- The offset of an element. -/
def isSlot (o : Nat) : Bool := decide (1088 ≤ o ∧ o < 1728 ∧ (o - 1088) % 40 = 0)

theorem isSlot_le {o : Nat} (h : isSlot o = true) : 1088 ≤ o ∧ o + 40 ≤ 1728 ∧ o % 4 = 0 := by
  simp only [isSlot, decide_eq_true_eq] at h
  omega_using [h]

theorem isSlot_sep {o q : Nat} (ho : isSlot o = true) (hq : isSlot q = true) (hqo : q ≠ o) :
    q + 40 ≤ o ∨ o + 40 ≤ q := by
  simp only [isSlot, decide_eq_true_eq] at ho hq
  omega_using [ho, hq, hqo]

/-- The slots `qs` hold the reduced elements `v`. -/
def SlotsOk (m : Mem) (B : Addr) (qs : List Nat) (v : Nat → Fe) : Prop :=
  ∀ q ∈ qs, isSlot q = true ∧ Tight m B q ∧ FS m B q = v q

theorem SlotsOk.mono {m : Mem} {B : Addr} {qs qs' : List Nat} {v : Nat → Fe} (h : SlotsOk m B qs v)
    (hs : ∀ q ∈ qs', q ∈ qs) : SlotsOk m B qs' v := fun q hq => h q (hs q hq)

theorem SlotsOk.congr {m : Mem} {B : Addr} {qs : List Nat} {v w : Nat → Fe} (h : SlotsOk m B qs v)
    (hv : ∀ q ∈ qs, v q = w q) : SlotsOk m B qs w := fun q hq => by rw [← hv q hq]; exact h q hq

/-- `v` with `x` at `o`. -/
def upd (v : Nat → Fe) (o : Nat) (x : Fe) (q : Nat) : Fe := if q = o then x else v q

theorem upd_self (v : Nat → Fe) (o : Nat) (x : Fe) : upd v o x o = x := by simp [upd]

theorem upd_of_ne (v : Nat → Fe) {o q : Nat} (x : Fe) (h : q ≠ o) : upd v o x q = v q := by simp [upd, h]

section
variable {b : Addr}

/-- The limbs of a slot other than the one a frame writes. -/
theorem slot_keep {o q : Nat} (ho : isSlot o = true) (hq : isSlot q = true) (hqo : q ≠ o) {m m' : Mem}
    (hf : Frame [⟨b + BitVec.ofNat 64 o, 40⟩] m m') : ∀ k < 5, lw m' b q k = lw m b q k := fun k hk => by
  have h1 := isSlot_le ho; have h2 := isSlot_le hq; have h3 := isSlot_sep ho hq hqo
  exact dw_frame hf fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (by omega_using [h3, hk]) (by omega_using [h2, hk]) (by omega_using [h1])

/-- The slots after a write of `o`. -/
theorem SlotsOk.write {o : Nat} {qs : List Nat} {v : Nat → Fe} {m m' : Mem} {x : Fe}
    (ho : isSlot o = true) (hS : SlotsOk m b qs v) (hf : Frame [⟨b + BitVec.ofNat 64 o, 40⟩] m m')
    (ht : Tight m' b o) (hx : FS m' b o = x) : SlotsOk m' b (o :: qs) (upd v o x) := fun q hq => by
  by_cases hqo : q = o
  · subst hqo; exact ⟨ho, ht, by rw [upd_self]; exact hx⟩
  · obtain ⟨h1, h2, h3⟩ := hS q ((List.mem_cons.mp hq).resolve_left hqo)
    have e := slot_keep ho h1 hqo hf
    refine ⟨h1, fun k hk => by rw [e k hk]; exact h2 k hk, ?_⟩
    rw [upd_of_ne _ _ hqo, ← h3, FS, FS, V5, V5, val5_congr e]

theorem frame_FB {o : Nat} (ho : isSlot o = true) {m m' : Mem}
    (hf : Frame [⟨b + BitVec.ofNat 64 o, 40⟩] m m') : Frame [FB b] m m' := by
  have h := isSlot_le ho
  refine hf.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
  rw [List.mem_singleton.mp hr]
  exact Offset.sub _ (by omega_using [h]) (by omega_using [h])

/-! ## Between field operations -/

/-- The registers the code changes: all but the pointers to `out` (`r3`) and
the working space (`r6`). -/
abbrev work : List Reg :=
  [.r0, .r4, .r5, .r7, .r8, .r9, .r10, .r11, .r12, .r14, .r15, .r16, .r17, .r18, .r19, .r20, .r21, .r22,
    .r23, .r24, .r25, .r26, .r27, .r28, .r29, .r30, .r31]

/-- `s'` is `s` but for the registers `work` and the elements. -/
structure Stp (b : Addr) (s s' : State) : Prop where
  rest : Rest work s s'
  frame : Frame [FB b] s.mem s'.mem

theorem Stp.refl (b : Addr) (s : State) : Stp b s s := ⟨Rest.refl _ _, Frame.refl _ _⟩

theorem Stp.trans {b : Addr} {s₁ s₂ s₃ : State} (h₁ : Stp b s₁ s₂) (h₂ : Stp b s₂ s₃) : Stp b s₁ s₃ :=
  ⟨h₁.rest.trans h₂.rest, h₁.frame.trans h₂.frame⟩

theorem Stp.of_rest {b : Addr} {s s' : State} {ws : List Reg} (hr : Rest ws s s')
    (hws : ∀ r ∈ ws, r ∈ work) (hm : s'.mem = s.mem) : Stp b s s' :=
  ⟨hr.mono hws, by rw [hm]; exact Frame.refl _ _⟩

/-- Between field operations, from `s0`: `r0` and `r12` hold `a` and `c`,
and the slots `qs` the elements `v`. -/
structure Cur (b : Addr) (s0 : State) (a c : BitVec 64) (qs : List Nat) (v : Nat → Fe) (s : State) :
    Prop where
  ctx : Ctx b s
  stp : Stp b s0 s
  r0 : s.gpr .r0 = a
  r12 : s.gpr .r12 = c
  slots : SlotsOk s.mem b qs v

variable {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe}

theorem Cur.congr {qs' : List Nat} {w : Nat → Fe} {s : State} (h : Cur b s0 a c qs v s)
    (hq : ∀ q ∈ qs', q ∈ qs) (hv : ∀ q ∈ qs', v q = w q) : Cur b s0 a c qs' w s :=
  ⟨h.ctx, h.stp, h.r0, h.r12, (h.slots.mono hq).congr hv⟩

/-- A field operation storing `x` at `o`. -/
theorem Cur.op {code : List Instr} {o : Nat} {x : Fe} {s : State} (h : Cur b s0 a c qs v s)
    (ho : isSlot o = true) (hw : WP isa (.block code) s (OpPost b o x s)) :
    WP isa (.block code) s fun s' => Cur b s0 a c (o :: qs) (upd v o x) s' ∧ LoOk b o s' :=
  WP.mono hw fun _ ⟨hr, hf, ht, hx, hl⟩ =>
    ⟨⟨h.ctx.of_rest hr (by decide), h.stp.trans ⟨hr.mono (by decide), frame_FB ho hf⟩,
      by rw [hr.gpr _ (by decide), h.r0], by rw [hr.gpr _ (by decide), h.r12],
      h.slots.write ho hf ht hx⟩, hl⟩

end

/-! ## The operations on slots -/

section
variable {b : Addr} {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe}

theorem Cur.mul {o x y : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true) (hx : x ∈ qs)
    (hy : y ∈ qs) :
    WP isa (.block (mul o x y)) s fun s' => Cur b s0 a c (o :: qs) (upd v o (v x * v y)) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  obtain ⟨sy, ty, fy⟩ := h.slots y hy
  have lo := isSlot_le ho; have lx := isSlot_le sx; have ly := isSlot_le sy
  have := mul_ok (b := b) (o := o) (x := x) (y := y) (by omega_using [lo]) lo.2.2 (by omega_using [lx]) lx.2.2
    (by omega_using [ly]) ly.2.2 h.ctx tx ty
  rw [fx, fy] at this
  exact h.op ho this

theorem Cur.sqr {o x : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true) (hx : x ∈ qs) :
    WP isa (.block (sqr o x)) s fun s' => Cur b s0 a c (o :: qs) (upd v o (v x * v x)) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  have lo := isSlot_le ho; have lx := isSlot_le sx
  have := sqr_ok (b := b) (o := o) (x := x) (by omega_using [lo]) lo.2.2 (by omega_using [lx]) lx.2.2 h.ctx tx
  rw [fx] at this
  exact h.op ho this

theorem Cur.sqrL {o x : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true) (hx : x ∈ qs)
    (hl : LoOk b x s) :
    WP isa (.block (sqrL o)) s fun s' => Cur b s0 a c (o :: qs) (upd v o (v x * v x)) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  have lo := isSlot_le ho
  have := sqrL_ok (b := b) (o := o) (x := x) (by omega_using [lo]) lo.2.2 h.ctx tx hl
  rw [fx] at this
  exact h.op ho this

theorem Cur.mulDS {o x y z w : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true)
    (hx : x ∈ qs) (hy : y ∈ qs) (hz : z ∈ qs) (hw : w ∈ qs) :
    WP isa (.block (mulDS o x y z w)) s fun s' =>
      Cur b s0 a c (o :: qs) (upd v o ((v x - v y) * (v z + v w))) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  obtain ⟨sy, ty, fy⟩ := h.slots y hy
  obtain ⟨sz, tz, fz⟩ := h.slots z hz
  obtain ⟨sw, tw, fw⟩ := h.slots w hw
  have lo := isSlot_le ho; have lx := isSlot_le sx; have ly := isSlot_le sy
  have lz := isSlot_le sz; have lw' := isSlot_le sw
  have := mulDS_ok (b := b) (o := o) (a := x) (c := y) (e := z) (d := w) (by omega_using [lo]) lo.2.2
    (by omega_using [lx]) lx.2.2 (by omega_using [ly]) ly.2.2 (by omega_using [lz]) lz.2.2
    (by omega_using [lw']) lw'.2.2 h.ctx tx ty tz tw
  rw [fx, fy, fz, fw] at this
  exact h.op ho this

theorem Cur.mulSub {o x y z : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true)
    (hx : x ∈ qs) (hy : y ∈ qs) (hz : z ∈ qs) :
    WP isa (.block (mulSub o x y z)) s fun s' =>
      Cur b s0 a c (o :: qs) (upd v o ((v x - v y) * v z)) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  obtain ⟨sy, ty, fy⟩ := h.slots y hy
  obtain ⟨sz, tz, fz⟩ := h.slots z hz
  have lo := isSlot_le ho; have lx := isSlot_le sx; have ly := isSlot_le sy; have lz := isSlot_le sz
  have := mulSub_ok (b := b) (o := o) (a := x) (c := y) (e := z) (by omega_using [lo]) lo.2.2
    (by omega_using [lx]) lx.2.2 (by omega_using [ly]) ly.2.2 (by omega_using [lz]) lz.2.2 h.ctx tx ty tz
  rw [fx, fy, fz] at this
  exact h.op ho this

theorem Cur.sqrAdd {o x y : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true)
    (hx : x ∈ qs) (hy : y ∈ qs) :
    WP isa (.block (sqrAdd o x y)) s fun s' =>
      Cur b s0 a c (o :: qs) (upd v o ((v x + v y) * (v x + v y))) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  obtain ⟨sy, ty, fy⟩ := h.slots y hy
  have lo := isSlot_le ho; have lx := isSlot_le sx; have ly := isSlot_le sy
  have := sqrAdd_ok (b := b) (o := o) (a := x) (c := y) (by omega_using [lo]) lo.2.2
    (by omega_using [lx]) lx.2.2 (by omega_using [ly]) ly.2.2 h.ctx tx ty
  rw [fx, fy] at this
  exact h.op ho this

theorem Cur.sqrSub {o x y : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true)
    (hx : x ∈ qs) (hy : y ∈ qs) :
    WP isa (.block (sqrSub o x y)) s fun s' =>
      Cur b s0 a c (o :: qs) (upd v o ((v x - v y) * (v x - v y))) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  obtain ⟨sy, ty, fy⟩ := h.slots y hy
  have lo := isSlot_le ho; have lx := isSlot_le sx; have ly := isSlot_le sy
  have := sqrSub_ok (b := b) (o := o) (a := x) (c := y) (by omega_using [lo]) lo.2.2
    (by omega_using [lx]) lx.2.2 (by omega_using [ly]) ly.2.2 h.ctx tx ty
  rw [fx, fy] at this
  exact h.op ho this

theorem Cur.addA24 {o x y : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true)
    (hx : x ∈ qs) (hy : y ∈ qs) :
    WP isa (.block (addA24 o x y)) s fun s' =>
      Cur b s0 a c (o :: qs) (upd v o (v x + a24 * (v x - v y))) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  obtain ⟨sy, ty, fy⟩ := h.slots y hy
  have lo := isSlot_le ho; have lx := isSlot_le sx; have ly := isSlot_le sy
  have := addA24_ok (b := b) (o := o) (a := x) (c := y) (by omega_using [lo]) lo.2.2
    (by omega_using [lx]) lx.2.2 (by omega_using [ly]) ly.2.2 h.ctx tx ty
  rw [fx, fy] at this
  exact h.op ho this

theorem Cur.sqrSel (sub : Bool) {o x y z w sw : Nat} {s : State}
    (h : Cur b s0 (BitVec.ofNat 64 sw) c qs v s) (hsw : sw ≤ 1) (ho : isSlot o = true)
    (hx : x ∈ qs) (hy : y ∈ qs) (hz : z ∈ qs) (hw : w ∈ qs) :
    WP isa (.block (sqrSel o sub x y z w)) s fun s' =>
      Cur b s0 (BitVec.ofNat 64 sw) c (o :: qs) (upd v o
        (let t := VG.Proof.X25519.sel sw (if sub then v x - v y else v x + v y)
          (if sub then v z - v w else v z + v w)
        t * t)) s' ∧ LoOk b o s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  obtain ⟨sy, ty, fy⟩ := h.slots y hy
  obtain ⟨sz, tz, fz⟩ := h.slots z hz
  obtain ⟨sw', tw, fw⟩ := h.slots w hw
  have lo := isSlot_le ho; have lx := isSlot_le sx; have ly := isSlot_le sy
  have lz := isSlot_le sz; have lw' := isSlot_le sw'
  have := sqrSel_ok (b := b) sub (o := o) (a := x) (c := y) (e := z) (d := w) (by omega_using [lo]) lo.2.2
    (by omega_using [lx]) lx.2.2 (by omega_using [ly]) ly.2.2 (by omega_using [lz]) lz.2.2
    (by omega_using [lw']) lw'.2.2 h.ctx hsw h.r0 tx ty tz tw
  rw [fx, fy, fz, fw] at this
  exact h.op ho this

end

/-! ## One iteration -/

/-- The slots the ladder's state lives in. -/
def LQ : List Nat := [X1, X2, Z2, X3, Z3]

/-- The elements of the ladder's state `st`, and `x1`. -/
def ladV (x1 : Fe) (st : Ladder) (q : Nat) : Fe :=
  if q = X1 then x1 else if q = X2 then st.x2 else if q = Z2 then st.z2 else if q = X3 then st.x3
  else st.z3

theorem fe_add_comm (x y : Fe) : x + y = y + x := Fin.ext (by rw [Fin.val_add, Fin.val_add, Nat.add_comm])

/-- A difference's square is the opposite difference's. -/
theorem fe_sub_sq (x y : Fe) : (x - y) * (x - y) = (y - x) * (y - x) := by
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_mul, Fin.val_sub, Fin.val_sub]
  have hx := x.isLt; have hy := y.isLt
  have hP : P = 2 ^ 255 - 19 := rfl
  generalize x.val = xv at *
  generalize y.val = yv at *
  generalize hu : (P - yv + xv) % P = u
  generalize hw : (P - xv + yv) % P = w
  have h : (u = 0 ∧ w = 0) ∨ u + w = P := by rw [hP] at *; omega_using [hu, hw, hx, hy]
  rcases h with ⟨rfl, rfl⟩ | h
  · rfl
  · have e : w * w + P * (2 * u) = u * u + P * P := by rw [← h]; grind
    have := congrArg (· % P) e
    simp only [Nat.add_mul_mod_self_left] at this
    exact this.symm

/-- An iteration, with its swap as a selection of what `AA` and `BB` square. -/
theorem ladder_vals (k : Nat) (x1 : Fe) (st : Ladder) (t : Nat) :
    ladderStep k x1 st t =
      let sw := st.swap ^^^ bit k t
      let A := VG.Proof.X25519.sel sw (st.x2 + st.z2) (st.x3 + st.z3)
      let B := VG.Proof.X25519.sel sw (st.x2 - st.z2) (st.x3 - st.z3)
      let AA := A * A
      let BB := B * B
      let DA := (st.x3 - st.z3) * (st.x2 + st.z2)
      let CB := (st.x2 - st.z2) * (st.x3 + st.z3)
      { x2 := AA * BB, z2 := (AA - BB) * (AA + a24 * (AA - BB)), x3 := (DA + CB) * (DA + CB),
        z3 := x1 * ((DA - CB) * (DA - CB)), swap := bit k t } := by
  rw [ladderStep_eq]
  simp only [Spec.X25519.cswap, VG.Proof.X25519.sel]
  by_cases h : st.swap ^^^ bit k t = 1
  · simp only [h, ↓reduceIte]
    rw [Fin.mul_comm (st.x2 + st.z2) (st.x3 - st.z3),
      fe_add_comm ((st.x2 - st.z2) * (st.x3 + st.z3)) ((st.x3 - st.z3) * (st.x2 + st.z2)),
      fe_sub_sq ((st.x2 - st.z2) * (st.x3 + st.z3)) ((st.x3 - st.z3) * (st.x2 + st.z2))]
  · simp only [h, ↓reduceIte]
    rw [Fin.mul_comm (st.x3 + st.z3) (st.x2 - st.z2)]

/-- The loop invariant of the ladder from `sL`, before the iteration for the
bit `n - 1`. -/
structure LadInv (b : Addr) (k : Nat) (x1 : Fe) (sL : State) (n : Nat) (s : State) : Prop where
  cur : Cur b sL (BitVec.ofNat 64 (ladderAfter k x1 n).swap) (BitVec.ofNat 64 n) LQ
    (ladV x1 (ladderAfter k x1 n)) s

section
variable {b : Addr}

/-- A bit of the scalar, which the elements' frame keeps. -/
theorem bit_at {k : Nat} {sL s : State} (hbits : Bits b k sL.mem) (hf : Frame [FB b] sL.mem s.mem)
    {t : Nat} (ht : t < 255) :
    s.mem (b + BitVec.ofNat 64 (t + Impl.X25519.PPC64LE.BITS)) = BitVec.ofNat 8 (bit k t) := by
  have hB : Impl.X25519.PPC64LE.BITS = 608 := rfl
  rw [hf _ fun r hr => ?_, Nat.add_comm, hbits _ ht]
  rw [List.mem_singleton.mp hr]
  exact fun h => Offset.disjoint b (d := t + Impl.X25519.PPC64LE.BITS) (n := 1) (e := 1088) (k := 640)
    (.inl (by omega_using [ht, hB])) (by omega_using [ht, hB]) (by omega_using []) _
    (Region.contains_self _ _) h

/-- `stepHead`: `swap ^= k_t` for the bit `t = n - 1`. -/
theorem head_ok {k : Nat} {x1 : Fe} {sL : State} (hbits : Bits b k sL.mem)
    {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 255) {s : State} (h : LadInv b k x1 sL n s) :
    WP isa (.block stepHead) s (Cur b sL (BitVec.ofNat 64 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1)))
      (BitVec.ofNat 64 (n - 1)) LQ (ladV x1 (ladderAfter k x1 n))) := by
  obtain ⟨hcur⟩ := h
  have hc := hcur.ctx
  have hB : Impl.X25519.PPC64LE.BITS = 608 := rfl
  have hsw := ladderAfter_swap_le k x1 hn'
  have hbt := bit_le k (n - 1)
  simp only [stepHead]
  refine wp_subi (by decide) (by decide) fun s1 u1 => ?_
  have e12 : s1.gpr .r12 = BitVec.ofNat 64 (n - 1) := by
    rw [u1.gpr, hcur.r12, ofNat_sub_one hn (by omega_arith)]
  refine wp_add fun s2 u2 => ?_
  refine wp_lbz (a := b + BitVec.ofNat 64 (n - 1 + Impl.X25519.PPC64LE.BITS)) (by decide) (by decide)
    (by rw [u2.gpr, e12, u1.other _ (by decide), hc.r6, Offset.add_add])
    (by rw [u2.rd, u2.wr, u1.rd, u1.wr]; exact hc.inR (by omega_arith)) fun s3 u3 => ?_
  have e4 : s3.gpr .r4 = BitVec.ofNat 64 (bit k (n - 1)) := by
    rw [u3.gpr, u2.mem, u1.mem, bit_at hbits hcur.stp.frame (by omega_arith), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_arith)]
  refine wp_xor fun s4 u4 => WP.block_nil ?_
  have hr4 : Rest [.r0, .r4, .r12] s s4 :=
    (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans (u4.rest (by decide))))
  have hm4 : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  exact ⟨hc.of_rest hr4 (by decide), hcur.stp.trans (Stp.of_rest hr4 (by decide) hm4),
    by rw [u4.gpr, e4, u3.other _ (by decide), u2.other _ (by decide), u1.other _ (by decide), hcur.r0,
      ofNat_xor (by omega_arith) (by omega_arith)],
    by rw [u4.other _ (by decide), u3.other _ (by decide), u2.other _ (by decide), e12],
    by rw [hm4]; exact hcur.slots⟩

/-- `stepBit`: `swap = k_t`. -/
theorem stepBit_ok {k : Nat} {sL : State} (hbits : Bits b k sL.mem) {a : BitVec 64} {n : Nat} (hn : 1 ≤ n)
    (hn' : n ≤ 255) {qs : List Nat} {v : Nat → Fe} {s : State}
    (h : Cur b sL a (BitVec.ofNat 64 (n - 1)) qs v s) :
    WP isa (.block stepBit) s (Cur b sL (BitVec.ofNat 64 (bit k (n - 1))) (BitVec.ofNat 64 (n - 1)) qs v) := by
  have hc := h.ctx
  have hB : Impl.X25519.PPC64LE.BITS = 608 := rfl
  have hbt := bit_le k (n - 1)
  simp only [stepBit]
  refine wp_add fun s1 u1 => ?_
  refine wp_lbz (a := b + BitVec.ofNat 64 (n - 1 + Impl.X25519.PPC64LE.BITS)) (by decide) (by decide)
    (by rw [u1.gpr, h.r12, hc.r6, Offset.add_add])
    (by rw [u1.rd, u1.wr]; exact hc.inR (by omega_arith)) fun s2 u2 => WP.block_nil ?_
  have hr2 : Rest [.r0, .r4] s s2 := (u1.rest (by decide)).trans (u2.rest (by decide))
  have hm2 : s2.mem = s.mem := by rw [u2.mem, u1.mem]
  exact ⟨hc.of_rest hr2 (by decide), h.stp.trans (Stp.of_rest hr2 (by decide) hm2),
    by rw [u2.gpr, u1.mem, bit_at hbits h.stp.frame (by omega_arith), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_arith)],
    by rw [u2.other _ (by decide), u1.other _ (by decide), h.r12], by rw [hm2]; exact h.slots⟩

/-- The elements of an iteration's slots. -/
def SV (x1 x2 z2 x3 z3 aa bb da cb g t : Fe) (q : Nat) : Fe :=
  if q = X1 then x1 else if q = X2 then x2 else if q = Z2 then z2 else if q = X3 then x3
  else if q = Z3 then z3 else if q = AA then aa else if q = BB then bb else if q = DA then da
  else if q = CB then cb else if q = G then g else t

theorem step_ok {k : Nat} {x1 : Fe} {sL : State} (hbits : Bits b k sL.mem)
    {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 255) {s : State} (h : LadInv b k x1 sL n s) :
    WP isa step s fun s' => LadInv b k x1 sL (n - 1) s' ∧ (s'.gpr .r12 != 0) = decide (n - 1 ≠ 0) := by
  have hsw : (ladderAfter k x1 n).swap ^^^ bit k (n - 1) ≤ 1 :=
    xor_le_one (ladderAfter_swap_le k x1 hn') (bit_le k (n - 1))
  unfold step
  refine WP.seq (WP.mono (head_ok hbits hn hn' h) fun s1 h1 => ?_)
  generalize hst' : ladderAfter k x1 n = st at h1 hsw
  generalize hsw' : st.swap ^^^ bit k (n - 1) = sw at h1 hsw
  let A := VG.Proof.X25519.sel sw (st.x2 + st.z2) (st.x3 + st.z3)
  let B := VG.Proof.X25519.sel sw (st.x2 - st.z2) (st.x3 - st.z3)
  let aa := A * A
  let bb := B * B
  let da := (st.x3 - st.z3) * (st.x2 + st.z2)
  let cb := (st.x2 - st.z2) * (st.x3 + st.z3)
  let g := aa + a24 * (aa - bb)
  let t := (da - cb) * (da - cb)
  have h1 := h1.congr (qs' := LQ) (w := SV x1 (st.x2) (st.z2) (st.x3) (st.z3) 0 0 0 0 0 0) (fun _ h => h) (by
      intro q hq; simp only [LQ, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h1.sqrSel false (o := AA) (x := X2) (y := Z2) (z := X3) (w := Z3) hsw (by decide) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨h2, _⟩ => ?_)
  have h2 := h2.congr (qs' := [AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) (st.z2) (st.x3) (st.z3) aa 0 0 0 0 0) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h2.sqrSel true (o := BB) (x := X2) (y := Z2) (z := X3) (w := Z3) hsw (by decide) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨h3, _⟩ => ?_)
  have h3 := h3.congr (qs' := [BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) (st.z2) (st.x3) (st.z3) aa bb 0 0 0 0) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (stepBit_ok hbits hn hn' h3) fun s4 h4 => ?_)
  refine WP.seq (WP.mono (h4.mulDS (o := DA) (x := X3) (y := Z3) (z := X2) (w := Z2) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s5 ⟨h5, _⟩ => ?_)
  have h5 := h5.congr (qs' := [DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) (st.z2) (st.x3) (st.z3) aa bb da 0 0 0) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h5.mulDS (o := CB) (x := X2) (y := Z2) (z := X3) (w := Z3) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s6 ⟨h6, _⟩ => ?_)
  have h6 := h6.congr (qs' := [CB, DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) (st.z2) (st.x3) (st.z3) aa bb da cb 0 0) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h6.addA24 (o := G) (x := AA) (y := BB) (by decide) (by decide) (by decide)) fun s7 ⟨h7, _⟩ => ?_)
  have h7 := h7.congr (qs' := [G, CB, DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) (st.z2) (st.x3) (st.z3) aa bb da cb g 0) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h7.sqrSub (o := T) (x := DA) (y := CB) (by decide) (by decide) (by decide)) fun s8 ⟨h8, _⟩ => ?_)
  have h8 := h8.congr (qs' := [T, G, CB, DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) (st.z2) (st.x3) (st.z3) aa bb da cb g t) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h8.sqrAdd (o := X3) (x := DA) (y := CB) (by decide) (by decide) (by decide)) fun s9 ⟨h9, _⟩ => ?_)
  have h9 := h9.congr (qs' := [T, G, CB, DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) (st.z2) ((da + cb) * (da + cb)) (st.z3) aa bb da cb g t) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h9.mulSub (o := Z2) (x := AA) (y := BB) (z := G) (by decide) (by decide) (by decide) (by decide)) fun s10 ⟨h10, _⟩ => ?_)
  have h10 := h10.congr (qs' := [T, G, CB, DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) ((aa - bb) * g) ((da + cb) * (da + cb)) (st.z3) aa bb da cb g t) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.seq (WP.mono (h10.mul (o := Z3) (x := X1) (y := T) (by decide) (by decide) (by decide)) fun s11 ⟨h11, _⟩ => ?_)
  have h11 := h11.congr (qs' := [T, G, CB, DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (st.x2) ((aa - bb) * g) ((da + cb) * (da + cb)) (x1 * t) aa bb da cb g t) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine WP.mono (h11.mul (o := X2) (x := AA) (y := BB) (by decide) (by decide) (by decide)) fun s12 ⟨h12, _⟩ => ?_
  have h12 := h12.congr (qs' := [T, G, CB, DA, BB, AA, X1, X2, Z2, X3, Z3]) (w := SV x1 (aa * bb) ((aa - bb) * g) ((da + cb) * (da + cb)) (x1 * t) aa bb da cb g t) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hst : ladderAfter k x1 (n - 1) = ladderStep k x1 st (n - 1) := by
    rw [ladderAfter_step k x1 (show n - 1 < 255 by omega_arith), Nat.sub_add_cancel hn, hst']
  refine ⟨⟨?_⟩, by rw [h12.r12, ofNat_ne_zero (by omega_arith)]⟩
  rw [hst]
  have hs : (ladderStep k x1 st (n - 1)).swap = bit k (n - 1) := by rw [ladderStep_eq]
  rw [hs]
  refine h12.congr (by decide) fun q hq => ?_
  rw [ladder_vals, hsw']
  simp only [LQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The ladder, from the state with the bits of the scalar in `BITS` and the
initial elements in `LQ`. -/
theorem ladder_ok {k : Nat} {x1 : Fe} {s : State} (hc : Ctx b s) (hbits : Bits b k s.mem)
    (hS : SlotsOk s.mem b LQ (ladV x1 (VG.Proof.X25519.init x1))) :
    WP isa ladder s fun s' => Stp b s s' ∧ Ctx b s' ∧
      s'.gpr .r0 = BitVec.ofNat 64 (ladderAfter k x1 0).swap ∧
      SlotsOk s'.mem b LQ (ladV x1 (ladderAfter k x1 0)) := by
  unfold ladder
  refine WP.seq (wp_li (by decide) fun s1 u1 => wp_li (by decide) fun s2 u2 => WP.block_nil ?_)
  have hr2 : Rest [.r0, .r12] s s2 := (u1.rest (by decide)).trans (u2.rest (by decide))
  have hm2 : s2.mem = s.mem := by rw [u2.mem, u1.mem]
  have hbits2 : Bits b k s2.mem := by rw [hm2]; exact hbits
  have h255 : LadInv b k x1 s2 255 s2 :=
    ⟨⟨hc.of_rest hr2 (by decide), Stp.refl _ _, by rw [u2.gpr]; rfl,
      by rw [u2.other _ (by decide), u1.gpr], by rw [hm2]; exact hS⟩⟩
  have hst : Stp b s s2 := Stp.of_rest hr2 (by decide) hm2
  refine WP.mono (Q := LadInv b k x1 s2 0) (WP.loop (M := isa)
    (fun m s' => 1 ≤ m ∧ m ≤ 255 ∧ LadInv b k x1 s2 m s') ?_ 255 s2 ⟨by decide, Nat.le_refl _, h255⟩)
    fun s' ⟨h'⟩ => ⟨hst.trans h'.stp, h'.ctx, h'.r0, h'.slots⟩
  rintro m s' ⟨h1, h2, hl⟩
  refine WP.mono (step_ok hbits2 h1 h2 hl) fun s'' ⟨hl', hz⟩ => ?_
  by_cases hm : m - 1 = 0
  · exact .inl ⟨by rw [eval_nonzero, hz]; simp [hm], by rw [hm] at hl'; exact hl'⟩
  · exact .inr ⟨by rw [eval_nonzero, hz]; simp [hm], m - 1, by omega_arith, by omega_arith, by omega_arith, hl'⟩

end

/-! ## The swap after the loop -/

section
variable {b : Addr}

/-- While swapping `x` and `y` from `s0`, after `n` limbs. -/
structure SwapInv (b : Addr) (x y sw : Nat) (s0 : State) (n : Nat) (s : State) : Prop where
  rest : Rest [.r5, .r7, .r8] s0 s
  frame : Frame [⟨b + BitVec.ofNat 64 x, 8 * n⟩, ⟨b + BitVec.ofNat 64 y, 8 * n⟩] s0.mem s.mem
  lx : ∀ j < n, lw s.mem b x j = VG.Proof.X25519.sel sw (lw s0.mem b x j) (lw s0.mem b y j)
  ly : ∀ j < n, lw s.mem b y j = VG.Proof.X25519.sel sw (lw s0.mem b y j) (lw s0.mem b x j)

theorem cswap_ok {x y : Nat} (hx : x + 40 ≤ 4096) (hy : y + 40 ≤ 4096) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0)
    (hxy : x + 40 ≤ y ∨ y + 40 ≤ x) {s0 : State} (hc : Ctx b s0) {sw : Nat} (hsw : sw ≤ 1)
    (h11 : s0.gpr .r11 = 0 - BitVec.ofNat 64 sw) :
    WP isa (.block (cswap x y)) s0 (SwapInv b x y sw s0 5) := by
  refine wp_range_flatMap (M := isa) (SwapInv b x y sw s0) (fun k s hk h => ?_) 5 (Nat.le_refl _) s0
    ⟨Rest.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hcs : Ctx b s := hc.of_rest h.rest (by decide)
  have wx : dw s.mem b (x + 8 * k) = lw s0.mem b x k :=
    dw_frame h.frame fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint _ (.inr (by omega_using [])) (by omega_using [hx, hk]) (by omega_using [hx, hk])
      · exact Offset.disjoint _ (by omega_using [hxy, hk]) (by omega_using [hx, hk]) (by omega_using [hy, hk])
  have wy : dw s.mem b (y + 8 * k) = lw s0.mem b y k :=
    dw_frame h.frame fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint _ (by omega_using [hxy, hk]) (by omega_using [hy, hk]) (by omega_using [hx, hk])
      · exact Offset.disjoint _ (.inr (by omega_using [])) (by omega_using [hy, hk]) (by omega_using [hy, hk])
  unfold cswapStep
  refine ld0_ok hcs (d := x + 8 * k) (by omega_using [hx, hk]) (by omega_using [hx4]) fun t1 v1 => ?_
  refine ld0_ok (hcs.of_rest (v1.rest (ws := [.r5]) (by decide)) (by decide)) (d := y + 8 * k)
    (by omega_using [hy, hk]) (by omega_using [hy4]) fun t2 v2 => ?_
  refine wp_xor fun t3 v3 => wp_and fun t4 v4 => ?_
  refine wp_xor fun t5 v5 => wp_xor fun t6 v6 => ?_
  have hr6 : Rest [.r5, .r7, .r8] s t6 :=
    (v1.rest (by decide)).trans ((v2.rest (by decide)).trans ((v3.rest (by decide)).trans
      ((v4.rest (by decide)).trans ((v5.rest (by decide)).trans (v6.rest (by decide))))))
  have hc6 : Ctx b t6 := hcs.of_rest hr6 (by decide)
  refine sd0_ok hc6 (d := x + 8 * k) (by omega_using [hx, hk]) (by omega_using [hx4]) fun t7 v7 => ?_
  refine sd0_ok (hc6.of_rest (v7.rest []) (by decide)) (d := y + 8 * k) (by omega_using [hy, hk])
    (by omega_using [hy4]) fun t8 v8 => ?_
  refine WP.block_nil ?_
  have eX : t2.gpr .r5 = s.mem.readW (b + BitVec.ofNat 64 (x + 8 * k)) 64 := by
    rw [v2.other _ (by decide), v1.gpr]
  have eY : t2.gpr .r7 = s.mem.readW (b + BitVec.ofNat 64 (y + 8 * k)) 64 := by
    rw [v2.gpr, v1.mem]
  have em : t3.gpr .r11 = 0 - BitVec.ofNat 64 sw := by
    rw [v3.other _ (by decide), v2.other _ (by decide), v1.other _ (by decide), h.rest.gpr _ (by decide), h11]
  have e6x : t6.gpr .r5 = t2.gpr .r5 ^^^ ((t2.gpr .r5 ^^^ t2.gpr .r7) &&& (0 - BitVec.ofNat 64 sw)) := by
    rw [v6.other _ (by decide), v5.gpr, v4.other _ (by decide), v3.other _ (by decide), v4.gpr, v3.gpr, em]
  have e6y : t6.gpr .r7 = t2.gpr .r7 ^^^ ((t2.gpr .r5 ^^^ t2.gpr .r7) &&& (0 - BitVec.ofNat 64 sw)) := by
    rw [v6.gpr, v5.other _ (by decide), v4.other _ (by decide), v3.other _ (by decide), v5.other _ (by decide),
      v4.gpr, v3.gpr, em]
  have hm8 : t8.mem = (s.mem.writeW (b + BitVec.ofNat 64 (x + 8 * k)) (t6.gpr .r5)).writeW
      (b + BitVec.ofNat 64 (y + 8 * k)) (t6.gpr .r7) := by
    rw [v8.mem, v7.gpr, v7.mem, v6.mem, v5.mem, v4.mem, v3.mem, v2.mem, v1.mem]
  have vx : (t6.gpr .r5).toNat = VG.Proof.X25519.sel sw (lw s0.mem b x k) (lw s0.mem b y k) := by
    rw [e6x, eX, eY, ← wx, ← wy]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
    · rw [sel0]; rfl
    · rw [sel1]; rfl
  have vy : (t6.gpr .r7).toNat = VG.Proof.X25519.sel sw (lw s0.mem b y k) (lw s0.mem b x k) := by
    rw [e6y, eX, eY, ← wx, ← wy]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
    · rw [sel0']; rfl
    · rw [sel1']; rfl
  refine ⟨h.rest.trans (hr6.trans ((v7.rest _).trans (v8.rest _))), ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hm8]
    refine ((h.frame.sub fun r hr => ?_).writeW (List.mem_cons_self ..) _
      (Offset.contains _ (Nat.le_add_right _ _) (by omega_using []) (by omega_using [hx, hk]))).writeW
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (Offset.contains _ (Nat.le_add_right _ _) (by omega_using []) (by omega_using [hy, hk]))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by omega_using [])⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Region.sub_prefix (by omega_using [])⟩
  · rw [lw, hm8, dw_write_other _ _ _ (by omega_using [hxy, hk, hj]) (by omega_using [hx, hk, hj]) (by omega_using [hy, hk])]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [dw_write_other _ _ _ (by omega_using [hj]) (by omega_arith) (by omega_using [hx, hk])]; exact h.lx j hj
    · rw [dw_write_self, vx]
  · rw [lw, hm8]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [dw_write_other _ _ _ (by omega_using [hj]) (by omega_arith) (by omega_using [hy, hk]),
        dw_write_other _ _ _ (by omega_arith) (by omega_arith) (by omega_using [hx, hk])]; exact h.ly j hj
    · rw [dw_write_self, vy]

/-- The elements after swapping `x` and `y` if `sw = 1`. -/
def swapV (x y sw : Nat) (v : Nat → Fe) (q : Nat) : Fe :=
  if q = x then VG.Proof.X25519.sel sw (v x) (v y) else if q = y then VG.Proof.X25519.sel sw (v y) (v x)
  else v q

theorem cswapS {x y : Nat} {qs : List Nat} {v : Nat → Fe} (hx : x ∈ qs) (hy : y ∈ qs) (hxy : x ≠ y)
    {s : State} (hc : Ctx b s) {sw : Nat} (hsw : sw ≤ 1) (h11 : s.gpr .r11 = 0 - BitVec.ofNat 64 sw)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (.block (cswap x y)) s fun s' => Rest [.r5, .r7, .r8] s s' ∧ Frame [FB b] s.mem s'.mem ∧
      SlotsOk s'.mem b qs (swapV x y sw v) := by
  obtain ⟨sx, tx, fx⟩ := hS x hx
  obtain ⟨sy, ty, fy⟩ := hS y hy
  have lx := isSlot_le sx; have ly := isSlot_le sy
  have hsep := isSlot_sep sy sx hxy
  refine WP.mono (cswap_ok (b := b) (by omega_using [lx]) (by omega_using [ly]) lx.2.2 ly.2.2 hsep hc hsw h11)
    fun s' h => ⟨h.rest, ?_, ?_⟩
  · refine h.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Offset.sub _ (by omega_using [lx, ly]) (by omega_using [lx, ly])
  · intro q hq
    obtain ⟨sq, tq, fq⟩ := hS q hq
    have hlx : ∀ k < 5, lw s'.mem b x k = VG.Proof.X25519.sel sw (lw s.mem b x k) (lw s.mem b y k) := h.lx
    have hly : ∀ k < 5, lw s'.mem b y k = VG.Proof.X25519.sel sw (lw s.mem b y k) (lw s.mem b x k) := h.ly
    refine ⟨sq, ?_⟩
    by_cases hqx : q = x
    · subst hqx
      simp only [swapV, ite_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
      · have e : ∀ k < 5, lw s'.mem b q k = lw s.mem b q k := fun k hk => by rw [hlx k hk]; rfl
        exact ⟨fun k hk => by rw [e k hk]; exact tx k hk, by rw [FS, V5, val5_congr e]; exact fx⟩
      · have e : ∀ k < 5, lw s'.mem b q k = lw s.mem b y k := fun k hk => by rw [hlx k hk]; rfl
        exact ⟨fun k hk => by rw [e k hk]; exact ty k hk, by rw [FS, V5, val5_congr e]; exact fy⟩
    by_cases hqy : q = y
    · subst hqy
      simp only [swapV, hqx, ite_false, ite_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
      · have e : ∀ k < 5, lw s'.mem b q k = lw s.mem b q k := fun k hk => by rw [hly k hk]; rfl
        exact ⟨fun k hk => by rw [e k hk]; exact ty k hk, by rw [FS, V5, val5_congr e]; exact fy⟩
      · have e : ∀ k < 5, lw s'.mem b q k = lw s.mem b x k := fun k hk => by rw [hly k hk]; rfl
        exact ⟨fun k hk => by rw [e k hk]; exact tx k hk, by rw [FS, V5, val5_congr e]; exact fx⟩
    · simp only [swapV, hqx, hqy, ite_false]
      have lq := isSlot_le sq
      have s1 := isSlot_sep sx sq hqx
      have s2 := isSlot_sep sy sq hqy
      have e : ∀ k < 5, lw s'.mem b q k = lw s.mem b q k := fun k hk =>
        dw_frame h.frame fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact Offset.disjoint _ (by omega_using [s1, hk]) (by omega_using [lq, hk]) (by omega_using [lx])
          · exact Offset.disjoint _ (by omega_using [s2, hk]) (by omega_using [lq, hk]) (by omega_using [ly])
      exact ⟨fun k hk => by rw [e k hk]; exact tq k hk, by rw [FS, V5, val5_congr e]; exact fq⟩

theorem lastSwap_ok {s : State} (hc : Ctx b s) {sw : Nat} (hsw : sw ≤ 1)
    (h0 : s.gpr .r0 = BitVec.ofNat 64 sw) {v : Nat → Fe} (hS : SlotsOk s.mem b LQ v) :
    WP isa (.block lastSwap) s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem b LQ (swapV Z2 Z3 sw (swapV X2 X3 sw v)) := by
  simp only [lastSwap, Impl.X25519.PPC64LE.mask, List.cons_append, List.nil_append]
  refine wp_li (by decide) fun s1 u1 => wp_sub fun s2 u2 => ?_
  have hr2 : Rest [.r11] s s2 := (u1.rest (by decide)).trans (u2.rest (by decide))
  have hc2 : Ctx b s2 := hc.of_rest hr2 (by decide)
  have e11 : s2.gpr .r11 = 0 - BitVec.ofNat 64 sw := by
    rw [u2.gpr, u1.gpr, u1.other _ (by decide), h0]; rfl
  have hm2 : s2.mem = s.mem := by rw [u2.mem, u1.mem]
  refine WP.append (cswapS (v := v) (qs := LQ) (x := X2) (y := X3) (by decide) (by decide) (by decide) hc2
    hsw e11 (by rw [hm2]; exact hS)) fun s3 ⟨hr3, hf3, hS3⟩ => ?_
  have hc3 : Ctx b s3 := hc2.of_rest hr3 (by decide)
  refine WP.mono (cswapS (x := Z2) (y := Z3) (by decide) (by decide) (by decide) hc3 hsw
    (by rw [hr3.gpr _ (by decide), e11]) hS3) fun s4 ⟨hr4, hf4, hS4⟩ =>
    ⟨⟨(hr2.mono (by decide)).trans ((hr3.mono (by decide)).trans (hr4.mono (by decide))),
      by rw [← hm2]; exact hf3.trans hf4⟩, hc3.of_rest hr4 (by decide), hS4⟩

/-! ## The inversion -/

variable {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe}

/-- A product of the chain, the slots then `qs'` with the elements `w`. -/
theorem chainMul {o x y : Nat} {qs' : List Nat} {w : Nat → Fe} (ho : isSlot o = true) (hx : x ∈ qs)
    (hy : y ∈ qs) (hqs : ∀ q ∈ qs', q ∈ o :: qs) (hw : ∀ q ∈ qs', upd v o (v x * v y) q = w q) {s : State}
    (h : Cur b s0 a c qs v s) : WP isa (.block (mul o x y)) s (Cur b s0 a c qs' w) :=
  WP.mono (h.mul ho hx hy) fun _ h' => h'.1.congr hqs hw

/-- A square of the chain. -/
theorem chainSqr {o x : Nat} {qs' : List Nat} {w : Nat → Fe} (ho : isSlot o = true) (hx : x ∈ qs)
    (hqs : ∀ q ∈ qs', q ∈ o :: qs) (hw : ∀ q ∈ qs', upd v o (v x * v x) q = w q) {s : State}
    (h : Cur b s0 a c qs v s) : WP isa (.block (sqr o x)) s (Cur b s0 a c qs' w) :=
  WP.mono (h.sqr ho hx) fun _ h' => h'.1.congr hqs hw

theorem lo_ne12 : ∀ k < 5, lo k ≠ .r12 := by decide

/-- The squarings of `sqn` after the first, from `r12 = n - 1` and `[o]` the first square, which
`lo` holds. -/
theorem sqnLoop_ok {o x n : Nat} (ho : isSlot o = true) (hn : 2 ≤ n) (hn' : n ≤ 255) {s : State}
    (h2 : Cur b s0 a (BitVec.ofNat 64 (n - 1)) (o :: qs) (upd v o (VG.Proof.X25519.sqn (v x) 1)) s)
    (l2 : LoOk b o s) :
    WP isa (.loop (.block (sqrL o ++ ([.subi .r12 .r12 1] : List Instr))) (.nonzero .d .r12)) s
      (Cur b s0 a (BitVec.ofNat 64 0) (o :: qs) (upd v o (VG.Proof.X25519.sqn (v x) n))) := by
  refine WP.loop (M := isa)
    (fun m t => 1 ≤ m ∧ m ≤ n - 1 ∧
      Cur b s0 a (BitVec.ofNat 64 m) (o :: qs) (upd v o (VG.Proof.X25519.sqn (v x) (n - m))) t ∧ LoOk b o t) ?_
    (n - 1) s ⟨by omega_using [hn], Nat.le_refl _, by rw [show n - (n - 1) = 1 by omega_using [hn]]; exact h2, l2⟩
  rintro m t ⟨hm1, hm, ht, lt⟩
  refine WP.append (ht.sqrL (o := o) (x := o) ho List.mem_cons_self lt) fun t1 ⟨h1, l1⟩ => ?_
  have h1' : Cur b s0 a (BitVec.ofNat 64 m) (o :: qs)
      (upd v o (VG.Proof.X25519.sqn (v x) (n - (m - 1)))) t1 := by
    refine h1.congr (fun q hq => List.mem_cons_of_mem _ hq) fun q _ => ?_
    by_cases hqo : q = o
    · subst hqo
      simp only [upd_self]
      rw [show n - (m - 1) = (n - m) + 1 by omega_using [hm1, hm]]
      rfl
    · rw [upd_of_ne _ _ hqo, upd_of_ne _ _ hqo, upd_of_ne _ _ hqo]
  refine wp_subi (by decide) (by decide) fun t2 u2 => WP.block_nil ?_
  have e1 : t2.gpr .r12 = BitVec.ofNat 64 (m - 1) := by
    rw [u2.gpr, h1'.r12, ofNat_sub_one hm1 (by omega_using [hn', hm])]
  have h2' : Cur b s0 a (BitVec.ofNat 64 (m - 1)) (o :: qs)
      (upd v o (VG.Proof.X25519.sqn (v x) (n - (m - 1)))) t2 :=
    ⟨h1'.ctx.of_rest (u2.rest (ws := [.r12]) (by decide)) (by decide),
      h1'.stp.trans (Stp.of_rest (u2.rest (ws := [.r12]) (by decide)) (by decide) u2.mem),
      by rw [u2.other _ (by decide), h1'.r0], e1, by rw [u2.mem]; exact h1'.slots⟩
  have l2' : LoOk b o t2 := fun k hk => by rw [u2.other _ (lo_ne12 k hk), u2.mem]; exact l1 k hk
  rw [eval_nonzero, e1, ofNat_ne_zero (by omega_using [hn', hm])]
  by_cases hm0 : m - 1 = 0
  · refine .inl ⟨by simp [hm0], ?_⟩
    rw [show n - (m - 1) = n by omega_using [hm0], hm0] at h2'
    exact h2'
  · exact .inr ⟨by simp [hm0], m - 1, by omega_using [hm1], by omega_using [hm0], by omega_using [hm], h2', l2'⟩

/-- `[x]` squared `n` times into `[o]`, the slots then `qs'` with the elements `w`; `r12` counts. -/
theorem chainSqn {o x n : Nat} {qs' : List Nat} {w : Nat → Fe} (ho : isSlot o = true) (hx : x ∈ qs)
    (hn : 2 ≤ n) (hn' : n ≤ 255) (hqs : ∀ q ∈ qs', q ∈ o :: qs)
    (hw : ∀ q ∈ qs', upd v o (VG.Proof.X25519.sqn (v x) n) q = w q) {s : State}
    (h : Cur b s0 a c qs v s) :
    WP isa (Impl.X25519.PPC64LE.Fe51.sqn o x n) s fun s' => ∃ c', Cur b s0 a c' qs' w s' := by
  unfold Impl.X25519.PPC64LE.Fe51.sqn
  refine WP.seq (WP.mono (h.sqr ho hx) fun s1 ⟨h1, l1⟩ => ?_)
  refine WP.seq (wp_li (imm := n - 1) (by omega_using [hn']) fun s2 u2 => WP.block_nil ?_)
  have h2 : Cur b s0 a (BitVec.ofNat 64 (n - 1)) (o :: qs) (upd v o (VG.Proof.X25519.sqn (v x) 1)) s2 :=
    ⟨h1.ctx.of_rest (u2.rest (ws := [.r12]) (by decide)) (by decide),
      h1.stp.trans (Stp.of_rest (u2.rest (ws := [.r12]) (by decide)) (by decide) u2.mem),
      by rw [u2.other _ (by decide), h1.r0], u2.gpr, by rw [u2.mem]; exact h1.slots⟩
  have l2 : LoOk b o s2 := fun k hk => by rw [u2.other _ (lo_ne12 k hk), u2.mem]; exact l1 k hk
  exact WP.mono (sqnLoop_ok ho hn hn' h2 l2) fun t ht => ⟨_, ht.congr hqs hw⟩

/-- `[x]` copied to `[o]`, through `ra`. -/
theorem Cur.copy {o x : Nat} {s : State} (h : Cur b s0 a c qs v s) (ho : isSlot o = true) (hx : x ∈ qs) :
    WP isa (.block (ldV ra x ++ stores ra o)) s fun s' => Cur b s0 a c (o :: qs) (upd v o (v x)) s' := by
  obtain ⟨sx, tx, fx⟩ := h.slots x hx
  have lo' := isSlot_le ho; have lx := isSlot_le sx
  rw [WP.block_append_iff]
  refine WP.mono (ldV_ok opRegs_ra (by omega_using [lx]) lx.2.2 h.ctx) fun s1 ⟨v1, r1, m1⟩ => ?_
  have hc1 := h.ctx.of_rest r1 (by decide)
  refine WP.mono (stores_ok ra (by omega_using [lo']) lo'.2.2 hc1) fun s2 ⟨w2, f2, r2⟩ => ?_
  have hr : Rest (regs5 ra) s s2 := r1.trans (r2.mono (by simp))
  have f2' : Frame [⟨b + BitVec.ofNat 64 o, 40⟩] s.mem s2.mem := by rw [← m1]; exact f2
  have e : ∀ k < 5, lw s2.mem b o k = lw s.mem b x k := fun k hk => by rw [w2 k hk, v1 k hk]
  exact ⟨h.ctx.of_rest hr (by decide), h.stp.trans ⟨hr.mono (by decide), frame_FB ho f2'⟩,
    by rw [hr.gpr _ (by decide), h.r0], by rw [hr.gpr _ (by decide), h.r12],
    h.slots.write ho f2' (fun k hk => by rw [e k hk]; exact tx k hk) (by rw [FS, V5, val5_congr e]; exact fx)⟩

/-- The count's slot is `T`'s first limb: no slot of the chain, and within the elements. -/
theorem cnt_sep {q : Nat} (hq : isSlot q = true) (hqT : q ≠ T) :
    (⟨b + BitVec.ofNat 64 CNT, 8⟩ : Region).Disjoint ⟨b + BitVec.ofNat 64 q, 40⟩ := by
  have h1 := isSlot_le hq; have h3 := isSlot_sep (show isSlot T = true by decide) hq hqT
  exact Offset.disjoint _ (by simp only [CNT, T] at h3 ⊢; omega_using [h3]) (by simp only [CNT, T]; omega_using [])
    (by omega_using [h1])

/-- `vg_x25519_fe51_sqn`: `[D]` squared `n` times in place, with `n - 1` in the count's slot. -/
theorem sqnD_ok {n : Nat} (hD : D ∈ qs) (hn : 2 ≤ n) (hn' : n ≤ 255) {s : State} (h : Cur b s0 a c qs v s)
    (hcnt : s.mem.readW (b + BitVec.ofNat 64 CNT) 64 = BitVec.ofNat 64 (n - 1)) :
    WP isa sqnD s fun s' => ∃ c', Cur b s0 a c' (D :: qs) (upd v D (VG.Proof.X25519.sqn (v D) n)) s' := by
  unfold sqnD
  refine WP.seq (ld0_ok h.ctx (d := CNT) (by decide) (by decide) fun s1 u1 => ?_)
  rw [hcnt] at u1
  have h1 : Cur b s0 a (BitVec.ofNat 64 (n - 1)) qs v s1 :=
    ⟨h.ctx.of_rest (u1.rest (ws := [.r12]) (by decide)) (by decide),
      h.stp.trans (Stp.of_rest (u1.rest (ws := [.r12]) (by decide)) (by decide) u1.mem),
      by rw [u1.other _ (by decide), h.r0], u1.gpr, by rw [u1.mem]; exact h.slots⟩
  refine WP.mono (h1.sqr (o := D) (x := D) (by decide) hD) fun s2 ⟨h2, l2⟩ => ?_
  exact WP.mono (sqnLoop_ok (x := D) (by decide) hn hn' h2 l2) fun t ht => ⟨_, ht⟩

theorem sqnD_lrSafe : lrSafe sqnD = true := by decide

/-- A write apart from the elements' block keeps the elements. -/
theorem SlotsOk.frame_out {qs : List Nat} {v : Nat → Fe} {m m' : Mem} {rs : List Region}
    (hS : SlotsOk m b qs v) (hf : Frame rs m m') (hd : ∀ r ∈ rs, (FB b).Disjoint r) : SlotsOk m' b qs v :=
  fun q hq => by
    obtain ⟨sq, tq, fq⟩ := hS q hq
    have l1 := isSlot_le sq
    have e : ∀ k < 5, lw m' b q k = lw m b q k := fun k hk =>
      dw_frame hf fun r hr => (hd r hr).sub_left (Offset.sub _ (by omega_using [l1, hk]) (by omega_using [l1, hk]))
    exact ⟨sq, fun k hk => by rw [e k hk]; exact tq k hk, by rw [FS, V5, val5_congr e]; exact fq⟩

/-! ### The chain's loop

Each step reads its byte of `chainWord` from the word at `PRM` (`cw j` before step `j`): `cN j`
squarings of `[B]` into `[D]` by the call, the product by its multiplier `[cM j]`, and the slot
`cS j` its result is copied to. -/

/-- Step `j`'s byte. -/
def cb (j : Nat) : Nat := chainWord / 2 ^ (8 * j) % 256

/-- Step `j`'s multiplier. -/
def cM (j : Nat) : Nat := 40 * (cb j / 32 % 4) + A

/-- The slot step `j` copies its result to. -/
def cS (j : Nat) : Nat := 40 * (cb j / 128 % 2) + C

/-- Step `j`'s squarings. -/
def cN (j : Nat) : Nat := 5 * (cb j % 32)

/-- The word before step `j`. -/
def cw (j : Nat) : BitVec 64 := BitVec.ofNat 64 (chainWord / 2 ^ (8 * j))

/-- The elements after step `j` from `v`. -/
def stepV (j : Nat) (v : Nat → Fe) : Nat → Fe :=
  upd (upd (upd v D (VG.Proof.X25519.sqn (v B) (cN j))) B (VG.Proof.X25519.sqn (v B) (cN j) * v (cM j)))
    (cS j) (VG.Proof.X25519.sqn (v B) (cN j) * v (cM j))

/-- The elements after the first `j` steps from `v`. -/
def runV (v : Nat → Fe) : Nat → Nat → Fe
  | 0 => v
  | j + 1 => stepV j (runV v j)

/-- The loop's slots. -/
abbrev CQ : List Nat := [B, C, A, Z2, X2]

/-- What the steps read of their bytes. -/
theorem chain_facts : ∀ j < 8,
    ((cw j <<< 59 >>> 59) + (cw j <<< 59 >>> 59) <<< 2) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (cN j - 1) ∧
    ((cw j <<< 57 >>> 62) <<< 3) + (cw j <<< 57 >>> 62) <<< 5 = BitVec.ofNat 64 (40 * (cb j / 32 % 4)) ∧
    ((cw j <<< 56 >>> 63) <<< 3) + (cw j <<< 56 >>> 63) <<< 5 = BitVec.ofNat 64 (40 * (cb j / 128 % 2)) ∧
    cw j >>> 8 = cw (j + 1) ∧ (cw (j + 1) != 0) = decide (j + 1 < 8) ∧
    2 ≤ cN j ∧ cN j ≤ 255 ∧ cM j ∈ CQ ∧ cM j ≠ D ∧ isSlot (cM j) = true ∧ cS j ∈ D :: CQ ∧
    isSlot (cS j) = true := by
  decide

theorem cw_zero :
    ((((BitVec.ofNat 16 (chainWord / 2 ^ 48) ++ (0 : BitVec 16)).signExtend 64 |||
      (BitVec.ofNat 16 (chainWord / 2 ^ 32)).setWidth 64) <<< 32) |||
      (BitVec.ofNat 16 (chainWord / 2 ^ 16)).setWidth 64 <<< 16) |||
      (BitVec.ofNat 16 chainWord).setWidth 64 = cw 0 := by
  decide

/-- `ld t, off(n)`. -/
theorem wp_ldP {is : List Instr} {s : State} {Q : State → Prop} {t n : Reg} {off : Nat} {a : Addr}
    (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0) (ha : s.gpr n + BitVec.ofNat 64 off = a)
    (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' t (s.mem.readW a 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  subst ha
  exact WP.cons (exec_load_d hn ho hin) (k _ (Upd.write _ _ _))

/-- `std t, off(n)`. -/
theorem wp_stdP {is : List Instr} {s : State} {Q : State → Prop} {t n : Reg} {off : Nat} {a : Addr}
    (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0) (ha : s.gpr n + BitVec.ofNat 64 off = a)
    (hout : InRegions s.wr a 8)
    (k : ∀ s', Mupd s s' (s.mem.writeW a (s.gpr t)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store .d t n off :: is)) s Q := by
  subst ha
  exact WP.cons (exec_store_d hn ho hout) (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- `ldVP p rs a` from `p = b + d`: the limbs of `[d + a]` in `rs`. -/
theorem ldVP_ok {p : Reg} (hp : p ≠ .r0) {rs : Nat → Reg} (hrs : OpRegs rs) (hpr : p ∉ regs5 rs) {d a : Nat}
    (ha : d + a + 40 ≤ 4096) (ha' : a + 40 ≤ 2 ^ 15) (ha4 : a % 4 = 0) {s : State} (hc : Ctx b s)
    (hps : s.gpr p = b + BitVec.ofNat 64 d) :
    WP isa (.block (ldVP p rs a)) s fun s' =>
      (∀ k < 5, (s'.gpr (rs k)).toNat = lw s.mem b (d + a) k) ∧ Rest (regs5 rs) s s' ∧ s'.mem = s.mem := by
  rw [show ldVP p rs a = (List.range 5).flatMap fun k => [.load .d (rs k) p (a + 8 * k)] from rfl]
  refine WP.mono (limbs_ok (rs := rs) (rs' := rs) (tmp := []) (ws := regs5 rs) (val := lw s.mem b (d + a))
    (val' := lw s.mem b (d + a)) (fun k hk r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hr; rw [hr]; exact (hrs.2 k hk).1)
    (fun j hj k hk hjk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, and_self]; exact hrs.1 j hj k hk hjk)
    fun k hk t hr hm => ?_) fun s' ⟨hv, hr, hm⟩ => ⟨fun k hk => (hv k hk).1, hr, hm⟩
  have hct : Ctx b t := hc.of_rest hr fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h
    · exact (hrs.2 0 (by decide)).2.1 h.symm
    · exact (hrs.2 1 (by decide)).2.1 h.symm
    · exact (hrs.2 2 (by decide)).2.1 h.symm
    · exact (hrs.2 3 (by decide)).2.1 h.symm
    · exact (hrs.2 4 (by decide)).2.1 h.symm
  have hpt : t.gpr p + BitVec.ofNat 64 (a + 8 * k) = b + BitVec.ofNat 64 (d + a + 8 * k) := by
    rw [hr.gpr _ hpr, hps, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  refine wp_ldP hp ⟨by omega_using [ha', hk], by omega_using [ha4]⟩ hpt (hct.inR (by omega_using [ha, hk]))
    fun t1 u1 => WP.block_nil ?_
  have e : (t1.gpr (rs k)).toNat = lw s.mem b (d + a) k := by rw [u1.gpr, hm]; rfl
  exact ⟨e, e, u1.rest (by simp), u1.mem⟩

/-- `storesP p rs o` to `p = b + d`: the limbs in `rs` at `d + o`. -/
theorem storesP_ok {p : Reg} (hp : p ≠ .r0) (rs : Nat → Reg) {d o : Nat} (ho : d + o + 40 ≤ 4096)
    (ho' : o + 40 ≤ 2 ^ 15) (ho4 : o % 4 = 0) {s : State} (hc : Ctx b s)
    (hps : s.gpr p = b + BitVec.ofNat 64 d) :
    WP isa (.block (storesP p rs o)) s fun s' =>
      (∀ k < 5, lw s'.mem b (d + o) k = (s.gpr (rs k)).toNat) ∧
      Frame [⟨b + BitVec.ofNat 64 (d + o), 40⟩] s.mem s'.mem ∧ Rest [] s s' := by
  have ha : ∀ k, s.gpr p + BitVec.ofNat 64 (o + k) = b + BitVec.ofNat 64 (d + o + k) := fun k => by
    rw [hps, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have ha0 : s.gpr p + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (d + o) := by simpa using ha 0
  simp only [storesP, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul]
  refine wp_stdP hp ⟨by omega_using [ho'], ho4⟩ ha0 (hc.inW (by omega_using [ho])) fun s1 u1 => ?_
  refine wp_stdP (a := b + BitVec.ofNat 64 (d + o + 8)) hp ⟨by omega_using [ho'], by omega_using [ho4]⟩ (by rw [u1.gpr]; exact ha 8)
    (by rw [u1.wr]; exact hc.inW (by omega_using [ho])) fun s2 u2 => ?_
  refine wp_stdP (a := b + BitVec.ofNat 64 (d + o + 16)) hp ⟨by omega_using [ho'], by omega_using [ho4]⟩ (by rw [u2.gpr, u1.gpr]; exact ha 16)
    (by rw [u2.wr, u1.wr]; exact hc.inW (by omega_using [ho])) fun s3 u3 => ?_
  refine wp_stdP (a := b + BitVec.ofNat 64 (d + o + 24)) hp ⟨by omega_using [ho'], by omega_using [ho4]⟩ (by rw [u3.gpr, u2.gpr, u1.gpr]; exact ha 24)
    (by rw [u3.wr, u2.wr, u1.wr]; exact hc.inW (by omega_using [ho])) fun s4 u4 => ?_
  refine wp_stdP (a := b + BitVec.ofNat 64 (d + o + 32)) hp ⟨by omega_using [ho'], by omega_using [ho4]⟩
    (by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr]; exact ha 32)
    (by rw [u4.wr, u3.wr, u2.wr, u1.wr]; exact hc.inW (by omega_using [ho])) fun s5 u5 => WP.block_nil ⟨?_, ?_, ?_⟩
  · have g4 : s4.gpr = s.gpr := by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr]
    have g3 : s3.gpr = s.gpr := by rw [u3.gpr, u2.gpr, u1.gpr]
    have g2 : s2.gpr = s.gpr := by rw [u2.gpr, u1.gpr]
    have g1 : s1.gpr = s.gpr := u1.gpr
    have hl : d + o + 40 ≤ 2 ^ 64 := by omega_using [ho]
    rw [u5.mem, u4.mem, u3.mem, u2.mem, u1.mem, g4, g3, g2, g1]
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega_using [hk]
    simp only [lw]
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul]
    · rw [dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
        dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
        dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
        dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]), dw_write_self]
    · rw [dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
        dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
        dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]), dw_write_self]
    · rw [dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]),
        dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]), dw_write_self]
    · rw [dw_write_other _ _ _ (by omega_using []) (by omega_using [hl]) (by omega_using [hl]), dw_write_self]
    · rw [dw_write_self]
  · rw [u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
    exact ((((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [ho]))).writeW (List.mem_singleton_self _) _
      (Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [ho]))).writeW (List.mem_singleton_self _) _
      (Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [ho])) |>.writeW (List.mem_singleton_self _) _
      (Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [ho]))).writeW (List.mem_singleton_self _) _
      (Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [ho]))
  · exact ⟨fun r _ => by rw [u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr], by rw [u5.rd, u4.rd, u3.rd, u2.rd, u1.rd],
      by rw [u5.wr, u4.wr, u3.wr, u2.wr, u1.wr], by rw [u5.sp, u4.sp, u3.sp, u2.sp, u1.sp]⟩

/-- The word of steps is apart from the elements. -/
theorem prm_frame {m m' : Mem} (hf : Frame [FB b] m m') :
    m'.readW (b + BitVec.ofNat 64 PRM) 64 = m.readW (b + BitVec.ofNat 64 PRM) 64 :=
  hf.readW (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (.inr (by simp only [PRM, LRS]; omega_using [])) (by simp only [PRM, LRS]; omega_using [])
      (by omega_using [])) (by decide)

/-- The squarings of step `j`: `[B]` copied to `[D]`, the count stored, and the call of
`vg_x25519_fe51_sqn`. -/
theorem chainSq_ok {j : Nat} (hj : j < 8) {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe}
    (hB : B ∈ qs) (hT : ∀ q ∈ qs, q ≠ T) {s : State} (h : Cur b s0 a c qs v s)
    (hp : s0.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw j) :
    WP isa (.seq (.block chainHead) (.call "vg_x25519_fe51_sqn" sqnD)) s fun s' =>
      ∃ a' c', Cur b s0 a' c' (D :: qs) (upd v D (VG.Proof.X25519.sqn (v B) (cN j))) s' := by
  obtain ⟨f1, -, -, -, -, fN1, fN2, -⟩ := chain_facts j hj
  unfold chainHead
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (h.copy (o := D) (by decide) hB) fun s1 h1 => ?_
  have hp1 : s1.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw j := by rw [prm_frame h1.stp.frame, hp]
  refine ld0_ok h1.ctx (d := PRM) (by decide) (by decide) fun s2 u2 => ?_
  rw [hp1] at u2
  refine wp_lsl (by decide) fun s3 u3 => wp_lsr (by decide) fun s4 u4 => wp_lsl (by decide) fun s5 u5 =>
    wp_add fun s6 u6 => wp_subi (by decide) (by decide) fun s7 u7 => ?_
  have hr7 : Rest [.r4, .r5, .r7] s1 s7 :=
    (u2.rest (by decide)).trans ((u3.rest (by decide)).trans ((u4.rest (by decide)).trans
      ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans (u7.rest (by decide))))))
  have hm7 : s7.mem = s1.mem := by rw [u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem]
  have e7 : s7.gpr .r5 = BitVec.ofNat 64 (cN j - 1) := by
    rw [u7.gpr, u6.gpr, u5.other _ (by decide), u5.gpr, u4.gpr, u3.gpr, u2.gpr, f1]
  have hc7 : Ctx b s7 := h1.ctx.of_rest hr7 (by decide)
  refine sd0_ok hc7 (d := CNT) (by decide) (by decide) fun s8 u8 => WP.block_nil ?_
  have hf8 : Frame [⟨b + BitVec.ofNat 64 CNT, 8⟩] s1.mem s8.mem := by
    rw [u8.mem, hm7]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hr8 : Rest [.r4, .r5, .r7] s1 s8 := hr7.trans ⟨fun r _ => by rw [u8.gpr], u8.rd, u8.wr, u8.sp⟩
  have hS8 : SlotsOk s8.mem b (D :: qs) (upd v D (v B)) := fun q hq => by
    obtain ⟨sq, tq, fq⟩ := h1.slots q hq
    have hqT : q ≠ T := by
      rcases List.mem_cons.mp hq with rfl | hq'
      · decide
      · exact hT q hq'
    have l1 := isSlot_le sq
    have l3 := isSlot_sep (show isSlot T = true by decide) sq hqT
    have e : ∀ k < 5, lw s8.mem b q k = lw s1.mem b q k := fun k hk =>
      dw_frame hf8 fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact Offset.disjoint _ (by simp only [CNT, T] at l3 ⊢; omega_using [l3, hk])
          (by omega_using [l1, hk]) (by simp only [CNT, T]; omega_using [])
    exact ⟨sq, fun k hk => by rw [e k hk]; exact tq k hk, by rw [FS, V5, val5_congr e]; exact fq⟩
  have h8 : Cur b s0 a c (D :: qs) (upd v D (v B)) s8 :=
    ⟨h1.ctx.of_rest hr8 (by decide),
      h1.stp.trans ⟨hr8.mono (by decide), hf8.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by simp only [CNT, T]; omega_using [])
          (by simp only [CNT, T]; omega_using [])⟩⟩,
      by rw [hr8.gpr _ (by decide), h1.r0], by rw [hr8.gpr _ (by decide), h1.r12], hS8⟩
  have hcnt : s8.mem.readW (b + BitVec.ofNat 64 CNT) 64 = BitVec.ofNat 64 (cN j - 1) := by
    rw [u8.mem, Mem.readW_writeW_self64, e7]
  refine WP.callSafe sqnD_lrSafe ?_
  have hce : Cur b s0 (s8.callEntry.gpr .r0) (s8.callEntry.gpr .r12) (D :: qs) (upd v D (v B)) s8.callEntry :=
    ⟨⟨by rw [State.callEntry_gpr _ (by decide)]; exact h8.ctx.r6, by rw [State.callEntry_wr]; exact h8.ctx.wr⟩,
      h8.stp.trans ⟨(⟨fun r hr => State.callEntry_gpr _ (by revert hr; cases r <;> decide), rfl, rfl, rfl⟩ :
        Rest work s8 s8.callEntry), by rw [State.callEntry_mem]; exact Frame.refl _ _⟩,
      rfl, rfl, by rw [State.callEntry_mem]; exact h8.slots⟩
  refine WP.mono (sqnD_ok (by simp) fN1 fN2 hce (by rw [State.callEntry_mem]; exact hcnt))
    fun t ⟨c', ht⟩ => ⟨_, c', ht.congr (fun q hq => List.mem_cons_of_mem _ hq) fun q _ => ?_⟩
  by_cases hqD : q = D
  · subst hqD; rw [upd_self, upd_self, upd_self]
  · rw [upd_of_ne _ _ hqD, upd_of_ne _ _ hqD, upd_of_ne _ _ hqD]

/-- The product of step `j`: `[B] = [D] · [cM j]`. -/
theorem chainProd_ok {j : Nat} (hj : j < 8) {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe}
    (hD : D ∈ qs) (hM : cM j ∈ qs) {s : State} (h : Cur b s0 a c qs v s)
    (hp : s0.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw j) :
    WP isa (.block chainProd) s fun s' =>
      Cur b s0 a c (B :: qs) (upd v B (v D * v (cM j))) s' ∧ LoOk b B s' := by
  obtain ⟨-, f2, -⟩ := chain_facts j hj
  obtain ⟨sD, tD, fD⟩ := h.slots D hD
  obtain ⟨sM, tM, fM⟩ := h.slots (cM j) hM
  have lM := isSlot_le sM
  have hpS : s.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw j := by rw [prm_frame h.stp.frame, hp]
  have hM' : 40 * (cb j / 32 % 4) + A = cM j := rfl
  have hpre : WP isa (.block ([.load .d .r4 .r6 PRM, .lsl .r11 .r4 57, .lsr .d .r11 .r11 62] ++ ptr40 .r11 ++
      ldV ra D ++ ldVP .r11 rb A)) s fun s1 => (∀ i < 5, (s1.gpr (ra i)).toNat = lw s.mem b D i) ∧
        (∀ i < 5, (s1.gpr (rb i)).toNat = lw s.mem b (cM j) i) ∧
        Rest ([.r4, .r11, .r5] ++ regs5 ra ++ regs5 rb) s s1 ∧ s1.mem = s.mem := by
    have hptr : WP isa (.block ([.load .d .r4 .r6 PRM, .lsl .r11 .r4 57, .lsr .d .r11 .r11 62] ++ ptr40 .r11)) s
        fun t => Ctx b t ∧ t.gpr .r11 = b + BitVec.ofNat 64 (40 * (cb j / 32 % 4)) ∧ Rest [.r4, .r11, .r5] s t ∧
          t.mem = s.mem := by
      simp only [ptr40, List.cons_append, List.nil_append]
      refine ld0_ok h.ctx (d := PRM) (by decide) (by decide) fun t1 u1 => wp_lsl (by decide) fun t2 u2 =>
        wp_lsr (by decide) fun t3 u3 => wp_lsl (by decide) fun t4 u4 => wp_lsl (by decide) fun t5 u5 =>
        wp_add fun t6 u6 => wp_add fun t7 u7 => WP.block_nil ?_
      have hr : Rest [.r4, .r11, .r5] s t7 :=
        (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
          ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
            (u7.rest (by decide)))))))
      refine ⟨h.ctx.of_rest hr (by decide), ?_, hr, by rw [u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]⟩
      rw [u7.gpr, u6.other _ (by decide), u5.other _ (by decide), u4.other _ (by decide), u3.other _ (by decide),
        u2.other _ (by decide), u1.other _ (by decide), h.ctx.r6, u6.gpr, u5.gpr, u5.other _ (by decide),
        u4.other _ (by decide), u4.gpr, u3.gpr, u2.gpr, u1.gpr, hpS, f2]
    rw [WP.block_append_iff, WP.block_append_iff]
    refine WP.mono hptr fun s1 ⟨hc1, ht1, hr1, hm1⟩ => ?_
    refine WP.mono (ldV_ok opRegs_ra (a := D) (by decide) (by decide) hc1) fun s2 ⟨v2, r2, m2⟩ => ?_
    have hc2 : Ctx b s2 := hc1.of_rest r2 (by decide)
    refine WP.mono (ldVP_ok (p := .r11) (d := 40 * (cb j / 32 % 4)) (a := A) (by decide) opRegs_rb (by decide)
      (by rw [hM']; omega_using [lM]) (by decide) (by decide) hc2 (by rw [r2.gpr _ (by decide), ht1]))
      fun s3 ⟨v3, r3, m3⟩ => ⟨fun i hi => ?_, fun i hi => ?_, ?_, by rw [m3, m2, hm1]⟩
    · rw [r3.gpr _ (by revert i; decide), v2 i hi, hm1]
    · rw [v3 i hi, m2, hm1, hM']
    · exact (hr1.mono (by decide)).trans ((r2.mono (by decide)).trans (r3.mono (by decide)))
  have hw := mulOp_ok (b := b) (o := B) (ws := [.r4, .r11, .r5] ++ regs5 ra ++ regs5 rb)
    (by decide) (by decide) h.ctx (by decide) hpre tD.lt53 tM.lt53
  have hw' : WP isa (.block chainProd) s (OpPost b B (v D * v (cM j)) s) := by
    rw [← fD, ← fM]; exact hw
  exact h.op (by decide) hw'

/-- The region of the word of steps. -/
abbrev PR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 PRM, 8⟩

theorem FB_PR (b : Addr) : (FB b).Disjoint (PR b) :=
  Offset.disjoint _ (.inl (by simp only [PRM, LRS]; omega_using [])) (by omega_using [])
    (by simp only [PRM, LRS]; omega_using [])

/-- The end of step `j`: `[B]`, which `lo` holds, copied to `[cS j]`, and the word of steps
shifted to step `j + 1`'s. -/
theorem chainTail_ok {j : Nat} (hj : j < 8) {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe}
    (hB : B ∈ qs) (hS : cS j ∈ qs) {s : State} (h : Cur b s0 a c qs v s) (hl : LoOk b B s)
    (hp : s0.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw j) :
    WP isa (.block chainTail) s fun s' => Rest work s s' ∧ Frame [FB b, PR b] s.mem s'.mem ∧ Ctx b s' ∧
      SlotsOk s'.mem b qs (upd v (cS j) (v B)) ∧ s'.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw (j + 1) ∧
      s'.gpr .r4 = cw (j + 1) := by
  obtain ⟨-, -, f3, f4, -⟩ := chain_facts j hj
  obtain ⟨-, tB, fB⟩ := h.slots B hB
  obtain ⟨sS, -, -⟩ := h.slots (cS j) hS
  have lS := isSlot_le sS
  have hpS : s.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw j := by rw [prm_frame h.stp.frame, hp]
  have hS' : 40 * (cb j / 128 % 2) + C = cS j := rfl
  unfold chainTail
  simp only [ptr40, List.cons_append, List.nil_append]
  refine ld0_ok h.ctx (d := PRM) (by decide) (by decide) fun t1 u1 => wp_lsl (by decide) fun t2 u2 =>
    wp_lsr (by decide) fun t3 u3 => wp_lsl (by decide) fun t4 u4 => wp_lsl (by decide) fun t5 u5 =>
    wp_add fun t6 u6 => wp_add fun t7 u7 => ?_
  have hr7 : Rest [.r4, .r12, .r5] s t7 :=
    (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
        (u7.rest (by decide)))))))
  have hm7 : t7.mem = s.mem := by rw [u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
  have hc7 : Ctx b t7 := h.ctx.of_rest hr7 (by decide)
  have e4 : t7.gpr .r4 = cw j := by
    rw [u7.other _ (by decide), u6.other _ (by decide), u5.other _ (by decide), u4.other _ (by decide),
      u3.other _ (by decide), u2.other _ (by decide), u1.gpr, hpS]
  have e12 : t7.gpr .r12 = b + BitVec.ofNat 64 (40 * (cb j / 128 % 2)) := by
    rw [u7.gpr, u6.other _ (by decide), u5.other _ (by decide), u4.other _ (by decide), u3.other _ (by decide),
      u2.other _ (by decide), u1.other _ (by decide), h.ctx.r6, u6.gpr, u5.gpr, u5.other _ (by decide),
      u4.other _ (by decide), u4.gpr, u3.gpr, u2.gpr, u1.gpr, hpS, f3]
  rw [WP.block_append_iff]
  refine WP.mono (storesP_ok (p := .r12) (d := 40 * (cb j / 128 % 2)) (o := C) (by decide) lo
    (by rw [hS']; omega_using [lS]) (by decide) (by decide) hc7 e12) fun t8 ⟨v8, f8, r8⟩ => ?_
  rw [hS'] at v8 f8
  have hc8 : Ctx b t8 := hc7.of_rest r8 (by decide)
  refine wp_lsr (by decide) fun t9 u9 => sd0_ok (hc8.of_rest (u9.rest (ws := [.r4]) (by decide)) (by decide))
    (d := PRM) (by decide) (by decide) fun t10 u10 => WP.block_nil ?_
  have e9 : t9.gpr .r4 = cw (j + 1) := by rw [u9.gpr, r8.gpr _ (by decide), e4, f4]
  have hf10 : Frame [PR b] t9.mem t10.mem := by
    rw [u10.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hr10 : Rest [.r4, .r12, .r5] s t10 :=
    hr7.trans ((r8.mono (by decide)).trans ((u9.rest (by decide)).trans (u10.rest _)))
  have e : ∀ k < 5, lw t8.mem b (cS j) k = lw s.mem b B k := fun k hk => by
    rw [v8 k hk, hr7.gpr _ (by revert k; decide), hl k hk]
  have hS8 : SlotsOk t8.mem b (cS j :: qs) (upd v (cS j) (v B)) :=
    SlotsOk.write (m := t7.mem) sS (by rw [hm7]; exact h.slots) f8
      (fun k hk => by rw [e k hk]; exact tB k hk) (by rw [FS, V5, val5_congr e]; exact fB)
  have e' : ∀ k < 5, lw t8.mem b (cS j) k = lw s.mem b B k := e
  refine ⟨hr10.mono (by decide), ?_, hc8.of_rest ((u9.rest (ws := [.r4]) (by decide)).trans (u10.rest _))
    (by decide), ?_, ?_, by rw [u10.gpr, e9]⟩
  · rw [← hm7]
    exact ((frame_FB sS f8).mono (by simp)).trans ((u9.mem ▸ hf10).mono (by simp))
  · have := (hS8.mono fun q hq => List.mem_cons_of_mem _ hq).frame_out (u9.mem ▸ hf10)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact FB_PR b)
    exact this
  · rw [u10.mem, Mem.readW_writeW_self64, e9]

/-- Before step `j` of the loop, from `s0`. -/
structure LInv (b : Addr) (s0 : State) (v : Nat → Fe) (j : Nat) (s : State) : Prop where
  rest : Rest work s0 s
  frame : Frame [FB b, PR b] s0.mem s.mem
  ctx : Ctx b s
  slots : SlotsOk s.mem b CQ (runV v j)
  prm : s.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw j

/-- Step `j` of the loop. -/
theorem chainStep_ok {j : Nat} (hj : j < 8) {s0 : State} {v : Nat → Fe} {s : State} (h : LInv b s0 v j s) :
    WP isa chainStep s fun s' => LInv b s0 v (j + 1) s' ∧ s'.gpr .r4 = cw (j + 1) := by
  obtain ⟨-, -, -, -, -, -, -, fM, fMD, -, fS, -⟩ := chain_facts j hj
  have h0 : Cur b s (s.gpr .r0) (s.gpr .r12) CQ (runV v j) s := ⟨h.ctx, Stp.refl _ _, rfl, rfl, h.slots⟩
  unfold chainStep
  refine WP.seq (WP.mono (chainSq_ok hj (by decide) (by decide) h0 h.prm) fun s1 ⟨a1, c1, h1⟩ => ?_)
  refine WP.seq (WP.mono (chainProd_ok hj (by simp) (List.mem_cons_of_mem _ fM) h1 h.prm)
    fun s2 ⟨h2, l2⟩ => ?_)
  refine WP.mono (chainTail_ok hj (by simp) (List.mem_cons_of_mem _ fS) h2 l2 h.prm)
    fun s3 ⟨r3, f3, c3, S3, p3, e3⟩ => ⟨⟨h.rest.trans (h2.stp.rest.trans r3),
      h.frame.trans ((h2.stp.frame.mono (by simp)).trans f3), c3,
      (S3.mono fun q hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)).congr fun q _ => ?_, p3⟩, e3⟩
  have eD : upd (runV v j) D (VG.Proof.X25519.sqn (runV v j B) (cN j)) (cM j) = runV v j (cM j) :=
    upd_of_ne _ _ fMD
  have eB : upd (runV v j) D (VG.Proof.X25519.sqn (runV v j B) (cN j)) D =
      VG.Proof.X25519.sqn (runV v j B) (cN j) := upd_self _ _ _
  simp only [runV, stepV]
  rw [eD, eB]
  by_cases hS : q = cS j
  · rw [hS, upd_self, upd_self, upd_self]
  · rw [upd_of_ne _ _ hS, upd_of_ne _ _ hS]

/-- The loop: the eight steps. -/
theorem chainLoop_ok {s0 : State} {v : Nat → Fe} {s : State} (h : LInv b s0 v 0 s) :
    WP isa (.loop chainStep (.nonzero .d .r4)) s (LInv b s0 v 8) := by
  refine WP.loop (M := isa) (fun m t => 1 ≤ m ∧ m ≤ 8 ∧ LInv b s0 v (8 - m) t)
    ?_ 8 s ⟨by decide, Nat.le_refl _, by rw [Nat.sub_self]; exact h⟩
  rintro m t ⟨hm1, hm, ht⟩
  have hj : 8 - m < 8 := by omega_using [hm1]
  refine WP.mono (chainStep_ok hj ht) fun t' ⟨h', e'⟩ => ?_
  obtain ⟨-, -, -, -, f5, -⟩ := chain_facts (8 - m) hj
  rw [eval_nonzero, e', f5]
  by_cases hm0 : m = 1
  · subst hm0
    exact .inl ⟨rfl, h'⟩
  · refine .inr ⟨by simp only [decide_eq_true_eq, Option.some.injEq]; omega_using [hm1, hm0], m - 1,
      by omega_using [hm1], by omega_using [hm1, hm0], by omega_using [hm], ?_⟩
    rw [show 8 - (m - 1) = 8 - m + 1 by omega_using [hm1, hm0, hm]]
    exact h'

theorem wp_orisC {is : List Instr} {s : State} {Q : State → Prop} {d n : Reg} {imm : BitVec 16}
    (k : ∀ s', Upd s s' d (s.gpr n ||| imm.setWidth 64 <<< 16) → WP isa (.block is) s' Q) :
    WP isa (.block (.oris d n imm :: is)) s Q :=
  WP.cons exec_oris (k _ (Upd.write _ _ _))

/-- `chainInit`: the word of steps at `PRM`. -/
theorem chainInit_ok {s : State} (hc : Ctx b s) :
    WP isa (.block chainInit) s fun s' => Rest [.r4] s s' ∧ Frame [PR b] s.mem s'.mem ∧ Ctx b s' ∧
      s'.mem.readW (b + BitVec.ofNat 64 PRM) 64 = cw 0 := by
  unfold chainInit
  refine wp_lis fun s1 u1 => wp_ori fun s2 u2 => wp_lsl (by decide) fun s3 u3 => wp_orisC fun s4 u4 =>
    wp_ori fun s5 u5 => ?_
  have hr5 : Rest [.r4] s s5 := (u1.rest (by decide)).trans ((u2.rest (by decide)).trans
    ((u3.rest (by decide)).trans ((u4.rest (by decide)).trans (u5.rest (by decide)))))
  have hm5 : s5.mem = s.mem := by rw [u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
  have hc5 : Ctx b s5 := hc.of_rest hr5 (by decide)
  refine sd0_ok hc5 (d := PRM) (by decide) (by decide) fun s6 u6 => WP.block_nil ⟨hr5.trans (u6.rest _), ?_,
    hc5.of_rest (u6.rest []) (by decide), ?_⟩
  · rw [u6.mem, hm5]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  · rw [u6.mem, Mem.readW_writeW_self64, u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr, cw_zero]

theorem chain_params : cM 0 = B ∧ cS 0 = C ∧ cN 0 = 5 ∧ cM 1 = B ∧ cS 1 = D ∧ cN 1 = 10 ∧
    cM 2 = B ∧ cS 2 = D ∧ cN 2 = 20 ∧ cM 3 = C ∧ cS 3 = C ∧ cN 3 = 10 ∧ cM 4 = B ∧ cS 4 = D ∧
    cN 4 = 50 ∧ cM 5 = B ∧ cS 5 = D ∧ cN 5 = 100 ∧ cM 6 = C ∧ cS 6 = D ∧ cN 6 = 50 ∧ cM 7 = A ∧
    cS 7 = D ∧ cN 7 = 5 := by
  decide

/-- The loop leaves the slots other than `B`, `C` and `D`. -/
theorem runV_other (v : Nat → Fe) {q : Nat} (h2 : q ≠ B) (h3 : q ≠ C) (h4 : q ≠ D) :
    ∀ j, runV v j q = v q
  | 0 => rfl
  | j + 1 => by
    have hS : q ≠ cS j := by
      have hC : C = 1608 := rfl
      have hD : D = 1648 := rfl
      simp only [cS]
      omega_using [h3, h4, hC, hD]
    simp only [runV, stepV]
    rw [upd_of_ne _ _ hS, upd_of_ne _ _ h2, upd_of_ne _ _ h4]
    exact runV_other v h2 h3 h4 j

/-- The loop's result: ref10's chain from `z^(2^5 - 1)` at `B`, with `z^11` at `A`. -/
theorem runV_B (v : Nat → Fe) : runV v 8 B =
    let x10 := VG.Proof.X25519.sqn (v B) 5 * v B
    let x20 := VG.Proof.X25519.sqn x10 10 * x10
    let x40 := VG.Proof.X25519.sqn x20 20 * x20
    let x50 := VG.Proof.X25519.sqn x40 10 * x10
    let x100 := VG.Proof.X25519.sqn x50 50 * x50
    let x200 := VG.Proof.X25519.sqn x100 100 * x100
    let x250 := VG.Proof.X25519.sqn x200 50 * x50
    VG.Proof.X25519.sqn x250 5 * v A := by
  obtain ⟨m0, s0, n0, m1, s1, n1, m2, s2, n2, m3, s3, n3, m4, s4, n4, m5, s5, n5, m6, s6, n6, m7, s7, n7⟩ :=
    chain_params
  simp only [runV, stepV, m0, s0, n0, m1, s1, n1, m2, s2, n2, m3, s3, n3, m4, s4, n4, m5, s5, n5, m6, s6, n6,
    m7, s7, n7, upd, A, B, C, D, Nat.reduceEqDiff, ↓reduceIte]


/-- The chain's slots: `z` at `Z2`, `x2` at `X2` and `t0`–`t3` at `A`–`D`. -/
def chv (z x2 t0 t1 t2 t3 : Fe) (q : Nat) : Fe :=
  if q = Z2 then z else if q = X2 then x2 else if q = A then t0 else if q = B then t1 else if q = C then t2
  else t3

/-- The slots of the inversion. -/
def IQ : List Nat := [Z2, B, X2]

/-- **The inversion**: `[B] = [Z2]^(p-2)` by ref10's chain (`VG.Proof.X25519.invert`). -/
theorem invert_ok {a : BitVec 64} {v : Nat → Fe} {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b [Z2, X2] v) (h0 : s.gpr .r0 = a) :
    WP isa Impl.X25519.PPC64LE.Fe51.invert s fun s' => Rest work s s' ∧ Frame [FB b, PR b] s.mem s'.mem ∧
      Ctx b s' ∧ SlotsOk s'.mem b IQ (upd v B (VG.Proof.X25519.pw (v Z2) (P - 2))) := by
  let z := v Z2
  let x2 := v X2
  have h : Cur b s a (s.gpr .r12) [Z2, X2] (chv z x2 0 0 0 0) s :=
    ⟨hc, Stp.refl _ _, h0, rfl, hS.congr fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl⟩
  unfold Impl.X25519.PPC64LE.Fe51.invert
  let t0 := z * z
  refine WP.seq (WP.mono (chainSqr (o := A) (x := Z2) (qs' := [A, Z2, X2]) (w := chv z x2 t0 0 0 0)
    (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl) h) fun s1 h1 => ?_)
  let t1a := t0 * t0
  refine WP.seq (WP.mono (chainSqr (o := B) (x := A) (qs' := [B, A, Z2, X2]) (w := chv z x2 t0 t1a 0 0)
    (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl) h1) fun s2 h2 => ?_)
  let t1b := t1a * t1a
  refine WP.seq (WP.mono (chainSqr (o := B) (x := B) (qs' := [B, A, Z2, X2]) (w := chv z x2 t0 t1b 0 0)
    (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl) h2) fun s3 h3 => ?_)
  let t1c := z * t1b
  refine WP.seq (WP.mono (chainMul (o := B) (x := Z2) (y := B) (qs' := [B, A, Z2, X2]) (w := chv z x2 t0 t1c 0 0)
    (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl) h3) fun s4 h4 => ?_)
  let t0' := t0 * t1c
  refine WP.seq (WP.mono (chainMul (o := A) (x := A) (y := B) (qs' := [B, A, Z2, X2]) (w := chv z x2 t0' t1c 0 0)
    (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl) h4) fun s5 h5 => ?_)
  let t2a := t0' * t0'
  refine WP.seq (WP.mono (chainSqr (o := C) (x := A) (qs' := [C, B, A, Z2, X2]) (w := chv z x2 t0' t1c t2a 0)
    (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl) h5) fun s6 h6 => ?_)
  let t1d := t1c * t2a
  refine WP.seq (WP.mono (chainMul (o := B) (x := B) (y := C) (qs' := [C, B, A, Z2, X2]) (w := chv z x2 t0' t1d t2a 0)
    (by decide) (by decide) (by decide) (by decide) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl) h6) fun s7 h7 => ?_)
  refine WP.seq (WP.mono (chainInit_ok h7.ctx) fun s8 ⟨r8, f8, c8, p8⟩ => ?_)
  let v0 := chv z x2 t0' t1d t2a 0
  have h8 : LInv b s7 v0 0 s8 := ⟨r8.mono (by decide), f8.mono (by simp), c8,
    (h7.slots.mono fun q hq => by simp only [CQ, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega_using [hq]).frame_out
      f8 (fun r hr => by rw [List.mem_singleton.mp hr]; exact FB_PR b), p8⟩
  refine WP.mono (chainLoop_ok h8) fun s' h' => ⟨h7.stp.rest.trans h'.rest,
    (h7.stp.frame.mono (by simp)).trans h'.frame, h'.ctx, ?_⟩
  have hinv : runV v0 8 B = VG.Proof.X25519.pw (v Z2) (P - 2) := by
    rw [runV_B, ← VG.Proof.X25519.pow_pw, ← VG.Proof.X25519.invert_eq]
    rfl
  have hZ : runV v0 8 Z2 = v Z2 := by
    rw [runV_other v0 (by decide) (by decide) (by decide)]; rfl
  have hX : runV v0 8 X2 = v X2 := by
    rw [runV_other v0 (by decide) (by decide) (by decide)]; rfl
  intro q hq
  simp only [IQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [upd_of_ne _ _ (by decide), ← hZ]; exact h'.slots _ (by decide)
  · rw [upd_self, ← hinv]; exact h'.slots _ (by decide)
  · rw [upd_of_ne _ _ (by decide), ← hX]; exact h'.slots _ (by decide)

/-- **The inversion, keeping the link register**: its calls write it, so it is kept at `LRS`, above
the elements. -/
theorem invertLr_ok {v : Nat → Fe} {s : State} (hc : Ctx b s) (hS : SlotsOk s.mem b [Z2, X2] v) :
    WP isa invertLr s fun s' => Rest work s s' ∧ Frame [FB b, ⟨b + BitVec.ofNat 64 LRS, 16⟩] s.mem s'.mem ∧
      Ctx b s' ∧ SlotsOk s'.mem b IQ (upd v B (VG.Proof.X25519.pw (v Z2) (P - 2))) ∧ s'.lr = s.lr := by
  unfold invertLr
  refine WP.seq (WP.cons exec_mflr ?_)
  have u1 : Upd s (s.write .r0 s.lr) .r0 s.lr := Upd.write _ _ _
  have hc1 : Ctx b (s.write .r0 s.lr) := hc.of_rest (u1.rest (ws := [.r0]) (by decide)) (by decide)
  refine sd0_ok hc1 (d := LRS) (by decide) (by decide) fun s2 u2 => WP.block_nil ?_
  have hf2 : Frame [⟨b + BitVec.ofNat 64 LRS, 8⟩] s.mem s2.mem := by
    rw [u2.mem, u1.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hr2 : Rest [.r0] s s2 := (u1.rest (by decide)).trans (u2.rest _)
  have hc2 : Ctx b s2 := hc.of_rest hr2 (by decide)
  have hS2 : SlotsOk s2.mem b [Z2, X2] v := hS.frame_out hf2 fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (.inl (by simp only [LRS]; omega_using [])) (by omega_using [])
      (by simp only [LRS]; omega_using [])
  refine WP.seq (WP.mono (invert_ok hc2 hS2 rfl) fun s3 ⟨hr3, hf3, hc3, hS3⟩ => ?_)
  refine ld0_ok hc3 (d := LRS) (by decide) (by decide) fun s4 u4 => WP.cons exec_mtlr (WP.block_nil ?_)
  have hlr : s4.gpr .r0 = s.lr := by
    rw [u4.gpr, hf3.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint _ (.inr (by simp only [LRS]; omega_using [])) (by simp only [LRS]; omega_using [])
          (by omega_using [])
      · exact Offset.disjoint _ (.inl (by simp only [PRM, LRS]; omega_using [])) (by simp only [LRS]; omega_using [])
          (by simp only [PRM, LRS]; omega_using [])) (by decide), u2.mem, Mem.readW_writeW_self64, u1.gpr]
  refine ⟨(hr2.mono (by decide)).trans (hr3.trans ⟨fun r hr => u4.other r fun e => hr (e ▸ by decide),
      u4.rd, u4.wr, u4.sp⟩), ?_, ⟨by rw [← hc3.r6]; exact u4.other _ (by decide), by rw [u4.wr]; exact hc3.wr⟩,
    by show SlotsOk s4.mem _ _ _; rw [u4.mem]; exact hS3, hlr⟩
  show Frame _ s.mem s4.mem
  rw [u4.mem]
  have hL : (⟨b + BitVec.ofNat 64 LRS, 8⟩ : Region).Sub ⟨b + BitVec.ofNat 64 LRS, 16⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [])
  have hP : (PR b).Sub ⟨b + BitVec.ofNat 64 LRS, 16⟩ :=
    Offset.sub _ (by simp only [PRM, LRS]; omega_using []) (by simp only [PRM, LRS]; omega_using [])
  refine (hf2.sub fun r hr => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
    rw [List.mem_singleton.mp hr]; exact hL⟩).trans (hf3.sub fun r hr => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Region.sub_prefix (Nat.le_refl _)⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hP⟩

end

end VG.Proof.X25519.PPC64LE.Fe51
