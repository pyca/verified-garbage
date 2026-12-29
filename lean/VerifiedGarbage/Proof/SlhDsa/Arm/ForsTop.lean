module

-- separate module: the heights above the subtrees, apart from the loop of the trees so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsSubLoop
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop

/-!
# SLH-DSA on ARMv7: `forsSign`, the heights of a tree above its subtrees

`topHeights` (`Impl/SlhDsa/Arm/Fors.lean`) for tree `t`, once its
`2^(a-s)` subtrees are done: if `s < a`, the subtree roots to the nodes (by
`copyLoop`, a word a step: `copyLoop_ok`, with the invariant `CL`) and
`levels`' parameters (`topA_ok`: the path at `sig + t·tsl + n + s·n`, from
height `s`, the first node 0, its number `t·2^a`), `levels` (`topC_ok`: the
tree's root at `oN`, the path's nodes from height `s`, which the subtrees
left zero); then the root, at `rootOff`, to lane 0 of `B`, as the `t`-th
string of `T_k`'s message (`topR_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (rB)
open VG.Proof.SlhDsa.X86_64.Fors (node sib acc)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-- The registers of tree `t` after its subtrees. -/
structure TR (hE : Entry p σ S SG KP pk a16 sk) (t : Nat) (x : State) : Prop where
  base : Base hE x
  r6 : x.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t)
  r7 : x.gpr .r7 = BitVec.ofNat 32 t
  r8 : x.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p)

/-- The registers `TR` fixes. -/
abbrev trRegs : List Reg := [.r6, .r7, .r8]

theorem TR.of {hE : Entry p σ S SG KP pk a16 sk} {t : Nat} {x x' : State} (h : TR hE t x) (hb : Base hE x')
    (hg : ∀ g ∈ trRegs, x'.gpr g = x.gpr g) : TR hE t x' :=
  ⟨hb, by rw [hg _ (by decide), h.r6], by rw [hg _ (by decide), h.r7], by rw [hg _ (by decide), h.r8]⟩

/-! ## A copy of words in a loop -/

/-- After `i` steps of `copyLoop w` entered in `s`, from `P` to `Q`. -/
structure CL (s : State) (P Q : BitVec 32) (w i : Nat) (u : State) : Prop where
  r0 : u.gpr .r0 = P + BitVec.ofNat 32 (4 * i)
  r1 : u.gpr .r1 = Q + BitVec.ofNat 32 (4 * i)
  r3 : u.gpr .r3 = BitVec.ofNat 32 (w - i)
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r3 → r ≠ .r12 → u.gpr r = s.gpr r
  sp : u.sp = s.sp
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  syms : u.syms = s.syms
  bytes : ∀ q < 4 * i, u.mem (State.addr Q + BitVec.ofNat 64 q) = s.mem (State.addr P + BitVec.ofNat 64 q)
  frame : Frame [⟨State.addr Q, 4 * w⟩] s.mem u.mem

/-- What `copyLoop w` entered in `s` leaves, from `P` to `Q`. -/
structure CLPost (s : State) (P Q : BitVec 32) (w : Nat) (u : State) : Prop where
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r3 → r ≠ .r12 → u.gpr r = s.gpr r
  sp : u.sp = s.sp
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  syms : u.syms = s.syms
  bytes : ∀ q < 4 * w, u.mem (State.addr Q + BitVec.ofNat 64 q) = s.mem (State.addr P + BitVec.ofNat 64 q)
  frame : Frame [⟨State.addr Q, 4 * w⟩] s.mem u.mem

section
variable {s : State} {P Q : BitVec 32} {w : Nat} (hP : P.toNat + 4 * w ≤ 2 ^ 32) (hQ : Q.toNat + 4 * w ≤ 2 ^ 32)
  (hsrc : InRegions (s.rd ++ s.wr) (State.addr P) (4 * w)) (hdst : InRegions s.wr (State.addr Q) (4 * w))
  (hdis : Region.Disjoint ⟨State.addr Q, 4 * w⟩ ⟨State.addr P, 4 * w⟩)
include hP hQ hsrc hdst hdis

theorem copyStep_ok {i : Nat} (hi : i < w) {u : State} (h : CL s P Q w i u) :
    WP isa (.block Impl.SlhDsa.Arm.Fors.copyStep) u (fun u' => CL s P Q w (i + 1) u' ∧ u'.z = decide (i + 1 = w)) := by
  have hw : w < 2 ^ 32 := by omega
  have eP : at' (u.gpr .r0) 0 = State.addr P + BitVec.ofNat 64 (4 * i) := by
    rw [h.r0, at0, addr_add (by omega)]
  have eQ : at' (u.gpr .r1) 0 = State.addr Q + BitVec.ofNat 64 (4 * i) := by
    rw [h.r1, at0, addr_add (by omega)]
  rw [Impl.SlhDsa.Arm.Fors.copyStep, WP.block_append_iff]
  refine WP.mono (copy4_ok (s := u) (t := .r1) (sr := .r0) (e₁ := 0) (e₂ := 0) (by decide) (by decide) (by decide)
    (by rw [h.r0, VerifyFors.toNat_add32 (by omega)]; omega) (by rw [h.r1, VerifyFors.toNat_add32 (by omega)]; omega)
    (by rw [eP, h.rd, h.wr]; exact inRegions_off hsrc (by omega))
    (by rw [eQ, h.wr]; exact inRegions_off hdst (by omega))) fun u₁ c => ?_
  rw [eP, eQ] at c
  refine wp_dp (op := .add) (eval_imm (by decide)) fun u₂ v₂ => wp_dp (op := .add) (eval_imm (by decide))
    fun u₃ v₃ => wp_subs (eval_imm (by decide)) fun u₄ v₄ => WP.block_nil ?_
  have m4 : u₄.mem = u₁.mem := by rw [v₄.fl.mem, v₃.mem, v₂.mem]
  have g4 : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r3 → u₄.gpr r = u₁.gpr r := fun r h0 h1 h3 => by
    rw [v₄.other _ h3, v₃.other _ h1, v₂.other _ h0]
  refine ⟨⟨?_, ?_, ?_, fun r h0 h1 h3 h12 => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_⟩, ?_⟩
  · rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, c.gpr _ (by decide) (by decide), h.r0]
    simp only [dpAp]
    rw [BitVec.add_assoc, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [v₄.other _ (by decide), v₃.gpr, v₂.other _ (by decide), c.gpr _ (by decide) (by decide), h.r1]
    simp only [dpAp]
    rw [BitVec.add_assoc, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), c.gpr _ (by decide) (by decide), h.r3]
    exact VG.Arm.ZeroLoop.count_pred hi
  · rw [g4 r h0 h1 h3, c.gpr r h12 h12, h.gpr r h0 h1 h3 h12]
  · rw [v₄.fl.sp, v₃.sp, v₂.sp, c.keep.sp, h.sp]
  · rw [v₄.fl.rd, v₃.rd, v₂.rd, c.keep.rd, h.rd]
  · rw [v₄.fl.wr, v₃.wr, v₂.wr, c.keep.wr, h.wr]
  · rw [v₄.fl.syms, v₃.syms, v₂.syms, c.keep.syms, h.syms]
  · rw [m4]
    by_cases cq : q < 4 * i
    · rw [c.frame.bytes (R := ⟨State.addr Q, 4 * i⟩) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.base_disjoint _ (Nat.le_refl _) (by omega)) (by show 4 * i ≤ 2 ^ 64; omega) cq, h.bytes q cq]
    · have := c.bytes (q - 4 * i) (by omega)
      rw [ofNat_add', ofNat_add', Nat.add_sub_cancel' (by omega)] at this
      rw [this]
      exact h.frame.bytes (R := ⟨State.addr P, 4 * w⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hdis.symm) (by show 4 * w ≤ 2 ^ 64; omega) (show q < 4 * w by omega)
  · rw [m4]
    exact h.frame.trans (c.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩)
  · rw [v₄.fl.z, v₃.other _ (by decide), v₂.other _ (by decide), c.gpr _ (by decide) (by decide), h.r3,
      VG.Arm.ZeroLoop.count_pred hi]
    exact VG.Arm.ZeroLoop.count_z hw hi

/-- `copyLoop w`, from `r0 = P` to `r1 = Q`. -/
theorem copyLoop_ok (hw0 : 0 < w) (h0 : s.gpr .r0 = P) (h1 : s.gpr .r1 = Q) :
    WP isa (Impl.SlhDsa.Arm.Fors.copyLoop w) s (CLPost s P Q w) := by
  have hw : w < 2 ^ 32 := by omega
  refine WP.seq ?_
  rw [← List.append_nil (Impl.SlhDsa.Arm.movI .r3 w)]
  refine movI_ok fun y u => WP.block_nil ?_
  refine WP.loop (M := isa) (fun m t => ∃ i, i < w ∧ m = w - i ∧ CL s P Q w i t) ?_ w y
    ⟨0, hw0, (Nat.sub_zero _).symm, ?_⟩
  · rintro m t ⟨i, hi, rfl, ht⟩
    refine WP.mono (copyStep_ok hP hQ hsrc hdst hdis hi ht) fun t' ⟨ht', hz⟩ => ?_
    by_cases e : i + 1 = w
    · refine .inl ⟨by show some (!t'.z) = some false; rw [hz, decide_eq_true e]; rfl, ?_⟩
      rw [e] at ht'
      exact ⟨ht'.gpr, ht'.sp, ht'.rd, ht'.wr, ht'.syms, ht'.bytes, ht'.frame⟩
    · exact .inr ⟨by show some (!t'.z) = some true; rw [hz, decide_eq_false e]; rfl, w - (i + 1), by omega,
        i + 1, by omega, rfl, ht'⟩
  · refine ⟨by rw [u.other _ (by decide), h0, Nat.mul_zero, BitVec.add_zero],
      by rw [u.other _ (by decide), h1, Nat.mul_zero, BitVec.add_zero], by rw [u.gpr, Nat.sub_zero],
      fun r _ _ h3 _ => u.other _ h3, u.sp, u.rd, u.wr, u.syms, fun q hq => absurd hq (by omega), ?_⟩
    rw [u.mem]; exact Frame.refl _ _

end

/-! ## `levels`' arguments above the subtrees -/

/-- After the arguments of `levels` above the subtrees, from `x`. -/
structure TA (hE : Entry p σ S SG KP pk a16 sk) (t : Nat) (x y : State) : Prop where
  tr : TR hE t y
  regs : ∀ g ∈ trRegs, y.gpr g = x.gpr g
  r0 : y.gpr .r0 = S
  r1 : y.gpr .r1 = BitVec.ofNat 32 (2 ^ (p.a - sh p.a))
  r2 : y.gpr .r2 = BitVec.ofNat 32 (sh p.a)
  r3 : y.gpr .r3 = SG + BitVec.ofNat 32 (t * tsl p + p.n + sh p.a * p.n)
  v0 : varAt y.mem S 3 0 = BitVec.ofNat 32 0
  v1 : varAt y.mem S 3 1 = BitVec.ofNat 32 (t * 2 ^ p.a)
  v2 : varAt y.mem S 3 2 = BitVec.ofNat 32 3
  v3 : varAt y.mem S 3 3 = BitVec.ofNat 32 KP
  v4 : varAt y.mem S 3 4 = BitVec.ofNat 32 (ixOf σ S p t)
  nodes : ∀ i < 2 ^ (p.a - sh p.a), bytesAt y.mem (at' S (Layout.oN + i * p.n)) p.n =
    bytesAt x.mem (at' S (Layout.oRoots + i * p.n)) p.n
  frame : Frame [⟨at' S Layout.oN, 2 ^ (p.a - sh p.a) * p.n⟩, ⟨at' S 1256, 20⟩] x.mem y.mem

theorem topA_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t : Nat} (ht : t < p.k) {x : State}
    (hx : TR hE t x) :
    WP isa (Impl.SlhDsa.Arm.Fors.topA ⟨p.n, p.len⟩ p.a) x (TA hE t x) := by
  have hn := hP.n32
  have hf := hE.scr_fit
  have hpas := hP.pow_as
  have hw : 4 * (2 ^ (p.a - sh p.a) * p.n / 4) = 2 ^ (p.a - sh p.a) * p.n :=
    Nat.mul_div_cancel' (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hP.vp.n4) (Nat.dvd_mul_left _ _))
  have hX : 2 ^ (p.a - sh p.a) * p.n ≤ 1024 := Nat.mul_le_mul hpas hn
  have hps := part_s hP ht
  unfold Impl.SlhDsa.Arm.Fors.topA
  refine WP.seq ?_
  rw [← List.append_nil (Impl.SlhDsa.Arm.lea .r1 .r4 Layout.oN)]
  refine lea_ok (d := .r0) (b := .r4) (.inl (by decide)) fun y₁ u₁ =>
    lea_ok (d := .r1) (b := .r4) (.inl (by decide)) fun y₂ u₂ => WP.block_nil ?_
  have hb₂ := (hx.base.upd u₁ (by decide) (by decide)).upd u₂ (by decide) (by decide)
  have e0 : y₂.gpr .r0 = S + BitVec.ofNat 32 Layout.oRoots := by rw [u₂.other _ (by decide), u₁.gpr, hx.base.r4]
  have e1 : y₂.gpr .r1 = S + BitVec.ofNat 32 Layout.oN := by rw [u₂.gpr, u₁.other _ (by decide), hx.base.r4]
  have a0 : at' (y₂.gpr .r0) 0 = at' S Layout.oRoots := by rw [e0, hE.scr_at (by flay), Nat.add_zero]
  have a1 : at' (y₂.gpr .r1) 0 = at' S Layout.oN := by rw [e1, hE.scr_at (by flay), Nat.add_zero]
  have m2 : y₂.mem = x.mem := by rw [u₂.mem, u₁.mem]
  have eR : State.addr (S + BitVec.ofNat 32 Layout.oRoots) = at' S Layout.oRoots := addr_at' (by flay)
  have eN : State.addr (S + BitVec.ofNat 32 Layout.oN) = at' S Layout.oN := addr_at' (by flay)
  have hw0 : 0 < 2 ^ (p.a - sh p.a) * p.n / 4 := by
    have := Nat.mul_le_mul (Nat.one_le_two_pow (n := p.a - sh p.a)) hP.n16; omega_using [this]
  refine WP.seq (WP.mono (copyLoop_ok (s := y₂) (P := S + BitVec.ofNat 32 Layout.oRoots)
    (Q := S + BitVec.ofNat 32 Layout.oN) (w := 2 ^ (p.a - sh p.a) * p.n / 4)
    (by rw [hE.scr_toNat (by flay), hw]; flay) (by rw [hE.scr_toNat (by flay), hw]; flay)
    (by rw [eR, hw]; exact in_scr' (hE.scr_mem hb₂.wr) (by flay))
    (by rw [eN, hw]; exact in_scr (hE.scr_mem hb₂.wr) (by flay))
    (by rw [eR, eN, hw]; exact disj_scr S (.inl (by flay)) (by flay) (by flay)) hw0 e0 e1) fun y₃ c => ?_)
  have cb := c.bytes
  have cf := c.frame
  rw [eR, eN, hw] at cb
  rw [eN, hw] at cf
  unfold Impl.SlhDsa.Arm.Fors.topArgs
  rw [← List.append_nil (Impl.SlhDsa.Arm.movI .r2 (sh p.a))]
  simp only [List.append_assoc, List.singleton_append, Impl.SlhDsa.Arm.mov]
  have hb₃ := hb₂.mono hP c.rd c.wr c.sp (c.gpr _ (by decide) (by decide) (by decide) (by decide))
    (c.gpr _ (by decide) (by decide) (by decide) (by decide)) cf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact wok_nodes S SG (by flay) (by flay))
  refine wp_movr fun y₄ u₄ => addI_ok (by decide) fun y₅' u₅' =>
    wp_mov (eval_lsl hP.a31) fun y₅ u₅ => ?_
  have hb₅ := ((hb₃.upd u₄ (by decide) (by decide)).same u₅'.keep.rd u₅'.keep.wr u₅'.keep.sp u₅'.mem
    (u₅'.other _ (by decide) (by decide)) (u₅'.other _ (by decide) (by decide))).upd u₅ (by decide) (by decide)
  refine params_ok hP hE hb₅ _ _ _ _ _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) fun y₆ hb₆ g₆ e₀ e₁ e₂ e₃ e₄ f₆ => ?_
  refine wp_movr fun y₇ u₇ => movI_ok fun y₈ u₈ => movI_ok fun y₉ u₉ => WP.block_nil ?_
  have hb₉ := ((hb₆.upd u₇ (by decide) (by decide)).upd u₈ (by decide) (by decide)).upd u₉ (by decide) (by decide)
  have m9 : y₉.mem = y₆.mem := by rw [u₉.mem, u₈.mem, u₇.mem]
  have m5 : y₅.mem = y₃.mem := by rw [u₅.mem, u₅'.mem, u₄.mem]
  have g5 : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r3 → g ≠ .r12 → y₅.gpr g = x.gpr g := fun g h0 h1 h3 h12 => by
    rw [u₅.other _ h0, u₅'.other _ h3 h12, u₄.other _ h3, c.gpr _ h0 h1 h3 h12, u₂.other _ h1, u₁.other _ h0]
  have g9 : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → y₉.gpr g = x.gpr g :=
    fun g h0 h1 h2 h3 h12 => by rw [u₉.other _ h2, u₈.other _ h1, u₇.other _ h0, g₆ _ h12, g5 _ h0 h1 h3 h12]
  have rg : ∀ g ∈ trRegs, y₉.gpr g = x.gpr g := fun g hg => g9 g (by revert hg; revert g; decide)
    (by revert hg; revert g; decide) (by revert hg; revert g; decide) (by revert hg; revert g; decide)
    (by revert hg; revert g; decide)
  have hk := hP.k33
  refine ⟨hx.of hb₉ rg, rg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_⟩
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, g₆ _ (by decide), hb₅.r4]
  · rw [u₉.other _ (by decide), u₈.gpr]
  · rw [u₉.gpr]
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), g₆ _ (by decide), u₅.other _ (by decide),
      u₅'.gpr, u₄.gpr,
      c.gpr _ (by decide) (by decide) (by decide) (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hx.r8, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.add_assoc]
  · rw [m9, e₀]; rfl
  · rw [m9, e₁]; simp only [srcVal]
    rw [u₅.gpr, u₅'.other _ (by decide) (by decide), u₄.other _ (by decide),
      c.gpr _ (by decide) (by decide) (by decide) (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hx.r7,
      ← BitVec.zero_add (_ <<< _)]
    exact (treeLeaf 0 t p.a)
  · rw [m9, e₂]; rfl
  · rw [m9, e₃]; simp only [srcVal]; rw [g5 _ (by decide) (by decide) (by decide) (by decide), hx.base.r5]
  · rw [m9, e₄]; simp only [srcVal]; rw [g5 _ (by decide) (by decide) (by decide) (by decide), hx.r6]
  · have hi' : i * p.n + p.n ≤ 2 ^ (p.a - sh p.a) * p.n := by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ 2 ^ (p.a - sh p.a) by omega_using [hi]); rwa [Nat.succ_mul] at this
    rw [m9, bytesAt_frame f₆ (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact disj_scr S (.inr (by flay)) (by flay) (by decide)) (by omega_using [hn]),
      m5, ← m2, at'_add, at'_add]
    refine bytesAt_ext fun q hq => ?_
    have := cb (i * p.n + q) (by omega_using [hq, hi'])
    rwa [← ofNat_add' (at' S Layout.oN) (i * p.n) q, ← ofNat_add' (at' S Layout.oRoots) (i * p.n) q] at this
  · have f₆' : Frame [⟨at' S 1256, 20⟩] y₃.mem y₆.mem := by rw [← m5]; exact f₆
    rw [m9, ← m2]
    exact (cf.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self).trans
      (f₆'.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_of_mem _ List.mem_cons_self)


/-! ## `levels` above the subtrees -/

/-- What the heights above the subtrees and the root's copy change. -/
abbrev topW (p : Params) (S SG : BitVec 32) (t : Nat) : List Region :=
  levelsChanges p S (2 ^ (p.a - sh p.a)) ++
    [⟨at' SG (t * tsl p + p.n + sh p.a * p.n), (p.a - sh p.a) * p.n⟩, ⟨at' S (rB p t), p.n⟩]

/-- After `levels` above the subtrees, from `x`. -/
structure TC (hE : Entry p σ S SG KP pk a16 sk) (t : Nat) (x z : State) : Prop where
  tr : TR hE t z
  regs : ∀ g ∈ trRegs, z.gpr g = x.gpr g
  root : bytesAt z.mem (at' S Layout.oN) p.n = node p sk pk a16 KP t p.a
  auth : ∀ r < p.a - sh p.a, bytesAt z.mem (authR p SG t (sh p.a + r)).base p.n =
    xorB (bytesAt x.mem (authR p SG t (sh p.a + r)).base p.n)
      (node p sk pk a16 KP (t * 2 ^ (p.a - (sh p.a + r)) + sib (ixOf σ S p t) (sh p.a + r)) (sh p.a + r))
  frame : Frame (topW p S SG t) x.mem z.mem

theorem topC_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {t : Nat} (ht : t < p.k) (hsa : sh p.a < p.a) {x y : State} (ha : TA hE t x y)
    (hr : ∀ i < 2 ^ (p.a - sh p.a), bytesAt x.mem (at' S (Layout.oRoots + i * p.n)) p.n =
      node p sk pk a16 KP (t * 2 ^ (p.a - sh p.a) + i) (sh p.a)) :
    WP isa (.call ln (Impl.SlhDsa.Arm.Tree.levels ⟨p.n, p.len⟩ t4name T.code)) y (TC hE t x) := by
  have hn32 := hP.n32
  have ha14 := hP.a14
  have hpa := hP.pow_a
  have hka := hP.ka
  have hpas := hP.pow_as
  have hps := part_s hP ht
  have hI : ixOf σ S p t < 2 ^ p.a := VerifyFors.ix_lt p σ.mem S t
  have hta : t * 2 ^ p.a < 2 ^ 19 := by
    have := Nat.mul_le_mul_right (2 ^ p.a) (show t + 1 ≤ p.k by omega_using [ht]); rw [Nat.succ_mul] at this
    have h2 := Nat.two_pow_pos p.a
    omega_using [this, hka, h2]
  have hpart : t * tsl p + p.n + sh p.a * p.n + (p.a - sh p.a) * p.n ≤ p.forsSigLen := by
    have e : sh p.a * p.n + (p.a - sh p.a) * p.n = p.a * p.n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hP.sa]
    have := part_in (p := p) (o := p.n + sh p.a * p.n) (l := (p.a - sh p.a) * p.n) ht (by
      simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using [e])
    omega_using [this]
  have hc : (2 ^ (p.a - sh p.a) + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    have := Nat.mul_le_mul (show 2 ^ (p.a - sh p.a) + 8 ≤ 520 by omega_using [hpas]) hn32
    simp only [Layout.nodeSlots]; omega_using [this]
  have key : ∀ {o l : Nat}, o + l ≤ p.forsSigLen →
      bytesAt y.mem (at' SG o) l = bytesAt x.mem (at' SG o) l := fun h =>
    bytesAt_frame ha.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hX := Nat.mul_le_mul hpas hn32
        exact hE.dsig h (by flay)
      · exact hE.dsig h (by flay)) (by have := hP.sigLen; omega_using [h, this])
  refine lvcall_ok hP hE T t4name ln ha.tr.base (h := p.a - sh p.a) (z₀ := sh p.a)
    (o := t * tsl p + p.n + sh p.a * p.n) (by omega_using [hsa]) (by omega_using [hsa, ha14]) hc
    (by omega_using [hpart]) (by
      have := Nat.mul_pos (show 0 < p.a - sh p.a by omega_using [hsa]) (show 0 < p.n by have := hP.n16; omega_using [this])
      omega_using [hpart, this])
    ha.r0 ha.r1 ha.r2 ha.r3 (by rw [ha.v0]; decide)
    (by rw [ha.v1, Wots4.toNat_small (a := t * 2 ^ p.a) (by omega_using [hta])]; omega_using [hta])
    (by rw [ha.v4, Wots4.toNat_small (a := ixOf σ S p t) (by omega_using [hI, hpa])]; omega_using [hI, hpa])
    fun z hb hpr hnode hauth hf => ?_
  have t1 : (BitVec.ofNat 32 (t * 2 ^ p.a)).toNat = t * 2 ^ p.a := Wots4.toNat_small (by omega_using [hta])
  have t2 : (BitVec.ofNat 32 3).toNat = 3 := rfl
  have t3 : (BitVec.ofNat 32 KP).toNat = KP := Wots4.toNat_small hE.kp
  have t4 : (BitVec.ofNat 32 (ixOf σ S p t)).toNat = ixOf σ S p t := Wots4.toNat_small (by omega_using [hI, hpa])
  have t0 : (BitVec.ofNat 32 0).toNat = 0 := rfl
  rw [ha.v0, ha.v1, ha.v2, ha.v3, ha.v4, t0, t1, t2, t3, t4] at hauth
  rw [ha.v1, ha.v2, ha.v3, t1, t2, t3] at hnode
  have e3 : upNodes p pk a16 3 = upNodes p pk a16 FORS_TREE := rfl
  rw [e3] at hnode hauth
  have hup := X86_64.Fors.up_node p sk pk a16 KP (base := t * 2 ^ p.a) (z := sh p.a) (m := p.a - sh p.a)
    (L := nodesAt p y.mem (at' S Layout.oN) (2 ^ (p.a - sh p.a))) (nodesAt_length _ _ _)
    (by rw [Nat.add_sub_cancel' hP.sa]; exact Nat.dvd_mul_left _ _)
    (fun j hj => by
      rw [nodesAt_getD _ _ hj, ← at'_add, ha.nodes j hj, hr j hj, mul_pow_div t hP.sa])
  refine ⟨ha.tr.of hb fun g hg => hpr g (by revert hg; revert g; decide) (by revert hg; revert g; decide),
    fun g hg => by rw [hpr g (by revert hg; revert g; decide) (by revert hg; revert g; decide), ha.regs g hg],
    ?_, fun r hr => ?_, ?_⟩
  · rw [hnode, (hup (p.a - sh p.a) (Nat.le_refl _)).2 0 (by rw [Nat.sub_self, Nat.pow_zero]; decide),
      Nat.add_sub_cancel' hP.sa, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.add_zero]
  · obtain ⟨hlen, hget⟩ := hup r (Nat.le_of_lt hr)
    have hrn : r * p.n + p.n ≤ (p.a - sh p.a) * p.n := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a - sh p.a by omega_using [hr]); rwa [Nat.succ_mul] at this
    have e : t * tsl p + p.n + (sh p.a + r) * p.n = t * tsl p + p.n + sh p.a * p.n + r * p.n := by
      rw [Nat.add_mul]; omega_using []
    show bytesAt z.mem (at' SG (t * tsl p + p.n + (sh p.a + r) * p.n)) p.n = xorB (bytesAt x.mem
      (at' SG (t * tsl p + p.n + (sh p.a + r) * p.n)) p.n) _
    have hlen' : (upNodes p pk a16 FORS_TREE KP (t * 2 ^ p.a) (sh p.a)
        (nodesAt p y.mem (at' S Layout.oN) (2 ^ (p.a - sh p.a))) r).length = 2 ^ (p.a - (sh p.a + r)) := by
      rw [hlen, Nat.sub_sub]
    rw [e, hauth r hr, key (by omega_using [hpart, hrn]), Nat.zero_div,
      X86_64.Fors.pick_eq hlen' (fun i => node p sk pk a16 KP (t * 2 ^ (p.a - (sh p.a + r)) + i) (sh p.a + r)) (fun j hj => by
        rw [hget j (by rw [Nat.sub_sub]; exact hj), mul_pow_div t (by omega_using [hr]), Nat.zero_add]),
      ite_eq_left ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact X86_64.Fors.sib_lt hI (by omega_using [hr])⟩]
  · refine (ha.frame.sub fun r hr => ?_).trans (hf.mono fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨⟨at' S Layout.oN, (2 ^ (p.a - sh p.a) + 8) * p.n⟩, by simp [levelsChanges], ?_⟩
        exact sub_scr S (Nat.le_refl _) (by rw [Nat.add_mul]; omega_using [])
      · exact ⟨⟨at' S (Layout.oFrame 3), Layout.frameLen⟩, by simp [levelsChanges], sub_scr S (by flay) (by flay)⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · rw [List.mem_singleton.mp hr]; exact List.mem_append_right _ List.mem_cons_self


/-! ## The root to lane 0 of `B` -/

theorem topR_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t ro : Nat} (ht : t < p.k)
    (hro : ro = Layout.oN ∨ ro = Layout.oRoots) {z : State} (hz : TR hE t z) :
    WP isa (.block ([Impl.SlhDsa.Arm.mov .r0 .r7] ++ Impl.SlhDsa.Arm.mulN p.n .r0 ++ ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++
      Impl.SlhDsa.Arm.addI .r0 (Layout.laneB 0 + (Wots4.L p).msgOff) .r1 ++ Impl.SlhDsa.Arm.lea .r1 .r4 ro ++
      Impl.SlhDsa.Arm.copyWords .r0 0 .r1 0 (p.n / 4))) z (fun z' => TR hE t z' ∧
      (∀ g ∈ trRegs, z'.gpr g = z.gpr g) ∧ bytesAt z'.mem (at' S (rB p t)) p.n = bytesAt z.mem (at' S ro) p.n ∧
      Frame [⟨at' S (rB p t), p.n⟩] z.mem z'.mem) := by
  have hn := hP.n32
  have h4 := hP.n4
  have hf := hE.scr_fit
  have hkb := hP.kb
  have htn : t * p.n + p.n ≤ p.k * p.n := by
    have := Nat.mul_le_mul_right p.n (show t + 1 ≤ p.k by omega_using [ht]); rwa [Nat.succ_mul] at this
  have hk := hP.k33
  have hro' : 12096 ≤ ro ∧ ro + p.n ≤ 29760 := by rcases hro with rfl | rfl <;> flay
  simp only [List.append_assoc, List.singleton_append, Impl.SlhDsa.Arm.mov]
  refine wp_movr fun z₁ u₁ => mulN_ok hP.vp.nn fun z₂ u₂ => wp_addr fun z₃ u₃ => addI_ok (by decide) fun z₄ u₄ =>
    lea_ok (.inl (by decide)) fun z₅ u₅ => ?_
  have hb₅ := ((((hz.base.upd u₁ (by decide) (by decide)).upd u₂ (by decide) (by decide)).upd u₃ (by decide)
    (by decide)).same u₄.keep.rd u₄.keep.wr u₄.keep.sp u₄.mem (u₄.other _ (by decide) (by decide))
    (u₄.other _ (by decide) (by decide))).upd u₅ (by decide) (by decide)
  have g5 : ∀ g, g ≠ .r0 → g ≠ .r1 → z₅.gpr g = z.gpr g := fun g h0 h1 => by
    rw [u₅.other _ h1, u₄.other _ h0 h1, u₃.other _ h0, u₂.other _ h0, u₁.other _ h0]
  have m5 : z₅.mem = z.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have e1 : z₅.gpr .r1 = S + BitVec.ofNat 32 ro := by
    rw [u₅.gpr, u₄.other _ (by decide) (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hz.base.r4]
  have e0 : z₅.gpr .r0 = S + BitVec.ofNat 32 (rB p t) := by
    rw [u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide),
      hz.r7, Wots4.toNat_small (a := t) (by omega_using [ht, hk]), hz.base.r4,
      BitVec.add_comm (BitVec.ofNat 32 (t * p.n)) S, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show t * p.n + (Layout.laneB 0 + (Wots4.L p).msgOff) = rB p t by
      show t * p.n + (Layout.laneB 0 + (p.n + 32)) = Layout.laneB 0 + p.n + 32 + t * p.n; omega_using []]
  have a0 : at' (z₅.gpr .r0) 0 = at' S (rB p t) := by rw [e0, hE.scr_at (by flay), Nat.add_zero]
  have a1 : at' (z₅.gpr .r1) 0 = at' S ro := by rw [e1, hE.scr_at (by omega_using [hro'.2, hn]), Nat.add_zero]
  refine WP.mono (copyWords_ok (s := z₅) (t := .r0) (sr := .r1) (d₁ := 0) (d₂ := 0) (w := p.n / 4) (by decide)
    (by decide) (by omega_using [h4, hn]) (by omega_using [h4, hn])
    (by rw [e1, hE.scr_toNat (by omega_using [hro'.2, hn])]; omega_using [hro'.2, h4, hf])
    (by rw [e0, hE.scr_toNat (by flay)]; flay)
    (by rw [a1, h4]; exact in_scr' (hE.scr_mem hb₅.wr) (by omega_using [hro'.2]))
    (by rw [a0, h4]; exact in_scr (hE.scr_mem hb₅.wr) (by flay))
    (by rw [a0, a1, h4]; exact disj_scr S (.inl (by flay)) (by flay) (by omega_using [hro'.2]))) fun z' c => ?_
  rw [a0, a1, h4] at c
  have dW : WOk p S SG ⟨at' S (rB p t), p.n⟩ := by
    show WOk p S SG ⟨at' S (Layout.laneB 0 + p.n + 32 + t * p.n), p.n⟩
    rw [Nat.add_assoc, Nat.add_assoc]
    exact wok_laneB0 hP S SG (by omega_using []) (by omega_using [htn, hkb])
  have rg : ∀ g ∈ trRegs, z'.gpr g = z.gpr g := fun g hg => by
    rw [c.gpr g (by revert hg; revert g; decide) (by revert hg; revert g; decide),
      g5 g (by revert hg; revert g; decide) (by revert hg; revert g; decide)]
  have cf := c.frame
  rw [m5] at cf
  exact ⟨hz.of (hb₅.mono hP c.keep.rd c.keep.wr c.keep.sp (c.gpr _ (by decide) (by decide))
      (c.gpr _ (by decide) (by decide)) c.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dW)) rg, rg,
    by rw [bytesAt_ext fun q hq => c.bytes q hq, m5], cf⟩

end VG.Proof.SlhDsa.Arm.Fors
