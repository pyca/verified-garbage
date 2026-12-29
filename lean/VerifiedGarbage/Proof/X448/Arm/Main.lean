module

public import VerifiedGarbage.Proof.X448.Contract
public import VerifiedGarbage.Impl.Ed448.Arm.ScalarBase
import VerifiedGarbage.Proof.X448.Arm.Bits
import VerifiedGarbage.Proof.X448.Arm.Finish
import VerifiedGarbage.Proof.X448.Arm.Restore
public import VerifiedGarbage.Proof.X25519.Bytes
import VerifiedGarbage.Proof.X448.Arm.Inv
public import VerifiedGarbage.Spec.X448.Contract
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.X448.Arm.Env
public import VerifiedGarbage.Proof.X448.Arm.Setup
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit

/-!
# X448 on ARMv7: the whole function

The contract the proof is written against (the facts of
`Proof.X448.x448Contract` it uses, stated for ARMv7), and the correctness of
`vg_x448` against it: every write is in the working space but the result's, so
the arguments are read unchanged, the callee-saved registers restored from the
working space, and the return address kept.
-/

@[expose] public section

namespace VG.Proof.X448

open VG VG.Arm in
/-- `vg_x448(out = r0, scalar = r1, point = r2, scratch = r3)`. -/
def x448Arm : Contract Arm.isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 56⟩
    let scalar : Region := ⟨State.addr (s.gpr .r1), 56⟩
    let point : Region := ⟨State.addr (s.gpr .r2), 56⟩
    let scratch : Region := ⟨State.addr (s.gpr .r3), 8192⟩
    s.rd = [scalar, point] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      scalar.Disjoint scratch ∧ point.Disjoint scratch ∧
      (s.gpr .r3).toNat + 8192 ≤ 2 ^ 32 ∧
      (s.gpr .r0).toNat + 56 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 56 ≤ 2 ^ 32 ∧
      (s.gpr .r2).toNat + 56 ≤ 2 ^ 32
  post s s' := Spec.X448.bytesAt s'.mem (State.addr (s.gpr .r0)) 56 =
    Spec.X448.x448 (Spec.X448.bytesAt s.mem (State.addr (s.gpr .r1)) 56)
      (Spec.X448.bytesAt s.mem (State.addr (s.gpr .r2)) 56)
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧
    s₁.gpr .r2 = s₂.gpr .r2 ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.sp = s₂.sp

open VG VG.Arm in
/-- `vg_x448_base(out = r0, scalar = r1, scratch = r2)`. -/
def x448BaseArm : Contract Arm.isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 56⟩
    let scalar : Region := ⟨State.addr (s.gpr .r1), 56⟩
    let scratch : Region := ⟨State.addr (s.gpr .r2), 8192⟩
    let tb : Region := ⟨State.addr (s.syms VG.Impl.Ed448.Arm.combSym), 1792⟩
    s.rd = [scalar, tb] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ scalar.Disjoint scratch ∧
      (s.gpr .r2).toNat + 8192 ≤ 2 ^ 32 ∧
      (s.gpr .r0).toNat + 56 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 56 ≤ 2 ^ 32 ∧
      (s.syms VG.Impl.Ed448.Arm.combSym).toNat + 1792 ≤ 2 ^ 32 ∧
      (∀ j < 224, s.mem.readW (State.addr (s.syms VG.Impl.Ed448.Arm.combSym) + BitVec.ofNat 64 (8 * j)) 64 =
        VG.Impl.Ed448.Arm.combWord j) ∧
      tb.Disjoint scratch
  post s s' := Spec.X448.bytesAt s'.mem (State.addr (s.gpr .r0)) 56 =
    Spec.X448.x448 (Spec.X448.bytesAt s.mem (State.addr (s.gpr .r1)) 56) Spec.X448.basePoint
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧
    s₁.gpr .r2 = s₂.gpr .r2 ∧ s₁.sp = s₂.sp ∧ s₁.syms VG.Impl.Ed448.Arm.combSym = s₂.syms VG.Impl.Ed448.Arm.combSym

end VG.Proof.X448

namespace VG.Proof.X448.Arm

open VG VG.Arm VG.Impl.X448.Arm VG.Proof.X448

variable {fv : Bool}

section
variable (s₀ : State)
abbrev outR : Region := ⟨State.addr (s₀.gpr .r0), 56⟩
abbrev scalarR : Region := ⟨State.addr (s₀.gpr .r1), 56⟩
abbrev pointR : Region := ⟨State.addr (s₀.gpr .r2), 56⟩
abbrev scR : Region := ⟨State.addr (s₀.gpr .r3), 8192⟩
end

/-- The precondition, by name. -/
structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [scalarR s₀, pointR s₀]
  wr : s₀.wr = [outR s₀, scR s₀]
  out_sc : (outR s₀).Disjoint (scR s₀)
  scalar_sc : (scalarR s₀).Disjoint (scR s₀)
  point_sc : (pointR s₀).Disjoint (scR s₀)
  sc_fit : (s₀.gpr .r3).toNat + 8192 ≤ 2 ^ 32
  out_fit : (s₀.gpr .r0).toNat + 56 ≤ 2 ^ 32
  scalar_fit : (s₀.gpr .r1).toNat + 56 ≤ 2 ^ 32
  point_fit : (s₀.gpr .r2).toNat + 56 ≤ 2 ^ 32

theorem Pre.of (s₀ : State) (h : Proof.X448.x448Arm.pre s₀) : Pre s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- A byte of a region disjoint from the working space is beyond it. -/
theorem far {base p : Addr} {n : Nat} (hd : (⟨p, n⟩ : Region).Disjoint ⟨base, 8192⟩) {i : Nat}
    (hi : i < n) (hn : n ≤ 2 ^ 64) : 8192 ≤ ofs base (p + BitVec.ofNat 64 i) := by
  refine Nat.le_of_not_lt fun h => hd _ (Offset.contains_base p (d := i) (n := 1) (k := n) (by omega_using [hi]) (by omega_using [hi, hn])) ?_
  simp only [Region.Contains]; simp only [ofs] at h; omega_using [h]

theorem bytesAt_outside {base p : Addr} {m m' : Mem} (h : Outside base 0 8192 m m')
    (hp : ∀ i < 56, 8192 ≤ ofs base (p + BitVec.ofNat 64 i)) :
    Spec.X448.bytesAt m' p 56 = Spec.X448.bytesAt m p 56 := by
  simp only [Spec.X448.bytesAt]
  refine List.map_congr_left fun i hi => h _ (Or.inr ?_)
  simp only [List.mem_range] at hi
  exact hp i hi

theorem far_output {base p : Addr} (hd : (⟨p, 56⟩ : Region).Disjoint ⟨base, 8192⟩) {i : Nat}
    (hi : i < 8192) : 56 ≤ ofs p (off base i) := by
  refine Nat.le_of_not_lt fun h => hd _ ?_ (Offset.contains_base base (d := i) (n := 1) (k := 8192) (by omega_using [hi]) (by omega_using [hi]))
  simp only [Region.Contains]
  change ofs p (off base i) + 1 ≤ 56
  omega_using [h]

theorem E_outside {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') (i : Index)
    (hi : slot i.val + 112 ≤ o ∨ o + n ≤ slot i.val) : E m' base i = E m base i := by
  simp only [E, F]
  rw [h.fe hi (by have := i.isLt; simp only [slot]; omega_using [])]

/-- What `setup` leaves, for the u-coordinate `u`. -/
def SetupPost (s₀ : State) (base : Addr) (u : Spec.X448.Fe) (t : State) : Prop :=
  Scr t base ∧ BoundedEnv t.mem base ∧
    Keeps setupRegs s₀ t ∧ Outside base 0 8192 s₀.mem t.mem ∧ SavedL savedL base s₀.gpr t.mem ∧
    E t.mem base 0 = u ∧ E t.mem base 1 = 1 ∧ E t.mem base 2 = 0 ∧
    E t.mem base 3 = E t.mem base 0 ∧ E t.mem base 4 = 1 ∧ word t.mem base SWAP = 0

/-- What `x448` holds before the encoding: the working space in `r0`, the output's address in `r12`,
and the result in slot 1. -/
structure HeadPost (s₀ : State) (base : Addr) (pb : List Byte) (t : State) : Prop where
  scr : Scr t base
  bounded : Bounded t.mem base X2
  saved : SavedL savedL base s₀.gpr t.mem
  out : t.gpr .r12 = s₀.gpr .r0
  keeps : ∀ r ∈ [Reg.r10, .r11], t.gpr r = s₀.gpr r
  wr : t.wr = s₀.wr
  result : VG.Proof.X25519.leBytes 56 (fe t.mem base X2) =
    Spec.X448.x448 (Spec.X448.bytesAt s₀.mem (State.addr (s₀.gpr .r1)) 56) pb

/-- The code after the setup and up to the encoding, from the ladder's initial state for the
u-coordinate `pb`. -/
theorem afterSetup_ok {s₀ s₁ : State} {base : Addr} {pb : List Byte}
    (hsr : scalarR s₀ ∈ s₀.rd) (scalar_sc : (scalarR s₀).Disjoint ⟨base, 8192⟩)
    (scalar_fit : (s₀.gpr .r1).toNat + 56 ≤ 2 ^ 32)
    (h₁ : SetupPost s₀ base (toFe (Spec.X448.decodeUCoordinate pb)) s₁) :
    WP isa (afterSetup fv) s₁ (HeadPost s₀ base pb) := by
  obtain ⟨hs₁, b₁, k₁, o₁, sv₁, x1₁, x2₁, z2₁, x3₁, z3₁, sw₁⟩ := h₁
  have kd : ∀ j < 56, 8192 ≤ ofs base (off (State.addr (s₀.gpr .r1)) j) :=
    fun j hj => far scalar_sc hj (by decide)
  unfold afterSetup
  have kr : ∀ j < 56, InRegions (s₁.rd ++ s₁.wr) (off (State.addr (s₀.gpr .r1)) j) 1 := fun j hj =>
    ⟨scalarR s₀, by rw [k₁.2.1]; exact List.mem_append_left _ hsr, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩
  refine WP.seq (WP.mono (bits_ok (k := State.addr (s₀.gpr .r1)) hs₁ (by rw [k₁.1 _ (by decide)])
    (by rw [k₁.1 _ (by decide)]; exact scalar_fit) kr kd)
    fun s₂ ⟨g₂, rd₂, wr₂, o₂, bits₂⟩ => ?_)
  have k₂ : Keeps bitRegs s₁ s₂ := ⟨g₂, rd₂, wr₂⟩
  have k02 := k₁.then k₂
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have sv₂ : SavedL savedL base s₀.gpr s₂.mem := by exact SavedL.outside sv₁ o₂ (by decide)
  have e₂ : ∀ i : Index, E s₂.mem base i = E s₁.mem base i := by
    intro i; exact E_outside o₂ i (Or.inl (by have := i.isLt; simp only [slot, BITS]; omega_using []))
  have b₂ : BoundedEnv s₂.mem base := by
    intro i j hj
    rw [o₂.limbs (d := slot i.val) (Or.inl (by have := i.isLt; simp only [slot, BITS]; omega_using []))
      (by have := i.isLt; simp only [slot]; omega_using []) hj]
    exact b₁ i j hj
  have kb := bytesAt_outside o₁ kd
  refine WP.seq (WP.mono (ladder_ok (s₀ := s₂) (s := s₂)
    (k := Spec.X448.decodeScalar448 (Spec.X448.bytesAt s₀.mem (State.addr (s₀.gpr .r1)) 56))
    (u := toFe (Spec.X448.decodeUCoordinate pb))
    (fun t ht => by rw [bits₂ t ht, kb])
    (fun s' hb hg hm hr hw => ⟨
      ⟨by rw [hg _ (by decide)]; exact hs₂.r0, (hg _ (by decide)).trans hs₂.mask, hw ▸ hs₂.wr,
        by rw [hg _ (by decide)]; exact hs₂.nowrap⟩, hm ▸ b₂,
      ⟨fun r h => hg r (fun e => h (by subst r; exact List.mem_cons_self)), hr, hw⟩,
      hb, hm ▸ Outside2.refl _ _ _ _ _ _,
      by rw [hm, e₂ 0, x1₁], by rw [hm, e₂ 1, x2₁]; rfl,
      by rw [hm, e₂ 2, z2₁]; rfl, by rw [hm, e₂ 3, x3₁, x1₁]; rfl,
      by rw [hm, e₂ 4, z3₁]; rfl,
      by rw [hm, o₂.word (d := SWAP) (by decide) (by decide), sw₁]; rfl⟩)) fun s₄ L => ?_)
  refine WP.seq (WP.mono (lastSwap_ok L.scr L.bounded
    (by have := ladderAfter_swap_le
          (Spec.X448.decodeScalar448 (Spec.X448.bytesAt s₀.mem (State.addr (s₀.gpr .r1)) 56))
          (toFe (Spec.X448.decodeUCoordinate pb))
          (n := 0) (by decide); omega_using [this]) L.swap) fun s₅ ⟨k₅, b₅, e₅⟩ => ?_)
  have hs₅ := k₅.scr L.scr
  refine WP.seq (WP.mono (invert_ok hs₅ b₅) fun s₆ ⟨k₆, b₆, e₆⟩ => ?_)
  have k26 := L.regs.then (k₅.regs.then k₆.regs)
  have sv₆ := ((SavedL.outside2 sv₂ L.mem (by decide) (by decide)).outside2 k₅.mem (by decide)
    (by decide)).outside2 k₆.mem (by decide) (by decide)
  refine WP.mono (finishHead_ok (k₆.scr hs₅) b₆ sv₆) fun s' ⟨V, out⟩ => ?_
  have kall := (k02.then k26).then V.keeps
  refine ⟨V.scr, V.bounded, V.saved, out, fun r hr => ?_, kall.2.2, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact kall.1 _ (by decide)
  · rw [V.result, x448_eq]
    apply congrArg Spec.X448.encodeUCoordinate
    rw [e₆, invEnv_x2, invEnv_eval, e₅]
    simp (config := {decide := true}) only [opSwap, Fun.update_apply, ite_true, ite_false]
    rw [L.x2, L.x3, L.z2, L.z3, cswap_fst, cswap_fst]


/-- The code up to the encoding. -/
theorem head_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.seq setup (afterSetup fv)) s₀
      (HeadPost s₀ (State.addr (s₀.gpr .r3)) (Spec.X448.bytesAt s₀.mem (State.addr (s₀.gpr .r2)) 56)) := by
  obtain ⟨base, hbase⟩ : ∃ b, State.addr (s₀.gpr .r3) = b := ⟨_, rfl⟩
  have hn := hp.sc_fit
  have hw₀ : (⟨base, 8192⟩ : Region) ∈ s₀.wr := by rw [hp.wr, ← hbase]; simp
  have hr : ∀ j < 56, InRegions (s₀.rd ++ s₀.wr) (off (State.addr (s₀.gpr .r2)) j) 1 := fun j hj =>
    ⟨pointR s₀, by rw [hp.rd]; simp, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩
  have hd : ∀ j < 56, 8192 ≤ ofs base (off (State.addr (s₀.gpr .r2)) j) :=
    fun j hj => far (hbase ▸ hp.point_sc) hj (by decide)
  rw [hbase]
  exact WP.seq (WP.mono (setup_ok hbase hw₀ hn rfl hp.point_fit hr hd) fun s₁ h₁ =>
    afterSetup_ok (by rw [hp.rd]; simp) (hbase ▸ hp.scalar_sc) hp.scalar_fit h₁)

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa (x448 fv) s₀ fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ Proof.X448.x448Arm.post s₀ s' := by
  refine WP.seq (WP.mono (head_ok hp) fun v V => ?_)
  refine WP.mono (finishTail_ok (p := State.addr (s₀.gpr .r0)) (by decide) savedL_inj savedL_mem (by decide)
    V.scr V.bounded V.saved (by rw [V.out]) (by rw [V.out]; exact hp.out_fit)
    (fun j hj => ⟨outR s₀, by rw [V.wr, hp.wr]; simp, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩)
    fun j hj => far_output hp.out_sc hj) fun s' ⟨restored, kf, result⟩ => ⟨fun r hr => ?_, result.trans V.result⟩
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact restored 0 (by decide)
  · exact restored 1 (by decide)
  · exact restored 2 (by decide)
  · exact restored 3 (by decide)
  · exact restored 4 (by decide)
  · exact restored 5 (by decide)
  · exact (kf.1 _ (by decide)).trans (V.keeps _ (by decide))
  · exact (kf.1 _ (by decide)).trans (V.keeps _ (by decide))
  · exact restored 6 (by decide)

/-- `vg_x448_base`'s precondition, by name. -/
structure BasePre (s₀ : State) : Prop where
  rd : s₀.rd = [scalarR s₀, ⟨State.addr (s₀.syms VG.Impl.Ed448.Arm.combSym), 1792⟩]
  wr : s₀.wr = [outR s₀, ⟨State.addr (s₀.gpr .r2), 8192⟩]
  out_sc : (outR s₀).Disjoint ⟨State.addr (s₀.gpr .r2), 8192⟩
  scalar_sc : (scalarR s₀).Disjoint ⟨State.addr (s₀.gpr .r2), 8192⟩
  sc_fit : (s₀.gpr .r2).toNat + 8192 ≤ 2 ^ 32
  out_fit : (s₀.gpr .r0).toNat + 56 ≤ 2 ^ 32
  scalar_fit : (s₀.gpr .r1).toNat + 56 ≤ 2 ^ 32
  tfit : (s₀.syms VG.Impl.Ed448.Arm.combSym).toNat + 1792 ≤ 2 ^ 32
  words : ∀ j < 224, s₀.mem.readW (State.addr (s₀.syms VG.Impl.Ed448.Arm.combSym) + BitVec.ofNat 64 (8 * j)) 64 =
    VG.Impl.Ed448.Arm.combWord j
  tbl_ws : (⟨State.addr (s₀.syms VG.Impl.Ed448.Arm.combSym), 1792⟩ : Region).Disjoint ⟨State.addr (s₀.gpr .r2), 8192⟩

theorem BasePre.of (s₀ : State) (h : Proof.X448.x448BaseArm.pre s₀) : BasePre s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end VG.Proof.X448.Arm
