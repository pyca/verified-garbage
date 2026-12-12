module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Acc
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.Apart
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes

/-!
# Hamburg's comb on RISC-V with one accumulator over the rounds, for four-word coordinates

`Impl/Ecdsa/RISCV64/Comb.lean`'s `combFnA` on four-word coordinates (`c4 F`,
P-224 and P-256), from `Proof/Ecdsa/RISCV64/CombH/Main.lean`'s lemmas:

* the formulas on `J` (slots 49 to 51, at byte 1632) and on `T` (byte 704)
  in place: the mixed addition of `D` (`maddA_ok`), the doubling
  (`dblA_ok`), and at the end `R = J + T` (`endA_ok`);
* the entry of step `q`, of the comb `hCmbA nc q` (`selectA_ok`);
* a step (`stepA_ok`) keeps `HInvA`: `J` stands for `[aJ j]P` and `T` for
  `[aT j]P`, each exactly, since the accumulator before each incomplete
  addition is neither `O` nor `±` the entry (`hamb_acc_ne`, `hamb_top_ne`);
* the body (`bodyA_ok`) leaves `R` representing `[hHi B 7 2 nc 0]P`, as the
  comb of `body_ok` does.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.CombH

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg copy_ok)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass (Unch hIdx hTop combAt)
open VG.Proof.Ecdsa.RISCV64.Comb (entAddr RowOk selRegs montOf)
open VG.Impl.Ecdsa.RISCV64.Comb (maskReg treeRegs)

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-! ## The formulas -/

/-- The slots of the formulas: zero, `a`, `b`, `R`, `D`, `T`, the
temporaries and `J`. -/
abbrev accSl : List Nat :=
  [160, 256, 1344, 512, 544, 576, 608, 640, 672, 704, 736, 768, 800, 832, 864, 896, 928, 960, 1632, 1664, 1696]

theorem accLay : Lay p256.MP' (own 4) (· ∈ accSl) :=
  ⟨by decide, fun x y hx hy => apart_of (n := 8 * 4) (l := accSl) (by decide) x hx y hy, by decide, by decide⟩

/-- A field program on the slots `accSl`, from the values the state holds. -/
theorem fp4_ok {C : Curve} (F : Field) (hF : FieldOk F) (hk : F.S.k = 4) (hm : F.S.m = C.p)
    (hu : UnitMod C.p (2 ^ 256)) {s : State} {base : Addr} (hw : WsReg s base) (ops : List FOp) (V : List Nat)
    (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ accSl) (hV : ∀ x ∈ V, x ∈ accSl)
    (hlt : ∀ x ∈ V, wordsVal s.mem base x 4 < C.p) (hR : readsOk ops V = true) :
    WP isa (fprog F ops) s fun s' => KeepR 4 base (ops.map FOp.out) s s' ∧
      ∀ x ∈ validAfter ops V, wordsVal s'.mem base x 4 < C.p ∧
        tmv C 4 base s' x = runOps ops (fun y => tmv C 4 base s y) x := by
  obtain ⟨⟨cv, wh, m, k, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩ := F
  dsimp only at hk hm
  subst hk hm
  have hI : Inv 4 base C.p (· ∈ accSl) V (fun x => tmv C 4 base s x) s := ⟨hw, hV, hlt, fun _ _ => rfl⟩
  exact WP.mono (fprog_ok (M := p256.MP') (F := ⟨⟨cv, wh, C.p, 4, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩)
    hF rfl accLay (fun x hx => by have := (by decide : ∀ x ∈ accSl, x < 4095) x hx; exact this) hu ops hI hS hR)
    fun s' ⟨K, I⟩ => ⟨K, fun x hx => ⟨I.lt x hx, I.val x hx⟩⟩

/-- `p = p + D` in place, for `p` at `x` (`T` or `J`): `p` stands for `Q + d`,
for `Q` neither `O` nor `d`. -/
theorem maddA_ok {C : Curve} (hL : Law C) (ha : AM3 C) (F : Field) (hF : FieldOk F) (hk : F.S.k = 4)
    (hm : F.S.m = C.p) (hu : UnitMod C.p (2 ^ 256)) {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 704 ∧ y = 736 ∧ z = 768 ∨ x = 1632 ∧ y = 1664 ∧ z = 1696) (hlt : ∀ w ∈ [x, y, z, 608, 640], wordsVal s.mem base w 4 < C.p)
    {Q d : Point C} (hQ : Spec.Weierstrass.onCurve C Q = true) (hd : Spec.Weierstrass.onCurve C d = true)
    (hD : Rep C (tmv C 4 base s 608) (tmv C 4 base s 640) 1 d)
    (hJ : InvJ C (tmv C 4 base s x) (tmv C 4 base s (y)) (tmv C 4 base s (z)) Q)
    (hZ : Q ≠ .infinity) (hne : Q ≠ d) :
    WP isa (fprog F (maddJ p256.rcb3Slots ⟨x, y, z⟩ ⟨608, 640, 672⟩ ⟨x, y, z⟩)) s fun s' =>
      Kp s s' ∧ Unch base [(x, 96), (800, 192), (3840, 256)] s.mem s'.mem ∧
      (∀ w ∈ [x, y, z], wordsVal s'.mem base w 4 < C.p) ∧
      InvJ C (tmv C 4 base s' x) (tmv C 4 base s' (y)) (tmv C 4 base s' (z))
        (Spec.Weierstrass.add Q d) := by
  have hn := hw.nowrap
  obtain rfl := Rep.eq_affine hL hD
  refine WP.mono (fp4_ok F hF hk hm hu hw _ [x, y, z, 608, 640]
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) hlt
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)) fun s' ⟨K, v⟩ => ?_
  have hv := maddIP_run p256.rcb3Slots ⟨x, y, z⟩ ⟨608, 640, 672⟩ (fun w => tmv C 4 base s w)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
  have hva : ∀ w ∈ [x, y, z], w ∈ validAfter (maddJ p256.rcb3Slots ⟨x, y, z⟩
      ⟨608, 640, 672⟩ ⟨x, y, z⟩) [x, y, z, 608, 640] := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨l0, e0⟩ := v x (hva x (by simp))
  obtain ⟨l1, e1⟩ := v (y) (hva (y) (by simp))
  obtain ⟨l2, e2⟩ := v (z) (hva (z) (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover
      (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide), ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · rw [e0, e1, e2]
    rw [Prod.mk.injEq, Prod.mk.injEq] at hv
    obtain ⟨vx, vy, vz⟩ := hv
    simp only at vx vy vz
    rw [vx, vy, vz]
    exact InvJ.madd hL ha hQ hd hJ (invJ_z_ne hL hJ hZ) hne

/-- `p = 2 p` in place, for `p` at `x` (`T` or `J`). -/
theorem dblA_ok {C : Curve} (hL : Law C) (ha : AM3 C) (F : Field) (hF : FieldOk F) (hk : F.S.k = 4)
    (hm : F.S.m = C.p) (hu : UnitMod C.p (2 ^ 256)) {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 704 ∧ y = 736 ∧ z = 768 ∨ x = 1632 ∧ y = 1664 ∧ z = 1696) (hlt : ∀ w ∈ [x, y, z], wordsVal s.mem base w 4 < C.p)
    {Q : Point C} (hQ : Spec.Weierstrass.onCurve C Q = true)
    (hJ : InvJ C (tmv C 4 base s x) (tmv C 4 base s (y)) (tmv C 4 base s (z)) Q) :
    WP isa (fprog F (dblJMul p256.rcb3Slots ⟨x, y, z⟩ ⟨x, y, z⟩)) s fun s' =>
      Kp s s' ∧ Unch base [(x, 96), (800, 192), (3840, 256)] s.mem s'.mem ∧
      (∀ w ∈ [x, y, z], wordsVal s'.mem base w 4 < C.p) ∧
      InvJ C (tmv C 4 base s' x) (tmv C 4 base s' (y)) (tmv C 4 base s' (z))
        (Spec.Weierstrass.add Q Q) := by
  have hn := hw.nowrap
  refine WP.mono (fp4_ok F hF hk hm hu hw _ [x, y, z]
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) hlt
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)) fun s' ⟨K, v⟩ => ?_
  have hv := dblIP_run p256.rcb3Slots ⟨x, y, z⟩ (fun w => tmv C 4 base s w)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
  have hva : ∀ w ∈ [x, y, z], w ∈ validAfter (dblJMul p256.rcb3Slots ⟨x, y, z⟩
      ⟨x, y, z⟩) [x, y, z] := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨l0, e0⟩ := v x (hva x (by simp))
  obtain ⟨l1, e1⟩ := v (y) (hva (y) (by simp))
  obtain ⟨l2, e2⟩ := v (z) (hva (z) (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover
      (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide), ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · rw [e0, e1, e2]
    exact InvJ.dbl' hL ha hQ hJ hv

/-- `p` to projective coordinates in place, for `p` at `x` (`T` or `J`) of a
point other than `O`: a representative. -/
theorem fromJA_ok {C : Curve} (F : Field) (hF : FieldOk F) (hk : F.S.k = 4)
    (hm : F.S.m = C.p) (hu : UnitMod C.p (2 ^ 256)) {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 704 ∧ y = 736 ∧ z = 768 ∨ x = 1632 ∧ y = 1664 ∧ z = 1696) (hlt : ∀ w ∈ [x, y, z], wordsVal s.mem base w 4 < C.p)
    (hz : wordsVal s.mem base 160 4 = 0) {Q : Point C}
    (hJ : InvJ C (tmv C 4 base s x) (tmv C 4 base s (y)) (tmv C 4 base s (z)) Q)
    (hQ : Q ≠ .infinity) :
    WP isa (fprog F (fromJ p256.rcb3Slots ⟨x, y, z⟩ ⟨160, 160, 160⟩ ⟨x, y, z⟩)) s fun s' =>
      Kp s s' ∧ Unch base [(x, 96), (800, 192), (3840, 256)] s.mem s'.mem ∧
      (∀ w ∈ [x, y, z], wordsVal s'.mem base w 4 < C.p) ∧
      Rep C (tmv C 4 base s' x) (tmv C 4 base s' (y)) (tmv C 4 base s' (z)) Q := by
  have hn := hw.nowrap
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  refine WP.mono (fp4_ok F hF hk hm hu hw _ [x, y, z, 160]
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hlt _ (by simp)
      · exact hlt _ (by simp)
      · exact hlt _ (by simp)
      · rw [hz]; exact hp0)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)) fun s' ⟨K, v⟩ => ?_
  have hv := fromJIP_run p256.rcb3Slots ⟨x, y, z⟩ ⟨160, 160, 160⟩ (fun w => tmv C 4 base s w)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
  have hva : ∀ w ∈ [x, y, z], w ∈ validAfter (fromJ p256.rcb3Slots ⟨x, y, z⟩
      ⟨160, 160, 160⟩ ⟨x, y, z⟩) [x, y, z, 160] := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨l0, e0⟩ := v x (hva x (by simp))
  obtain ⟨l1, e1⟩ := v (y) (hva (y) (by simp))
  obtain ⟨l2, e2⟩ := v (z) (hva (z) (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover
      (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide), ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · rw [Prod.mk.injEq, Prod.mk.injEq] at hv
    obtain ⟨vx, vy, vz⟩ := hv
    simp only at vx vy vz
    have h0 : tmv C 4 base s 160 = 0 := by simp only [tmv]; rw [hz]; exact toM_zero _ _
    rw [e0, e1, e2, vx, vy, vz, h0, Lean.Grind.AddCommMonoid.add_zero]
    exact invJ_rep_ne hJ hQ

/-- `R = J + T` by Algorithm 4, for `J` and `T` representing `Q₁` and `Q₂`. -/
theorem rcbA_ok {C : Curve} (hL : Law C) (ha3 : AM3 C) (F : Field) (hF : FieldOk F) (hk : F.S.k = 4)
    (hm : F.S.m = C.p) (hu : UnitMod C.p (2 ^ 256)) {s : State} {base : Addr} (hw : WsReg s base)
    (hlt : ∀ x ∈ [256, 1344, 1632, 1664, 1696, 704, 736, 768], wordsVal s.mem base x 4 < C.p)
    {P Q : Point C} (hP : Spec.Weierstrass.onCurve C P = true) (hQ : Spec.Weierstrass.onCurve C Q = true)
    (ha : tmv C 4 base s 256 = Fin.ofNat C.p C.a) (hb : tmv C 4 base s 1344 = Fin.ofNat C.p C.b)
    (hR : Rep C (tmv C 4 base s 1632) (tmv C 4 base s 1664) (tmv C 4 base s 1696) P)
    (hD : Rep C (tmv C 4 base s 704) (tmv C 4 base s 736) (tmv C 4 base s 768) Q) :
    WP isa (fprog F (CombForm.m3.ops false p256.rcb3Slots ⟨1632, 1664, 1696⟩ ⟨704, 736, 768⟩ ⟨512, 544, 576⟩)) s
      fun s' => Kp s s' ∧ Unch base [(512, 32), (544, 32), (576, 32), (800, 192), (3840, 256)] s.mem s'.mem ∧
        (∀ x ∈ [512, 544, 576], wordsVal s'.mem base x 4 < C.p) ∧
        Rep C (tmv C 4 base s' 512) (tmv C 4 base s' 544) (tmv C 4 base s' 576) (Spec.Weierstrass.add P Q) := by
  obtain ⟨⟨cv, wh, m, k, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩ := F
  dsimp only at hk hm
  subst hk hm
  have hn := hw.nowrap
  generalize hS : p256.rcb3Slots = S
  obtain hSa : S.a = 256 := hS ▸ rfl
  obtain hSb : S.b3 = 1344 := hS ▸ rfl
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ : S.t0 = 800 ∧ S.t1 = 832 ∧ S.t2 = 864 ∧ S.t3 = 896 ∧ S.t4 = 928 ∧
      S.t5 = 960 := by rw [← hS]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain hW : rcbW S ⟨512, 544, 576⟩ = [800, 832, 864, 896, 928, 960, 512, 544, 576] := by
    simp only [rcbW, t0, t1, t2, t3, t4, t5]
  obtain hRd : rcbR S ⟨1632, 1664, 1696⟩ ⟨704, 736, 768⟩ = [256, 1344, 1632, 1664, 1696, 704, 736, 768] := by
    simp only [rcbR, hSa, hSb]
  obtain hA : RcbApart S ⟨1632, 1664, 1696⟩ ⟨704, 736, 768⟩ ⟨512, 544, 576⟩ := by
    refine ⟨by rw [hW]; decide, fun x hx => ?_⟩
    rw [hRd] at hx; rw [hW]
    revert x; decide
  obtain hI : Inv 4 base C.p (· ∈ accSl) [256, 1344, 1632, 1664, 1696, 704, 736, 768]
      (fun x => tmv C 4 base s x) s :=
    ⟨hw, by decide, hlt, fun _ _ => rfl⟩
  rw [ops_eq]
  refine WP.mono (ofN_ok (M := p256.MP') (F := ⟨⟨cv, wh, C.p, 4, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩)
    hF rfl accLay (fun x hx => by have := (by decide : ∀ x ∈ accSl, x < 4095) x hx; exact this) hu
    (formN_ok .m3 false) hA
    (fun x hx => by rw [hW, hRd] at hx; revert x; decide)
    hI (fun x hx => by rw [hRd] at hx; exact hx)) fun s₁ ⟨K₁, I₁, v₁, _⟩ => ?_
  obtain hT : ∀ x ∈ [512, 544, 576], x ∈ [(Pt.mk 512 544 576).x, (Pt.mk 512 544 576).y,
      (Pt.mk 512 544 576).z] ++ [256, 1344, 1632, 1664, 1696, 704, 736, 768] := fun x hx => List.mem_append_left _ hx
  refine ⟨K₁.kp, ?_, fun x hx => I₁.lt x (hT x hx), ?_⟩
  · have U₁ : Unch base ((rcbW S ⟨512, 544, 576⟩).map (fun w => (w, 8 * 4)) ++ [(own 4, 64 * 4)])
        s.mem s₁.mem := fun x hx => K₁.mem x hx
    rw [hW] at U₁
    exact U₁.cover (by decide)
  · simp only [tmv]
    obtain h512 : toM C.p (2 ^ (64 * 4)) (wordsVal s₁.mem base 512 4) = _ := I₁.val 512 (hT 512 (by simp))
    obtain h544 : toM C.p (2 ^ (64 * 4)) (wordsVal s₁.mem base 544 4) = _ := I₁.val 544 (hT 544 (by simp))
    obtain h576 : toM C.p (2 ^ (64 * 4)) (wordsVal s₁.mem base 576 4) = _ := I₁.val 576 (hT 576 (by simp))
    rw [h512, h544, h576]
    rw [Prod.mk.injEq, Prod.mk.injEq] at v₁
    obtain ⟨vx, vy, vz⟩ := v₁
    rw [show (⟨512, 544, 576⟩ : Pt).x = 512 from rfl] at vx
    rw [show (⟨512, 544, 576⟩ : Pt).y = 544 from rfl] at vy
    rw [show (⟨512, 544, 576⟩ : Pt).z = 576 from rfl] at vz
    rw [vx, vy, vz]
    have rσ : ∀ i, rcbσ S ⟨1632, 1664, 1696⟩ ⟨704, 736, 768⟩ ⟨512, 544, 576⟩ i =
        ([800, 832, 864, 896, 928, 960, 512, 544, 576] ++ [256, 1344, 1632, 1664, 1696, 704, 736, 768]).getD i 256 := by
      intro i; rw [rcbσ, hW, hRd, hSa]
    refine formN_rep (f := .m3) (aff := false)
      (e := fun y => tmv C 4 base s (rcbσ S ⟨1632, 1664, 1696⟩ ⟨704, 736, 768⟩ ⟨512, 544, 576⟩ y))
      hL ha3 hP hQ ?_ ?_ (fun h => absurd h (by decide)) ?_ ?_
    · show tmv C 4 base s (rcbσ _ _ _ _ 9) = _; rw [rσ]; exact ha
    · show tmv C 4 base s (rcbσ _ _ _ _ 10) = _; rw [rσ]; exact hb
    · show Rep C (tmv C 4 base s (rcbσ _ _ _ _ 11)) (tmv C 4 base s (rcbσ _ _ _ _ 12))
        (tmv C 4 base s (rcbσ _ _ _ _ 13)) P
      rw [rσ, rσ, rσ]; exact hR
    · show Rep C (tmv C 4 base s (rcbσ _ _ _ _ 14)) (tmv C 4 base s (rcbσ _ _ _ _ 15))
        (tmv C 4 base s (rcbσ _ _ _ _ 16)) Q
      rw [rσ, rσ, rσ]; exact hD

end

/-! ## The entry -/

/-- The entry of step `q` (`s1 = q`, after the decrement), for the comb
`c = hCmbA nc q` in round `i = hRnd nc q`, of `B` the five words at `KC`:
`D` the affine entry `hIdx` of row `c`, in Montgomery's form, with `Z` the one
at `ONEP`, and the mask of the top tooth's complement in `PT`'s first word. -/
theorem selectA_ok (F : Field) {nc p : Nat} {comb : List (List (Nat × Nat))} (hl : comb.length = nc)
    (hh : ∀ j < nc, (comb.getD j []).length = 64) (hp0 : 0 < p) (hp : p < 2 ^ 256) (hnc : nc ≤ 19)
    {s : State} {base T : Addr} (hw : WsReg s base) {q : Nat} (hq : q < 2 * nc)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 q) (h2 : s.gpr .s4 = T)
    (hT : TabH nc (Impl.Weierstrass.tcombWords 4 (2 ^ 256) p comb) s base T) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.selectA (c4 F) nc)) s fun s' =>
      wordsVal s'.mem base 608 4 = montOf p (combAt comb (hCmbA nc q)
        (hIdx (wordsVal s.mem base 1536 5) 7 2 (hCmbA nc q) (hRnd nc q))).1 ∧
      wordsVal s'.mem base 640 4 = montOf p (combAt comb (hCmbA nc q)
        (hIdx (wordsVal s.mem base 1536 5) 7 2 (hCmbA nc q) (hRnd nc q))).2 ∧
      wordsVal s'.mem base 672 4 = wordsVal s.mem base 224 4 ∧
      word s'.mem base 1024 = maskOf (!hTop (wordsVal s.mem base 1536 5) 7 2 (hCmbA nc q) (hRnd nc q)) ∧
      Unch base [(608, 96), (1024, 8)] s.mem s'.mem ∧ Rest selRegs s s' := by
  have hn := hw.nowrap
  have hc := hCmbA_lt hq
  have hr := hRnd_le nc q
  generalize hB : wordsVal s.mem base 1536 5 = B
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.selectA (c4 F) nc = Impl.Ecdsa.RISCV64.CombH.Cfg.selectA p256 nc from rfl,
    Impl.Ecdsa.RISCV64.CombH.Cfg.selectA]
  simp only [List.append_assoc]
  -- The comb and the bit.
  refine WP.block_append (WP.mono (posA_ok (by omega_using [hnc]) hq h1) fun s₁ ⟨c₁, p₁, r₁, m₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  -- The window.
  refine WP.block_append (WP.mono (window_ok hw₁ (p := 14 * hCmbA nc q + hRnd nc q) (by omega_using [hc, hnc, hr]) p₁)
    fun s₂ ⟨t₂, r₂, m₂⟩ => ?_)
  rw [m₁, hB] at t₂
  obtain hw₂ := hw₁.of_rest r₂
  -- The digit.
  refine WP.block_append (WP.mono (digit_ok hw₂) fun s₃ ⟨t₃, pt₃, O₃, r₃⟩ => ?_)
  obtain ⟨ei, et⟩ := teeth_eq (x := s₂.gpr .t6) (B := B) (c := hCmbA nc q) (i := hRnd nc q) t₂
  rw [ei] at t₃
  rw [et] at pt₃
  obtain hw₃ := hw₂.of_rest r₃
  generalize hix : hIdx B 7 2 (hCmbA nc q) (hRnd nc q) = ix at t₃
  obtain hix64 : ix < 64 := hix ▸ VG.Proof.Weierstrass.hIdx_lt B 7 2 _ _
  -- The masks.
  refine WP.block_append (WP.mono Comb.masks_ok fun s₄ ⟨v₄, r₄, m₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  -- The row.
  obtain c₄ : s₄.gpr .t5 = BitVec.ofNat 64 (hCmbA nc q) := by
    rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), c₁]
  obtain e2 : s₄.gpr .s4 = T := by
    rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2]
  refine WP.block_append (WP.mono (row_ok (by omega_using [hc, hnc]) c₄) fun s₅ ⟨a₅, a7₅, r₅, m₅⟩ => ?_)
  rw [e2] at a₅
  obtain hw₅ := hw₄.of_rest r₅
  obtain U₅ : Unch base [(1024, 8)] s.mem s₅.mem := by
    rw [m₅, m₄, ← m₁, ← m₂]; exact O₃.unch
  obtain hT₅ : TabH nc (Impl.Weierstrass.tcombWords 4 (2 ^ 256) p comb) s₅ base T :=
    hT.of_unch (by rw [r₅.rd, r₄.rd, r₃.rd, r₂.rd, r₁.rd]) (by simp) U₅
  obtain hm₅ : ∀ c < 6, s₅.gpr (maskReg c) = maskOf (ix.testBit c) := fun c hc => by
    rw [r₅.gpr _ (by
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), v₄ c hc, t₃, BitVec.getLsbD_ofNat]
    simp only [show c < 64 by omega_using [hc], decide_true, Bool.true_and]
  -- The scans.
  refine WP.block_append (WP.mono (WP.rdwr (scans_ok hc 8 (Nat.le_refl _) hw₅ hT₅ a₅ a7₅ hm₅))
    fun s₆ ⟨⟨v₆, O₆, k₆⟩, rd₆, wr₆, sp₆⟩ => ?_)
  obtain r₆ : Rest treeRegs s₅ s₆ := ⟨k₆.1, rd₆, wr₆, sp₆⟩
  obtain hw₆ := hw₅.of_rest r₆
  -- `Z = 1`.
  refine WP.mono (copy_ok 4 hw₆ (o := 672) (a := 224) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₇ ⟨e₇, r₇, O₇⟩ => ?_
  -- What the slots hold.
  obtain hD : ∀ q' < 8, word s₇.mem base (608 + 8 * q') =
      if q' < 4 then Impl.Weierstrass.wordOf (montOf p (combAt comb (hCmbA nc q) ix).1) q'
      else Impl.Weierstrass.wordOf (montOf p (combAt comb (hCmbA nc q) ix).2) (q' - 4) := by
    intro q' hq'
    rw [O₇.word (by omega_using [hq']) (by omega_using [hq']), v₆ q' hq', a₅, Nat.mod_eq_of_lt hix64,
      entry_word hl hh hT₅ hc hix64 hq']
  obtain hpx : montOf p (combAt comb (hCmbA nc q) ix).1 < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain hpy : montOf p (combAt comb (hCmbA nc q) ix).2 < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain U₆ : Unch base [(1024, 8), (608, 64)] s.mem s₆.mem := U₅.trans O₆.unch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpx fun i hi => ?_
    rw [hD i (by omega_using [hi])]; simp only [show i < 4 from hi, ↓reduceIte]; rfl
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpy fun i hi => ?_
    rw [show 640 + 8 * i = 608 + 8 * (i + 4) by omega_using [], hD (i + 4) (by omega_using [hi])]
    simp only [show ¬ i + 4 < 4 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]; rfl
  · rw [e₇, U₆.wordsVal (by simp) (by omega_using [])]
  · rw [O₇.word (by omega_using []) (by omega_using []), O₆.word (by omega_using []) (by omega_using []), m₅, m₄, pt₃]
  · exact (U₆.trans O₇.unch).cover (by decide)
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans
      ((r₄.mono (by decide)).trans ((r₅.mono (by decide)).trans ((r₆.mono (by decide)).trans
      (r₇.mono (by decide)))))))

/-! ## A step -/

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- `o = D`, for `o` at `x` (`T` or `J`). -/
theorem cpA_ok {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 704 ∧ y = 736 ∧ z = 768 ∨ x = 1632 ∧ y = 1664 ∧ z = 1696) :
    WP isa (.block (copy 4 x 608 ++ copy 4 (y) 640 ++ copy 4 (z) 672)) s fun s' =>
      Rest [.t0] s s' ∧ Unch base [(x, 96)] s.mem s'.mem ∧ wordsVal s'.mem base x 4 = wordsVal s.mem base 608 4 ∧
      wordsVal s'.mem base (y) 4 = wordsVal s.mem base 640 4 ∧
      wordsVal s'.mem base (z) 4 = wordsVal s.mem base 672 4 := by
  have hn := hw.nowrap
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (copy_ok 4 hw (o := x) (a := 608) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide))
    fun s₁ ⟨e₁, r₁, O₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  refine WP.block_append (WP.mono (copy_ok 4 hw₁ (o := y) (a := 640) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide))
    fun s₂ ⟨e₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine WP.mono (copy_ok 4 hw₂ (o := z) (a := 672) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide))
    fun s₃ ⟨e₃, r₃, O₃⟩ => ⟨(r₁.trans r₂).trans r₃, ?_, ?_, ?_, ?_⟩
  · exact ((O₁.unch.trans O₂.unch).trans O₃.unch).cover (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
  · rw [O₃.wordsVal (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by omega_using [hx]),
      O₂.wordsVal (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by omega_using [hx]), e₁]
  · rw [O₃.wordsVal (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by omega_using [hx]), e₂,
      O₁.wordsVal (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)]
  · rw [e₃, O₂.wordsVal (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide),
      O₁.wordsVal (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)]

/-- What the steps write: `R`, `D`, `T`, the temporaries, `ACC`, `PT`, `J`
and the field functions' own space. -/
abbrev stepWA : List (Nat × Nat) := [(512, 544), (1632, 96), (3840, 256)]

/-- The loop's invariant at `s1 = j`: `J` stands for `[aJ j]P` once set,
`T` for `[aT j]P` once set. -/
structure HInvA (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (nc : Nat) (base T : Addr)
    (s₀ s : State) (j : Nat) : Prop where
  ws : WsReg s base
  ctr : s.gpr .s1 = BitVec.ofNat 64 j
  keep : Kc s₀ s
  unch : Unch base stepWA s₀.mem s.mem
  tab : TabH nc (hWords C.p tbl) s base T
  jlt : j < 2 * nc → ∀ x ∈ [1632, 1664, 1696], wordsVal s.mem base x 4 < C.p
  jrep : j < 2 * nc → InvJ C (tmv C 4 base s 1632) (tmv C 4 base s 1664) (tmv C 4 base s 1696)
    (zmul (aJ (bOf s₀.mem base) nc j) P)
  tlt : j ≤ nc → ∀ x ∈ [704, 736, 768], wordsVal s.mem base x 4 < C.p
  trep : j ≤ nc → InvJ C (tmv C 4 base s 704) (tmv C 4 base s 736) (tmv C 4 base s 768)
    (zmul (aT (bOf s₀.mem base) nc j) P)

/-- A step: from `HInvA … j` to `HInvA … (j - 1)`. -/
theorem stepA_ok {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F .m3 P tbl nc) (hS : HSafe C nc) {base T : Addr} {s₀ : State}
    (hP : HPre C .m3 base T s₀) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 2 * nc) {s : State}
    (hI : HInvA C P tbl nc base T s₀ s j) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.stepA (c4 F) nc) s fun s' => HInvA C P tbl nc base T s₀ s' (j - 1) := by
  have hw := hI.ws
  have hn := hw.nowrap
  have hnc := h.nc19
  have h2 := hS.nc2
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  have hPt := h.hamb.onP
  have hu := hI.unch
  obtain uS : ∀ d, d + 32 ≤ 512 ∨ 1056 ≤ d → d + 32 ≤ 1632 ∨ 1728 ≤ d → d + 32 ≤ 3840 →
      wordsVal s.mem base d 4 = wordsVal s₀.mem base d 4 := fun d h1 h2 h3 =>
    hu.wordsVal (by simp; omega_using [h1, h2, h3]) (by omega_using [h3])
  obtain hB : wordsVal s.mem base 1536 5 = bOf s₀.mem base :=
    hu.wordsVal (by simp) (by omega_using [])
  generalize hBv : bOf s₀.mem base = B at hB
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.stepA, Impl.Ecdsa.RISCV64.CombH.Cfg.tailA, Impl.Ecdsa.RISCV64.CombH.Cfg.cpPt,
    Impl.Ecdsa.RISCV64.CombH.Cfg.cpPt,
    show (c4 F).pt TX TY TZ = p256.pt TX TY TZ from rfl, show p256.pt TX TY TZ = ⟨704, 736, 768⟩ from rfl,
    show (c4 F).pt DX DY DZ = p256.pt DX DY DZ from rfl, show p256.pt DX DY DZ = ⟨608, 640, 672⟩ from rfl,
    show Impl.Ecdsa.RISCV64.CombH.Cfg.accJ (c4 F) = p256.pt 49 50 51 from rfl,
    show p256.pt 49 50 51 = ⟨1632, 1664, 1696⟩ from rfl,
    show (c4 F).rcb3Slots = p256.rcb3Slots from rfl, show (c4 F).FP = F from rfl, show (c4 F).n = 4 from rfl]
  -- `s1 -= 1` and the entry.
  refine WP.seq (wp_decCounter hj1 hI.ctr fun s₁ u₁ => ?_)
  obtain hw₁ := hw.of_kc (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))
  refine WP.mono (selectA_ok F h.hamb.len (fun c hc => h.hamb.lenH c hc) hp0 h.plt hnc hw₁ (q := j - 1)
    (by omega_using [hj, hj1]) u₁.gpr
    (by rw [u₁.other _ (by decide), hI.keep.gpr _ (by decide) (by decide), hP.s4])
    (hI.tab.of_mem u₁.rd fun x _ => by rw [u₁.mem])) fun s₂ ⟨dx₂, dy₂, dz₂, pt₂, U₂, r₂⟩ => ?_
  rw [u₁.mem, hB] at dx₂ dy₂ pt₂
  rw [u₁.mem] at dz₂ U₂
  rw [uS 224 (by omega_using []) (by omega_using []) (by omega_using []), hP.one] at dz₂
  obtain hw₂ := hw₁.of_rest r₂
  generalize hcq : hCmbA nc (j - 1) = c at dx₂ dy₂ pt₂
  generalize hiq : hRnd nc (j - 1) = i at dx₂ dy₂ pt₂
  obtain hc : c < nc := hcq ▸ hCmbA_lt (by omega_using [hj, hj1])
  generalize hE : combAt tbl c (hIdx B 7 2 c i) = E at dx₂ dy₂
  -- The negation.
  refine WP.seq (WP.mono (negate_ok F h.field h.k hw₂
    (by rw [U₂.wordsVal (by simp) (by omega_using []), uS 160 (by omega_using []) (by omega_using [])
      (by omega_using []), hP.zero])
    (by rw [dy₂, h.m]; exact Nat.mod_lt _ hp0) pt₂) fun s₃ ⟨dy₃, U₃, K₃⟩ => ?_)
  rw [dy₂, h.m] at dy₃
  obtain hw₃ := hw₂.of_kp K₃
  obtain e₃ : ∀ d, (d + 32 ≤ 640 ∨ 672 ≤ d) → (d + 32 ≤ 992 ∨ 1024 ≤ d) → d + 32 ≤ 3840 →
      wordsVal s₃.mem base d 4 = wordsVal s₂.mem base d 4 := fun d h1 h2 h3 =>
    U₃.wordsVal (by simp; omega_using [h1, h2, h3]) (by omega_using [h3])
  obtain ex : wordsVal s₃.mem base 608 4 = montOf C.p E.1 := by
    rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), dx₂]
  obtain ez : wordsVal s₃.mem base 672 4 = 2 ^ 256 % C.p := by
    rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), dz₂]
  obtain hD : Rep C (tmv C 4 base s₃ 608) (tmv C 4 base s₃ 640) (tmv C 4 base s₃ 672)
      (zmul (hDig B 7 2 c i) P) := by
    simp only [tmv]
    rw [ex, ez, dy₃, ← hE]
    exact entryH_rep h hc
  obtain hz1 : tmv C 4 base s₃ 672 = 1 := by simp only [tmv]; rw [ez]; exact toM_one h.unit
  obtain hDlt : ∀ x ∈ [608, 640, 672], wordsVal s₃.mem base x 4 < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | rfl
    · rw [ex]; exact Nat.mod_lt _ hp0
    · rw [dy₃]; split
      · exact Nat.mod_lt _ hp0
      · exact Nat.mod_lt _ hp0
    · rw [ez]; exact Nat.mod_lt _ hp0
  obtain c₃ : s₃.gpr .s1 = BitVec.ofNat 64 (j - 1) := by
    rw [K₃.gpr _ (by decide), r₂.gpr _ (by decide), u₁.gpr]
  obtain U₃' : Unch base [(608, 96), (1024, 8), (992, 32), (3840, 256), (640, 32)] s.mem s₃.mem := by
    exact U₂.trans U₃
  obtain Kc₃ : Kc s₀ s₃ := ((hI.keep.trans (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))).trans
    (Kc.of_rest r₂)).trans K₃.kc
  obtain hT₃ : TabH nc (hWords C.p tbl) s₃ base T :=
    hI.tab.of_unch (by rw [K₃.rd, r₂.rd, u₁.rd]) (by decide) U₃'
  obtain eS : ∀ d ∈ [1632, 1664, 1696, 704, 736, 768], wordsVal s₃.mem base d 4 = wordsVal s.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact U₃'.wordsVal (by simp) (by omega_using [])
  obtain U₃₀ : Unch base stepWA s₀.mem s₃.mem := (hu.trans U₃').cover (by decide)
  obtain jlt₃ : j < 2 * nc → ∀ x ∈ [1632, 1664, 1696], wordsVal s₃.mem base x 4 < C.p := fun hl x hx => by
    rw [eS x (by simp at hx ⊢; omega_using [hx])]; exact hI.jlt hl x hx
  obtain jrep₃ : j < 2 * nc → InvJ C (tmv C 4 base s₃ 1632) (tmv C 4 base s₃ 1664) (tmv C 4 base s₃ 1696)
      (zmul (aJ B nc j) P) := fun hl => by
    simp only [tmv]; rw [eS 1632 (by simp), eS 1664 (by simp), eS 1696 (by simp), ← hBv]; exact hI.jrep hl
  obtain tlt₃ : j ≤ nc → ∀ x ∈ [704, 736, 768], wordsVal s₃.mem base x 4 < C.p := fun hl x hx => by
    rw [eS x (by simp at hx ⊢; omega_using [hx])]; exact hI.tlt hl x hx
  obtain trep₃ : j ≤ nc → InvJ C (tmv C 4 base s₃ 704) (tmv C 4 base s₃ 736) (tmv C 4 base s₃ 768)
      (zmul (aT B nc j) P) := fun hl => by
    simp only [tmv]; rw [eS 704 (by simp), eS 736 (by simp), eS 768 (by simp), ← hBv]; exact hI.trep hl
  clear eS
  -- `q = nc`: `T = D`.
  rw [liAt_lt (show nc < 2048 by omega_using [hnc])]
  refine WP.seq (wp_li (by omega_using [hnc]) fun s₄ u₄ => WP.block_nil ?_)
  obtain r₄ : Rest [.t0] s₃ s₄ := u₄.rest (by decide)
  obtain c₄ : s₄.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₄.other _ (by decide), c₃]
  refine WP.ite (decide (j - 1 = nc))
    (eval_eq_ofNat s₄ (by omega_using [hj, hnc]) (by omega_using [hnc]) c₄ u₄.gpr) (fun ht => ?_) (fun hf => ?_)
  · obtain hjn : j - 1 = nc := of_decide_eq_true ht
    refine WP.mono (cpA_ok (hw₃.of_rest r₄) (x := 704) (.inl ⟨rfl, rfl, rfl⟩)) fun s₅ ⟨r₅, U₅, vx, vy, vz⟩ => ?_
    rw [u₄.mem] at vx vy vz U₅
    obtain eJ : ∀ d ∈ [1632, 1664, 1696], wordsVal s₅.mem base d 4 = wordsVal s₃.mem base d 4 := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact U₅.wordsVal (by simp) (by omega_using [])
    refine ⟨hw₃.of_rest (r₄.trans r₅), by rw [r₅.gpr _ (by decide), c₄], Kc₃.trans (Kc.of_rest (r₄.trans r₅)),
      (U₃₀.trans U₅).cover (by decide), hT₃.of_unch (by rw [r₅.rd, r₄.rd]) (by decide) U₅,
      fun _ x hx => ?_, fun _ => ?_, fun _ x hx => ?_, fun _ => ?_⟩
    · rw [eJ x hx]; exact jlt₃ (by omega_using [hjn, h2]) x hx
    · simp only [tmv]
      rw [eJ 1632 (by simp), eJ 1664 (by simp), eJ 1696 (by simp), hBv, hjn, ← aJ_top1 h2]
      have := jrep₃ (by omega_using [hjn, h2])
      rwa [show j = nc + 1 by omega_using [hjn, hj1]] at this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | rfl
      · rw [vx]; exact hDlt 608 (by simp)
      · rw [vy]; exact hDlt 640 (by simp)
      · rw [vz]; exact hDlt 672 (by simp)
    · simp only [tmv]
      rw [hjn] at hcq hiq
      rw [vx, vy, vz, hBv, hjn, aT_first, hcq, hiq]
      have hD' := hD
      simp only [tmv] at hD' hz1
      exact InvJ.of_rep01 hD' (.inl hz1)
  -- `q = 0`: `T = T + D`.
  obtain hq1 : j - 1 ≠ nc := of_decide_eq_false hf
  refine WP.seq (wp_li (by decide) fun s₅ u₅ => WP.block_nil ?_)
  obtain r₅ : Rest [.t0] s₃ s₅ := r₄.trans (u₅.rest (by decide))
  obtain m₅ : s₅.mem = s₃.mem := by rw [u₅.mem, u₄.mem]
  obtain c₅ : s₅.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₅.other _ (by decide), c₄]
  refine WP.ite (decide (j - 1 = 0))
    (eval_eq_ofNat s₅ (by omega_using [hj, hnc]) (by decide) c₅ u₅.gpr) (fun ht => ?_) (fun hf => ?_)
  · obtain hj0 : j - 1 = 0 := of_decide_eq_true ht
    obtain hjv : j = 0 + 1 := by omega_using [hj0, hj1]
    rw [hj0] at hcq hiq
    rw [hCmbA_lo (by omega_using [h2]), Nat.sub_zero] at hcq
    rw [hRnd_lo (by omega_using [h2])] at hiq
    subst hcq hiq
    obtain ⟨ne1, -, ne3⟩ := hamb_top_ne h.law hPt h.hamb.dbl hS.ord hS.pos hS.cop hS.odd (nc := nc) (by decide)
      (by decide) hS.top (i := 0) (by decide) B
    obtain hTr := trep₃ (by omega_using [hjv, h2])
    rw [hjv, aT_pre0 h2, hRnd_lo (by omega_using [h2])] at hTr
    refine WP.mono (maddA_ok h.law hS.am3 F h.field h.k h.m h.unit (hw₃.of_rest r₅) (x := 704) (.inl ⟨rfl, rfl, rfl⟩)
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [m₅]
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact tlt₃ (by omega_using [hjv, h2]) 704 (by simp)
        · exact tlt₃ (by omega_using [hjv, h2]) 736 (by simp)
        · exact tlt₃ (by omega_using [hjv, h2]) 768 (by simp)
        · exact hDlt 608 (by simp)
        · exact hDlt 640 (by simp))
      (h.law.onCurve_zmul hPt _) (h.law.onCurve_zmul hPt _) (by simp only [tmv] at hD hz1 ⊢; rw [m₅]; rw [hz1] at hD; exact hD)
      (by simp only [tmv] at hTr ⊢; rw [m₅]; exact hTr) (ne3 (by decide)) ne1) fun s₆ ⟨K₆, U₆, lt₆, R₆⟩ => ?_
    rw [m₅] at U₆
    obtain eJ : ∀ d ∈ [1632, 1664, 1696], wordsVal s₆.mem base d 4 = wordsVal s₃.mem base d 4 := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact U₆.wordsVal (by simp) (by omega_using [])
    refine ⟨(hw₃.of_rest r₅).of_kp K₆, by rw [K₆.gpr _ (by decide), c₅], (Kc₃.trans (Kc.of_rest r₅)).trans K₆.kc,
      (U₃₀.trans U₆).cover (by decide), hT₃.of_unch (by rw [K₆.rd, r₅.rd]) (by decide) U₆,
      fun _ x hx => ?_, fun _ => ?_, fun _ => lt₆, fun _ => ?_⟩
    · rw [eJ x hx]; exact jlt₃ (by omega_using [hjv, h2]) x hx
    · simp only [tmv]
      rw [eJ 1632 (by simp), eJ 1664 (by simp), eJ 1696 (by simp), hBv, hj0, ← aJ_top0 h2, ← hjv]
      exact jrep₃ (by omega_using [hjv, h2])
    · rw [hBv, hj0, aT_zero h2, hRnd_lo (by omega_using [h2]), hCmbA_lo (by omega_using [h2]), Nat.sub_zero]
      rw [h.law.add_zmul hPt] at R₆
      exact R₆
  obtain hq0 : j - 1 ≠ 0 := of_decide_eq_false hf
  -- `q = 2 nc - 1`: `J = D`.
  rw [liAt_lt (show 2 * nc - 1 < 2048 by omega_using [hnc])]
  refine WP.seq (wp_li (by omega_using [hnc]) fun s₆ u₆ => WP.block_nil ?_)
  obtain r₆ : Rest [.t0] s₃ s₆ := r₅.trans (u₆.rest (by decide))
  obtain m₆ : s₆.mem = s₃.mem := by rw [u₆.mem, m₅]
  obtain c₆ : s₆.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₆.other _ (by decide), c₅]
  refine WP.ite (decide (j - 1 = 2 * nc - 1))
    (eval_eq_ofNat s₆ (by omega_using [hj, hnc]) (by omega_using [hnc]) c₆ u₆.gpr) (fun ht => ?_) (fun hf => ?_)
  · obtain hjn : j - 1 = 2 * nc - 1 := of_decide_eq_true ht
    refine WP.mono (cpA_ok (hw₃.of_rest r₆) (x := 1632) (.inr ⟨rfl, rfl, rfl⟩)) fun s₇ ⟨r₇, U₇, vx, vy, vz⟩ => ?_
    rw [m₆] at vx vy vz U₇
    refine ⟨hw₃.of_rest (r₆.trans r₇), by rw [r₇.gpr _ (by decide), c₆], Kc₃.trans (Kc.of_rest (r₆.trans r₇)),
      (U₃₀.trans U₇).cover (by decide), hT₃.of_unch (by rw [r₇.rd, r₆.rd]) (by decide) U₇,
      fun _ x hx => ?_, fun _ => ?_, fun hl => absurd hl (by omega_using [hjn, h2]),
      fun hl => absurd hl (by omega_using [hjn, h2])⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | rfl
      · rw [vx]; exact hDlt 608 (by simp)
      · rw [vy]; exact hDlt 640 (by simp)
      · rw [vz]; exact hDlt 672 (by simp)
    · simp only [tmv]
      rw [hjn] at hcq hiq
      rw [vx, vy, vz, hBv, hjn, aJ_first h2, hcq, hiq]
      have hD' := hD
      simp only [tmv] at hD' hz1
      exact InvJ.of_rep01 hD' (.inl hz1)
  obtain hq2 : j - 1 ≠ 2 * nc - 1 := of_decide_eq_false hf
  -- The doubling before round 0, then `J = J + D`.
  rw [liAt_lt (show nc - 1 < 2048 by omega_using [hnc])]
  refine WP.seq (wp_li (by omega_using [hnc]) fun s₇ u₇ => WP.block_nil ?_)
  obtain r₇ : Rest [.t0] s₃ s₇ := r₆.trans (u₇.rest (by decide))
  obtain m₇ : s₇.mem = s₃.mem := by rw [u₇.mem, m₆]
  obtain c₇ : s₇.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₇.other _ (by decide), c₆]
  obtain hw₇ := hw₃.of_rest r₇
  refine WP.seq (WP.mono (Q := fun (s₈ : State) => WsReg s₈ base ∧ s₈.gpr .s1 = BitVec.ofNat 64 (j - 1) ∧ Kc s₃ s₈ ∧
      Unch base [(1632, 96), (704, 96), (800, 192), (3840, 256)] s₃.mem s₈.mem ∧ s₈.rd = s₃.rd ∧
      (∀ x ∈ [1632, 1664, 1696], wordsVal s₈.mem base x 4 < C.p) ∧
      InvJ C (tmv C 4 base s₈ 1632) (tmv C 4 base s₈ 1664) (tmv C 4 base s₈ 1696)
        (zmul (2 * hAccJ B 7 2 nc (i + 1) + hPre B 7 2 i c) P) ∧
      (j - 1 ≤ nc → (∀ x ∈ [704, 736, 768], wordsVal s₈.mem base x 4 < C.p) ∧
        InvJ C (tmv C 4 base s₈ 704) (tmv C 4 base s₈ 736) (tmv C 4 base s₈ 768) (zmul (aT B nc (j - 1)) P)))
    (WP.ite (decide (j - 1 = nc - 1))
      (eval_eq_ofNat s₇ (by omega_using [hj, hnc]) (by omega_using [hnc]) c₇ u₇.gpr) (fun ht => ?_) (fun hf => ?_))
    (fun s₈ ⟨hw₈, c₈, K₈, U₈, rd₈, jlt₈, J₈, T₈⟩ => ?_))
  · -- `J = 2 J`, `T = 2 T`.
    obtain hjn : j - 1 = nc - 1 := of_decide_eq_true ht
    obtain hjv : j = nc := by omega_using [hjn, hj1, h2]
    have hJr := jrep₃ (by omega_using [hjv, h2])
    rw [hjv] at hJr
    refine WP.seq (WP.mono (dblA_ok h.law hS.am3 F h.field h.k h.m h.unit hw₇ (x := 1632) (.inr ⟨rfl, rfl, rfl⟩)
      (Q := zmul (aJ B nc nc) P)
      (fun y hy => by rw [m₇]; exact jlt₃ (by omega_using [hjv, h2]) y hy) (h.law.onCurve_zmul hPt _)
      (by simp only [tmv] at hJr ⊢; rw [m₇]; exact hJr)) fun s₈ ⟨K₈, U₈, lt₈, R₈⟩ => ?_)
    have hTr := trep₃ (by omega_using [hjv])
    rw [hjv] at hTr
    rw [m₇] at U₈
    obtain eT : ∀ d ∈ [704, 736, 768], wordsVal s₈.mem base d 4 = wordsVal s₃.mem base d 4 := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact U₈.wordsVal (by simp) (by omega_using [])
    refine WP.mono (dblA_ok h.law hS.am3 F h.field h.k h.m h.unit (hw₇.of_kp K₈) (x := 704) (.inl ⟨rfl, rfl, rfl⟩)
      (Q := zmul (aT B nc nc) P)
      (fun y hy => by rw [eT y hy]; exact tlt₃ (by omega_using [hjv]) y hy) (h.law.onCurve_zmul hPt _)
      (by simp only [tmv] at hTr ⊢; rw [eT 704 (by simp), eT 736 (by simp), eT 768 (by simp)]; exact hTr))
      fun s₉ ⟨K₉, U₉, lt₉, R₉⟩ => ?_
    obtain eJ : ∀ d ∈ [1632, 1664, 1696], wordsVal s₉.mem base d 4 = wordsVal s₈.mem base d 4 := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact U₉.wordsVal (by simp) (by omega_using [])
    refine ⟨(hw₇.of_kp K₈).of_kp K₉, by rw [K₉.gpr _ (by decide), K₈.gpr _ (by decide), c₇],
      (Kc.of_rest r₇).trans (K₈.kc.trans K₉.kc), (U₈.trans U₉).cover (by decide), by rw [K₉.rd, K₈.rd, r₇.rd],
      fun x hx => by rw [eJ x hx]; exact lt₈ x hx, ?_, fun _ => ⟨lt₉, ?_⟩⟩
    · simp only [tmv]
      rw [eJ 1632 (by simp), eJ 1664 (by simp), eJ 1696 (by simp)]
      rw [h.law.add_zmul hPt, ← Int.two_mul, aJ_dbl h2, ← hjn, hcq, hiq] at R₈
      simp only [tmv] at R₈
      exact R₈
    · rw [h.law.add_zmul hPt, ← Int.two_mul, aT_dbl h2] at R₉
      rw [hjv]
      exact R₉
  · -- No doubling.
    obtain hq3 : j - 1 ≠ nc - 1 := of_decide_eq_false hf
    obtain hjv : j = j - 1 + 1 := by omega_using [hj1]
    refine WP.block_nil ⟨hw₇, c₇, Kc.of_rest r₇, by rw [m₇]; exact Unch.refl _ _ _, r₇.rd,
      fun x hx => by rw [m₇]; exact jlt₃ (by omega_using [hq2, hj, hj1]) x hx, ?_, fun hl => ⟨?_, ?_⟩⟩
    · have := jrep₃ (by omega_using [hq2, hj, hj1])
      rw [hjv, aJ_pre (by omega_using [hj, hj1]) (by omega_using [hq3, hj1]), hcq, hiq] at this
      simp only [tmv] at this ⊢
      rw [m₇]; exact this
    · intro x hx; rw [m₇]; exact tlt₃ (by omega_using [hl, hq1, hj1]) x hx
    · have := trep₃ (by omega_using [hl, hq1, hj1])
      rw [aT_mid (by omega_using [hq0, hj1]) (by omega_using [hl, hq1, hq3, hj1])] at this
      simp only [tmv] at this ⊢
      rw [m₇]; exact this
  -- `J = J + D`.
  obtain hc1 : c + 1 < nc := hcq ▸ hCmbA_succ_lt (by omega_using [hj, hj1]) hq0 hq1
  obtain hcp : 1 ≤ c ∨ i + 1 < 2 := hcq ▸ hiq ▸ hCmbA_pos (by omega_using [hj, hj1]) hq2
  obtain ⟨ne1, -, ne3⟩ := hamb_acc_ne h.law hPt h.hamb.dbl hS.ord hS.pos hS.cop hS.odd (by decide) (by decide) h2
    hS.span (hiq ▸ Nat.lt_of_le_of_lt (hRnd_le nc (j - 1)) (by decide)) hc1 B
  obtain eD : ∀ d ∈ [608, 640, 672], wordsVal s₈.mem base d 4 = wordsVal s₃.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact U₈.wordsVal (by simp) (by omega_using [])
  refine WP.mono (maddA_ok h.law hS.am3 F h.field h.k h.m h.unit hw₈ (x := 1632) (.inr ⟨rfl, rfl, rfl⟩)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact jlt₈ 1632 (by simp)
      · exact jlt₈ 1664 (by simp)
      · exact jlt₈ 1696 (by simp)
      · rw [eD 608 (by simp)]; exact hDlt 608 (by simp)
      · rw [eD 640 (by simp)]; exact hDlt 640 (by simp))
    (h.law.onCurve_zmul hPt _) (h.law.onCurve_zmul hPt _)
    (by simp only [tmv] at hD hz1 ⊢; rw [eD 608 (by simp), eD 640 (by simp)]; rw [hz1] at hD; exact hD)
    J₈ (ne3 hcp) ne1) fun s₉ ⟨K₉, U₉, lt₉, R₉⟩ => ?_
  obtain eT : ∀ d ∈ [704, 736, 768], wordsVal s₉.mem base d 4 = wordsVal s₈.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact U₉.wordsVal (by simp) (by omega_using [])
  refine ⟨hw₈.of_kp K₉, by rw [K₉.gpr _ (by decide), c₈], (Kc₃.trans K₈).trans K₉.kc,
    ((U₃₀.trans U₈).trans U₉).cover (by decide), hT₃.of_unch (by rw [K₉.rd, rd₈]) (by decide) (U₈.trans U₉),
    fun _ => lt₉, fun _ => ?_, fun hl x hx => by rw [eT x hx]; exact (T₈ hl).1 x hx, fun hl => ?_⟩
  · rw [h.law.add_zmul hPt, Int.add_assoc, ← VG.Proof.Weierstrass.hPre_succ, ← hcq, ← hiq,
      ← aJ_post (by omega_using [hj, hj1]) hq0 hq1] at R₉
    rw [hBv]
    exact R₉
  · simp only [tmv]
    rw [eT 704 (by simp), eT 736 (by simp), eT 768 (by simp), hBv]
    have := (T₈ hl).2
    simp only [tmv] at this
    exact this

end

/-! ## The body -/

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The end: `J` and `T` to projective coordinates, `R = J + T`. -/
theorem endA_ok {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F .m3 P tbl nc) (hS : HSafe C nc) {s : State} {base : Addr} (hw : WsReg s base)
    (hz : wordsVal s.mem base 160 4 = 0)
    (ha : tmv C 4 base s 256 = Fin.ofNat C.p C.a) (hb : tmv C 4 base s 1344 = Fin.ofNat C.p C.b)
    (hlt : ∀ x ∈ [256, 1344, 1632, 1664, 1696, 704, 736, 768], wordsVal s.mem base x 4 < C.p) {a b : Int}
    (hJ : InvJ C (tmv C 4 base s 1632) (tmv C 4 base s 1664) (tmv C 4 base s 1696) (zmul a P))
    (hT : InvJ C (tmv C 4 base s 704) (tmv C 4 base s 736) (tmv C 4 base s 768) (zmul b P))
    (ha0 : zmul a P ≠ .infinity) (hb0 : zmul b P ≠ .infinity) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.endA (c4 F) (c4 F).FP (c4 F).rcb3Slots
        (Impl.Ecdsa.RISCV64.CombH.Cfg.accJ (c4 F))) s fun s' =>
      Kp s s' ∧ Unch base [(512, 544), (1632, 96), (3840, 256)] s.mem s'.mem ∧
      (∀ x ∈ [512, 544, 576], wordsVal s'.mem base x 4 < C.p) ∧
      Rep C (tmv C 4 base s' 512) (tmv C 4 base s' 544) (tmv C 4 base s' 576) (zmul (a + b) P) := by
  have hn := hw.nowrap
  have hPt := h.hamb.onP
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.endA,
    show (c4 F).pt TX TY TZ = p256.pt TX TY TZ from rfl, show p256.pt TX TY TZ = ⟨704, 736, 768⟩ from rfl,
    show (c4 F).pt RX RY RZ = p256.pt RX RY RZ from rfl, show p256.pt RX RY RZ = ⟨512, 544, 576⟩ from rfl,
    show (c4 F).pt ZERO ZERO ZERO = p256.pt ZERO ZERO ZERO from rfl,
    show p256.pt ZERO ZERO ZERO = ⟨160, 160, 160⟩ from rfl,
    show Impl.Ecdsa.RISCV64.CombH.Cfg.accJ (c4 F) = p256.pt 49 50 51 from rfl,
    show p256.pt 49 50 51 = ⟨1632, 1664, 1696⟩ from rfl,
    show (c4 F).rcb3Slots = p256.rcb3Slots from rfl, show (c4 F).FP = F from rfl]
  refine WP.seq (WP.mono (fromJA_ok F h.field h.k h.m h.unit hw (x := 1632) (.inr ⟨rfl, rfl, rfl⟩)
    (fun x hx => hlt x (by simp at hx ⊢; omega_using [hx])) hz hJ ha0) fun s₁ ⟨K₁, U₁, lt₁, R₁⟩ => ?_)
  obtain e₁ : ∀ d ∈ [160, 256, 1344, 704, 736, 768], wordsVal s₁.mem base d 4 = wordsVal s.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact U₁.wordsVal (by simp) (by omega_using [])
  refine WP.seq (WP.mono (fromJA_ok F h.field h.k h.m h.unit (hw.of_kp K₁) (x := 704) (.inl ⟨rfl, rfl, rfl⟩)
    (fun x hx => by rw [e₁ x (by simp at hx ⊢; omega_using [hx])]; exact hlt x (by simp at hx ⊢; omega_using [hx]))
    (by rw [e₁ 160 (by simp)]; exact hz)
    (by simp only [tmv] at hT ⊢; rw [e₁ 704 (by simp), e₁ 736 (by simp), e₁ 768 (by simp)]; exact hT) hb0)
    fun s₂ ⟨K₂, U₂, lt₂, R₂⟩ => ?_)
  obtain e₂ : ∀ d ∈ [256, 1344, 1632, 1664, 1696], wordsVal s₂.mem base d 4 = wordsVal s₁.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact U₂.wordsVal (by simp) (by omega_using [])
  refine WP.mono (rcbA_ok h.law hS.am3 F h.field h.k h.m h.unit ((hw.of_kp K₁).of_kp K₂) (fun x hx => ?_)
    (h.law.onCurve_zmul hPt a) (h.law.onCurve_zmul hPt b)
    (by simp only [tmv] at ha ⊢; rw [e₂ 256 (by simp), e₁ 256 (by simp)]; exact ha)
    (by simp only [tmv] at hb ⊢; rw [e₂ 1344 (by simp), e₁ 1344 (by simp)]; exact hb)
    (by simp only [tmv] at R₁ ⊢; rw [e₂ 1632 (by simp), e₂ 1664 (by simp), e₂ 1696 (by simp)]; exact R₁) R₂)
    fun s₃ ⟨K₃, U₃, lt₃, R₃⟩ => ⟨(K₁.trans K₂).trans K₃, ((U₁.trans U₂).trans U₃).cover (by decide), lt₃, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e₂ 256 (by simp), e₁ 256 (by simp)]; exact hlt 256 (by simp)
    · rw [e₂ 1344 (by simp), e₁ 1344 (by simp)]; exact hlt 1344 (by simp)
    · rw [e₂ 1632 (by simp)]; exact lt₁ 1632 (by simp)
    · rw [e₂ 1664 (by simp)]; exact lt₁ 1664 (by simp)
    · rw [e₂ 1696 (by simp)]; exact lt₁ 1696 (by simp)
    · exact lt₂ 704 (by simp)
    · exact lt₂ 736 (by simp)
    · exact lt₂ 768 (by simp)
  · rw [h.law.add_zmul hPt] at R₃
    exact R₃

/-- What the body writes: `B` and `J`, `R` to `PT`, and the field functions' own space. -/
abbrev bodyWA : List (Nat × Nat) := [(1536, 192), (512, 544), (3840, 256)]

/-- The body: `B = k + c₀` at `KC`, then the `2 nc` steps leave `R`
representing `[hHi B]P`, both rounds of the comb. -/
theorem bodyA_ok {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F .m3 P tbl nc) (hS : HSafe C nc) {s : State} {base T : Addr} (hw : WsReg s base) (h2 : s.gpr .s4 = T)
    (hT : TabH nc (hWords C.p tbl) s base T) (hz : wordsVal s.mem base 160 4 = 0)
    (hone : wordsVal s.mem base 224 4 = 2 ^ 256 % C.p)
    (ha : tmv C 4 base s 256 = Fin.ofNat C.p C.a) (hb : tmv C 4 base s 1344 = Fin.ofNat C.p C.b)
    (hap : wordsVal s.mem base 256 4 < C.p) (hbp : wordsVal s.mem base 1344 4 < C.p)
    {c0 : Nat} (hc0 : c0 + 2 ^ (64 * 4) ≤ 2 ^ (64 * 5)) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.bodyA (c4 F) nc c0) s fun s' =>
      Kc s s' ∧ Unch base bodyWA s.mem s'.mem ∧ TabH nc (hWords C.p tbl) s' base T ∧
      (∀ x ∈ [512, 544, 576], wordsVal s'.mem base x 4 < C.p) ∧
      Rep C (tmv C 4 base s' 512) (tmv C 4 base s' 544) (tmv C 4 base s' 576)
        (zmul (hHi (wordsVal s.mem base 1056 4 + c0) 7 2 nc 0) P) := by
  have hn := hw.nowrap
  have hnc := h.nc19
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.bodyA (c4 F) nc c0 =
      .seq (.seq (.block (Impl.Ecdh.RISCV64.setConst (p256.n + 1) (p256.sl DX) c0 ++
        Impl.Ecdsa.RISCV64.CombH.Cfg.addWords p256 (p256.n + 1) ++ [.li ctr ((2 * nc : Nat) : Int)]))
        (.loop (Impl.Ecdsa.RISCV64.CombH.Cfg.stepA (c4 F) nc) more)) (Impl.Ecdsa.RISCV64.CombH.Cfg.endA (c4 F) (c4 F).FP (c4 F).rcb3Slots
        (Impl.Ecdsa.RISCV64.CombH.Cfg.accJ (c4 F)))
      from rfl,
    show p256.n = 4 from rfl, show p256.sl DX = 608 from rfl, show (4 + 1 : Nat) = 5 from rfl]
  simp only [List.append_assoc]
  refine WP.seq (WP.seq ?_)
  -- `c₀` at `DX`.
  refine WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok 5 hw (o := 608) (x := c0) (by decide)
    (by decide)) fun s₁ ⟨r₁, O₁, e₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  -- `B = k + c₀` at `KC`.
  refine WP.block_append (WP.mono (addWords_ok 5 (by decide) hw₁) fun s₂ ⟨v₂, c₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine wp_li (by omega_using [hnc]) fun s₃ u₃ => WP.block_nil ?_
  obtain hw₃ : WsReg s₃ base := hw₂.of_kc (Kc.of_rest (u₃.rest (ws := [.s1]) (by decide)))
  obtain m₃ : s₃.mem = s₂.mem := u₃.mem
  obtain U₃ : Unch base [(608, 40), (1536, 40)] s.mem s₃.mem := by rw [m₃]; exact O₁.unch.trans O₂.unch
  obtain e₃ : ∀ d, d + 32 ≤ 608 ∨ 648 ≤ d → d + 32 ≤ 1536 ∨ 1576 ≤ d → d + 32 ≤ 4096 →
      wordsVal s₃.mem base d 4 = wordsVal s.mem base d 4 := fun d h1 h2 h3 =>
    U₃.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h3])
  obtain hk : wordsVal s₁.mem base 1056 4 = wordsVal s.mem base 1056 4 :=
    O₁.wordsVal (by omega_using []) (by omega_using [])
  obtain hB : bOf s₃.mem base = wordsVal s.mem base 1056 4 + c0 := by
    have hl := wordsVal_lt s.mem base 1056 4
    have hv := wordsVal_lt s₂.mem base 1536 5
    simp only [kLow, show min 5 4 = 4 from rfl, hk] at v₂
    rw [e₁] at v₂
    show wordsVal s₃.mem base 1536 5 = _
    rw [m₃]
    generalize 2 ^ (64 * 5) = W at hc0 v₂ hv
    generalize 2 ^ (64 * 4) = W' at hc0 hl
    rw [Nat.mod_eq_of_lt (show c0 < W by omega_using [hc0, hl])] at v₂
    rcases Nat.lt_or_ge (s₂.gpr .t3).toNat 1 with hc | hc
    · rw [show (s₂.gpr .t3).toNat = 0 by omega_using [hc], Nat.mul_zero, Nat.add_zero] at v₂; exact v₂
    · exfalso
      have : W * 1 ≤ W * (s₂.gpr .t3).toNat := Nat.mul_le_mul_left _ hc
      omega_using [v₂, this, hl, hc0, hv]
  obtain hT₃ : TabH nc (hWords C.p tbl) s₃ base T :=
    hT.of_unch (by rw [u₃.rd, r₂.rd, r₁.rd]) (by decide) U₃
  obtain eA : ∀ d ∈ [256, 1344], wordsVal s₃.mem base d 4 = wordsVal s.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact e₃ _ (by omega_using []) (by omega_using []) (by omega_using [])
  obtain hP : HPre C .m3 base T s₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u₃.other _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2]
    · rw [e₃ 160 (by omega_using []) (by omega_using []) (by omega_using [])]; exact hz
    · rw [e₃ 224 (by omega_using []) (by omega_using []) (by omega_using [])]; exact hone
    · simp only [tmv]; rw [eA 256 (by simp)]; exact ha
    · simp only [tmv]; rw [show b3At .m3 = 1344 from rfl, eA 1344 (by simp)]; exact hb
    · rw [eA 256 (by simp)]; exact hap
    · rw [show b3At .m3 = 1344 from rfl, eA 1344 (by simp)]; exact hbp
  obtain hI : HInvA C P tbl nc base T s₃ s₃ (2 * nc) :=
    ⟨hw₃, u₃.gpr, Kc.refl _, Unch.refl _ _ _, hT₃, fun hl => absurd hl (Nat.lt_irrefl _),
      fun hl => absurd hl (Nat.lt_irrefl _), fun hl => absurd hl (by omega_using [hS.nc2]),
      fun hl => absurd hl (by omega_using [hS.nc2])⟩
  -- The steps.
  refine countLoop_ok (Inv := fun j s' => HInvA C P tbl nc base T s₃ s' j) (n := 2 * nc) (fun j s' hi => hi.ctr)
    (fun j s' h1 h2 hi => stepA_ok h hS hP h1 h2 hi) (fun s' hi => ?_) (by omega_using [h.nc1])
    (by omega_using [hnc]) hI
  -- `R = J + T`.
  obtain e' : ∀ d ∈ [160, 256, 1344], wordsVal s'.mem base d 4 = wordsVal s₃.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact hi.unch.wordsVal (by simp) (by omega_using [])
  have hj := hi.jlt (by omega_using [hS.nc2])
  have ht := hi.tlt (by omega_using [hS.nc2])
  refine WP.mono (endA_ok h hS hi.ws (by rw [e' 160 (by simp)]; exact hP.zero)
    (by simp only [tmv]; rw [e' 256 (by simp)]; exact hP.a)
    (by simp only [tmv]; rw [e' 1344 (by simp)]; exact hP.b)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e' 256 (by simp)]; exact hP.alt
      · rw [e' 1344 (by simp)]; exact hP.blt
      · exact hj 1632 (by simp)
      · exact hj 1664 (by simp)
      · exact hj 1696 (by simp)
      · exact ht 704 (by simp)
      · exact ht 736 (by simp)
      · exact ht 768 (by simp))
    (hi.jrep (by omega_using [hS.nc2])) (hi.trep (by omega_using [hS.nc2]))
    (aJ_zero_ne h.law h.hamb hS _) (aT_zero_ne h.law h.hamb hS _)) fun s₄ ⟨K₄, U₄, lt₄, R₄⟩ => ?_
  obtain r₀ : Rest [.t0, .t1, .t2, .t3, .t4] s s₂ := (r₁.mono (by decide)).trans r₂
  refine ⟨((Kc.of_rest r₀).trans ((Kc.of_rest (u₃.rest (ws := [.s1]) (by decide))).trans hi.keep)).trans K₄.kc,
    ((U₃.trans hi.unch).trans U₄).cover (by decide), hi.tab.of_unch K₄.rd (by decide) U₄, lt₄, ?_⟩
  rw [aJ_aT hS.nc2, hB] at R₄
  exact R₄

end

end VG.Proof.Ecdsa.RISCV64.CombH
