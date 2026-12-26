module

import VerifiedGarbage.Proof.MlKem.Arm.Common
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlKem.Arm.Keccak
public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Blocks
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Rc2.PairMem
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Sign
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Top
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Call
public import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.Sig

/-! ### `MlDsa.Arm.Sign.Prims`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on ARMv7: the primitives it calls

What the proofs need of the implementations of the primitives (`PrimsOk`):
each is verified against its shared contract (`Proof/MlDsa/Contract.lean`) for a
stack that, with the frame of its stack arguments, fits in the `D` bytes the
function gives its calls (`Callee`); and, of the two samplers whose result the
function branches on, that the result is public in their own runs (`RetPub`)
and that they succeed only when the algorithm finishes within `maxBounds`, the
bounds the leakage of signing is stated for.

A callee's precondition is stated of its entry state `E` (`Ent`): its stack
pointer leaves `S` bytes below it, apart from the buffers of the layout, and
its memory agrees with the caller's on those buffers; the entry state of a
call with its arguments in registers is one (`ent_R`), and so is that of a
call with a frame of stack arguments (`ent_S`). For each call of an
arithmetic primitive: what it does (`…At_ok`), and that two runs in the
same layout leak the same (`…At_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlKem.Arm (push2_frame push2_arg addr_sub setWidth_append32)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- What the proofs need of the implementations `P` of the primitives, with
`D` bytes of stack for each call. -/
structure PrimsOk (P : Prims) (D : Nat) where
  ntt : Callee (fun S => nttContract Arm.abi S) 0 D P.ntt
  invNtt : Callee (fun S => nttInvContract Arm.abi S) 0 D P.invNtt
  mul : Callee (fun S => mulContract Arm.abi S) 0 D P.mul
  mulAdd : Callee (fun S => mulAddContract Arm.abi S) 0 D P.mulAdd
  add : Callee (fun S => addContract Arm.abi S) 0 D P.add
  sub : Callee (fun S => subContract Arm.abi S) 0 D P.sub
  rejNTT : Callee (fun S => rejNTTContract Arm.abi S) 0 D P.rejNTT
  expandMask : Callee (fun S => expandMaskContract Arm.abi S) 0 D P.expandMask
  ball : Callee (fun S => sampleInBallContract Arm.abi S) 8 D P.ball
  highBits : Callee (fun S => highBitsContract Arm.abi S) 0 D P.highBits
  lowBits : Callee (fun S => lowBitsContract Arm.abi S) 0 D P.lowBits
  normLt : Callee (fun S => normLtContract Arm.abi S) 0 D P.normLt
  makeHint : Callee (fun S => makeHintContract Arm.abi S) 0 D P.makeHint
  simpleBitPack : Callee (fun S => simpleBitPackContract Arm.abi S) 0 D P.simpleBitPack
  bitPack : Callee (fun S => bitPackContract Arm.abi S) 8 D P.bitPack
  bitUnpack : Callee (fun S => bitUnpackContract Arm.abi S) 8 D P.bitUnpack
  hintBitPack : Callee (fun S => hintBitPackContract Arm.abi S) 8 D P.hintBitPack
  /-- `vg_mldsa_rej_ntt_poly`'s result depends only on its public data (its seed). -/
  rejRet : RetPub (rejNTTContract Arm.abi rejNTT.S) P.rejNTT
  /-- `vg_mldsa_rej_ntt_poly` succeeds only if `RejNTTPoly` finishes within `maxBounds`. -/
  rejMax : ∀ s t s', (rejNTTContract Arm.abi rejNTT.S).pre s → Exec isa P.rejNTT s t s' →
    s'.gpr .r0 = 1 → (rejNTTPoly maxBounds.rejNTT (bytesAt s.mem (State.addr (s.gpr .r0)) 34)).isSome
  /-- `vg_mldsa_sample_in_ball`'s result depends only on its public data (`c̃`). -/
  ballRet : RetPub (sampleInBallContract Arm.abi ball.S) P.ball
  /-- `vg_mldsa_sample_in_ball` succeeds only if `SampleInBall` finishes within `maxBounds`. -/
  ballMax : ∀ s t s', (sampleInBallContract Arm.abi ball.S).pre s → Exec isa P.ball s t s' →
    s'.gpr .r0 = 1 →
    (sampleInBall (s.gpr .r2).toNat maxBounds.ball (bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1).toNat)).isSome
  /-- `D` leaves room for the frames of the calls of the sponge functions. -/
  hD : 8 ≤ D
  hD' : D < 2 ^ 32

/-- `k` with the fact `X` of each run added to its postcondition. -/
def withPost (k : Contract isa) (X : State → State → Prop) : Contract isa :=
  { k with post := fun s s' => k.post s s' ∧ X s s' }

theorem hv_with {c : Prog isa} {k : Contract isa} {X : State → State → Prop}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hx : ∀ s t s', k.pre s → Exec isa c s t s' → X s s') :
    ∀ s, (withPost k X).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (withPost k X).post s s' :=
  fun s hs => let ⟨t, s', e, a, p⟩ := hv s hs; ⟨t, s', e, a, p, hx s t s' hs e⟩

/-! ## Values of arguments -/

theorem toNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 32 v).toNat = v := by
  rw [BitVec.toNat_ofNat]; omega_using [h]

/-! ## The entry state of a callee -/

/-- The entry state `E` of a callee called from `s` in a layout, for a
callee with a stack of `S` bytes: the `S` bytes below its stack pointer
lie apart from the buffers, and its memory agrees with `s`'s on them. -/
structure Ent (D : Nat) (rbs wbs : List (Reg × Nat)) (s : State) (S : Nat) (E : State) : Prop where
  L : Lay D rbs wbs s
  stk : ∀ p l, inB (rbs ++ wbs) p l = true → (belowA E.sp S).Disjoint ⟨pa s p, l⟩
  wf : S ≤ E.sp.toNat
  mem : ∀ p l, inB (rbs ++ wbs) p l = true → ∀ i < l, E.mem (pa s p + BitVec.ofNat 64 i) = s.mem (pa s p + BitVec.ofNat 64 i)

section
variable {D S : Nat} {rbs wbs : List (Reg × Nat)} {s E : State} (En : Ent D rbs wbs s S E)
include En

theorem Ent.poly {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) : polyAt E.mem (pa s p) = polyAt s.mem (pa s p) :=
  polyAt_congr fun k hk => En.mem p 1024 h k hk

theorem Ent.red {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) (hr : Reduced s.mem (pa s p)) :
    Reduced E.mem (pa s p) :=
  reduced_congr (fun k hk => En.mem p 1024 h k hk) hr

theorem Ent.bytes {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) :
    bytesAt E.mem (pa s p) l = bytesAt s.mem (pa s p) l :=
  VG.Proof.MlKem.bytesAt_congr fun k hk => En.mem p l h k hk

theorem Ent.coeff {p : Ptr} (h : inB (rbs ++ wbs) p 1024 = true) {i : Nat} (hi : i < 256) :
    coeffAt E.mem (pa s p) i = coeffAt s.mem (pa s p) i :=
  coeffAt_congr₂ (fun k hk => En.mem p 1024 h k hk) hi

theorem Ent.hint {p : Ptr} {k : Nat} (h : inB (rbs ++ wbs) p (1024 * k) = true) :
    hintAt E.mem (pa s p) k = hintAt s.mem (pa s p) k :=
  hintAt_congr fun x hx => En.mem p _ h x hx

theorem Ent.coeffs {p : Ptr} {len : Nat} (h : inB (rbs ++ wbs) p (len * 4) = true) :
    (List.range len).map (fun i => (coeffAt E.mem (pa s p) i).toNat) =
      (List.range len).map (fun i => (coeffAt s.mem (pa s p) i).toNat) :=
  coeffs_congr fun x hx => En.mem p _ h x (by omega_using [hx])

/-- The stack of the callee, apart from buffers of the layout. -/
theorem Ent.conj {bs : List (Ptr × Nat)} (h : ∀ b ∈ bs, inB (rbs ++ wbs) b.1 b.2 = true) :
    Sig.conj ((List.map (fun r => (bs.map fun b => (⟨pa s b.1, b.2⟩ : Region)).map fun B => r.Disjoint B)
      (stackBelow (State.addr E.sp) S)).flatten) := by
  cases S with
  | zero => exact trivial
  | succ S =>
    simp only [stackBelow, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [Sig.conj_map]
    intro B hB
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    exact En.stk b.1 b.2 (h b hb)

end

/-- The stack of a callee, apart from the regions `bs`. -/
theorem conj_stk {sp : BitVec 32} {S : Nat} (bs : List Region) (h : ∀ B ∈ bs, (belowA sp S).Disjoint B) :
    Sig.conj ((List.map (fun r => bs.map fun B => r.Disjoint B) (stackBelow (State.addr sp) S)).flatten) := by
  cases S with
  | zero => exact trivial
  | succ S =>
    simp only [stackBelow, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [Sig.conj_map]
    exact h

theorem wf0 {S : Nat} {sp : BitVec 32} (h : S ≤ sp.toNat) :
    (match (generalizing := false) S with | 0 => sp.toNat ≤ 2 ^ 32 | n => n ≤ sp.toNat ∧ sp.toNat ≤ 2 ^ 32) := by
  have := sp.isLt
  cases S <;> simp only <;> omega_arith

theorem wf4 {S : Nat} {sp : BitVec 32} (h : S ≤ sp.toNat) (h' : sp.toNat + 4 ≤ 2 ^ 32) :
    (match (generalizing := false) S with
      | 0 => sp.toNat + 4 ≤ 2 ^ 32 | n => n ≤ sp.toNat ∧ sp.toNat + 4 ≤ 2 ^ 32) := by
  cases S <;> simp only <;> omega_arith

/-- The entry state of a call with its arguments in registers. -/
theorem ent_R {D S : Nat} {rbs wbs : List (Reg × Nat)} {s s1 : State} (L : Lay D rbs wbs s)
    (k : Keep argRegs s s1) (hS : S ≤ D) (rd wr : List Region) :
    Ent D rbs wbs s S (s1.callEntry.withRegions rd wr) := by
  refine ⟨L, fun p l h => ?_, ?_, fun p l h i hi => ?_⟩
  · simp only [State.withRegions_sp, State.callEntry_sp, k.sp]
    exact (L.stkD h).sub_left (belowA_sub hS)
  · simp only [State.withRegions_sp, State.callEntry_sp, k.sp]; have := L.sp; omega_using [hS, this]
  · simp only [State.withRegions_mem, State.callEntry_mem, k.mem]

theorem pushed_sp8 (s : State) : (pushed [.r12, .lr] s).sp = s.sp - BitVec.ofNat 32 8 := rfl

/-- The entry state of a call with a frame of stack arguments. -/
theorem ent_S {D S : Nat} {rbs wbs : List (Reg × Nat)} {s s1 : State} (L : Lay D rbs wbs s)
    (k : Keep argRegs s s1) (hS : S + 8 ≤ D) (rd wr : List Region) :
    Ent D rbs wbs s S ((pushed [.r12, .lr] s1).callEntry.withRegions rd wr) := by
  have h8 : 8 ≤ s.sp.toNat := by have := L.sp; omega_using [hS, this]
  refine ⟨L, fun p l h => ?_, ?_, fun p l h i hi => ?_⟩
  · simp only [State.withRegions_sp, State.callEntry_sp, pushed_sp8, k.sp]
    exact (L.stkD h).sub_left fun x hx => belowA_sub (show 8 + S ≤ D by omega_using [hS]) x
      (belowA_push (by have := L.sp; omega_using [hS, this]) x hx)
  · simp only [State.withRegions_sp, State.callEntry_sp, pushed_sp8, k.sp, sp_sub8 h8]; have := L.sp; omega_using [hS, this]
  · simp only [State.withRegions_mem, State.callEntry_mem]
    have f := push2_frame (s := s1) (by rw [k.sp]; exact h8)
    rw [k.mem] at f
    refine f _ fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    have hd := (L.stkD h).sub_left (belowA_sub (show 8 ≤ D by omega_using [hS]))
    intro hc
    refine hd _ (by rw [← k.sp]; exact hc) (Offset.contains_base _ (by omega_using [hi]) (by have := L.nwp h; omega_using [hi, this]))

/-! ## The stack argument of a call with a frame -/

section
variable {D : Nat} {rbs wbs : List (Reg × Nat)} {s s1 : State} (L : Lay D rbs wbs s) (k : Keep argRegs s s1)
include L k

/-- The address and value of the stack argument, in the callee's entry state. -/
theorem stk_arg (hD : 8 ≤ D) (rd wr : List Region) :
    stackArgAddr ((pushed [.r12, .lr] s1).callEntry.withRegions rd wr) 0 = State.addr s.sp - BitVec.ofNat 64 8 ∧
      stackArg ((pushed [.r12, .lr] s1).callEntry.withRegions rd wr) 0 = s1.gpr .r12 := by
  have h8 : 8 ≤ s1.sp.toNat := by rw [k.sp]; have := L.sp; omega_using [hD, this]
  obtain ⟨a0, a1, -⟩ := push2_arg (t := (pushed [.r12, .lr] s1).callEntry.withRegions rd wr) h8 rfl rfl
  rw [← k.sp]; exact ⟨a0, a1⟩

/-- The regions a callee with a frame of stack arguments is given, in the
state after the push. -/
theorem cov_S (hD : 8 ≤ D) {rd wr : List Region} (hc : Covers rd (s.rd ++ s.wr)) (hw : Covers wr s.wr) :
    Covers ((rd ++ [argR s]) ++ wr) ((pushed [.r12, .lr] s1).rd ++ (pushed [.r12, .lr] s1).wr) ∧
      Covers wr (pushed [.r12, .lr] s1).wr := by
  have h8 : 8 ≤ s1.sp.toNat := by rw [k.sp]; have := L.sp; omega_using [hD, this]
  have hwp : (pushed [.r12, .lr] s1).wr = belowA s.sp 8 :: s.wr := by
    rw [VG.Arm.pushed_wr, frame8 h8, k.wr, k.sp]
  rw [VG.Arm.pushed_rd, hwp, k.rd]
  refine ⟨fun x m hx => ?_, fun x m hx => ?_⟩
  · rcases (by simpa only [InRegions, List.mem_append, or_assoc] using hx : ∃ r, (r ∈ rd ∨ r ∈ [argR s] ∨ r ∈ wr) ∧
      r.Contains x m) with ⟨r, (hr | hr | hr), hcr⟩
    · obtain ⟨r', hr', hc'⟩ := hc x m ⟨r, hr, hcr⟩
      rcases List.mem_append.mp hr' with h | h
      · exact ⟨r', List.mem_append_left _ h, hc'⟩
      · exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ h), hc'⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), argR_contains hcr⟩
    · obtain ⟨r', hr', hc'⟩ := hw x m ⟨r, hr, hcr⟩
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hc'⟩
  · obtain ⟨r', hr', hc'⟩ := hw x m hx
    exact ⟨r', List.mem_cons_of_mem _ hr', hc'⟩

omit k in
/-- The stack argument lies apart from the buffers. -/
theorem argR_disj (hD : 8 ≤ D) {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) :
    (argR s).Disjoint ⟨pa s p, l⟩ :=
  (L.stkD h).sub_left fun x hx => belowA_sub hD x (argR_sub s x hx)

omit k in
/-- The stack argument lies above the callee's stack. -/
theorem argR_stk {S : Nat} (hS : S + 8 ≤ D) : (belowA (s.sp - BitVec.ofNat 32 8) S).Disjoint (argR s) := by
  have h8 : 8 ≤ s.sp.toNat := by have := L.sp; omega_using [hS, this]
  have := L.sp; have := s.sp.isLt
  simp only [belowA, argR]
  rw [addr_sub h8]
  exact (Offset.base_disjoint_below _ (by omega_arith)).symm

end

/-! ## Registers of the entry state -/

theorem vR (s : State) (rd wr : List Region) {r : Reg} (hr : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ hr]

theorem vS (s : State) (rd wr : List Region) {r : Reg} (hr : r ∉ linkRegs) :
    ((pushed [.r12, .lr] s).callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ hr, VG.Arm.pushed_gpr]

theorem nl0 : Reg.r0 ∉ linkRegs := by decide
theorem nl1 : Reg.r1 ∉ linkRegs := by decide
theorem nl2 : Reg.r2 ∉ linkRegs := by decide
theorem nl3 : Reg.r3 ∉ linkRegs := by decide

/-! ## Addition and subtraction -/

section
variable {D : Nat} {rbs wbs : List (Reg × Nat)}

/-- The contract of `vg_mldsa_add` (`t = add`) or `vg_mldsa_sub` (`t = sub`). -/
abbrev accC (t : Poly → Poly → Poly) (S : Nat) : Contract isa :=
  accSig.contract Arm.abi
    (pre := fun f g m => Reduced m f ∧ Reduced m g)
    (post := fun f g m m' _ => PolyIs m' f (t (polyAt m f) (polyAt m g)))
    (writeArgs := true)
    (stack := S)

/-- What a call of `vg_mldsa_add` or `vg_mldsa_sub` on `f`, `g` needs of the layout. -/
def accChk (bs wbs : List (Reg × Nat)) (f g : Ptr) : Bool :=
  inB wbs f 1024 && inB bs f 1024 && inB bs g 1024 && sepB bs f 1024 g 1024 && decide (f.1 ∈ bases) &&
    decide (g.1 ∈ bases)

theorem accChk_spec {bs wbs : List (Reg × Nat)} {f g : Ptr} (hc : accChk bs wbs f g = true) :
    inB wbs f 1024 = true ∧ inB bs f 1024 = true ∧ inB bs g 1024 = true ∧ sepB bs f 1024 g 1024 = true ∧
      ([Arg.ptr f, .ptr g].all Arg.ok) = true := by
  simp only [accChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  exact ⟨h1, h2, h3, h4, by simp [Arg.ok, h5, h6]⟩

theorem accPre {t : Poly → Poly → Poly} {S : Nat} {s E : State} (En : Ent D rbs wbs s S E) {f g : Ptr}
    (hc : accChk (rbs ++ wbs) wbs f g = true) (g0 : E.gpr .r0 = s.gpr f.1 + BitVec.ofNat 32 f.2)
    (g1 : E.gpr .r1 = s.gpr g.1 + BitVec.ofNat 32 g.2) (hrd : E.rd = [pR (pa s g)]) (hwr : E.wr = [pR (pa s f)])
    (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    (accC t S).pre E := by
  obtain ⟨_, i1, i2, d12, _⟩ := accChk_spec hc
  sig_pre [accSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [g0, g1, En.L.w i1 (by decide), En.L.w i2 (by decide)]
  exact ⟨wf0 En.wf, hrd, hwr, En.L.disj d12, En.conj (bs := [(f, 1024), (g, 1024)]) (by simp [i1, i2]),
    En.L.fit i1 (by decide), En.L.fit i2 (by decide), En.red i1 rf, En.red i2 rg⟩

theorem accAt_ok {t : Poly → Poly → Poly} {n : String} {c : Prog isa} (C : Callee (fun S => accC t S) 0 D c)
    {s : State} (L : Lay D rbs wbs s) {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true)
    (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    WP isa (callR n c [.ptr f, .ptr g]) s fun s' => PPostB D s s' [(f, 1024)] ∧ CS s s' ∧
      PolyIs s'.mem (pa s f) (t (polyAt s.mem (pa s f)) (polyAt s.mem (pa s g))) := by
  obtain ⟨w1, i1, i2, _, ok⟩ := accChk_spec hc
  refine WP.mono (callR_ok C.ver.1 (by have := C.su; have := C.hS; omega_arith) ok L.sp
    (rd := [pR (pa s g)]) (wr := [pR (pa s f)])
    (fun s1 hA k => accPre (ent_R L k (by have := C.hS; omega_using [this]) _ _) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn2 hA).1) (by rw [vR _ _ _ nl1]; exact (argsIn2 hA).2) rfl rfl rf rg)
    (Covers.append_left (L.cR i2) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, k, hq⟩ => ⟨hpost, hcs, ?_⟩
  obtain ⟨e1, e2⟩ := argsIn2 hA
  sig_post [accSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hq
  simp only [e1, e2, Arg.val, k.mem, L.w i1 (by decide), L.w i2 (by decide)] at hq
  exact hq

theorem accAt_tr {t : Poly → Poly → Poly} {n : String} {c : Prog isa} (C : Callee (fun S => accC t S) 0 D c)
    {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) :
    RelCT isa (fun x y => LRel D rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ Reduced x.mem (pa x g)) ∧
      (Reduced y.mem (pa y f) ∧ Reduced y.mem (pa y g))) (callR n c [.ptr f, .ptr g]) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, ok⟩ := accChk_spec hc
  have hS : C.S ≤ D := by have := C.hS; omega_using [this]
  refine callR_tr C.ver.1 C.ver.2.1 ok fun x y x1 y1 ⟨R, ⟨rfx, rgx⟩, ⟨rfy, rgy⟩⟩ ⟨hAx, kx⟩ ⟨hAy, ky⟩ =>
    ⟨_, _, _, _, accPre (ent_R R.lx kx hS [pR (pa x g)] [pR (pa x f)]) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn2 hAx).1) (by rw [vR _ _ _ nl1]; exact (argsIn2 hAx).2) rfl rfl rfx rgx,
      accPre (ent_R R.ly ky hS [pR (pa y g)] [pR (pa y f)]) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn2 hAy).1) (by rw [vR _ _ _ nl1]; exact (argsIn2 hAy).2) rfl rfl rfy rgy, ?_,
      by rw [kx.rd, kx.wr]; exact Covers.append_left (R.lx.cR i2) (Covers.right (R.lx.cW w1)),
      by rw [kx.wr]; exact R.lx.cW w1,
      by rw [ky.rd, ky.wr]; exact Covers.append_left (R.ly.cR i2) (Covers.right (R.ly.cW w1)),
      by rw [ky.wr]; exact R.ly.cW w1⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [accSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [kx.sp, ky.sp, hx1, hx2, hy1, hy2, Arg.val, R.eq i1, R.eq i2, R.sp, and_self]

theorem addAt_ok {P : Prims} (hP : PrimsOk P D) {s : State} (L : Lay D rbs wbs s) {f g : Ptr}
    (hc : accChk (rbs ++ wbs) wbs f g = true) (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    WP isa (addAt P f g) s fun s' => PPostB D s s' [(f, 1024)] ∧ CS s s' ∧
      PolyIs s'.mem (pa s f) (add (polyAt s.mem (pa s f)) (polyAt s.mem (pa s g))) :=
  accAt_ok (t := add) hP.add L hc rf rg

theorem subAt_ok {P : Prims} (hP : PrimsOk P D) {s : State} (L : Lay D rbs wbs s) {f g : Ptr}
    (hc : accChk (rbs ++ wbs) wbs f g = true) (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    WP isa (subAt P f g) s fun s' => PPostB D s s' [(f, 1024)] ∧ CS s s' ∧
      PolyIs s'.mem (pa s f) (sub (polyAt s.mem (pa s f)) (polyAt s.mem (pa s g))) :=
  accAt_ok (t := sub) hP.sub L hc rf rg

theorem addAt_tr {P : Prims} (hP : PrimsOk P D) {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) :
    RelCT isa (fun x y => LRel D rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ Reduced x.mem (pa x g)) ∧
      (Reduced y.mem (pa y f) ∧ Reduced y.mem (pa y g))) (addAt P f g) fun _ _ => True :=
  accAt_tr (t := add) hP.add hc

theorem subAt_tr {P : Prims} (hP : PrimsOk P D) {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) :
    RelCT isa (fun x y => LRel D rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ Reduced x.mem (pa x g)) ∧
      (Reduced y.mem (pa y f) ∧ Reduced y.mem (pa y g))) (subAt P f g) fun _ _ => True :=
  accAt_tr (t := sub) hP.sub hc

end

end VG.Proof.MlDsa.Arm.Sign

end

end

/-! ### `MlDsa.Arm.Sign.Inv`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on ARMv7: what holds of the state between the pieces

The inputs of the function entered in `σ` (`skOf`, `muOf`, `rndOf`); what
holds of every state of it (`St`: `Top`, the layout, and the inputs where they
were), kept by each piece that writes only where `stChk` allows (`St.step`);
and polynomials in slots of the working space (`Pl`), in families of
consecutive slots (`Fam`), kept by pieces that write apart from them
(`Fam.keep`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The inputs -/

section
variable (p : Params)

/-- `sk`, `μ` and `rnd`, in the state `σ` the function is entered in. -/
abbrev skOf (σ : State) : List Byte := bytesAt σ.mem (State.addr (σ.gpr .r0)) p.skLen
abbrev muOf (σ : State) : List Byte := bytesAt σ.mem (State.addr (σ.gpr .r1)) 64
abbrev rndOf (σ : State) : List Byte := bytesAt σ.mem (State.addr (σ.gpr .r2)) 32

end

/-- The three parameter sets. -/
def Ok3 (p : Params) : Prop := p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87

/-! ## Every state -/

/-- What holds of every state of the function entered in `σ`. -/
structure St (p : Params) (D : Nat) (σ s : State) : Prop where
  top : Top σ s
  lay : Lay D (sgR p) (sgW p) s
  key : bytesAt s.mem (pa s (.r4, 0)) (keyLen p) = bytesAt σ.mem (State.addr (σ.gpr .r0)) (keyLen p)
  mu : bytesAt s.mem (pa s (.r5, 0)) 64 = muOf σ
  rnd : bytesAt s.mem (pa s (.r6, 0)) 32 = rndOf σ

theorem St.pa0 {p : Params} {D : Nat} {σ s : State} (h : St p D σ s) :
    pa s (.r4, 0) = State.addr (σ.gpr .r0) := by
  rw [pa, h.top.regs .r4 (by decide), BitVec.add_zero]; rfl

/-- The key is where it was. -/
theorem St.key' {p : Params} {D : Nat} {σ s : State} (h : St p D σ s) :
    bytesAt s.mem (State.addr (σ.gpr .r0)) (keyLen p) = bytesAt σ.mem (State.addr (σ.gpr .r0)) (keyLen p) :=
  h.pa0 ▸ h.key

theorem St.sk {p : Params} {D : Nat} {σ s : State} (h : St p D σ s) :
    bytesAt s.mem (pa s (.r4, 0)) p.skLen = skOf p σ := by
  rw [h.pa0]; exact encoding_congr (k := .matrix) h.key'

/-- A piece that writes `ws` keeps `St`. -/
def stChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  topChk (sgB p) ws && keepB (sgB p) ws (.r4, 0) (keyLen p) && keepB (sgB p) ws (.r5, 0) 64 &&
    keepB (sgB p) ws (.r6, 0) 32

theorem St.step {p : Params} {D : Nat} {σ s s' : State} (h : St p D σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : stChk p ws = true) : St p D σ s' := by
  simp only [stChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  exact ⟨h.top.step h.lay hP h1, h.lay.post hP (sgB_bases p), (h.lay.keepBytes hP h2).trans h.key,
    (h.lay.keepBytes hP h3).trans h.mu, (h.lay.keepBytes hP h4).trans h.rnd⟩

/-! ## Polynomials in slots -/

/-- Slot `j` holds `f`. -/
abbrev Pl (s : State) (j : Nat) (f : Poly) : Prop := PolyIs s.mem (pa s (pS j)) f

/-- The `m` slots from `b` hold `f 0, …, f (m - 1)`. -/
def Fam (s : State) (b m : Nat) (f : Nat → Poly) : Prop := ∀ j < m, Pl s (b + j) (f j)

/-- The `m` slots from `b` lie apart from `ws`. -/
def famChk (bs : List (Reg × Nat)) (ws : List (Ptr × Nat)) (b m : Nat) : Bool := m == 0 || keepB bs ws (pS b) (1024 * m)

theorem famChk_one {bs : List (Reg × Nat)} {ws : List (Ptr × Nat)} {b m j : Nat} (h : famChk bs ws b m = true) (hj : j < m) :
    keepB bs ws (pS (b + j)) 1024 = true := by
  simp only [famChk, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact absurd hj (Nat.not_lt_zero _)
  · refine keepB_sub h ?_ ?_ <;> simp only [oP] <;> omega_arith

theorem Fam.keep {D : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay D rbs wbs s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) {b m : Nat} {f : Nat → Poly}
    (hc : famChk (rbs ++ wbs) ws b m = true) (h : Fam s b m f) : Fam s' b m f :=
  fun j hj => L.keepPoly hP (famChk_one hc hj) (h j hj)

end VG.Proof.MlDsa.Arm.Sign

end

end

/-! ### `MlDsa.Arm.Sign.PrimsS`, which only this module used -/

section

/-!
# ML-DSA signing on ARMv7: calls of the samplers

As `Prims.lean`, for `vg_mldsa_rej_ntt_poly`, `vg_mldsa_expand_mask_poly` and
`vg_mldsa_sample_in_ball` (whose fifth argument is on the stack). The results
of `RejNTTPoly` and `SampleInBall` are public in two runs whose seeds agree
(`rejCall_tr`, `ballCall_tr`), and they succeed only if the algorithm finishes
within `maxBounds` (`rejCall_ok`, `ballCall_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlKem.Arm (setWidth_append32 push2_arg)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable {D : Nat} {rbs wbs : List (Reg × Nat)}

/-! ## `RejNTTPoly` -/

/-- What a call of `vg_mldsa_rej_ntt_poly` to `a` needs of the layout. -/
def rejChk (bs wbs : List (Reg × Nat)) (a : Ptr) : Bool :=
  inB wbs a 1024 && inB wbs (sc oPS) 2048 && inB bs (sc oRS) 34 && inB bs a 1024 && inB bs (sc oPS) 2048 &&
    sepB bs (sc oRS) 34 a 1024 && sepB bs (sc oRS) 34 (sc oPS) 2048 && sepB bs a 1024 (sc oPS) 2048 &&
    decide (a.1 ∈ bases)

theorem rejChk_spec {bs wbs : List (Reg × Nat)} {a : Ptr} (hc : rejChk bs wbs a = true) :
    inB wbs a 1024 = true ∧ inB wbs (sc oPS) 2048 = true ∧ inB bs (sc oRS) 34 = true ∧ inB bs a 1024 = true ∧
      inB bs (sc oPS) 2048 = true ∧ sepB bs (sc oRS) 34 a 1024 = true ∧ sepB bs (sc oRS) 34 (sc oPS) 2048 = true ∧
      sepB bs a 1024 (sc oPS) 2048 = true ∧ ([Arg.ptr (sc oRS), .ptr a, .ptr (sc oPS)].all Arg.ok) = true := by
  simp only [rejChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp [Arg.ok, h9]⟩

theorem rejPre {S : Nat} {s E : State} (En : Ent D rbs wbs s S E) {a : Ptr}
    (hc : rejChk (rbs ++ wbs) wbs a = true) (g0 : E.gpr .r0 = s.gpr .r7 + BitVec.ofNat 32 oRS)
    (g1 : E.gpr .r1 = s.gpr a.1 + BitVec.ofNat 32 a.2) (g2 : E.gpr .r2 = s.gpr .r7 + BitVec.ofNat 32 oPS)
    (hrd : E.rd = [⟨pa s (sc oRS), 34⟩]) (hwr : E.wr = [pR (pa s a), ⟨pa s (sc oPS), 2048⟩]) :
    (rejNTTContract Arm.abi S).pre E := by
  obtain ⟨_, _, i1, i2, i3, d12, d13, d23, _⟩ := rejChk_spec hc
  sig_pre [rejNTTContract, rejNTTSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [g0, g1, g2, En.L.w (p := sc oRS) i1 (by decide), En.L.w i2 (by decide),
    En.L.w (p := sc oPS) i3 (by decide)]
  exact ⟨wf0 En.wf, hrd, hwr, En.L.disj d12, En.L.disj d13, En.L.disj d23,
    En.conj (bs := [(sc oRS, 34), (a, 1024), (sc oPS, 2048)]) (by simp [i1, i2, i3]),
    En.L.fit (p := sc oRS) i1 (by decide), En.L.fit i2 (by decide), En.L.fit (p := sc oPS) i3 (by decide)⟩

/-- The call of `vg_mldsa_rej_ntt_poly`: its outcome, and that it succeeds
only if `RejNTTPoly` finishes within `maxBounds`. -/
theorem rejCall_ok {P : Prims} (hP : PrimsOk P D) {s : State} (L : Lay D rbs wbs s) {a : Ptr}
    (hc : rejChk (rbs ++ wbs) wbs a = true) :
    WP isa (callR "vg_mldsa_rej_ntt_poly" P.rejNTT [.ptr (sc oRS), .ptr a, .ptr (sc oPS)]) s fun s' =>
      PPostB D s s' [(a, 1024), (sc oPS, 2048)] ∧ CS s s' ∧
      (s'.gpr .r0 = 1 → Reduced s'.mem (pa s a)) ∧
      Outcome (fun b => rejNTTPoly b.rejNTT (bytesAt s.mem (pa s (sc oRS)) 34)) (s'.gpr .r0)
        (polyAt s'.mem (pa s a)) ∧
      (s'.gpr .r0 = 1 → (rejNTTPoly maxBounds.rejNTT (bytesAt s.mem (pa s (sc oRS)) 34)).isSome) := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, ok⟩ := rejChk_spec hc
  refine WP.mono (callR_ok (hv_with hP.rejNTT.ver.1 hP.rejMax) (by have := hP.rejNTT.su; have := hP.rejNTT.hS; omega_arith)
    ok L.sp (rd := [⟨pa s (sc oRS), 34⟩]) (wr := [pR (pa s a), ⟨pa s (sc oPS), 2048⟩])
    (fun s1 hA k => rejPre (ent_R L k (by have := hP.rejNTT.hS; omega_using [this]) _ _) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn3 hA).1) (by rw [vR _ _ _ nl1]; exact (argsIn3 hA).2.1)
      (by rw [vR _ _ _ nl2]; exact (argsIn3 hA).2.2) rfl rfl)
    (Covers.append_left (L.cR i1) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, k, hq, hx⟩ => ⟨hpost, hcs, ?_⟩
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  sig_post [rejNTTContract, rejNTTSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hq
  simp only [e1, e2, Arg.val, k.mem, setWidth_append32,
    L.w (p := sc oRS) i1 (by decide), L.w i2 (by decide)] at hq
  simp only [State.withRegions_gpr, State.withRegions_mem, vR _ _ _ nl0, State.callEntry_mem, e1, Arg.val, k.mem,
    State.addr, L.w (p := sc oRS) i1 (by decide)] at hx
  exact ⟨hq.1, hq.2, hx⟩

theorem rejCall_tr {P : Prims} (hP : PrimsOk P D) {a : Ptr} (hc : rejChk (rbs ++ wbs) wbs a = true) :
    RelCT isa (fun x y => LRel D rbs wbs x y ∧ bytesAt x.mem (pa x (sc oRS)) 34 = bytesAt y.mem (pa y (sc oRS)) 34)
      (callR "vg_mldsa_rej_ntt_poly" P.rejNTT [.ptr (sc oRS), .ptr a, .ptr (sc oPS)])
      fun x y => x.gpr .r0 = y.gpr .r0 := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, ok⟩ := rejChk_spec hc
  have hS : hP.rejNTT.S ≤ D := by have := hP.rejNTT.hS; omega_using [this]
  refine callRRet_tr hP.rejNTT.ver.1 hP.rejRet ok
    fun x y x1 y1 ⟨R, hb⟩ ⟨hAx, kx⟩ ⟨hAy, ky⟩ =>
    ⟨_, _, _, _, rejPre (ent_R R.lx kx hS [⟨pa x (sc oRS), 34⟩] [pR (pa x a), ⟨pa x (sc oPS), 2048⟩]) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn3 hAx).1) (by rw [vR _ _ _ nl1]; exact (argsIn3 hAx).2.1)
      (by rw [vR _ _ _ nl2]; exact (argsIn3 hAx).2.2) rfl rfl,
      rejPre (ent_R R.ly ky hS [⟨pa y (sc oRS), 34⟩] [pR (pa y a), ⟨pa y (sc oPS), 2048⟩]) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn3 hAy).1) (by rw [vR _ _ _ nl1]; exact (argsIn3 hAy).2.1)
      (by rw [vR _ _ _ nl2]; exact (argsIn3 hAy).2.2) rfl rfl, ?_,
      by rw [kx.rd, kx.wr]; exact Covers.append_left (R.lx.cR i1) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
      by rw [kx.wr]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
      by rw [ky.rd, ky.wr]; exact Covers.append_left (R.ly.cR i1) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
      by rw [ky.wr]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2)⟩
  obtain ⟨hx1, hx2, hx3⟩ := argsIn3 hAx
  obtain ⟨hy1, hy2, hy3⟩ := argsIn3 hAy
  sig_pub [rejNTTContract, rejNTTSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [kx.sp, ky.sp, kx.mem, ky.mem, hx1, hx2, hx3, hy1, hy2, hy3, Arg.val,
    R.lx.w (p := sc oRS) i1 (by decide), R.ly.w (p := sc oRS) i1 (by decide), hb]
  simp only [R.eq i1, R.eq i2, R.sp, and_self]

/-! ## `ExpandMask` -/

/-- What a call of `vg_mldsa_expand_mask_poly` to `a` needs of the layout. -/
def maskChk (bs wbs : List (Reg × Nat)) (a : Ptr) : Bool :=
  inB wbs a 1024 && inB wbs (sc oPS) 2048 && inB bs (sc oMS) 66 && inB bs a 1024 && inB bs (sc oPS) 2048 &&
    sepB bs (sc oMS) 66 a 1024 && sepB bs (sc oMS) 66 (sc oPS) 2048 && sepB bs a 1024 (sc oPS) 2048 &&
    decide (a.1 ∈ bases)

theorem maskChk_spec {bs wbs : List (Reg × Nat)} {a : Ptr} (hc : maskChk bs wbs a = true) :
    inB wbs a 1024 = true ∧ inB wbs (sc oPS) 2048 = true ∧ inB bs (sc oMS) 66 = true ∧ inB bs a 1024 = true ∧
      inB bs (sc oPS) 2048 = true ∧ sepB bs (sc oMS) 66 a 1024 = true ∧ sepB bs (sc oMS) 66 (sc oPS) 2048 = true ∧
      sepB bs a 1024 (sc oPS) 2048 = true ∧ a.1 ∈ bases := by
  simp only [maskChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem maskPre {S : Nat} {s E : State} (En : Ent D rbs wbs s S E) {γ : Nat} {a : Ptr}
    (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : maskChk (rbs ++ wbs) wbs a = true)
    (g0 : E.gpr .r0 = s.gpr .r7 + BitVec.ofNat 32 oMS) (g1 : E.gpr .r1 = BitVec.ofNat 32 γ)
    (g2 : E.gpr .r2 = s.gpr a.1 + BitVec.ofNat 32 a.2) (g3 : E.gpr .r3 = s.gpr .r7 + BitVec.ofNat 32 oPS)
    (hrd : E.rd = [⟨pa s (sc oMS), 66⟩]) (hwr : E.wr = [pR (pa s a), ⟨pa s (sc oPS), 2048⟩]) :
    (expandMaskContract Arm.abi S).pre E := by
  obtain ⟨_, _, i1, i2, i3, d12, d13, d23, _⟩ := maskChk_spec hc
  have hγ' : γ < 2 ^ 32 := by omega_arith
  sig_pre [expandMaskContract, expandMaskSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [g0, g1, g2, g3, En.L.w (p := sc oMS) i1 (by decide), En.L.w i2 (by decide),
    En.L.w (p := sc oPS) i3 (by decide), toNat32 hγ']
  exact ⟨wf0 En.wf, hrd, hwr, En.L.disj d12, En.L.disj d13, En.L.disj d23,
    En.conj (bs := [(sc oMS, 66), (a, 1024), (sc oPS, 2048)]) (by simp [i1, i2, i3]),
    En.L.fit (p := sc oMS) i1 (by decide), En.L.fit i2 (by decide), En.L.fit (p := sc oPS) i3 (by decide), hγ⟩

theorem maskArgs_ok {a : Ptr} {γ : Nat} (b1 : a.1 ∈ bases) :
    [Arg.ptr (sc oMS), .imm γ, .ptr a, .ptr (sc oPS)].all Arg.ok = true := by
  simp [Arg.ok, b1]

theorem maskAt_ok {P : Prims} (hP : PrimsOk P D) {s : State} (L : Lay D rbs wbs s) {γ : Nat} {a : Ptr}
    (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : maskChk (rbs ++ wbs) wbs a = true) :
    WP isa (maskAt P γ a) s fun s' => PPostB D s s' [(a, 1024), (sc oPS, 2048)] ∧ CS s s' ∧
      PolyIs s'.mem (pa s a) (toRq (bitUnpack (H (bytesAt s.mem (pa s (sc oMS)) 66) (32 * (1 + bitlen (γ - 1))))
        (γ - 1) γ)) := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1⟩ := maskChk_spec hc
  have hγ' : γ < 2 ^ 32 := by omega_arith
  refine WP.mono (callR_ok hP.expandMask.ver.1 (by have := hP.expandMask.su; have := hP.expandMask.hS; omega_arith)
    (maskArgs_ok b1) L.sp (rd := [⟨pa s (sc oMS), 66⟩]) (wr := [pR (pa s a), ⟨pa s (sc oPS), 2048⟩])
    (fun s1 hA k => maskPre (ent_R L k (by have := hP.expandMask.hS; omega_using [this]) _ _) hγ hc
      (by rw [vR _ _ _ nl0]; exact (argsIn4 hA).1) (by rw [vR _ _ _ nl1]; exact (argsIn4 hA).2.1)
      (by rw [vR _ _ _ nl2]; exact (argsIn4 hA).2.2.1) (by rw [vR _ _ _ nl3]; exact (argsIn4 hA).2.2.2) rfl rfl)
    (Covers.append_left (L.cR i1) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, k, hq⟩ => ⟨hpost, hcs, ?_⟩
  obtain ⟨e1, e2, e3, _⟩ := argsIn4 hA
  sig_post [expandMaskContract, expandMaskSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hq
  simp only [e1, e2, e3, Arg.val, k.mem, toNat32 hγ', L.w (p := sc oMS) i1 (by decide), L.w i2 (by decide)] at hq
  exact hq

theorem maskAt_tr {P : Prims} (hP : PrimsOk P D) {γ : Nat} {a : Ptr} (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19)
    (hc : maskChk (rbs ++ wbs) wbs a = true) :
    RelCT isa (LRel D rbs wbs) (maskAt P γ a) fun _ _ => True := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1⟩ := maskChk_spec hc
  have hS : hP.expandMask.S ≤ D := by have := hP.expandMask.hS; omega_using [this]
  refine callR_tr hP.expandMask.ver.1 hP.expandMask.ver.2.1 (maskArgs_ok b1)
    fun x y x1 y1 R ⟨hAx, kx⟩ ⟨hAy, ky⟩ =>
    ⟨_, _, _, _, maskPre (ent_R R.lx kx hS [⟨pa x (sc oMS), 66⟩] [pR (pa x a), ⟨pa x (sc oPS), 2048⟩]) hγ hc
      (by rw [vR _ _ _ nl0]; exact (argsIn4 hAx).1) (by rw [vR _ _ _ nl1]; exact (argsIn4 hAx).2.1)
      (by rw [vR _ _ _ nl2]; exact (argsIn4 hAx).2.2.1) (by rw [vR _ _ _ nl3]; exact (argsIn4 hAx).2.2.2) rfl rfl,
      maskPre (ent_R R.ly ky hS [⟨pa y (sc oMS), 66⟩] [pR (pa y a), ⟨pa y (sc oPS), 2048⟩]) hγ hc
      (by rw [vR _ _ _ nl0]; exact (argsIn4 hAy).1) (by rw [vR _ _ _ nl1]; exact (argsIn4 hAy).2.1)
      (by rw [vR _ _ _ nl2]; exact (argsIn4 hAy).2.2.1) (by rw [vR _ _ _ nl3]; exact (argsIn4 hAy).2.2.2) rfl rfl, ?_,
      by rw [kx.rd, kx.wr]; exact Covers.append_left (R.lx.cR i1) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
      by rw [kx.wr]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
      by rw [ky.rd, ky.wr]; exact Covers.append_left (R.ly.cR i1) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
      by rw [ky.wr]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2)⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := argsIn4 hAx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := argsIn4 hAy
  sig_pub [expandMaskContract, expandMaskSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [kx.sp, ky.sp, hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, Arg.val, R.eq i1, R.eq i2, R.sp, and_self]

/-! ## `SampleInBall` -/

/-- What a call of `vg_mldsa_sample_in_ball` of the `len` bytes at `CT` to `c` needs of the layout. -/
def ballChk (bs wbs : List (Reg × Nat)) (len : Nat) (c : Ptr) : Bool :=
  inB wbs c 1024 && inB wbs (sc oPS) 2048 && inB bs (sc oCT) len && inB bs c 1024 && inB bs (sc oPS) 2048 &&
    sepB bs (sc oCT) len c 1024 && sepB bs (sc oCT) len (sc oPS) 2048 && sepB bs c 1024 (sc oPS) 2048 &&
    decide (c.1 ∈ bases)

theorem ballChk_spec {bs wbs : List (Reg × Nat)} {len : Nat} {c : Ptr} (hc : ballChk bs wbs len c = true) :
    inB wbs c 1024 = true ∧ inB wbs (sc oPS) 2048 = true ∧ inB bs (sc oCT) len = true ∧ inB bs c 1024 = true ∧
      inB bs (sc oPS) 2048 = true ∧ sepB bs (sc oCT) len c 1024 = true ∧ sepB bs (sc oCT) len (sc oPS) 2048 = true ∧
      sepB bs c 1024 (sc oPS) 2048 = true ∧ c.1 ∈ bases := by
  simp only [ballChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem ballArgs_ok {len tau : Nat} {c : Ptr} (b1 : c.1 ∈ bases) :
    [Arg.ptr (sc oCT), .imm len, .imm tau, .ptr c, .ptr (sc oPS)].all Arg.ok = true := by
  simp [Arg.ok, b1]

theorem ballParams_lt {len tau : Nat} (hp : (len, tau) ∈ ballParams) : 0 < len ∧ len < 2 ^ 32 ∧ tau < 2 ^ 32 := by
  simp only [ballParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; omega_using [hp]

theorem ballPre {S : Nat} (hS : S + 8 ≤ D) {s E : State} (En : Ent D rbs wbs s S E) {len tau : Nat} {c : Ptr}
    (hp : (len, tau) ∈ ballParams) (hc : ballChk (rbs ++ wbs) wbs len c = true)
    (hsp : E.sp = s.sp - BitVec.ofNat 32 8) (ha : stackArgAddr E 0 = State.addr s.sp - BitVec.ofNat 64 8)
    (hv : stackArg E 0 = s.gpr .r7 + BitVec.ofNat 32 oPS)
    (g0 : E.gpr .r0 = s.gpr .r7 + BitVec.ofNat 32 oCT) (g1 : E.gpr .r1 = BitVec.ofNat 32 len)
    (g2 : E.gpr .r2 = BitVec.ofNat 32 tau) (g3 : E.gpr .r3 = s.gpr c.1 + BitVec.ofNat 32 c.2)
    (hrd : E.rd = [⟨pa s (sc oCT), len⟩, argR s]) (hwr : E.wr = [pR (pa s c), ⟨pa s (sc oPS), 2048⟩]) :
    (sampleInBallContract Arm.abi S).pre E := by
  obtain ⟨_, _, i1, i2, i3, d12, d13, d23, _⟩ := ballChk_spec hc
  obtain ⟨l0, l1, l2⟩ := ballParams_lt hp
  have h8 : 8 ≤ s.sp.toNat := by have := En.L.sp; omega_using [hS, this]
  have e8 : E.sp.toNat = s.sp.toNat - 8 := by rw [hsp, sp_sub8 h8]
  sig_pre [sampleInBallContract, sampleInBallSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [g0, g1, g2, g3, ha, hv, En.L.w (p := sc oCT) i1 (by omega_using [l0]), En.L.w i2 (by decide),
    En.L.w (p := sc oPS) i3 (by decide), toNat32 l1, toNat32 l2]
  have hD : 8 ≤ D := by omega_using [hS]
  refine ⟨wf4 En.wf (by have := s.sp.isLt; omega_using [e8]), hrd, hwr, En.L.disj d12, En.L.disj d13, En.L.disj d23,
    (argR_disj En.L hD i2).symm, (argR_disj (p := sc oPS) En.L hD i3).symm,
    conj_stk [⟨pa s (sc oCT), len⟩, pR (pa s c), ⟨pa s (sc oPS), 2048⟩, argR s] ?_,
    En.L.fit (p := sc oCT) i1 (by omega_using [l0]), En.L.fit i2 (by decide), En.L.fit (p := sc oPS) i3 (by decide), hp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨En.stk _ _ i1, En.stk _ _ i2, En.stk _ _ i3, hsp ▸ argR_stk En.L hS⟩

/-- The regions `SampleInBall` is given. -/
abbrev ballRd (s : State) (len : Nat) : List Region := [⟨pa s (sc oCT), len⟩]
abbrev ballWr (s : State) (c : Ptr) : List Region := [pR (pa s c), ⟨pa s (sc oPS), 2048⟩]

theorem ballPre' {P : Prims} (hP : PrimsOk P D) {s s1 : State} (L : Lay D rbs wbs s) (k : Keep argRegs s s1)
    {len tau : Nat} {c : Ptr} (hp : (len, tau) ∈ ballParams) (hc : ballChk (rbs ++ wbs) wbs len c = true)
    (hA : ArgsIn [.ptr (sc oCT), .imm len, .imm tau, .ptr c, .ptr (sc oPS)] s s1) :
    (sampleInBallContract Arm.abi hP.ball.S).pre
      ((pushed [.r12, .lr] s1).callEntry.withRegions (ballRd s len ++ [argR s]) (ballWr s c)) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := argsIn5 hA
  have hS := hP.ball.hS
  obtain ⟨ha, hv⟩ := stk_arg L k (by omega_using [hS]) (ballRd s len ++ [argR s]) (ballWr s c)
  exact ballPre hS (ent_S L k hS _ _) hp hc (by rw [State.withRegions_sp, State.callEntry_sp, pushed_sp8, k.sp]) ha
    (by rw [hv, e4]; rfl) (by rw [vS _ _ _ nl0, e0]; rfl) (by rw [vS _ _ _ nl1, e1]; rfl)
    (by rw [vS _ _ _ nl2, e2]; rfl) (by rw [vS _ _ _ nl3, e3]; rfl) rfl rfl

/-- The call of `vg_mldsa_sample_in_ball`: its outcome, and that it succeeds
only if `SampleInBall` finishes within `maxBounds`. -/
theorem ballCall_ok {P : Prims} (hP : PrimsOk P D) {s : State} (L : Lay D rbs wbs s) {len tau : Nat} {c : Ptr}
    (hp : (len, tau) ∈ ballParams) (hc : ballChk (rbs ++ wbs) wbs len c = true) :
    WP isa (ballAt P len tau c) s fun s' =>
      PPostB D s s' [(c, 1024), (sc oPS, 2048)] ∧ CS s s' ∧
      (s'.gpr .r0 = 1 → Reduced s'.mem (pa s c)) ∧
      Outcome (fun b => (sampleInBall tau b.ball (bytesAt s.mem (pa s (sc oCT)) len)).map toRq)
        (s'.gpr .r0) (polyAt s'.mem (pa s c)) ∧
      (s'.gpr .r0 = 1 → (sampleInBall tau maxBounds.ball (bytesAt s.mem (pa s (sc oCT)) len)).isSome) := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1⟩ := ballChk_spec hc
  obtain ⟨l0, l1, l2⟩ := ballParams_lt hp
  refine WP.mono (callS_ok (hv_with hP.ball.ver.1 hP.ballMax) (by have := hP.ball.su; have := hP.ball.hS; omega_arith)
    (ballArgs_ok b1) L.sp (rd := ballRd s len) (wr := ballWr s c)
    (fun s1 hA k => ballPre' hP L k hp hc hA) (L.cR i1) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, k, s₂, hm₂, hg₂, hq, hx⟩ => ⟨hpost, hcs, ?_⟩
  obtain ⟨e0, e1, e2, e3, _⟩ := argsIn5 hA
  have En := ent_S (S := hP.ball.S) L k hP.ball.hS (ballRd s len ++ [argR s]) (ballWr s c)
  have er : s₂.gpr .r0 = s'.gpr .r0 := hg₂ .r0 (by decide)
  let E := (pushed [.r12, .lr] s1).callEntry.withRegions (ballRd s len ++ [argR s]) (ballWr s c)
  try rewrite [show (pushed [.r12, .lr] s1).callEntry.withRegions (ballRd s len ++ [argR s]) (ballWr s c) = E from rfl] at *
  have hE : E = (pushed [.r12, .lr] s1).callEntry.withRegions (ballRd s len ++ [argR s]) (ballWr s c) := rfl
  have g0 : E.gpr .r0 = s.gpr .r7 + BitVec.ofNat 32 oCT := by rw [hE, vS _ _ _ nl0, e0]; rfl
  have g1 : E.gpr .r1 = BitVec.ofNat 32 len := by rw [hE, vS _ _ _ nl1, e1]; rfl
  have g2 : E.gpr .r2 = BitVec.ofNat 32 tau := by rw [hE, vS _ _ _ nl2, e2]; rfl
  have g3 : E.gpr .r3 = s.gpr c.1 + BitVec.ofNat 32 c.2 := by rw [hE, vS _ _ _ nl3, e3]; rfl
  have eb := En.bytes (p := sc oCT) i1
  clear_value E
  sig_post [sampleInBallContract, sampleInBallSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hq
  simp only [g0, g1, g2, g3, er, setWidth_append32, toNat32 l1, toNat32 l2,
    L.w (p := sc oCT) i1 (by omega_using [l0]), L.w i2 (by decide), eb] at hq
  simp only [State.withRegions_gpr, g0, g1, g2, er, toNat32 l1, toNat32 l2, State.addr,
    L.w (p := sc oCT) i1 (by omega_using [l0]), eb] at hx
  -- The polynomial is apart from the released frame.
  obtain hd : ∀ r ∈ [belowA s.sp D], (pR (pa s c)).Disjoint r := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact (L.stkD i2).symm
  refine ⟨fun h => reduced_frame hm₂ hd (hq.1 h), ?_, hx⟩
  rw [polyAt_congr (Proof.MlKem.bytes_frame hm₂ hd (by decide))]
  exact hq.2

theorem ballCall_tr {P : Prims} (hP : PrimsOk P D) {len tau : Nat} {c : Ptr} (hp : (len, tau) ∈ ballParams)
    (hc : ballChk (rbs ++ wbs) wbs len c = true) :
    RelCT isa (fun x y => LRel D rbs wbs x y ∧ bytesAt x.mem (pa x (sc oCT)) len = bytesAt y.mem (pa y (sc oCT)) len)
      (ballAt P len tau c) fun x y => x.gpr .r0 = y.gpr .r0 := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1⟩ := ballChk_spec hc
  obtain ⟨l0, l1, l2⟩ := ballParams_lt hp
  have hS := hP.ball.hS
  refine callSRet_tr hP.ball.ver.1 hP.ballRet (ballArgs_ok b1) (fun x y h => h.1.sp)
    fun x y x1 y1 ⟨R, hb⟩ ⟨hAx, kx⟩ ⟨hAy, ky⟩ =>
    ⟨_, _, _, _, ballPre' hP R.lx kx hp hc hAx, ballPre' hP R.ly ky hp hc hAy, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := argsIn5 hAx
    obtain ⟨hy0, hy1, hy2, hy3, hy4⟩ := argsIn5 hAy
    have Ex := ent_S (S := hP.ball.S) R.lx kx hS (ballRd x len ++ [argR x]) (ballWr x c)
    have Ey := ent_S (S := hP.ball.S) R.ly ky hS (ballRd y len ++ [argR y]) (ballWr y c)
    obtain ⟨-, vx⟩ := stk_arg R.lx kx (by omega_using [hS]) (ballRd x len ++ [argR x]) (ballWr x c)
    obtain ⟨-, vy⟩ := stk_arg R.ly ky (by omega_using [hS]) (ballRd y len ++ [argR y]) (ballWr y c)
    let X := (pushed [.r12, .lr] x1).callEntry.withRegions (ballRd x len ++ [argR x]) (ballWr x c)
    try rewrite [show (pushed [.r12, .lr] x1).callEntry.withRegions (ballRd x len ++ [argR x]) (ballWr x c) = X from rfl] at *
    have hX : X = (pushed [.r12, .lr] x1).callEntry.withRegions (ballRd x len ++ [argR x]) (ballWr x c) := rfl
    let Y := (pushed [.r12, .lr] y1).callEntry.withRegions (ballRd y len ++ [argR y]) (ballWr y c)
    try rewrite [show (pushed [.r12, .lr] y1).callEntry.withRegions (ballRd y len ++ [argR y]) (ballWr y c) = Y from rfl] at *
    have hY : Y = (pushed [.r12, .lr] y1).callEntry.withRegions (ballRd y len ++ [argR y]) (ballWr y c) := rfl
    have gx : ∀ r ∈ [Reg.r0, .r1, .r2, .r3], X.gpr r = x1.gpr r := by
      intro r hr; rw [hX, vS _ _ _ (by revert hr; decide +revert)]
    have gy : ∀ r ∈ [Reg.r0, .r1, .r2, .r3], Y.gpr r = y1.gpr r := by
      intro r hr; rw [hY, vS _ _ _ (by revert hr; decide +revert)]
    have sx : X.sp = x.sp - BitVec.ofNat 32 8 := by rw [hX, State.withRegions_sp, State.callEntry_sp, pushed_sp8, kx.sp]
    have sy : Y.sp = y.sp - BitVec.ofNat 32 8 := by rw [hY, State.withRegions_sp, State.callEntry_sp, pushed_sp8, ky.sp]
    have bx := Ex.bytes (p := sc oCT) i1
    have bY := Ey.bytes (p := sc oCT) i1
    clear_value X Y
    sig_pub [sampleInBallContract, sampleInBallSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    simp only [gx .r0 (by decide), gx .r1 (by decide), gx .r2 (by decide), gx .r3 (by decide),
      gy .r0 (by decide), gy .r1 (by decide), gy .r2 (by decide), gy .r3 (by decide), sx, sy,
      hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, vx, vy, hx4, hy4, Arg.val, toNat32 l1]
    rw [R.lx.w (p := sc oCT) i1 (by omega_using [l0]), R.ly.w (p := sc oCT) i1 (by omega_using [l0]), bx, bY, hb]
    simp only [R.eq i1, R.eq i2, R.sp, and_self]
  · exact (cov_S R.lx kx (by omega_using [hS]) (R.lx.cR i1) (Covers.cons (R.lx.cW w1) (R.lx.cW w2))).1
  · exact (cov_S R.lx kx (by omega_using [hS]) (R.lx.cR i1) (Covers.cons (R.lx.cW w1) (R.lx.cW w2))).2
  · exact (cov_S R.ly ky (by omega_using [hS]) (R.ly.cR i1) (Covers.cons (R.ly.cW w1) (R.ly.cW w2))).1
  · exact (cov_S R.ly ky (by omega_using [hS]) (R.ly.cR i1) (Covers.cons (R.ly.cW w1) (R.ly.cW w2))).2

end

end VG.Proof.MlDsa.Arm.Sign

end

end


/-!
# ML-DSA signing on ARMv7: the matrix key

`sk` is a matrix key: `r11` is its flag (`setFlag_ok`), and if it is 1 every
entry of `Â` is `RejNTTPoly`'s within `maxBounds`, and the key's rows hold `t̂₀`
and `Â` (`AEnd.im`); if it is 0, one entry's `RejNTTPoly` does not finish within
`minBounds`. The key is not written, so its rows are there in every state
(`IM.A`, `IM.t0`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- `ρ`. -/
abbrev rhoOf (σ : State) : List Byte := (skOf p σ).take 32

/-- The seed of entry `e = ℓi + j` of `Â`. -/
abbrev seedE (σ : State) (e : Nat) : List Byte := aSeed (rhoOf p σ) (e / p.ℓ) (e % p.ℓ)

/-- `Â[i, j]`, within `maxBounds`. -/
abbrev Am (σ : State) (i j : Nat) : Poly := aF maxBounds.rejNTT (rhoOf p σ) i j

/-- `t̂₀[i]` of the function entered in `σ`. -/
abbrev T0v (σ : State) (i : Nat) : Poly := t0F p (skOf p σ) i

/-- The flag of the key, in the state the function is entered in. -/
abbrev flagOf (σ : State) : BitVec 64 := keyFlag p.skLen .matrix σ.mem (State.addr (σ.gpr .r0))

end

theorem Fam.snoc {s : State} {b m : Nat} {f : Nat → Poly} (h : Fam s b m f) (h' : Pl s (b + m) (f m)) :
    Fam s b (m + 1) f := fun j hj => by
  rcases (by omega_using [hj] : j < m ∨ j = m) with hj | rfl
  exacts [h j hj, h']

theorem pa_sc_add (s : State) (a b : Nat) : pa s (sc a) + BitVec.ofNat 64 b = pa s (sc (a + b)) :=
  (pa_add s .r7 a b).symm

/-! ## The flag -/

/-- `r11` is the flag. -/
theorem setFlag_ok {p : Params} {D : Nat} {σ s : State} (hpre : (signK p D).pre σ) (h : St p D σ s) :
    WP isa (.block (setFlag p)) s fun s' => PPostB D s s' [] ∧ s'.mem = s.mem ∧
      s'.gpr .r11 = (flagOf p σ).setWidth 32 := by
  have hz : p.skLen + 8 ≤ keyLen p := MatrixKey.len_le p p.skLen
  have hf : (s.gpr .r4).toNat + keyLen p ≤ 2 ^ 32 := by
    rw [h.top.regs .r4 (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r4) + BitVec.ofNat 64 p.skLen) 4 := by
    rw [h.top.regs .r4 (by decide), h.top.rd, hpre.1]
    exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), Offset.contains_base _
      (show p.skLen + 4 ≤ keyLen p by omega_using [hz]) (by have := (σ.gpr .r0).isLt; omega_using [hf, hz])⟩
  refine WP.block_append_iff.mpr (WP.mono (lea_ok .r11 (.r4, p.skLen) (show Reg.r4 ≠ .r11 by decide) s) fun s₂ ⟨g₂, k₂⟩ => ?_)
  dsimp only at g₂
  refine Steps.wp_ldr (a := State.addr (s.gpr .r4) + BitVec.ofNat 64 p.skLen) (by decide)
    (by rw [g₂, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_zero]; exact addr_add (by omega_using [hf, hz]))
    (by rw [k₂.rd, k₂.wr]; exact hi) fun s₃ u₃ => WP.block_nil ?_
  have k : Keep [.r11] s s₃ := ⟨fun r hr => (u₃.other r (by simpa using hr)).trans (k₂.gpr r hr), u₃.mem.trans k₂.mem,
    u₃.rd.trans k₂.rd, u₃.wr.trans k₂.wr, u₃.sp.trans k₂.sp⟩
  refine ⟨(postB11 k _).1, k.mem, ?_⟩
  have e : keyFlag p.skLen .matrix s.mem (pa s (.r4, 0)) = flagOf p σ := by
    rw [h.pa0]; exact keyFlag_congr h.key'
  rw [u₃.gpr, k₂.mem, ← e, ← VG.Proof.Rc2.Word32.readW64_lo]
  simp only [pa, BitVec.add_zero, keyFlag, matrixKeyFlag]
  exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm

/-- The matrix key, if its flag is 1. -/
structure IM (p : Params) (D : Nat) (σ s : State) : Prop where
  st : St p D σ s
  holds : SecretHolds p .matrix σ.mem (State.addr (σ.gpr .r0))
  flag : flagOf p σ ≠ 0

theorem IM.step {p : Params} {D : Nat} {σ s s' : State} (h : IM p D σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : stChk p ws = true) : IM p D σ s' :=
  ⟨h.st.step hP hc, h.holds, h.flag⟩

theorem entry_ij {l r c : Nat} (hc : c < l) : (l * r + c) / l = r ∧ (l * r + c) % l = c := by
  constructor
  · rw [Nat.mul_add_div (by omega_using [hc]), Nat.div_eq_of_lt hc, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- The rows of the key, wherever its bytes are those it had. -/
theorem IM.rows {p : Params} {D : Nat} {σ s : State} (h : IM p D σ s) :
    (∀ r < p.k, ∀ c < p.ℓ, rejNTTPoly maxBounds.rejNTT (aSeed (rhoOf p σ) r c) = some (Am p σ r c)) ∧
      ∀ r < p.k, PolyIs s.mem (pa s (t0P p r)) (T0v p σ r) ∧
        ∀ c < p.ℓ, PolyIs s.mem (pa s (aP p r c)) (Am p σ r c) := by
  have hs := SecretHolds.congr (p := p) (k := .matrix) h.st.key' h.holds
  rw [← h.st.pa0] at hs
  have hf : keyFlag p.skLen .matrix s.mem (pa s (.r4, 0)) ≠ 0 := by
    rw [show keyFlag p.skLen .matrix s.mem (pa s (.r4, 0)) = flagOf p σ from by
      rw [h.st.pa0]; exact keyFlag_congr h.st.key']
    exact h.flag
  have hr := KeyHolds.rows hs hf
  rw [h.st.sk, MatrixKey.rho_secret] at hr
  obtain ⟨A, hA, hM⟩ := MatrixKey.rows_of hr
  have ha : ∀ o, pa s (.r4, 0) + BitVec.ofNat 64 (matrixKeyRows p.skLen) + BitVec.ofNat 64 o =
      pa s (.r4, matrixKeyRows p.skLen + o) := fun o => by
    rw [← pa_add, ← pa_add, Nat.zero_add]
  have e : ∀ r < p.k, ∀ c < p.ℓ, Am p σ r c = A r c := fun r hr c hc => by
    show (rejNTTPoly maxBounds.rejNTT (aSeed (rhoOf p σ) r c)).getD zero = _
    rw [show rejNTTPoly maxBounds.rejNTT (aSeed (rhoOf p σ) r c) = _ from hA r hr c hc]; rfl
  refine ⟨fun r hr c hc => by rw [e r hr c hc]; exact hA r hr c hc, fun r hr => ⟨?_, fun c hc => ?_⟩⟩
  · have := (hM r hr).1
    dsimp only at this
    rw [MatrixKey.secret_poly _ _ hr, ha] at this
    exact this
  · have := (hM r hr).2 c hc
    rw [ha, Nat.add_assoc ((p.ℓ + 1) * r)] at this
    rw [e r hr c hc]
    exact this

theorem IM.A {p : Params} {D : Nat} {σ s : State} (h : IM p D σ s) {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) :
    PolyIs s.mem (pa s (aP p i j)) (Am p σ i j) := (h.rows.2 i hi).2 j hj

theorem IM.t0 {p : Params} {D : Nat} {σ s : State} (h : IM p D σ s) {i : Nat} (hi : i < p.k) :
    PolyIs s.mem (pa s (t0P p i)) (T0v p σ i) := (h.rows.2 i hi).1

/-- Every entry of `Â` is `RejNTTPoly`'s within `maxBounds`. -/
theorem IM.ok {p : Params} {D : Nat} {σ s : State} (h : IM p D σ s) :
    ∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome := fun e he => by
  have hl : 0 < p.ℓ := Nat.pos_of_ne_zero fun h => by rw [h] at he; exact absurd he (Nat.not_lt_zero _)
  rw [seedE, h.rows.1 _ ((Nat.div_lt_iff_lt_mul hl).mpr he) _ (Nat.mod_lt e hl)]; rfl

/-- `r11` is the key's flag. -/
structure AEnd (p : Params) (D : Nat) (σ s : State) : Prop where
  st : St p D σ s
  holds : SecretHolds p .matrix σ.mem (State.addr (σ.gpr .r0))
  r11 : s.gpr .r11 = (flagOf p σ).setWidth 32

theorem AEnd.r01 {p : Params} {D : Nat} {σ s : State} (h : AEnd p D σ s) : s.gpr .r11 = 0 ∨ s.gpr .r11 = 1 := by
  rw [h.r11]
  rcases flag_01 h.holds with e | e <;> rw [show flagOf p σ = _ from e] <;> decide

theorem AEnd.im {p : Params} {D : Nat} {σ s : State} (h : AEnd p D σ s) (h1 : s.gpr .r11 = 1) : IM p D σ s :=
  ⟨h.st, h.holds, fun h0 => by rw [h.r11, h0] at h1; exact absurd h1 (by decide)⟩

/-- With the flag 0, `ExpandA` does not finish within `minBounds`. -/
theorem AEnd.bad {p : Params} {D : Nat} {σ s : State} (h : AEnd p D σ s) (h0 : s.gpr .r11 = 0) :
    expandA p minBounds (rhoOf p σ) = none := by
  rw [h.r11] at h0
  have hh := h.holds
  rcases (show MatrixKey _ _ _ _ _ _ from hh) with ⟨-, hn⟩ | ⟨h1, -⟩
  · rwa [MatrixKey.rho_secret] at hn
  · rw [show flagOf p σ = _ from h1] at h0; exact absurd h0 (by decide)

theorem flag_ok {p : Params} {D : Nat} {σ s : State} (hpre : (signK p D).pre σ) (h : St p D σ s)
    (hc : stChk p [] = true) : WP isa (.block (setFlag p)) s (AEnd p D σ) :=
  WP.mono (setFlag_ok hpre h) fun _ ⟨hP, _, e⟩ =>
    ⟨h.step hP hc, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, e⟩

end VG.Proof.MlDsa.Arm.Sign
