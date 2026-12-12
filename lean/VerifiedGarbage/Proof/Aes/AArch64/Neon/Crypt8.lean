module

public import VerifiedGarbage.Impl.Aes.AArch64.Neon.Blocks
public import VerifiedGarbage.Proof.Aes.InvRounds
public import VerifiedGarbage.Proof.Aes.Sbox0
public import VerifiedGarbage.Proof.Aes.Vector
public import VerifiedGarbage.Proof.Framework.AArch64.StraightQ
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The layers of AES bitsliced in AdvSIMD registers, on AArch64

`NRel Q S`: the slices `Q` hold the eight states `S`, bit `j` of byte `n` of
state `k` at bit `8 n + k` of slice `j`. The transposes are evaluated byte
by byte (`ByteEval`), the S-boxes on truth tables (`StraightV`), and the
permutations and MixColumns on whole vectors of atoms (`StraightQ`). Each
layer's theorem says what it does to `NRel`, or to the blocks, and that it
changes only vector registers, `x6` and the first slot of the scratch
buffer (`Keeps`).
-/

@[expose] public section

namespace VG.Proof.Aes.AArch64.Neon

open VG VG.AArch64 VG.Bitslice VG.Impl.Aes.AArch64.Neon VG.Proof.Aes
open VG.AArch64.StraightV (vAddr exec_vop_some addr_slot read16_readW)

/-! ## Byte by byte -/

namespace ByteEval

/-- The abstract value of a vector register, the same for each of its
bytes, and the byte at the bottom of `x6`. -/
structure Env (α : Type) where
  reg : VReg → Option α
  x6 : Option (BitVec 8) := none

variable {α : Type}

def Env.setReg (e : Env α) (d : VReg) (v : α) : Env α :=
  { e with reg := fun r => if r = d then some v else e.reg r }

section
variable (D : Dom α 8)

/-- `a ∧ m`, for a constant `m`. -/
def andC (m : BitVec 8) (a : α) : Option α := (D.const m).bind (D.and a)

/-- `a <<< n`. -/
def shl (n : Nat) (a : α) : Option α := (andC D (BitVec.allOnes 8 >>> n) a).bind (D.ror (8 - n))

/-- `a`, but `n` where `m` is 1. -/
def ins (a n m : α) : Option α :=
  (D.xor a n).bind fun t => (D.and t m).bind fun t => D.xor a t

def step (e : Env α) : Instr → Option (Env α)
  | .vop (.mov d n) => (e.reg n).map (e.setReg d)
  | .vop (.shift .ushr .b16 d n sh) =>
    if 1 ≤ sh ∧ sh ≤ 7 then (e.reg n).bind fun a => (D.shr sh a).map (e.setReg d) else none
  | .vop (.shift .shl .b16 d n sh) =>
    if 1 ≤ sh ∧ sh ≤ 7 then (e.reg n).bind fun a => (shl D sh a).map (e.setReg d) else none
  | .vop (.shift .sli .b16 d n sh) =>
    if 1 ≤ sh ∧ sh ≤ 7 then
      match e.reg d, e.reg n with
      | some a, some b => (andC D (~~~(BitVec.allOnes 8 <<< sh)) a).bind fun a =>
          (shl D sh b).bind fun b => (D.xor a b).map (e.setReg d)
      | _, _ => none
    else none
  | .vop (.shift .sri .b16 d n sh) =>
    if 1 ≤ sh ∧ sh ≤ 7 then
      match e.reg d, e.reg n with
      | some a, some b => (andC D (~~~(BitVec.allOnes 8 >>> sh)) a).bind fun a =>
          (D.shr sh b).bind fun b => (D.xor a b).map (e.setReg d)
      | _, _ => none
    else none
  | .vop (.bsel .bit d n m) =>
    match e.reg d, e.reg n, e.reg m with
    | some a, some b, some c => (ins D a b c).map (e.setReg d)
    | _, _, _ => none
  | .vop (.bsel .bif d n m) =>
    match e.reg d, e.reg n, e.reg m with
    | some a, some b, some c =>
      ((D.const (BitVec.allOnes 8)).bind (D.xor c)).bind fun c => (ins D a b c).map (e.setReg d)
    | _, _, _ => none
  | .movz .w d imm hw =>
    if d = .x6 ∧ hw = 0 then some { e with x6 := some (imm.setWidth 8) } else none
  | .vop (.dup .b16 d n) =>
    if n = .x6 then e.x6.bind fun v => (D.const v).map (e.setReg d) else none
  | _ => none

def eval : List Instr → Env α → Option (Env α)
  | [], e => some e
  | i :: is, e => (step D e i).bind (eval is)

def check (is : List Instr) (e : Env α) (post : Env α → Bool) : Bool :=
  match eval D is e with
  | some e' => post e'
  | none => false

theorem of_check {is : List Instr} {e : Env α} {post : Env α → Bool}
    (h : check D is e post = true) : ∃ e', eval D is e = some e' ∧ post e' = true := by
  unfold check at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

end

/-! ### Bytes -/

theorem vbyte_and (x y : BitVec 128) (e : Nat) : vbyte (x &&& y) e = vbyte x e &&& vbyte y e :=
  StraightQ.vbyte_and x y e

theorem vbyte_not (x : BitVec 128) {e : Nat} (he : e < 16) : vbyte (~~~x) e = ~~~vbyte x e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    show 8 * e + i < 128 by omega_using [he, hi]]

theorem shl_eq (x : BitVec 8) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 7) :
    (x &&& BitVec.allOnes 8 >>> n).rotateRight (8 - n) = x <<< n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_rotateRight_of_lt (by omega_using [h1])]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  by_cases h : i < 8 - (8 - n)
  · simp only [h, ite_true]
    simp [show i < n by omega_using [h], hi]
    omega_using []
  · simp only [h, ite_false]
    simp only [show ¬ i < n by omega_using [h2, h], decide_true, hi, Bool.true_and,
      show i - (8 - (8 - n)) = i - n by omega_using [h2]]
    simp [show n + (i - n) < 8 by omega_using [h2, hi]]

theorem sli_eq (a b : BitVec 8) (n : Nat) :
    (a &&& ~~~(BitVec.allOnes 8 <<< n)) ^^^ (b <<< n) = (a &&& ~~~(BitVec.allOnes 8 <<< n)) ||| (b <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h : i < n
  · simp [h]
  · simp [h, show i - n < 8 by omega_using [hi]]

theorem sri_eq (a b : BitVec 8) (n : Nat) :
    (a &&& ~~~(BitVec.allOnes 8 >>> n)) ^^^ (b >>> n) = (a &&& ~~~(BitVec.allOnes 8 >>> n)) ||| (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h : n + i < 8
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge b (n + i) (by omega_using [h])]

/-! ### The run -/

structure Rel (R : Nat → α → BitVec 8 → Prop) (e : Env α) (s : State) : Prop where
  reg : ∀ r a, e.reg r = some a → ∀ i < 16, R i a (vbyte (s.v r) i)
  x6 : ∀ v, e.x6 = some v → (s.gpr .x6).setWidth 8 = v

structure Post (R : Nat → α → BitVec 8 → Prop) (e' : Env α) (s s' : State) (writes : VReg → Prop) :
    Prop where
  rel : Rel R e' s'
  other : ∀ r, ¬ writes r → s'.v r = s.v r
  gpr : ∀ r, r ≠ .x6 → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

variable {D : Dom α 8} {R : Nat → α → BitVec 8 → Prop}

theorem post_setV {e : Env α} {s : State} (hrel : Rel R e s) {d : VReg} {a : α} {v : BitVec 128}
    (hv : ∀ i < 16, R i a (vbyte v i)) : Post R (e.setReg d a) s (s.setV d v) (· = d) where
  rel := {
    reg := fun r b h i hi => by
      simp only [Env.setReg] at h
      simp only [State.setV]
      split at h
      · rename_i hr; cases h; simp only [hr, ite_true]; exact hv i hi
      · rename_i hr; simp only [hr, ite_false]; exact hrel.reg r b h i hi
    x6 := fun w h => hrel.x6 w h }
  other r hr := by simp [State.setV, hr]
  gpr _ _ := rfl
  mem := rfl
  rd := rfl
  wr := rfl
  sp := rfl

/-- A vector instruction, as `step` evaluates it. -/
theorem vop_ok {e : Env α} {s : State} (hrel : Rel R e s) {op : VOp} {d : VReg} {a : α}
    {v : BitVec 128} (hop : op.eval s = some (d, v)) (hd : op.dst = d)
    (hv : ∀ i < 16, R i a (vbyte v i)) :
    ∃ s', exec (.vop op) s = some s' ∧
      Post R (e.setReg d a) s s' (fun r => vdstOf (.vop op) = some r) := by
  refine ⟨_, exec_vop_some hop, ?_⟩
  have := post_setV (d := d) hrel hv
  exact { this with other := fun r hr => this.other r fun hw => hr (by simp [vdstOf, hd, hw]) }

theorem andC_sound (hD : ∀ i < 16, D.Sound (R i)) {m : BitVec 8} {a c : α} {x : BitVec 8} {i : Nat}
    (hi : i < 16) (ha : R i a x) (h : andC D m a = some c) : R i c (x &&& m) := by
  simp only [andC, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  exact (hD i hi).and ha ((hD i hi).const hk) h

theorem shl_sound (hD : ∀ i < 16, D.Sound (R i)) {n : Nat} {a c : α} {x : BitVec 8} {i : Nat}
    (h1 : 1 ≤ n) (h2 : n ≤ 7) (hi : i < 16) (ha : R i a x) (h : shl D n a = some c) :
    R i c (x <<< n) := by
  simp only [shl, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, h⟩ := h
  rw [← shl_eq x h1 h2]
  exact (hD i hi).ror (andC_sound hD hi ha ht) h

theorem ins_sound (hD : ∀ i < 16, D.Sound (R i)) {a n m c : α} {x y z : BitVec 8} {i : Nat}
    (hi : i < 16) (ha : R i a x) (hn : R i n y) (hm : R i m z) (h : ins D a n m = some c) :
    R i c (x ^^^ ((x ^^^ y) &&& z)) := by
  simp only [ins, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, u, hu, h⟩ := h
  exact (hD i hi).xor ha ((hD i hi).and ((hD i hi).xor ha hn ht) hm hu) h

theorem step_ok (hD : ∀ i < 16, D.Sound (R i)) {e e' : Env α} {s : State} (hrel : Rel R e s)
    {i : Instr} (h : step D e i = some e') :
    ∃ s', exec i s = some s' ∧ Post R e' s s' (fun r => vdstOf i = some r) := by
  cases i with
  | vop op =>
    cases op with
    | mov d n =>
      simp only [step] at h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact vop_ok hrel rfl rfl (hrel.reg n a ha)
    | dup a d n =>
      cases a <;> simp only [step] at h <;> try cases h
      split at h
      · rename_i hn
        subst hn
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨v, hv, h⟩ := h
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
        refine vop_ok (v := Tbl.bc ((s.gpr .x6).setWidth 8)) hrel rfl rfl fun i hi => ?_
        rw [Tbl.vbyte_bc _ hi]
        have := (hD i hi).const hc
        rw [← hrel.x6 v hv] at this
        exact this
      · cases h
    | shift op a d n sh =>
      cases a <;> cases op <;> simp only [step] at h <;> try cases h
      all_goals (split at h <;> try cases h)
      · rename_i hsh
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨a, ha, h⟩ := h
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
        refine vop_ok hrel (show (VOp.shift .shl .b16 d n sh).eval s = some (d, VArr.b16.map2
            (fun w x y => VShiftOp.eval .shl sh w x y) (s.v d) (s.v n)) from
          ite_eq_left (by
            simp only [VShiftOp.ok, decide_eq_true_eq, show VArr.b16.esize = 8 from rfl]
            omega_using [hsh])) rfl fun i hi => ?_
        rw [VArr.map2, vbyte_ofVBytes _ hi]
        exact shl_sound hD hsh.1 hsh.2 hi (hrel.reg n a ha i hi) hc
      · rename_i hsh
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨a, ha, h⟩ := h
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
        refine vop_ok hrel (show (VOp.shift .ushr .b16 d n sh).eval s = some (d, VArr.b16.map2
            (fun w x y => VShiftOp.eval .ushr sh w x y) (s.v d) (s.v n)) from
          ite_eq_left (by
            simp only [VShiftOp.ok, decide_eq_true_eq, Bool.and_eq_true, show VArr.b16.esize = 8 from rfl]
            omega_using [hsh])) rfl fun i hi => ?_
        rw [VArr.map2, vbyte_ofVBytes _ hi]
        exact (hD i hi).shr (hrel.reg n a ha i hi) hc
      · rename_i hsh
        split at h
        · rename_i a b ha hb
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨t, ht, u, hu, h⟩ := h
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          refine vop_ok hrel (show (VOp.shift .sri .b16 d n sh).eval s = some (d, VArr.b16.map2
            (fun w x y => VShiftOp.eval .sri sh w x y) (s.v d) (s.v n)) from
          ite_eq_left (by
            simp only [VShiftOp.ok, decide_eq_true_eq, Bool.and_eq_true, show VArr.b16.esize = 8 from rfl]
            omega_using [hsh])) rfl fun i hi => ?_
          rw [VArr.map2, vbyte_ofVBytes _ hi]
          simp only [VShiftOp.eval]
          rw [← sri_eq]
          exact (hD i hi).xor (andC_sound hD hi (hrel.reg d a ha i hi) ht)
            ((hD i hi).shr (hrel.reg n b hb i hi) hu) hc
        · cases h
      · rename_i hsh
        split at h
        · rename_i a b ha hb
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨t, ht, u, hu, h⟩ := h
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          refine vop_ok hrel (show (VOp.shift .sli .b16 d n sh).eval s = some (d, VArr.b16.map2
            (fun w x y => VShiftOp.eval .sli sh w x y) (s.v d) (s.v n)) from
          ite_eq_left (by
            simp only [VShiftOp.ok, decide_eq_true_eq, show VArr.b16.esize = 8 from rfl]
            omega_using [hsh])) rfl fun i hi => ?_
          rw [VArr.map2, vbyte_ofVBytes _ hi]
          simp only [VShiftOp.eval]
          rw [← sli_eq]
          exact (hD i hi).xor (andC_sound hD hi (hrel.reg d a ha i hi) ht)
            (shl_sound hD hsh.1 hsh.2 hi (hrel.reg n b hb i hi) hu) hc
        · cases h
    | bsel op d n m =>
      cases op <;> simp only [step] at h <;> try cases h
      · split at h
        · rename_i a b c ha hb hc
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
          refine vop_ok hrel rfl rfl fun i hi => ?_
          simp only [VSelOp.eval, StraightQ.vbyte_xor, vbyte_and]
          exact ins_sound hD hi (hrel.reg d a ha i hi) (hrel.reg n b hb i hi) (hrel.reg m c hc i hi) ht
        · cases h
      · split at h
        · rename_i a b c ha hb hc
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨u, ⟨k, hk, hu⟩, h⟩ := h
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
          refine vop_ok hrel rfl rfl fun i hi => ?_
          simp only [VSelOp.eval, StraightQ.vbyte_xor, vbyte_and, vbyte_not _ hi]
          rw [← BitVec.xor_allOnes]
          exact ins_sound hD hi (hrel.reg d a ha i hi) (hrel.reg n b hb i hi)
            ((hD i hi).xor (hrel.reg m c hc i hi) ((hD i hi).const hk) hu) ht
        · cases h
    | _ => simp [step] at h
  | movz sz d imm hw =>
    cases sz <;> simp only [step] at h <;> try cases h
    split at h
    · rename_i hd
      obtain ⟨rfl, rfl⟩ := hd
      cases h
      refine ⟨_, exec_movz_w, ⟨fun r a h i hi => hrel.reg r a h i hi, fun v hv => ?_⟩, fun _ _ => rfl,
        fun r hr => by simp [State.write, hr], rfl, rfl, rfl, rfl⟩
      simp only [Option.some.injEq] at hv
      subst hv
      simp only [State.write, ite_true, Size.bits]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and,
        show j < 64 by omega_using [hj], show j < 32 by omega_using [hj]]
    · cases h
  | _ => simp [step] at h

theorem run (hD : ∀ i < 16, D.Sound (R i)) {is : List Instr} {e e' : Env α} {s : State}
    (hrel : Rel R e s) (h : eval D is e = some e') :
    ∃ s', runBlock isa is s = some s' ∧
      Post R e' s s' (fun r => (is.all fun i => !vclobbers i r) = false) := by
  induction is generalizing e s with
  | nil =>
    cases h
    exact ⟨s, runBlock_nil, hrel, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons i is ih =>
    simp only [eval, Option.bind_eq_some_iff] at h
    obtain ⟨e₁, h₁, h₂⟩ := h
    obtain ⟨s₁, hs₁, p₁⟩ := step_ok hD hrel h₁
    obtain ⟨s', hs', p⟩ := ih p₁.rel h₂
    refine ⟨s', by rw [runBlock_cons, hs₁, runStep_some]; exact hs', p.rel, fun r hr => ?_,
      fun r hr => (p.gpr r hr).trans (p₁.gpr r hr), p.mem.trans p₁.mem, p.rd.trans p₁.rd,
      p.wr.trans p₁.wr, p.sp.trans p₁.sp⟩
    simp only [List.all_cons, Bool.and_eq_false_iff, Bool.not_eq_false', not_or] at hr
    exact (p.other r hr.2).trans (p₁.other r fun h => hr.1 (vclobbers_of_vdstOf h))

end ByteEval

/-! ## What a layer keeps -/

/-- The scratch buffer, of 2048 bytes or more, is writable. -/
def ScrIn (b : Addr) (wr : List Region) : Prop :=
  ∃ L, 2048 ≤ L ∧ L < 2 ^ 64 ∧ (⟨b, L⟩ : Region) ∈ wr

theorem ScrIn.of_mem {b : Addr} {wr : List Region} (h : (⟨b, 2048⟩ : Region) ∈ wr) : ScrIn b wr :=
  ⟨2048, by decide, by decide, h⟩

structure Keeps (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .x6 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  frame : Frame [⟨s.gpr sb, 16⟩] s.mem s'.mem

theorem Keeps.trans {s₁ s₂ s₃ : State} (h : Keeps s₁ s₂) (h' : Keeps s₂ s₃) : Keeps s₁ s₃ :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr,
    h'.sp.trans h.sp, h.frame.trans (by rw [← h.gpr sb (by decide)]; exact h'.frame)⟩

/-- A block that changes only vector registers. -/
theorem Keeps.of_v {s s' : State} (h : s' = { s with v := s'.v }) : Keeps s s' := by
  rw [h]; exact ⟨fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _⟩

/-! ## Blocks and slices -/

/-- The words `Q` hold the states `S`, a block each. -/
def InRel (Q : Nat → BitVec 128) (S : Nat → Spec.Aes.State) : Prop :=
  ∀ b < 8, ∀ i < 16, ∀ j < 8, (Q b).getLsbD (8 * i + j) = ((S b).getD i 0).getLsbD j

/-- The slices `Q` hold the states `S`. -/
def NRel (Q : Nat → BitVec 128) (S : Nat → Spec.Aes.State) : Prop :=
  ∀ j < 8, ∀ n < 16, ∀ k < 8, (Q j).getLsbD (8 * n + k) = ((S k).getD n 0).getLsbD j

theorem NRel.congrW {Q Q' : Nat → BitVec 128} {S : Nat → Spec.Aes.State} (h : NRel Q S)
    (hQ : ∀ j < 8, Q j = Q' j) : NRel Q' S :=
  fun j hj n hn k hk => by rw [← hQ j hj]; exact h j hj n hn k hk

theorem NRel.congr {Q : Nat → BitVec 128} {S S' : Nat → Spec.Aes.State} (h : NRel Q S)
    (hS : ∀ k < 8, S k = S' k) : NRel Q S' :=
  fun j hj n hn k hk => by rw [← hS k hk]; exact h j hj n hn k hk

theorem NRel.byte {Q : Nat → BitVec 128} {S : Nat → Spec.Aes.State} (h : NRel Q S) {n k : Nat}
    (hn : n < 16) (hk : k < 8) : bsByte Q (8 * n + k) = (S k).getD n 0 :=
  byte_ext fun j hj => by rw [getLsbD_bsByte _ _ hj, h j hj n hn k hk]

/-! ## The transposes -/

def orthoEnv (P : Nat → VReg) : ByteEval.Env (Nat × Nat) :=
  { reg := fun r => ((List.range 8).find? (fun k => P k == r)).map (inWordW 8) }

/-- Bit `b` of slice `j`'s byte is bit `j` of block `b`'s. -/
def orthoPost (P : Nat → VReg) (e : ByteEval.Env (Nat × Nat)) : Bool :=
  (List.range 8).all fun j => outOkW 8 6 (e.reg (P j)) fun b => [8 * b + j]

theorem orthoA_check : ByteEval.check (lanes 8 6) (ortho A) (orthoEnv A) (orthoPost A) = true := by
  decide +kernel
theorem orthoB_check : ByteEval.check (lanes 8 6) (ortho B) (orthoEnv B) (orthoPost B) = true := by
  decide +kernel

theorem ortho_ok {P : Nat → VReg}
    (hchk : ByteEval.check (lanes 8 6) (ortho P) (orthoEnv P) (orthoPost P) = true) (s : State) :
    ∃ s', runBlock isa (ortho P) s = some s' ∧
      (∀ j < 8, ∀ i < 16, ∀ b < 8,
        (s'.v (P j)).getLsbD (8 * i + b) = (s.v (P b)).getLsbD (8 * i + j)) ∧ Keeps s s' := by
  obtain ⟨e', he, hpost⟩ := ByteEval.of_check _ hchk
  let W : Nat → Nat → BitVec 8 := fun i k => vbyte (s.v (P k)) i
  obtain ⟨s', hs', p⟩ := ByteEval.run (R := fun i => LaneRel 6 (assign (W i) (2 ^ 6)))
    (fun i _ => lanes_sound) (s := s) ⟨fun r a h i hi => by
      simp only [orthoEnv, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      have hr := List.find?_some hk
      have hk8 := List.mem_range.mp (List.mem_of_find?_eq_some hk)
      simp only [beq_iff_eq] at hr
      subst hr
      exact inWordW_rel (W i) (by omega_using [hk8]), fun v h => by cases h⟩ he
  refine ⟨s', hs', fun j hj i hi b hb => ?_, p.gpr, p.rd, p.wr, p.sp, p.mem ▸ Frame.refl _ _⟩
  obtain ⟨h1, h2⟩ := outOkW_spec (List.all_eq_true.mp hpost j (List.mem_range.mpr hj))
  have := outWordW_rel_of_lt h2 (p.rel.reg (P j) _ h1 i hi) b hb
  rw [xorBits_cons, xorBits_nil, Bool.xor_false, bitOf_word _ _ _ hj] at this
  simpa only [W, vbyte, BitVec.getLsbD_extractLsb', hb, hj, decide_true, Bool.true_and] using this

theorem nrel_of_in {Q Q' : Nat → BitVec 128} {S : Nat → Spec.Aes.State}
    (h : ∀ j < 8, ∀ i < 16, ∀ b < 8, (Q' j).getLsbD (8 * i + b) = (Q b).getLsbD (8 * i + j))
    (hin : InRel Q S) : NRel Q' S :=
  fun j hj n hn k hk => by rw [h j hj n hn k hk, hin k hk n hn j hj]

theorem in_of_nrel {Q Q' : Nat → BitVec 128} {S : Nat → Spec.Aes.State}
    (h : ∀ j < 8, ∀ i < 16, ∀ b < 8, (Q' j).getLsbD (8 * i + b) = (Q b).getLsbD (8 * i + j))
    (hbs : NRel Q S) : InRel Q' S :=
  fun b hb i hi j hj => by rw [h b hb i hi j hj, hbs j hj i hi b hb]

/-! ## The S-boxes -/

def sCfg : StraightV.Cfg := { base := sb, slots := 1 }

def sEnv : StraightV.Env Nat :=
  { reg := fun r => ((List.range 8).find? (fun k => A k == r)).map sbIn, slot := fun _ => none }

def sPost (T : List Nat) (e : StraightV.Env Nat) : Bool :=
  (List.range 8).all fun j => e.reg (B j) == some (T.getD j 0)

theorem sbox_check : StraightV.check (table 64 256) sCfg subBytes sEnv (sPost sbox0T) = true := by
  decide +kernel
theorem invSbox_check :
    StraightV.check (table 64 256) sCfg invSubBytes sEnv (sPost invSbox0T) = true := by
  decide +kernel

theorem sCfg_ok {s : State} (h : ScrIn (s.gpr sb) s.wr) : StraightV.Ok sCfg s := by
  obtain ⟨L, hL, hL', hm⟩ := h
  refine ⟨fun k hk => ⟨_, hm, ?_⟩, by decide⟩
  simp only [sCfg] at hk ⊢
  exact Offset.contains_base _ (by omega_using [hk, hL]) (by omega_using [hk])

/-- A circuit that the check finds to be `g`, on every byte. -/
theorem circuit_ok {is : List Instr} {T : List Nat} {g : Byte → Byte}
    (hchk : StraightV.check (table 64 256) sCfg is sEnv (sPost T) = true)
    (hT : ∀ c < 256, ∀ j < 8, (T.getD j 0).testBit c = (g (BitVec.ofNat 8 c)).getLsbD j)
    (hx6 : is.all (fun i => (dsts i).isEmpty) = true)
    {s : State} (hscr : ScrIn (s.gpr sb) s.wr) {S : Nat → Spec.Aes.State}
    (hS : NRel (fun j => s.v (A j)) S) :
    ∃ s', runBlock isa is s = some s' ∧ NRel (fun j => s'.v (B j)) (fun k => (S k).map g) ∧
      Keeps s s' := by
  obtain ⟨e', he, hpost⟩ := StraightV.of_check _ _ hchk
  have hout : ∀ j < 8, e'.reg (B j) = some (T.getD j 0) := fun j hj => by
    simpa using List.all_eq_true.mp hpost j (List.mem_range.mpr hj)
  let c : Nat → Byte := fun p => bsByte (fun j => s.v (A j)) p
  -- The run, on the input formed by the bits `p` of the slices.
  have key : ∀ t < 64, ∃ s', runBlock isa is s = some s' ∧
      StraightV.Post (fun q a (x : BitVec 64) => TableRel t (c (64 * q + t)).toNat a x) sCfg e' s s'
        (fun r => (is.all fun i => !vclobbers i r) = false)
        (fun r => (is.all fun i => !clobbers i r) = false) := fun t ht => by
    refine StraightV.run (fun q _ => table_sound ht (c (64 * q + t)).isLt) (sCfg_ok hscr)
      ⟨fun r a h q hq => ?_, (fun _ _ _ h => by cases h), fun _ _ h => by cases h⟩ he
    simp only [sEnv, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    have hr := List.find?_some hk
    have hk8 := List.mem_range.mp (List.mem_of_find?_eq_some hk)
    simp only [beq_iff_eq] at hr
    subst hr
    simp only [TableRel, sbIn, testBit_tableOf, (c (64 * q + t)).isLt, decide_true, Bool.true_and,
      BitVec.testBit_toNat, StraightV.getLsbD_vdword _ ht]
    exact getLsbD_bsByte _ _ hk8
  obtain ⟨s', hs', p₀⟩ := key 0 (by decide)
  refine ⟨s', hs', fun j hj n hn k hk => ?_, fun r _ => p₀.gpr r ?_, p₀.rd, p₀.wr, p₀.sp, p₀.frame⟩
  · let p := 8 * n + k
    obtain ⟨s'', hs'', p₁⟩ := key (p % 64) (Nat.mod_lt _ (by decide))
    obtain rfl : s'' = s' := by rw [hs''] at hs'; exact Option.some.inj hs'
    have hp : 64 * (p / 64) + p % 64 = p := Nat.div_add_mod p 64
    have h := p₁.rel.reg (B j) _ (hout j hj) (p / 64) (by omega_using [hn, hk])
    simp only [TableRel, StraightV.getLsbD_vdword _ (Nat.mod_lt p (show 0 < 64 by decide)), hp] at h
    rw [getD_map g _ hn, ← hS.byte hn hk]
    show (s''.v (B j)).getLsbD p = _
    rw [← h, hT _ (c p).isLt j hj, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [Bool.not_eq_false, List.all_eq_true]
    intro i hi
    rw [clobbers_eq_false_of_isEmpty (List.all_eq_true.mp hx6 i hi)]; rfl

theorem sbox_ok {s : State} (hscr : ScrIn (s.gpr sb) s.wr) {S : Nat → Spec.Aes.State}
    (hS : NRel (fun j => s.v (A j)) S) :
    ∃ s', runBlock isa subBytes s = some s' ∧
      NRel (fun j => s'.v (B j)) (fun k => (S k).map sbox0) ∧ Keeps s s' :=
  circuit_ok sbox_check (fun _ hc _ hj => sbox0T_bit hc hj) (by decide +kernel) hscr hS

theorem invSbox_ok {s : State} (hscr : ScrIn (s.gpr sb) s.wr) {S : Nat → Spec.Aes.State}
    (hS : NRel (fun j => s.v (A j)) S) :
    ∃ s', runBlock isa invSubBytes s = some s' ∧
      NRel (fun j => s'.v (B j)) (fun k => (S k).map invSbox0) ∧ Keeps s s' :=
  circuit_ok invSbox_check (fun _ hc _ hj => invSbox0T_bit hc hj) (by decide +kernel) hscr hS

/-! ## Permutations and columns -/

def insOf (P : Nat → VReg) : List (VReg × Nat) := (List.range 8).map fun j => (P j, j)

def outsOf (P : Nat → VReg) (T : Nat → Nat → List (Nat × Nat)) : List (VReg × (Nat → List Nat)) :=
  (List.range 8).map fun j => (P j, fun p => (T j p).map fun t => 128 * t.1 + t.2)

/-- Nothing external is read. -/
def qCfg : StraightQ.Cfg := { ext := sb, exts := 0 }

/-- A linear block on the slices `P`, leaving them in `P'`, with indices in `cs`. -/
theorem lin_ok {is : List Instr} {P P' : Nat → VReg} {cs : List (VReg × BitVec 128)}
    {T : Nat → Nat → List (Nat × Nat)}
    (hchk : StraightQ.check (lanes 128 10) qCfg (StraightQ.linExt 8) is
      (StraightQ.linEnv (insOf P) cs) (StraightQ.linPost 10 (outsOf P' T)) = true)
    (hT : ∀ j < 8, ∀ p < 128, ∀ t ∈ T j p, t.2 < 128) {s : State}
    (hcs : ∀ r v, (r, v) ∈ cs → s.v r = v) :
    ∃ s', runBlock isa is s = some s' ∧
      (∀ j < 8, ∀ p < 128, (s'.v (P' j)).getLsbD p = termsXor (fun k => s.v (P k)) (T j p)) ∧
      Keeps s s' := by
  obtain ⟨s', hs', h, hv, _⟩ := StraightQ.linear_ok hchk (s := s)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (fun k => s.v (P k))
    (fun r i hri => by
      simp only [insOf, List.mem_map, List.mem_range] at hri
      obtain ⟨k, hk, he⟩ := hri
      cases he
      exact ⟨by omega_using [hk], rfl⟩) hcs (fun k hk => absurd hk (Nat.not_lt_zero k))
  refine ⟨s', hs', fun j hj p hp => ?_, .of_v hv⟩
  rw [h (P' j) _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) p hp]
  exact xorBits_map _ _ (hT j hj p hp)

/-- The bytes permuted: byte `n` is byte `f n`. -/
def permT (f : Nat → Nat) (j p : Nat) : List (Nat × Nat) := [(j, 8 * f (p / 8) + p % 8)]

/-- The product of the columns by the coefficients `cs`, of bytes permuted by `f`. -/
def mixT (f : Nat → Nat) (cs : List Nat) (j p : Nat) : List (Nat × Nat) :=
  (List.range 4).flatMap fun i =>
    (mulTerms (cs.getD i 0) j).map fun b => (b, 8 * f (down (p / 8) i) + p % 8)

theorem srSrc_lt : ∀ n < 16, srSrc n < 16 := by decide
theorem isrSrc_lt : ∀ n < 16, isrSrc n < 16 := by decide

theorem permT_lt {f : Nat → Nat} (hf : ∀ n < 16, f n < 16) :
    ∀ j < 8, ∀ p < 128, ∀ t ∈ permT f j p, t.2 < 128 := fun j _ p hp t ht => by
  simp only [permT, List.mem_singleton] at ht
  subst ht
  have := hf (p / 8) (by omega_using [hp])
  show 8 * f (p / 8) + p % 8 < 128
  omega_using [this]

theorem mixT_lt {f : Nat → Nat} (hf : ∀ n < 16, f n < 16) (cs : List Nat) :
    ∀ j < 8, ∀ p < 128, ∀ t ∈ mixT f cs j p, t.2 < 128 := fun j _ p hp t ht => by
  simp only [mixT, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨i, _, b, _, rfl⟩ := ht
  have := hf (down (p / 8) i) (down_lt (by omega_using [hp]))
  show 8 * f (down (p / 8) i) + p % 8 < 128
  omega_using [this]

/-- `StraightQ.linPost` of the registers `P`, with the lanes of their words given as numbers. -/
def linPostS (P : Nat → VReg) (S : Nat → Nat) (e : StraightQ.Env (Nat × Nat)) : Bool :=
  (List.range 8).all fun j => outOkS 128 10 (e.reg (P j)) (S j)

theorem check_of {x : Nat → Option (Nat × Nat)} {is : List Instr} {e : StraightQ.Env (Nat × Nat)} {P : Nat → VReg}
    {T : Nat → Nat → List (Nat × Nat)} {S : Nat → Nat}
    (hS : ∀ j, mk 128 (fun p => (T j p).map fun t => 128 * t.1 + t.2) 128 = S j)
    (h : StraightQ.check (lanes 128 10) qCfg x is e (linPostS P S) = true) :
    StraightQ.check (lanes 128 10) qCfg x is e (StraightQ.linPost 10 (outsOf P T)) = true := by
  obtain ⟨e', he, hp⟩ := StraightQ.of_check _ _ h
  rw [StraightQ.check, he]
  refine List.all_eq_true.mpr fun o ho => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
  exact outOkW_of (hS j) (List.all_eq_true.mp hp j hj)

/-- The lanes of word `j` of `mixT`. -/
def mixTS (f : Nat → Nat) (cs : List Nat) (j : Nat) : Nat :=
  mixS 128 (fun i p => 8 * f (down (p / 8) i) + p % 8) fun i => mulTerms (cs.getD i 0) j

theorem mixTS_eq (f : Nat → Nat) (cs : List Nat) (j : Nat) :
    mk 128 (fun p => (mixT f cs j p).map fun t => 128 * t.1 + t.2) 128 = mixTS f cs j := mk_mix ..

theorem srA_check : StraightQ.check (lanes 128 10) qCfg (StraightQ.linExt 8) ((permute srOff B).tail)
    (StraightQ.linEnv (insOf B) [(.v24, srIdx)])
    (StraightQ.linPost 10 (outsOf B (permT srSrc))) = true := by decide +kernel
theorem isrA_check : StraightQ.check (lanes 128 10) qCfg (StraightQ.linExt 8) ((permute isrOff A).tail)
    (StraightQ.linEnv (insOf A) [(.v24, isrIdx)])
    (StraightQ.linPost 10 (outsOf A (permT isrSrc))) = true := by decide +kernel
theorem mc_check : StraightQ.check (lanes 128 10) qCfg (StraightQ.linExt 8) mcCore
    (StraightQ.linEnv (insOf B) [(.v24, srRotIdx), (.v25, srIdx)])
    (StraightQ.linPost 10 (outsOf A (mixT srSrc mcCoeffs))) = true :=
  check_of (mixTS_eq srSrc mcCoeffs) (by decide +kernel)
theorem imc_check : StraightQ.check (lanes 128 10) qCfg (StraightQ.linExt 8) imcCore
    (StraightQ.linEnv (insOf B) [(.v24, rotIdx)])
    (StraightQ.linPost 10 (outsOf A (mixT id invMcCoeffs))) = true :=
  check_of (mixTS_eq id invMcCoeffs) (by decide +kernel)

theorem NRel.perm {Q Q' : Nat → BitVec 128} {S T : Nat → Spec.Aes.State} (h : NRel Q S)
    {f : Nat → Nat} (hf : ∀ n < 16, f n < 16)
    (hQ : ∀ j < 8, ∀ p < 128, (Q' j).getLsbD p = termsXor Q (permT f j p))
    (hT : ∀ k < 8, ∀ n < 16, (T k).getD n 0 = (S k).getD (f n) 0) : NRel Q' T :=
  fun j hj n hn k hk => by
    rw [hQ j hj _ (by omega_using [hn, hk]), hT k hk n hn, ← h j hj _ (hf n hn) k hk]
    simp only [permT, termsXor, List.foldr_cons, List.foldr_nil, Bool.xor_false]
    congr 1
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hk]

theorem nrow {Q : Nat → BitVec 128} {S : Nat → Spec.Aes.State} (h : NRel Q S) {m k : Nat}
    (hm : m < 16) (hk : k < 8) : ∀ (l : List Nat), (∀ b ∈ l, b < 8) →
    termsXor Q (l.map fun b => (b, 8 * m + k)) =
      l.foldr (fun i b => ((S k).getD m 0).getLsbD i ^^ b) false
  | [], _ => rfl
  | t :: l, hl => by
    have := nrow h hm hk l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [termsXor, List.map_cons, List.foldr_cons] at this ⊢
    rw [this, h t (hl t List.mem_cons_self) m hm k hk]

theorem nmix_bit {Q : Nat → BitVec 128} {S : Nat → Spec.Aes.State} (h : NRel Q S) {f : Nat → Nat}
    (hf : ∀ n < 16, f n < 16) (cs : List Nat)
    (j : Nat) {n k : Nat} (hn : n < 16) (hk : k < 8) :
    termsXor Q (mixT f cs j (8 * n + k)) =
      (Spec.Aes.mul (BitVec.ofNat 8 (cs.getD 0 0)) ((S k).getD (f (down n 0)) 0) ^^^
       Spec.Aes.mul (BitVec.ofNat 8 (cs.getD 1 0)) ((S k).getD (f (down n 1)) 0) ^^^
       Spec.Aes.mul (BitVec.ofNat 8 (cs.getD 2 0)) ((S k).getD (f (down n 2)) 0) ^^^
       Spec.Aes.mul (BitVec.ofNat 8 (cs.getD 3 0)) ((S k).getD (f (down n 3)) 0)).getLsbD j := by
  have e : (8 * n + k) / 8 = n := by omega_using [hk]
  have e' : (8 * n + k) % 8 = k := by omega_using [hk]
  simp only [mixT, show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, termsXor_append, e, e', BitVec.getLsbD_xor]
  rw [nrow h (hf _ (down_lt hn)) hk _ (mulTerms_lt _ _), nrow h (hf _ (down_lt hn)) hk _ (mulTerms_lt _ _),
    nrow h (hf _ (down_lt hn)) hk _ (mulTerms_lt _ _), nrow h (hf _ (down_lt hn)) hk _ (mulTerms_lt _ _),
    mulTerms_ok, mulTerms_ok, mulTerms_ok, mulTerms_ok]
  simp only [Bool.xor_assoc]

theorem nrel_mc {Q Q' : Nat → BitVec 128} {S : Nat → Spec.Aes.State} (h : NRel Q S)
    (hQ : ∀ j < 8, ∀ p < 128, (Q' j).getLsbD p = termsXor Q (mixT srSrc mcCoeffs j p)) :
    NRel Q' fun k => Spec.Aes.mixColumns (Spec.Aes.shiftRows (S k)) := fun j hj n hn k hk => by
  have sr : ∀ m < 16, (S k).getD (srSrc m) 0 = (Spec.Aes.shiftRows (S k)).getD m 0 := fun m hm => by
    rw [Spec.Aes.shiftRows, getD_ofFn _ hm]; rfl
  show _ = ((Spec.Aes.mixColumns (Spec.Aes.shiftRows (S k))).getD n 0).getLsbD j
  rw [hQ j hj _ (by omega_using [hn, hk]), nmix_bit h srSrc_lt mcCoeffs j hn hk,
    sr _ (down_lt hn), sr _ (down_lt hn), sr _ (down_lt hn), sr _ (down_lt hn),
    Spec.Aes.mixColumns, getD_ofFn _ hn]
  simp only [mcCoeffs, List.getD_cons_zero, List.getD_cons_succ, down, mul_one_byte,
    show (BitVec.ofNat 8 1) = (1 : Byte) from rfl]
  rfl

theorem nrel_imc {Q Q' : Nat → BitVec 128} {S : Nat → Spec.Aes.State} (h : NRel Q S)
    (hQ : ∀ j < 8, ∀ p < 128, (Q' j).getLsbD p = termsXor Q (mixT id invMcCoeffs j p)) :
    NRel Q' fun k => Spec.Aes.invMixColumns (S k) := fun j hj n hn k hk => by
  show _ = ((Spec.Aes.invMixColumns (S k)).getD n 0).getLsbD j
  rw [hQ j hj _ (by omega_using [hn, hk]), nmix_bit (f := id) h (fun _ h => h) invMcCoeffs j hn hk,
    Spec.Aes.invMixColumns, getD_ofFn _ hn]
  rfl

/-! ## The indices, in their slots -/

/-- The indices are in their slots of the scratch buffer. -/
def IdxAt (m : Mem) (b : Addr) : Prop :=
  ∀ o v, (o, v) ∈ idxSlots → m.readW (b + BitVec.ofNat 64 o) 128 = v

theorem idx_load {s : State} (hscr : ScrIn (s.gpr sb) s.wr) (hi : IdxAt s.mem (s.gpr sb)) {o : Nat}
    {v : BitVec 128} (hov : (o, v) ∈ idxSlots) (d : VReg) :
    exec (.ldrq d sb o) s = some (s.setV d v) := by
  have ho : o % 16 = 0 ∧ o < 128 :=
    (by decide : ∀ o ∈ idxSlots.map (·.1), o % 16 = 0 ∧ o < 128) o (List.mem_map.mpr ⟨_, hov, rfl⟩)
  obtain ⟨L, hL, hL', hm⟩ := hscr
  have hin : InRegions (s.rd ++ s.wr) (s.gpr sb + BitVec.ofNat 64 o) 16 :=
    ⟨_, List.mem_append_right _ hm, Offset.contains_base _ (by omega_using [ho, hL]) (by omega_using [ho])⟩
  have ha : addr s 16 sb o = some (s.gpr sb + BitVec.ofNat 64 o) := by
    unfold addr; rw [ite_eq_left ⟨ho.1, by omega_using [ho]⟩]
  have hr := hi o v hov
  rw [← read16_readW] at hr
  simp [exec, ha, State.load, hin, hr]

theorem setV_keeps (s : State) (d : VReg) (v : BitVec 128) : Keeps s (s.setV d v) :=
  .of_v rfl

theorem shiftMix_ok {s : State} (hscr : ScrIn (s.gpr sb) s.wr) (hi : IdxAt s.mem (s.gpr sb))
    {S : Nat → Spec.Aes.State} (hS : NRel (fun j => s.v (B j)) S) :
    ∃ s', runBlock isa shiftMix s = some s' ∧
      NRel (fun j => s'.v (A j)) (fun k => Spec.Aes.mixColumns (Spec.Aes.shiftRows (S k))) ∧
      Keeps s s' := by
  let s₁ := s.setV .v24 srRotIdx
  let s₂ := s₁.setV .v25 srIdx
  obtain ⟨s', hs', h, hk⟩ := lin_ok mc_check (mixT_lt srSrc_lt _) (s := s₂) (fun r v hrv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrv
    rcases hrv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (RegUpd.v_setV_of_ne _ _ (by decide)).trans (RegUpd.v_setV_self _ _ _)
    · exact RegUpd.v_setV_self _ _ _)
  refine ⟨s', ?_, nrel_mc (hS.congrW fun j hj => ?_) h,
    ((setV_keeps s _ _).trans (setV_keeps s₁ _ _)).trans hk⟩
  · show runBlock isa (.ldrq .v24 sb srRotOff :: .ldrq .v25 sb srOff :: mcCore) s = _
    rw [runBlock_cons, idx_load hscr hi (v := srRotIdx) (by simp [idxSlots]) .v24, runStep_some, runBlock_cons,
      idx_load (s := s₁) hscr hi (v := srIdx) (by simp [idxSlots]) .v25, runStep_some, hs']
  · have hB : ∀ j < 8, B j ≠ .v24 ∧ B j ≠ .v25 := by decide
    show _ = ((s.setV .v24 _).setV .v25 _).v (B j)
    rw [RegUpd.v_setV_of_ne _ _ (hB j hj).2, RegUpd.v_setV_of_ne _ _ (hB j hj).1]

theorem invMix_ok {s : State} (hscr : ScrIn (s.gpr sb) s.wr) (hi : IdxAt s.mem (s.gpr sb))
    {S : Nat → Spec.Aes.State} (hS : NRel (fun j => s.v (B j)) S) :
    ∃ s', runBlock isa invMix s = some s' ∧
      NRel (fun j => s'.v (A j)) (fun k => Spec.Aes.invMixColumns (S k)) ∧ Keeps s s' := by
  let s₁ := s.setV .v24 rotIdx
  obtain ⟨s', hs', h, hk⟩ := lin_ok imc_check (mixT_lt (fun _ h => h) _) (s := s₁) (fun r v hrv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrv
    obtain ⟨rfl, rfl⟩ := hrv
    exact RegUpd.v_setV_self _ _ _)
  refine ⟨s', ?_, nrel_imc (hS.congrW fun j hj => ?_) h, (setV_keeps s _ _).trans hk⟩
  · show runBlock isa (.ldrq .v24 sb rotOff :: imcCore) s = _
    rw [runBlock_cons, idx_load hscr hi (v := rotIdx) (by simp [idxSlots]) .v24, runStep_some, hs']
  · exact (RegUpd.v_setV_of_ne _ _ ((by decide : ∀ j < 8, B j ≠ .v24) j hj)).symm

theorem permute_ok {P : Nat → VReg} {o : Nat} {v : BitVec 128} {f : Nat → Nat}
    (hP : ∀ j < 8, P j ≠ .v24) (hov : (o, v) ∈ idxSlots) (hf : ∀ n < 16, f n < 16)
    (hchk : StraightQ.check (lanes 128 10) qCfg (StraightQ.linExt 8) ((permute o P).tail)
      (StraightQ.linEnv (insOf P) [(.v24, v)]) (StraightQ.linPost 10 (outsOf P (permT f))) = true)
    {s : State} (hscr : ScrIn (s.gpr sb) s.wr) (hi : IdxAt s.mem (s.gpr sb))
    {S T : Nat → Spec.Aes.State} (hS : NRel (fun j => s.v (P j)) S)
    (hT : ∀ k < 8, ∀ n < 16, (T k).getD n 0 = (S k).getD (f n) 0) :
    ∃ s', runBlock isa (permute o P) s = some s' ∧ NRel (fun j => s'.v (P j)) T ∧ Keeps s s' := by
  let s₁ := s.setV .v24 v
  obtain ⟨s', hs', h, hk⟩ := lin_ok hchk (permT_lt hf) (s := s₁) (fun r v hrv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrv
    obtain ⟨rfl, rfl⟩ := hrv
    exact RegUpd.v_setV_self _ _ _)
  refine ⟨s', ?_, NRel.perm (hS.congrW fun j hj => ?_) hf h hT, (setV_keeps s _ _).trans hk⟩
  · rw [permute, runBlock_cons, idx_load hscr hi hov .v24, runStep_some]; exact hs'
  · exact (RegUpd.v_setV_of_ne _ _ (hP j hj)).symm

theorem shiftB_ok {s : State} (hscr : ScrIn (s.gpr sb) s.wr) (hi : IdxAt s.mem (s.gpr sb))
    {S : Nat → Spec.Aes.State} (hS : NRel (fun j => s.v (B j)) S) :
    ∃ s', runBlock isa (permute srOff B) s = some s' ∧
      NRel (fun j => s'.v (B j)) (fun k => Spec.Aes.shiftRows (S k)) ∧ Keeps s s' :=
  permute_ok (by decide) (v := srIdx) (by simp [idxSlots]) srSrc_lt srA_check hscr hi hS fun k _ n hn => by
    rw [Spec.Aes.shiftRows, getD_ofFn _ hn]; rfl

theorem invShiftA_ok {s : State} (hscr : ScrIn (s.gpr sb) s.wr) (hi : IdxAt s.mem (s.gpr sb))
    {S : Nat → Spec.Aes.State} (hS : NRel (fun j => s.v (A j)) S) :
    ∃ s', runBlock isa (permute isrOff A) s = some s' ∧
      NRel (fun j => s'.v (A j)) (fun k => Spec.Aes.invShiftRows (S k)) ∧ Keeps s s' :=
  permute_ok (by decide) (v := isrIdx) (by simp [idxSlots]) isrSrc_lt isrA_check hscr hi hS fun k _ n hn => by
    rw [Spec.Aes.invShiftRows, getD_ofFn _ hn]; rfl

/-! ## AddRoundKey -/

/-- The slices `K` of a round key, the same for the eight blocks. -/
def KeyRel (K : Nat → BitVec 128) (rk : List Byte) : Prop := NRel K fun _ => rkState rk

theorem addKey_ok {P : Nat → VReg} (hP : ∀ i < 8, P i ≠ .v24 ∧ ∀ j < 8, i ≠ j → P i ≠ P j)
    (n : Nat) (hn : n ≤ 8) {s : State} {a : Addr} (ha : s.gpr kp = a)
    (hin : ∀ k < 8, InRegions (s.rd ++ s.wr) (vAddr a k) 16) :
    ∃ s', runBlock isa ((List.range n).flatMap fun j =>
        ([.ldrq .v24 kp (16 * j), veor (P j) (P j) .v24] : List Instr)) s = some s' ∧
      (∀ j < 8, s'.v (P j) = if j < n then s.v (P j) ^^^ s.mem.readW (vAddr a j) 128 else s.v (P j)) ∧
      s' = { s with v := s'.v } := by
  induction n with
  | zero => exact ⟨s, rfl, fun j _ => by simp, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, hv, he⟩ := ih (Nat.le_of_succ_le hn)
    have hn8 : n < 8 := hn
    let u := t.setV .v24 (s.mem.readW (vAddr a n) 128)
    have hu : exec (.ldrq .v24 kp (16 * n)) t = some u := by
      have hg : t.gpr kp = a := by rw [he]; exact ha
      have hm : t.mem = s.mem := by rw [he]
      have hin' : InRegions (t.rd ++ t.wr) (vAddr a n) 16 := by rw [he]; exact hin n hn8
      simp [exec, addr_slot (show 16 * n < 65536 by omega_using [hn8]), State.load, hin', read16_readW,
        hg, hm, u]
    let w := u.setV (P n) (u.v (P n) ^^^ u.v .v24)
    refine ⟨w, ?_, fun j hj => ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine Tbl.runBlock_cat_some ht ?_
      rw [runBlock_cons, hu, runStep_some, runBlock_cons, veor, exec_vop_some rfl, runStep_some,
        runBlock_nil]
    · by_cases hjn : j = n
      · subst hjn
        simp only [w, u, RegUpd.v_setV_self, RegUpd.v_setV_of_ne _ _ (hP j hj).1, Nat.lt_succ_self, ite_true]
        rw [hv j hj, ite_eq_right (Nat.lt_irrefl j)]
      · simp only [w, u, RegUpd.v_setV_of_ne _ _ ((hP j hj).2 n hn8 hjn), RegUpd.v_setV_of_ne _ _ (hP j hj).1]
        rw [hv j hj]
        by_cases h : j < n
        · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
        · rw [ite_eq_right h, ite_eq_right (by omega_using [h, hjn])]
    · simp only [w, u, State.setV]; rw [he]

theorem addRoundKey_ok {P : Nat → VReg} (hP : ∀ i < 8, P i ≠ .v24 ∧ ∀ j < 8, i ≠ j → P i ≠ P j)
    {s : State} {a : Addr} (ha : s.gpr kp = a)
    (hin : ∀ k < 8, InRegions (s.rd ++ s.wr) (vAddr a k) 16) {rk : List Byte}
    (hK : KeyRel (fun k => s.mem.readW (vAddr a k) 128) rk) {S : Nat → Spec.Aes.State}
    (hS : NRel (fun j => s.v (P j)) S) :
    ∃ s', runBlock isa (Impl.Aes.AArch64.Neon.addRoundKey P) s = some s' ∧
      NRel (fun j => s'.v (P j)) (fun k => Spec.Aes.addRoundKey (S k) rk) ∧ Keeps s s' := by
  obtain ⟨s', hs', hv, he⟩ := addKey_ok hP 8 (Nat.le_refl 8) ha hin
  refine ⟨s', hs', fun j hj n hn k hk => ?_, .of_v he⟩
  have hK' := hK j hj n hn k hk
  rw [getD_rkState _ hn] at hK'
  show (s'.v (P j)).getLsbD (8 * n + k) = ((Spec.Aes.addRoundKey (S k) rk).getD n 0).getLsbD j
  rw [hv j hj, ite_eq_left hj, BitVec.getLsbD_xor, hS j hj n hn k hk, hK', Spec.Aes.addRoundKey,
    getD_ofFn _ hn, BitVec.getLsbD_xor]

end VG.Proof.Aes.AArch64.Neon

end

/-!
# Encrypting and decrypting eight blocks, bitsliced in AdvSIMD registers, on AArch64

`encrypt8_ok` and `decrypt8_ok`: from eight blocks in the registers `A j`
(`InRel`), with the bitsliced round keys and the indices in the scratch
buffer (`KeysAt`), `encrypt8` and `decrypt8` leave the eight results in the
registers `B j`, having written only the first 64 bytes of the scratch
buffer and the registers `x6`, `x7`, `kp` and `cnt`. The layers are composed
from their proofs (`Layers.lean`), with the round keys that have `{63}`
added (`round63`, `invRound63`); the round loops' invariants are the
specification's `foldl` over the rounds done.
-/

@[expose] public section

namespace VG.Proof.Aes.AArch64.Neon

open VG VG.AArch64 VG.Bitslice VG.Impl.Aes.AArch64.Neon VG.Proof.Aes
open VG.AArch64.StraightV (vAddr)
open VG.Proof.Aes.Vector (rnds)
open VG.Spec.Aes (roundKey subBytes shiftRows mixColumns addRoundKey cipher invCipher)

/-- The words of the state registers. -/
abbrev QA (s : State) (i : Nat) : BitVec 128 := s.v (A i)
abbrev QB (s : State) (i : Nat) : BitVec 128 := s.v (B i)

/-- Round key `j`, with `{63}` added unless it is the first. -/
def rkey (w : List Byte) (j : Nat) : List Byte := if j = 0 then roundKey w 0 else rk63 (roundKey w j)

/-- The bitsliced round keys `0 … R` of the schedule `w`, from byte 128 of
the scratch buffer at `b`, 128 bytes each, and the indices before them. -/
def KeysAt (m : Mem) (b : Addr) (R : Nat) (w : List Byte) : Prop :=
  IdxAt m b ∧ ∀ j ≤ R, KeyRel (fun k => m.readW (vAddr (b + BitVec.ofNat 64 (128 + 128 * j)) k) 128)
    (rkey w j)

/-- What the eight blocks need: the scratch buffer (2048 bytes at `sb`, `ScrIn`) is
writable, the round keys are in it, and `x1` is the number of rounds. -/
structure EncPre (s₀ : State) (R : Nat) (w : List Byte) : Prop where
  scr : ScrIn (s₀.gpr sb) s₀.wr
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  x1 : s₀.gpr .x1 = BitVec.ofNat 64 R
  keys : KeysAt s₀.mem (s₀.gpr sb) R w
  len : w.length = 16 * (R + 1)

/-- What stays the same. -/
structure Ctx (s₀ s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ kp → r ≠ cnt → s.gpr r = s₀.gpr r
  frame : Frame [⟨s₀.gpr sb, 64⟩] s₀.mem s.mem

theorem Ctx.refl (s₀ : State) : Ctx s₀ s₀ := ⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl, Frame.refl _ _⟩

theorem Ctx.base {s₀ s : State} (hc : Ctx s₀ s) : s.gpr sb = s₀.gpr sb :=
  hc.keep _ (by decide) (by decide) (by decide) (by decide)

theorem Ctx.step {s₀ s s' : State} (hc : Ctx s₀ s) (hk : Keeps s s') : Ctx s₀ s' :=
  ⟨hk.rd.trans hc.rd, hk.wr.trans hc.wr, hk.sp.trans hc.sp,
    fun r h6 h7 hkp hcn => (hk.gpr r h6).trans (hc.keep r h6 h7 hkp hcn),
    hc.frame.trans (hk.frame.sub fun r hr => ⟨⟨s₀.gpr sb, 64⟩, by simp, by
      simp only [List.mem_singleton] at hr; subst hr
      rw [hc.base]; exact Region.sub_prefix (by omega_using [])⟩)⟩

theorem Ctx.scr {s₀ s : State} {R : Nat} {w : List Byte} (hp : EncPre s₀ R w) (hc : Ctx s₀ s) :
    ScrIn (s.gpr sb) s.wr := by
  rw [hc.base, hc.wr]; exact hp.scr

theorem keyRel_congr {K K' : Nat → BitVec 128} {rk : List Byte} (h : KeyRel K rk)
    (he : ∀ k < 8, K' k = K k) : KeyRel K' rk := h.congrW fun k hk => (he k hk).symm

theorem key_addr (b : Addr) (n k : Nat) :
    vAddr (b + BitVec.ofNat 64 n) k = b + BitVec.ofNat 64 (n + 16 * k) := by
  simp only [vAddr]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem keysAt_frame {m m' : Mem} {b : Addr} {R : Nat} {w : List Byte} {rs : List Region}
    (hR : R ≤ 14) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨b + BitVec.ofNat 64 64, 1984⟩ r) (h : KeysAt m b R w) :
    KeysAt m' b R w := by
  refine ⟨fun o v hov => ?_, fun j hj => keyRel_congr (h.2 j hj) fun k hk => ?_⟩
  · have ho : 64 ≤ o ∧ o < 128 :=
      (by decide : ∀ o ∈ idxSlots.map (·.1), 64 ≤ o ∧ o < 128) o (List.mem_map.mpr ⟨_, hov, rfl⟩)
    rw [← h.1 o v hov]
    exact hf.readW (r := ⟨b + BitVec.ofNat 64 64, 1984⟩)
      (Offset.contains _ ho.1 (by omega_using [ho]) (by omega_using [])) hd (by decide)
  · simp only [key_addr]
    exact hf.readW (r := ⟨b + BitVec.ofNat 64 64, 1984⟩)
      (Offset.contains _ (by omega_using []) (by omega_using [hR, hj, hk]) (by omega_using [])) hd
      (by decide)

theorem EncPre.keysAt {s₀ s : State} {R : Nat} {w : List Byte} (hp : EncPre s₀ R w) (hc : Ctx s₀ s) :
    KeysAt s.mem (s₀.gpr sb) R w :=
  keysAt_frame (by rcases hp.rounds with h | h | h <;> omega_using [h]) hc.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint_base _ (by omega_using []) (by omega_using [])) hp.keys

theorem EncPre.idx {s₀ s : State} {R : Nat} {w : List Byte} (hp : EncPre s₀ R w) (hc : Ctx s₀ s) :
    IdxAt s.mem (s.gpr sb) := by rw [hc.base]; exact (hp.keysAt hc).1

theorem EncPre.rkLen {s₀ : State} {R : Nat} {w : List Byte} (hp : EncPre s₀ R w) {j : Nat} (hj : j ≤ R) :
    (roundKey w j).length = 16 := by
  simp only [roundKey, List.length_take, List.length_drop, hp.len]
  omega_using [hj]

theorem ark_in {s : State} {b : Addr} {n : Nat} (hscr : ScrIn b s.wr) (hn : n + 128 ≤ 2048) :
    ∀ k < 8, InRegions (s.rd ++ s.wr) (vAddr (b + BitVec.ofNat 64 n) k) 16 := by
  obtain ⟨L, hL, _, hscr⟩ := hscr
  intro k hk'
  refine ⟨⟨b, L⟩, List.mem_append_right _ hscr, ?_⟩
  rw [key_addr]
  exact Offset.contains_base b (by omega_using [hn, hk', hL]) (by omega_using [hn, hk'])

/-! ## One layer at a time -/

/-- A layer keeps `Ctx`, `kp` and `cnt`. -/
theorem layer_wp {s₀ s : State} {is : List Instr} {P : State → Prop} {Q : State → Prop}
    (hl : ∃ s', runBlock isa is s = some s' ∧ P s' ∧ Keeps s s') (hc : Ctx s₀ s)
    (hQ : ∀ s', Ctx s₀ s' → P s' → s'.gpr kp = s.gpr kp → s'.gpr cnt = s.gpr cnt → Q s') :
    WP isa (.block is) s Q := by
  obtain ⟨s', hs', hP, hk⟩ := hl
  exact WP.of_runBlock ⟨s', hs', hQ s' (hc.step hk) hP (hk.gpr kp (by decide))
    (hk.gpr cnt (by decide))⟩

/-- An instruction that writes `kp` or `cnt`, before the rest of its block. -/
theorem gpr_wp {s₀ s : State} {i : Instr} {is : List Instr} {d : Reg} {v : BitVec 64}
    {P : State → Prop} (he : exec i s = some (s.write .x d v)) (hc : Ctx s₀ s)
    (hd : d = kp ∨ d = cnt)
    (h : ∀ s', Ctx s₀ s' → s'.gpr d = v → (∀ r, r ≠ d → s'.gpr r = s.gpr r) → s'.v = s.v →
      s'.mem = s.mem → WP isa (.block is) s' P) :
    WP isa (.block (i :: is)) s P := by
  rw [WP.block_cons_iff]
  refine ⟨_, he, h _ ⟨hc.rd, hc.wr, hc.sp, fun r h6 h7 hkp hcn => ?_, hc.frame⟩ ?_ ?_ rfl rfl⟩
  · have hr : r ≠ d := by rcases hd with rfl | rfl <;> with_reducible assumption
    simp only [State.write, hr, ite_false]
    exact hc.keep r h6 h7 hkp hcn
  · simp [State.write]
  · intro r hr; simp [State.write, hr]

theorem read_x (s : State) (r : Reg) : s.read .x r = s.gpr r := by
  simp [State.read]

theorem ofNat_ne_zero {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k != 0) = !decide (k = 0) := by
  have : (BitVec.ofNat 64 k == 0) = decide (k = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    bv_omega
  rw [bne, this]

theorem eval_cnt {s : State} {k : Nat} (h : s.gpr cnt = BitVec.ofNat 64 k) (hk : k < 2 ^ 64) :
    AArch64.eval (.nonzero .x cnt) s = some (!decide (k = 0)) := by
  simp only [AArch64.eval, State.read, Size.bits, BitVec.setWidth_eq, h, ofNat_ne_zero hk]

theorem qa_congr {s s' : State} (h : s'.v = s.v) : QA s' = QA s := by
  funext i; show s'.v (A i) = s.v (A i); rw [h]

theorem qb_congr {s s' : State} (h : s'.v = s.v) : QB s' = QB s := by
  funext i; show s'.v (B i) = s.v (B i); rw [h]

/-! ## The rounds -/

theorem kp_step (b : Addr) (m : Nat) :
    b + BitVec.ofNat 64 (128 + 128 * m) + BitVec.ofNat 64 128 =
      b + BitVec.ofNat 64 (128 + 128 * (m + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 + 128 * m + 128 = 128 + 128 * (m + 1) by omega_using []]

theorem A_ne : ∀ i < 8, A i ≠ .v24 ∧ ∀ j < 8, i ≠ j → A i ≠ A j := by decide
theorem B_ne24 : ∀ i < 8, B i ≠ .v24 ∧ ∀ j < 8, i ≠ j → B i ≠ B j := by decide

/-- AddRoundKey with round key `j`, when `kp` is at it. -/
theorem ark_step {P : Nat → VReg} (hP : ∀ i < 8, P i ≠ .v24 ∧ ∀ j < 8, i ≠ j → P i ≠ P j)
    {s₀ s : State} {R j : Nat} {w : List Byte} {T : Nat → Spec.Aes.State}
    (hp : EncPre s₀ R w) (hc : Ctx s₀ s)
    (hk : s.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * j)) (hj : j ≤ R)
    (hbs : NRel (fun i => s.v (P i)) T) {Q : State → Prop}
    (h : ∀ s', Ctx s₀ s' → s'.gpr kp = s.gpr kp → s'.gpr cnt = s.gpr cnt →
      NRel (fun i => s'.v (P i)) (fun b => addRoundKey (T b) (rkey w j)) → Q s') :
    WP isa (.block (Impl.Aes.AArch64.Neon.addRoundKey P)) s Q := by
  have hR : R ≤ 14 := by rcases hp.rounds with h | h | h <;> omega_using [h]
  exact layer_wp (addRoundKey_ok hP hk
      (ark_in (b := s₀.gpr sb) (by rw [hc.wr]; exact hp.scr) (by omega_using [hR, hj]))
      ((hp.keysAt hc).2 j hj) hbs) hc
    fun s' hc' h' hk' hn' => h s' hc' hk' hn' h'

/-- A middle round of the cipher. -/
def rnd (w : List Byte) (j : Nat) (x : Spec.Aes.State) : Spec.Aes.State :=
  addRoundKey (mixColumns (shiftRows (subBytes x))) (roundKey w j)

theorem rkey_pos (w : List Byte) {j : Nat} (hj : 0 < j) : rkey w j = rk63 (roundKey w j) :=
  ite_eq_right (by omega_using [hj])

/-- A middle round. -/
theorem round_ok {s₀ s : State} {R m : Nat} {w : List Byte} {T : Nat → Spec.Aes.State}
    (hp : EncPre s₀ R w) (hc : Ctx s₀ s)
    (hk : s.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * m))
    (hn : s.gpr cnt = BitVec.ofNat 64 (R - 1 - m)) (hm : m + 1 < R) (hbs : NRel (QA s) T) :
    WP isa (.block roundBody) s fun s' => Ctx s₀ s' ∧
      s'.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * (m + 1)) ∧
      s'.gpr cnt = BitVec.ofNat 64 (R - 1 - (m + 1)) ∧
      NRel (QA s') (fun b => rnd w (m + 1) (T b)) := by
  simp only [roundBody]
  repeat rw [WP.block_append_iff (M := isa)]
  refine gpr_wp (exec_addImm_x (by decide)) hc (.inl rfl) fun s₁ hc₁ hk₁ ho₁ hv₁ _ => WP.block_nil ?_
  rw [read_x, hk, kp_step] at hk₁
  have hbs₁ : NRel (QA s₁) T := by rw [qa_congr hv₁]; exact hbs
  refine layer_wp (sbox_ok (hc₁.scr hp) hbs₁) hc₁ fun s₂ hc₂ hbs₂ hk₂ hn₂ => ?_
  refine layer_wp (shiftMix_ok (hc₂.scr hp) (hp.idx hc₂) hbs₂) hc₂ fun s₃ hc₃ hbs₃ hk₃ hn₃ => ?_
  refine ark_step A_ne hp hc₃ (j := m + 1) (by rw [hk₃, hk₂, hk₁]) (by omega_using [hm])
    hbs₃ fun s₅ hc₅ hk₅ hn₅ hbs₅ => ?_
  refine gpr_wp (exec_subImm_x (by decide)) hc₅ (.inr rfl) fun s₆ hc₆ hn₆ ho₆ hv₆ _ =>
    WP.block_nil ⟨hc₆, ?_, ?_, ?_⟩
  · rw [ho₆ kp (by decide), hk₅, hk₃, hk₂, hk₁]
  · rw [hn₆, read_x, hn₅, hn₃, hn₂, ho₁ cnt (by decide), hn,
      Offset.ofNat_sub_ofNat (by omega_using [hm]), Nat.sub_sub (R - 1) m 1]
  · rw [qa_congr hv₆]
    refine hbs₅.congr fun b _ => ?_
    rw [rkey_pos w (by omega_using []), round63 _ (hp.rkLen (by omega_using [hm]))]
    rfl

/-- Eight blocks, from `InRel` to `InRel` of their encryptions. -/
theorem encrypt8_ok {s₀ : State} {R : Nat} {w : List Byte} {S : Nat → Spec.Aes.State}
    (hp : EncPre s₀ R w) (hin : InRel (QA s₀) S) :
    WP isa encrypt8 s₀ fun s => Ctx s₀ s ∧ InRel (QB s) (fun b => cipher R w (S b)) := by
  have hR : R ≤ 14 := by rcases hp.rounds with h | h | h <;> omega_using [h]
  have hR1 : 2 ≤ R := by rcases hp.rounds with h | h | h <;> omega_using [h]
  -- The rounds done so far.
  let Inv : Nat → State → Prop := fun n s => ∃ m, n = R - 1 - m ∧ m + 1 < R ∧ Ctx s₀ s ∧
    s.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * m) ∧
    s.gpr cnt = BitVec.ofNat 64 (R - 1 - m) ∧ NRel (QA s) (fun b => rnds w (S b) m)
  let Mid : State → Prop := fun s => Ctx s₀ s ∧
    s.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * (R - 1)) ∧
    NRel (QA s) (fun b => rnds w (S b) (R - 1))
  refine WP.seq (WP.mono (Q := Inv (R - 1)) ?_ fun s h => WP.seq (WP.mono (Q := Mid) ?_ fun s h => ?_))
  · -- `ortho`, the first round key.
    rw [WP.block_append_iff (M := isa), WP.block_append_iff (M := isa)]
    refine layer_wp (ortho_ok orthoA_check s₀) (Ctx.refl s₀) fun s₁ hc₁ h₁ _ _ => ?_
    have hbs₁ : NRel (QA s₁) S := nrel_of_in h₁ hin
    refine gpr_wp (exec_addImm_x (by decide)) hc₁ (.inl rfl) fun s₂ hc₂ hk₂ ho₂ hv₂ _ => ?_
    refine gpr_wp (exec_subImm_x (by decide)) hc₂ (.inr rfl) fun s₃ hc₃ hn₃ ho₃ hv₃ _ =>
      WP.block_nil ?_
    have hk₃ : s₃.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * 0) := by
      rw [ho₃ kp (by decide), hk₂, read_x, hc₁.base]
    have hn₃' : s₃.gpr cnt = BitVec.ofNat 64 (R - 1) := by
      rw [hn₃, read_x, ho₂ .x1 (by decide), hc₁.keep .x1 (by decide) (by decide) (by decide) (by decide),
        hp.x1, Offset.ofNat_sub_ofNat (by omega_using [hR1])]
    have hbs₃ : NRel (QA s₃) S := by rw [qa_congr hv₃, qa_congr hv₂]; exact hbs₁
    exact ark_step A_ne hp hc₃ hk₃ (Nat.zero_le R) hbs₃ fun s₄ hc₄ hk₄ hn₄ hbs₄ =>
      ⟨0, by omega_using [], by omega_using [hR1], hc₄, by rw [hk₄, hk₃], by rw [hn₄, hn₃', Nat.sub_zero], hbs₄⟩
  · -- The middle rounds.
    refine WP.loop (M := isa) Inv (fun n s hs => ?_) (R - 1) s h
    obtain ⟨m, rfl, hm, hc, hk, hn, hbs⟩ := hs
    refine WP.mono (round_ok hp hc hk hn hm hbs) fun s' ⟨hc', hk', hn', hbs'⟩ => ?_
    have hz := eval_cnt hn' (by omega_using [hR])
    have hbs'' : NRel (QA s') (fun b => rnds w (S b) (m + 1)) :=
      hbs'.congr fun b _ => by rw [Vector.rnds_succ]; rfl
    by_cases hlast : m + 2 = R
    · refine .inl ⟨hz.trans (by simp [show R - 1 - (m + 1) = 0 by omega_using [hlast]]), hc', ?_, ?_⟩
      · rw [hk']; congr 3; omega_using [hlast]
      · rw [show R - 1 = m + 1 by omega_using [hlast]]
        exact hbs''
    · exact .inr ⟨hz.trans (by simp [show R - 1 - (m + 1) ≠ 0 by omega_using [hlast, hm]]),
        R - 1 - (m + 1), by omega_using [hm], m + 1, rfl, by omega_using [hlast, hm], hc', hk', hn',
        hbs''⟩
  · -- The last round, and back to blocks.
    obtain ⟨hc, hk, hbs⟩ := h
    rw [WP.block_append_iff (M := isa)]
    simp only [lastRound]
    repeat rw [WP.block_append_iff (M := isa)]
    refine gpr_wp (exec_addImm_x (by decide)) hc (.inl rfl) fun s₁ hc₁ hk₁ _ hv₁ _ => WP.block_nil ?_
    rw [read_x, hk, kp_step, show R - 1 + 1 = R by omega_using [hR1]] at hk₁
    have hbs₁ : NRel (QA s₁) (fun b => rnds w (S b) (R - 1)) := by rw [qa_congr hv₁]; exact hbs
    refine layer_wp (sbox_ok (hc₁.scr hp) hbs₁) hc₁ fun s₂ hc₂ hbs₂ hk₂ _ => ?_
    refine layer_wp (shiftB_ok (hc₂.scr hp) (hp.idx hc₂) hbs₂) hc₂ fun s₃ hc₃ hbs₃ hk₃ _ => ?_
    refine ark_step B_ne24 hp hc₃ (j := R) (by rw [hk₃, hk₂, hk₁]) (Nat.le_refl R) hbs₃
      fun s₄ hc₄ _ _ hbs₄ => ?_
    refine layer_wp (ortho_ok orthoB_check s₄) hc₄ fun s₅ hc₅ h₅ _ _ => ⟨hc₅, ?_⟩
    refine in_of_nrel h₅ (hbs₄.congr fun b _ => ?_)
    rw [rkey_pos w (by omega_using [hR1]), lastRound63 _ (hp.rkLen (Nat.le_refl R)), Vector.cipher_eq]

/-! ## The inverse cipher -/

theorem kp_back (b : Addr) {k : Nat} (hk : 0 < k) :
    b + BitVec.ofNat 64 (128 + 128 * k) - BitVec.ofNat 64 128 =
      b + BitVec.ofNat 64 (128 + 128 * (k - 1)) := by
  rw [Offset.add_ofNat_sub b (by omega_using []),
    show 128 + 128 * k - 128 = 128 + 128 * (k - 1) by omega_using [hk]]

theorem exec_lsl_x {s : State} {d n : Reg} {sh : Nat} (h : sh < 64) :
    exec (.lsl .x d n sh) s = some (s.write .x d (s.read .x n <<< sh)) := by
  simp [reduceExec, Size.bits, h]

theorem shl7 : ∀ R ≤ 14, BitVec.ofNat 64 R <<< 7 = BitVec.ofNat 64 (128 * R) := by decide

/-- A middle round of the inverse cipher. -/
theorem invRound_ok {s₀ s : State} {R m : Nat} {w : List Byte} {T : Nat → Spec.Aes.State}
    (hp : EncPre s₀ R w) (hc : Ctx s₀ s)
    (hk : s.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * (R - m)))
    (hn : s.gpr cnt = BitVec.ofNat 64 (R - 1 - m)) (hm : m + 1 < R) (hbs : NRel (QA s) fun b => c63 (T b)) :
    WP isa (.block invRoundBody) s fun s' => Ctx s₀ s' ∧
      s'.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * (R - (m + 1))) ∧
      s'.gpr cnt = BitVec.ofNat 64 (R - 1 - (m + 1)) ∧
      NRel (QA s') (fun b => c63 (irnd R w m (T b))) := by
  simp only [invRoundBody]
  repeat rw [WP.block_append_iff (M := isa)]
  refine gpr_wp (exec_subImm_x (by decide)) hc (.inl rfl) fun s₁ hc₁ hk₁ ho₁ hv₁ _ => WP.block_nil ?_
  rw [read_x, hk, kp_back _ (by omega_using [hm]), show R - m - 1 = R - (m + 1) by omega_using []] at hk₁
  have hbs₁ : NRel (QA s₁) (fun b => c63 (T b)) := by rw [qa_congr hv₁]; exact hbs
  refine layer_wp (invShiftA_ok (hc₁.scr hp) (hp.idx hc₁) hbs₁) hc₁ fun s₂ hc₂ hbs₂ hk₂ hn₂ => ?_
  refine layer_wp (invSbox_ok (hc₂.scr hp) hbs₂) hc₂ fun s₃ hc₃ hbs₃ hk₃ hn₃ => ?_
  refine ark_step B_ne24 hp hc₃ (j := R - (m + 1)) (by rw [hk₃, hk₂, hk₁]) (by omega_using [])
    hbs₃ fun s₄ hc₄ hk₄ hn₄ hbs₄ => ?_
  refine layer_wp (invMix_ok (hc₄.scr hp) (hp.idx hc₄) hbs₄) hc₄ fun s₅ hc₅ hbs₅ hk₅ hn₅ => ?_
  refine gpr_wp (exec_subImm_x (by decide)) hc₅ (.inr rfl) fun s₆ hc₆ hn₆ ho₆ hv₆ _ =>
    WP.block_nil ⟨hc₆, ?_, ?_, ?_⟩
  · rw [ho₆ kp (by decide), hk₅, hk₄, hk₃, hk₂, hk₁]
  · rw [hn₆, read_x, hn₅, hn₄, hn₃, hn₂, ho₁ cnt (by decide), hn,
      Offset.ofNat_sub_ofNat (by omega_using [hm]), Nat.sub_sub (R - 1) m 1]
  · rw [qa_congr hv₆]
    refine hbs₅.congr fun b _ => ?_
    rw [rkey_pos w (by omega_using [hm]), invRound63 _ (hp.rkLen (by omega_using []))]
    simp only [irnd, show R - 1 - m = R - (m + 1) by omega_using []]

/-- Eight blocks, from `InRel` to `InRel` of their decryptions. -/
theorem decrypt8_ok {s₀ : State} {R : Nat} {w : List Byte} {S : Nat → Spec.Aes.State}
    (hp : EncPre s₀ R w) (hin : InRel (QA s₀) S) :
    WP isa decrypt8 s₀ fun s => Ctx s₀ s ∧ InRel (QB s) (fun b => invCipher R w (S b)) := by
  have hR : R ≤ 14 := by rcases hp.rounds with h | h | h <;> omega_using [h]
  have hR1 : 2 ≤ R := by rcases hp.rounds with h | h | h <;> omega_using [h]
  let K : Nat → Spec.Aes.State := fun b => addRoundKey (S b) (roundKey w R)
  let Inv : Nat → State → Prop := fun n s => ∃ m, n = R - 1 - m ∧ m + 1 < R ∧ Ctx s₀ s ∧
    s.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * (R - m)) ∧
    s.gpr cnt = BitVec.ofNat 64 (R - 1 - m) ∧ NRel (QA s) (fun b => c63 (invMid R w m (K b)))
  let Mid : State → Prop := fun s => Ctx s₀ s ∧
    s.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * 1) ∧
    NRel (QA s) (fun b => c63 (invMid R w (R - 1) (K b)))
  refine WP.seq (WP.mono (Q := Inv (R - 1)) ?_ fun s h => WP.seq (WP.mono (Q := Mid) ?_ fun s h => ?_))
  · -- `ortho`, the last round key.
    rw [WP.block_append_iff (M := isa), WP.block_append_iff (M := isa)]
    refine layer_wp (ortho_ok orthoA_check s₀) (Ctx.refl s₀) fun s₁ hc₁ h₁ _ _ => ?_
    have hbs₁ : NRel (QA s₁) S := nrel_of_in h₁ hin
    have hx1 : s₁.gpr .x1 = BitVec.ofNat 64 R := by
      rw [hc₁.keep .x1 (by decide) (by decide) (by decide) (by decide), hp.x1]
    refine gpr_wp (exec_lsl_x (by decide)) hc₁ (.inl rfl) fun s₂ hc₂ hk₂ ho₂ hv₂ _ => ?_
    refine gpr_wp exec_add hc₂ (.inl rfl) fun s₃ hc₃ hk₃ ho₃ hv₃ _ => ?_
    refine gpr_wp (exec_addImm_x (by decide)) hc₃ (.inl rfl) fun s₄ hc₄ hk₄ ho₄ hv₄ _ => ?_
    refine gpr_wp (exec_subImm_x (by decide)) hc₄ (.inr rfl) fun s₅ hc₅ hn₅ ho₅ hv₅ _ =>
      WP.block_nil ?_
    have hk₅ : s₅.gpr kp = s₀.gpr sb + BitVec.ofNat 64 (128 + 128 * R) := by
      rw [ho₅ kp (by decide), hk₄, read_x, hk₃, read_x, read_x, hk₂, read_x, hx1,
        ho₂ sb (by decide), hc₁.base, shl7 R hR, BitVec.add_comm (BitVec.ofNat 64 (128 * R)),
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (128 * R) 128]
    have hn₅' : s₅.gpr cnt = BitVec.ofNat 64 (R - 1) := by
      rw [hn₅, read_x, ho₄ .x1 (by decide), ho₃ .x1 (by decide), ho₂ .x1 (by decide), hx1,
        Offset.ofNat_sub_ofNat (by omega_using [hR1])]
    have hbs₅ : NRel (QA s₅) S := by
      rw [qa_congr hv₅, qa_congr hv₄, qa_congr hv₃, qa_congr hv₂]; exact hbs₁
    exact ark_step A_ne hp hc₅ hk₅ (Nat.le_refl R) hbs₅ fun s₆ hc₆ hk₆ hn₆ hbs₆ =>
      ⟨0, by omega_using [], by omega_using [hR1], hc₆, by rw [hk₆, hk₅, Nat.sub_zero],
        by rw [hn₆, hn₅', Nat.sub_zero], hbs₆.congr fun b _ => by
          rw [rkey_pos w (by omega_using [hR1]), addRoundKey_rk63 _ (hp.rkLen (Nat.le_refl R))]; rfl⟩
  · -- The middle rounds.
    refine WP.loop (M := isa) Inv (fun n s hs => ?_) (R - 1) s h
    obtain ⟨m, rfl, hm, hc, hk, hn, hbs⟩ := hs
    refine WP.mono (invRound_ok hp hc hk hn hm hbs) fun s' ⟨hc', hk', hn', hbs'⟩ => ?_
    have hz := eval_cnt hn' (by omega_using [hR])
    by_cases hlast : m + 2 = R
    · refine .inl ⟨hz.trans (by simp [show R - 1 - (m + 1) = 0 by omega_using [hlast]]), hc', ?_, ?_⟩
      · rw [hk']; congr 3; omega_using [hlast]
      · rw [show R - 1 = m + 1 by omega_using [hlast]]
        exact hbs'.congr fun b _ => by rw [invMid_succ]
    · refine .inr ⟨hz.trans (by simp [show R - 1 - (m + 1) ≠ 0 by omega_using [hlast, hm]]),
        R - 1 - (m + 1), by omega_using [hm], m + 1, rfl, by omega_using [hlast, hm], hc', hk', hn',
        hbs'.congr fun b _ => by rw [invMid_succ]⟩
  · -- The last round, and back to blocks.
    obtain ⟨hc, hk, hbs⟩ := h
    rw [WP.block_append_iff (M := isa)]
    simp only [invLastRound]
    repeat rw [WP.block_append_iff (M := isa)]
    refine gpr_wp (exec_subImm_x (by decide)) hc (.inl rfl) fun s₁ hc₁ hk₁ _ hv₁ _ => WP.block_nil ?_
    rw [read_x, hk, kp_back _ (by decide)] at hk₁
    have hbs₁ : NRel (QA s₁) (fun b => c63 (invMid R w (R - 1) (K b))) := by rw [qa_congr hv₁]; exact hbs
    refine layer_wp (invShiftA_ok (hc₁.scr hp) (hp.idx hc₁) hbs₁) hc₁ fun s₂ hc₂ hbs₂ hk₂ _ => ?_
    refine layer_wp (invSbox_ok (hc₂.scr hp) hbs₂) hc₂ fun s₃ hc₃ hbs₃ hk₃ _ => ?_
    refine ark_step B_ne24 hp hc₃ (j := 0) (by rw [hk₃, hk₂, hk₁]) (Nat.zero_le R) hbs₃
      fun s₄ hc₄ _ _ hbs₄ => ?_
    refine layer_wp (ortho_ok orthoB_check s₄) hc₄ fun s₅ hc₅ h₅ _ _ => ⟨hc₅, ?_⟩
    refine in_of_nrel h₅ (hbs₄.congr fun b _ => ?_)
    rw [invShiftRows_c63, map_invSbox0, invCipher_eq]
    rfl

end VG.Proof.Aes.AArch64.Neon
