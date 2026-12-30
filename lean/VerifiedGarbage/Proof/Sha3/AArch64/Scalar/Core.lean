module

public import VerifiedGarbage.Proof.Sha3.AArch64.Rounds
public import VerifiedGarbage.Proof.Sha3.AArch64.Permute
public import VerifiedGarbage.Impl.Sha3.AArch64.Scalar.Core
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Keccak-f[1600] on AArch64, in general registers: the 24 rounds

`callCore_ok`: calling `vg_keccak_f1600_lanes` until its constants end permutes the state in the
lanes' registers, and changes no other register but its free ones, `v27` and
`v28`, and memory only in the 32 bytes below the stack pointer, its frame,
which the round constants (`Consts`) are apart from.
-/

-- separate module: the kernel's check of the rounds, not made again when the code around them changes

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Scalar

open VG VG.AArch64 VG.Impl.Sha3.AArch64.Scalar VG.Proof.Sha3.AArch64.Eval
open VG.Proof.Sha3.AArch64.Rounds
open VG.Proof.Sha3.Forms (core)
open VG.Spec.Sha3 (keccakF rnd RC)
open VG.Impl.Sha3.AArch64.Lanes (home)

/-- The lanes' registers hold `A`, between rounds of the same parity as the first. -/
abbrev Lanes (s : State) (A : Spec.Sha3.State) : Prop := Gen.Lanes conf.pd 0 s A

/-- The lanes spilled to the 24 bytes at `sp`, in the frame. -/
def mode : Mode := ⟨.x28, 0, 3, [], true⟩

/-- The registers the rounds write: all but `x28` and the frame pointer. -/
def writes : Nat := 0x27ffffff

theorem rounds_ok : ∀ r < 2, Gen.ok conf.pd mode writes (round r) r = true := by decide +kernel

/-- What the rounds keep. -/
structure Keep (s t : State) : Prop where
  x28 : t.gpr .x28 = s.gpr .x28
  v : t.v = s.v
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  syms : t.syms = s.syms
  frame : Frame [⟨s.sp, 24⟩] s.mem t.mem

theorem Keep.refl (s : State) : Keep s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Frame.refl _ _⟩

theorem Keep.trans {s t u : State} (h : Keep s t) (g : Keep t u) : Keep s u :=
  ⟨g.x28.trans h.x28, g.v.trans h.v, g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp,
    g.syms.trans h.syms, h.frame.trans (h.sp ▸ g.frame)⟩

/-- The frame's slots. -/
def Space (s : State) : Prop := ∀ k < 3, InRegions s.wr (s.sp + BitVec.ofNat 64 (8 * k)) 8

theorem Space.keep {s t : State} (h : Space s) (k : Keep s t) : Space t := fun i hi => by
  rw [k.sp, k.wr]; exact h i hi

theorem base_eq (s : State) : slotBase mode s = s.sp := by
  simp [slotBase, mode]

theorem lanes_mod (r : Nat) (pd : Nat → Nat) (s : State) (A : Spec.Sha3.State) :
    Gen.Lanes pd (r % 2) s A ↔ Gen.Lanes pd r s A := by
  simp only [Gen.Lanes, reg, home_mod r, home_mod (r % 2), Nat.mod_mod]

theorem round_ok (r : Nat) {s : State} {A : Spec.Sha3.State} (hl : Gen.Lanes conf.pd r s A) (hs : Space s) :
    ∃ t, runBlock isa (round (r % 2)) s = some t ∧ Gen.Lanes conf.pd (r + 1) t (core A) ∧ Keep s t := by
  obtain ⟨t, x, l, k⟩ := Gen.round_ok (Gen.pd_lt conf) (m := mode) (w := writes) (by decide)
    (Nat.mod_lt r (by decide)) (rounds_ok _ (Nat.mod_lt r (by decide))) (s := s)
    ⟨by decide, fun k hk _ => by rw [base_eq]; exact hs k hk, by decide, .inl rfl⟩ ((lanes_mod r _ _ _).mpr hl)
  refine ⟨t, x, ?_, ⟨k.gpr _ (by decide), k.v_eq rfl, k.rd, k.wr, k.sp, k.syms, ?_⟩⟩
  · rw [← lanes_mod, show (r + 1) % 2 = (r % 2 + 1) % 2 by omega, lanes_mod]; exact l
  · have := k.frame
    rw [slotR, base_eq] at this
    exact this

theorem reg_ne : ∀ r < 2, ∀ i < 25, reg r i ≠ .x16 ∧ reg r i ≠ .x17 ∧ reg r i ≠ .x30 ∧ reg r i ≠ .x28 ∧ (reg r i = .x0 ↔ i = 0) := by
  decide

theorem reg_ne' (r : Nat) {i : Nat} (hi : i < 25) :
    reg r i ≠ .x16 ∧ reg r i ≠ .x17 ∧ reg r i ≠ .x30 ∧ reg r i ≠ .x28 ∧ (reg r i = .x0 ↔ i = 0) := by
  have := reg_ne (r % 2) (Nat.mod_lt _ (by decide)) i hi
  simpa only [reg, home_mod r, home_mod (r % 2), Nat.mod_mod] using this

theorem runBlock_append (a b : List Instr) {s t : State} (h : runBlock isa a s = some t) :
    runBlock isa (a ++ b) s = runBlock isa b t := by
  induction a generalizing s with
  | nil => cases h; rfl
  | cons i a ih =>
    rw [List.cons_append, runBlock_cons]
    rw [runBlock_cons] at h
    rcases hi : exec i s with _ | u
    · rw [hi] at h; cases h
    · rw [hi, runStep_some] at h
      rw [runStep_some]; exact ih h

/-- ι, in general registers: lane 0 XORed with a word that is `RC n`. -/
theorem iota_lanes {r n : Nat} {A : Spec.Sha3.State} {pd : Nat → Nat} (h0 : pd 0 = 0) {s t : State}
    (hl : Gen.Lanes pd (r + 1) s (core A)) (hx : t.gpr .x0 = s.gpr .x0 ^^^ RC n)
    (ho : ∀ q, q ≠ .x0 → q ≠ .x16 → t.gpr q = s.gpr q) : Gen.Lanes pd (r + 1) t (rnd A n) := by
  intro i hi
  have hn := reg_ne' (r + 1) hi
  rw [Forms.rnd_core A n hi]
  by_cases hi0 : i = 0
  · subst hi0
    have h := hl 0 hi
    rw [hn.2.2.2.2.mpr rfl] at h ⊢
    rw [hx, h, h0]
    simp only [ite_true]
    have e : ∀ x : BitVec 64, x.rotateRight 0 = x := fun x => by
      ext j hj; simp [BitVec.getElem_rotateRight, hj]
    rw [e, e]
  · rw [ite_eq_right hi0, ho _ (fun h => hi0 (hn.2.2.2.2.mp h)) hn.1]
    exact hl i hi

/-- ι with the constant in the low doubleword of `v`. -/
theorem iota_run {v : VReg} {n : Nat} {s : State} (hv : vdword (s.v v) 0 = RC n) :
    ∃ t, runBlock isa (iota v) s = some t ∧ t.gpr .x0 = s.gpr .x0 ^^^ RC n ∧
      (∀ q, q ≠ .x0 → q ≠ .x16 → t.gpr q = s.gpr q) ∧ Keep s t := by
  let s₁ := s.write .x .x16 (vdword (s.v v) 0)
  let s₂ := s₁.write .x .x0 (s₁.gpr .x0 ^^^ s₁.gpr .x16)
  have e₁ : exec (.umov .x .x16 v 0) s = some s₁ := rfl
  have e₂ : exec (.logic .eor .x .x0 .x0 .x16) s₁ = some s₂ := by
    simp only [exec_logic, State.read, BitVec.setWidth_eq]; rfl
  have g16 : s₁.gpr .x16 = RC n := by simp only [s₁, RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]; exact hv
  have g : ∀ q, q ≠ .x16 → s₁.gpr q = s.gpr q := fun q h => by simp only [s₁, RegUpd.gpr_write, ite_eq_right h]
  refine ⟨s₂, ?_, ?_, fun q h0 h16 => ?_, ⟨?_, rfl, rfl, rfl, rfl, rfl, Frame.refl _ _⟩⟩
  · rw [iota, runBlock_cons, e₁, runStep_some, runBlock_cons, e₂, runStep_some, runBlock_nil]
  · simp only [s₂, RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]
    rw [g16, g _ (by decide)]
  · simp only [s₂, RegUpd.gpr_write, ite_eq_right h0]
    exact g q h16
  · simp only [s₂, RegUpd.gpr_write]
    rw [ite_eq_right (by decide)]; exact g _ (by decide)

/-- Round `n`, with ι. -/
theorem full_run {v : VReg} {n : Nat} {s : State} {A : Spec.Sha3.State} (hl : Gen.Lanes conf.pd n s A)
    (hs : Space s) (hv : vdword (s.v v) 0 = RC n) :
    ∃ t, runBlock isa (round (n % 2) ++ iota v) s = some t ∧ Gen.Lanes conf.pd (n + 1) t (rnd A n) ∧ Keep s t := by
  obtain ⟨u, y, l, k⟩ := round_ok n hl hs
  obtain ⟨w, z, h0, ho, k'⟩ := iota_run (v := v) (s := u) (by rw [k.v]; exact hv)
  exact ⟨w, by rw [runBlock_append _ _ y, z], iota_lanes (by decide) l h0 ho, k.trans k'⟩

/-- Rounds `2 k` and `2 k + 1`. -/
theorem two_run {k : Nat} {s : State} {A : Spec.Sha3.State} (hl : Lanes s A)
    (hs : Space s) (h0 : vdword (s.v .v26) 0 = RC (2 * k)) (h1 : vdword (s.v .v30) 0 = RC (2 * k + 1)) :
    ∃ t, runBlock isa (round 0 ++ iota .v26 ++ (round 1 ++ iota .v30)) s = some t ∧
      Lanes t (rnd (rnd A (2 * k)) (2 * k + 1)) ∧ Keep s t := by
  obtain ⟨u, x, l, ku⟩ := full_run (n := 2 * k) ((lanes_mod (2 * k) _ _ _).mp (by
    rw [Nat.mul_mod_right]; exact hl)) hs h0
  obtain ⟨w, y, l', kw⟩ := full_run (n := 2 * k + 1) l (hs.keep ku) (by rw [ku.v]; exact h1)
  rw [Nat.mul_mod_right] at x
  rw [show (2 * k + 1) % 2 = 1 by omega] at y
  refine ⟨w, by rw [runBlock_append _ _ x, y], ?_, ku.trans kw⟩
  have := (lanes_mod (2 * k + 1 + 1) _ _ _).mpr l'
  rwa [show (2 * k + 1 + 1) % 2 = 0 by omega] at this

/-- What a call of the core keeps. -/
structure CallKeep (s t : State) : Prop where
  x28 : t.gpr .x28 = s.gpr .x28
  v : ∀ r, r ≠ .v27 → t.v r = s.v r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  frame : Frame [⟨s.sp - 32, 32⟩] s.mem t.mem

/-- A call: two rounds. -/
theorem call_ok {k : Nat} {s : State} {A : Spec.Sha3.State} (hl : Lanes s A)
    (hsp : 32 ≤ s.sp.toNat) (h0 : vdword (s.v .v26) 0 = RC (2 * k)) (h1 : vdword (s.v .v30) 0 = RC (2 * k + 1))
    {Q : State → Prop} (hQ : ∀ t, Lanes t (rnd (rnd A (2 * k)) (2 * k + 1)) → CallKeep s t → Q t) :
    WP isa (.call coreName core) s Q := by
  let s₀ := s.callEntry
  let a := allocated 32 s₀
  let s₁ := a.setV .v27 (ofVDwords (a.gpr .x30) (a.gpr .x30))
  have g0 : ∀ q, q ∉ linkRegs → s₁.gpr q = s.gpr q := fun q h => State.callEntry_gpr s h
  have hvv : ∀ r, r ≠ .v27 → s₁.v r = s.v r := fun r h27 => by
    simp only [s₁, RegUpd.v_setV, ite_eq_right h27]
    rfl
  have hsp₁ : s₁.sp = s.sp - BitVec.ofNat 64 32 := rfl
  have hwr₁ : s₁.wr = ⟨s.sp - BitVec.ofNat 64 32, 32⟩ :: s.wr := rfl
  have hl₁ : Lanes s₁ A := fun i hi => by
    have hn := reg_ne 0 (by decide) i hi
    rw [g0 _ (by simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hn.1, hn.2.1, hn.2.2.1⟩)]
    exact hl i hi
  have hs₁ : Space s₁ := fun k hk => by
    rw [hsp₁, hwr₁]
    exact ⟨_, List.mem_cons_self .., VG.Offset.contains_base _ (by omega) (by omega)⟩
  have hv27 : vdword (s₁.v .v27) 0 = s₀.gpr .x30 := by
    simp only [s₁, RegUpd.v_setV, ite_true, vdword_ofVDwords_0]; rfl
  obtain ⟨t, x, l, kt⟩ := two_run hl₁ hs₁ (by rw [hvv _ (by decide)]; exact h0) (by rw [hvv _ (by decide)]; exact h1)
  have hrun : runBlock isa coreCode a = some (t.write .x .x30 (vdword (t.v .v27) 0)) := by
    unfold coreCode
    rw [List.append_assoc, runBlock_append _ _ (show runBlock isa _ a = some s₁ from rfl), runBlock_append _ _ x]
    rfl
  -- The frame: its body runs the block, and the free releases it.
  have hcore : WP isa core s₀ fun w => w.gpr .x30 = s₀.gpr .x30 ∧ Lanes w (rnd (rnd A (2 * k)) (2 * k + 1)) ∧
      CallKeep s w := by
    refine WP.alloc ⟨by decide, by decide, by decide⟩ (by rw [State.callEntry_sp]; exact hsp)
      (WP.mono (WP.of_runBlock (M := isa) (Q := (· = _)) ⟨_, hrun, rfl⟩) fun w hw m un hm => ?_)
    subst hw
    rw [show s₀.sp = s.sp from rfl] at hm
    have hn : ∀ i < 25, reg 0 i ≠ .x30 := fun i hi => (reg_ne 0 (by decide) i hi).2.2.1
    refine ⟨?_, fun i hi => ?_, ⟨?_, fun r h27 => ?_, ?_, ?_, ?_, ?_⟩⟩
    · show (t.write .x .x30 (vdword (t.v .v27) 0)).gpr .x30 = _
      simp only [RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]
      rw [kt.v, hv27]
    · show (t.write .x .x30 (vdword (t.v .v27) 0)).gpr (reg 0 i) = _
      simp only [RegUpd.gpr_write, ite_eq_right (hn i hi)]
      exact l i hi
    · show (t.write .x .x30 (vdword (t.v .v27) 0)).gpr .x28 = _
      simp only [RegUpd.gpr_write]
      rw [ite_eq_right (by decide), kt.x28, g0 _ (by decide)]
    · show (t.write .x .x30 (vdword (t.v .v27) 0)).v r = _
      simp only [RegUpd.v_write]
      rw [kt.v, hvv r h27]
    · show (t.write .x .x30 (vdword (t.v .v27) 0)).rd = _
      simp only [RegUpd.rd_write]; rw [kt.rd]; rfl
    · show (t.write .x .x30 (vdword (t.v .v27) 0)).wr.tail = _
      simp only [RegUpd.wr_write]; rw [kt.wr]; rfl
    · show (t.write .x .x30 (vdword (t.v .v27) 0)).sp + BitVec.ofNat 64 32 = _
      simp only [RegUpd.sp_write]; rw [kt.sp, hsp₁]
      exact BitVec.sub_add_cancel _ _
    · show Frame _ s.mem m
      have kf := kt.frame
      rw [hsp₁] at kf
      have e0 : s₁.mem = s.mem := rfl
      rw [e0] at kf
      refine (kf.sub fun R hR => ⟨_, List.mem_singleton_self _, ?_⟩).trans ?_
      · rw [List.mem_singleton.mp hR]
        exact Region.sub_prefix (by decide)
      · exact hm
  obtain ⟨tr, w, he, hx30, hlw, hkw⟩ := hcore
  have hret : isa.ret s₀ w = some w := by
    simp only [isa, ret]
    rw [ite_eq_left hx30]
  exact ⟨_, w, Exec.call (call_callEntry s) he hret, hQ w hlw hkw⟩

/-- The permissions and the stack pointer are kept. -/
structure Env (s t : State) : Prop where
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem Env.refl (s : State) : Env s s := ⟨rfl, rfl, rfl⟩
theorem Env.trans {s t u : State} (h : Env s t) (g : Env t u) : Env s u :=
  ⟨g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp⟩
theorem Env.upd {s t : State} {d : Reg} {v : BitVec 64} (u : Upd s t d v) : Env s t := ⟨u.rd, u.wr, u.sp⟩

/-- `v` is `s` with the doublewords of `d` set to `x`. -/
structure Dup (s t : State) (d : VReg) (x : BitVec 64) : Prop where
  v : vdword (t.v d) 0 = x
  other : ∀ r, r ≠ d → t.v r = s.v r
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  env : Env s t

theorem wp_dup {d : VReg} {n : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ t, Dup s t d (s.gpr n) → WP isa (.block is) t Q) : WP isa (.block (.vop (.dup .d2 d n) :: is)) s Q := by
  refine WP.cons (s' := s.setV d (ofVDwords (s.gpr n) (s.gpr n))) rfl (k _ ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩)
  · rw [RegUpd.v_setV, ite_eq_left rfl, vdword_ofVDwords_0]
  · rw [RegUpd.v_setV, ite_eq_right hr]

theorem wp_umov {d : Reg} {n : VReg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ t, Upd s t d (vdword (s.v n) 0) → WP isa (.block is) t Q) : WP isa (.block (.umov .x d n 0 :: is)) s Q :=
  WP.cons (s' := s.write .x d (vdword (s.v n) 0)) rfl (k _ (Upd.write64 _ _ _))

/-! ## The loop -/

/-- The round constants, `st` bytes apart from `p`, `v28` pointing to round `n`'s. -/
structure Consts (p : Addr) (st n : Nat) (s : State) : Prop where
  cur : vdword (s.v .v28) 0 = p + BitVec.ofNat 64 (st * n)
  rc : ∀ r < 24, s.mem.readW (p + BitVec.ofNat 64 (st * r)) 64 = RC r
  rd : ∀ r < 24, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (st * r)) 8

/-- The vector registers the rounds write. -/
def scratchVec : List VReg := [.v26, .v27, .v28, .v30]

/-- What the 24 rounds keep. -/
structure CoreKeep (s t : State) : Prop where
  x28 : t.gpr .x28 = s.gpr .x28
  v : ∀ r, r ∉ scratchVec → t.v r = s.v r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  frame : Frame [⟨s.sp - 32, 32⟩] s.mem t.mem

theorem CoreKeep.refl (s : State) : CoreKeep s s := ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _⟩

theorem CoreKeep.trans {s t u : State} (h : CoreKeep s t) (g : CoreKeep t u) : CoreKeep s u :=
  ⟨g.x28.trans h.x28, fun r hr => (g.v r hr).trans (h.v r hr), g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp,
    h.frame.trans (h.sp ▸ g.frame)⟩

theorem CallKeep.core {s t : State} (h : CallKeep s t) : CoreKeep s t :=
  ⟨h.x28, fun r hr => h.v r (by rintro rfl; exact hr (by decide)), h.rd, h.wr, h.sp, h.frame⟩

theorem CoreKeep.upd {s t : State} {d : Reg} {x : BitVec 64} (u : Upd s t d x) (hd : d ≠ .x28 := by decide) :
    CoreKeep s t :=
  ⟨u.other _ (Ne.symm hd), fun _ _ => by rw [u.vec], u.rd, u.wr, u.sp, by rw [u.mem]; exact Frame.refl _ _⟩

/-- The constants are apart from the function's frame. -/
def Outside (p : Addr) (st : Nat) (sp : Addr) : Prop :=
  ∀ r < 24, (⟨p + BitVec.ofNat 64 (st * r), 8⟩ : Region).Disjoint ⟨sp - 32, 32⟩

theorem Consts.core {p : Addr} {st n k : Nat} {s t : State} (h : Consts p st n s) (kt : CoreKeep s t)
    (ha : Outside p st s.sp) (hc : vdword (t.v .v28) 0 = p + BitVec.ofNat 64 (st * k)) : Consts p st k t :=
  ⟨hc, fun r hr => by
      rw [kt.frame.readW (Region.contains_self _ _) (fun R hR => by
        rw [List.mem_singleton.mp hR]; exact ha r hr) (by decide)]
      exact h.rc r hr,
    fun r hr => by rw [kt.rd, kt.wr]; exact h.rd r hr⟩

/-- The next constants. -/
theorem next_ok {p : Addr} {st k : Nat} (hk : k < 12) (h16 : st ≤ 16) (h8 : st % 8 = 0) {s : State}
    (hc : Consts p st (2 * k) s) (ha : Outside p st s.sp) :
    WP isa (.block (next st)) s fun t => Consts p st (2 * (k + 1)) t ∧ CoreKeep s t ∧
      vdword (t.v .v26) 0 = RC (2 * k) ∧ vdword (t.v .v30) 0 = RC (2 * k + 1) ∧
      ∀ r, r ≠ .x16 → r ≠ .x17 → t.gpr r = s.gpr r := by
  unfold next
  have a₀ : ∀ x : Addr, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  have a₁ : p + BitVec.ofNat 64 (st * (2 * k)) + BitVec.ofNat 64 st = p + BitVec.ofNat 64 (st * (2 * k + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  have a₂ : p + BitVec.ofNat 64 (st * (2 * k)) + BitVec.ofNat 64 (2 * st) = p + BitVec.ofNat 64 (st * (2 * (k + 1))) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.mul_add, Nat.mul_comm 2 st]
  refine wp_umov fun t₁ u₁ => ?_
  have x₁ : t₁.gpr .x16 = p + BitVec.ofNat 64 (st * (2 * k)) := by rw [u₁.gpr, hc.cur]
  refine wp_ldr ⟨by decide, by decide⟩ (by rw [x₁, a₀]) (by rw [u₁.rd, u₁.wr]; exact hc.rd _ (by omega)) fun a wa =>
    wp_dup fun t₂ u₂ => ?_
  rw [u₁.mem, hc.rc _ (by omega)] at wa
  rw [wa.gpr] at u₂
  have x₂ : t₂.gpr .x16 = p + BitVec.ofNat 64 (st * (2 * k)) := by rw [u₂.gpr, wa.other _ (by decide), x₁]
  refine wp_ldr ⟨h8, by omega⟩ (by rw [x₂, a₁]) (by rw [u₂.env.rd, u₂.env.wr, wa.rd, wa.wr, u₁.rd, u₁.wr]; exact hc.rd _ (by omega))
    fun b wb => wp_dup fun t₃ u₃ => ?_
  rw [u₂.mem, wa.mem, u₁.mem, hc.rc _ (by omega)] at wb
  rw [wb.gpr] at u₃
  refine wp_addImm (by omega) fun t₄ u₄ => wp_dup fun t₅ u₅ => wp_nil ?_
  have x₄ : t₄.gpr .x16 = p + BitVec.ofNat 64 (st * (2 * (k + 1))) := by rw [u₄.gpr, u₃.gpr, wb.other _ (by decide), x₂, a₂]
  have g : ∀ r, r ≠ .x16 → r ≠ .x17 → t₅.gpr r = s.gpr r := fun r hr h17 => by
    rw [u₅.gpr, u₄.other r hr, u₃.gpr, wb.other r h17, u₂.gpr, wa.other r h17, u₁.other r hr]
  have kk : CoreKeep s t₅ := by
    refine ⟨g _ (by decide) (by decide), fun r hr => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scratchVec, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u₅.other r hr.2.2.1, u₄.vec, u₃.other r hr.2.2.2, wb.vec, u₂.other r hr.1, wa.vec, u₁.vec]
    · rw [u₅.env.rd, u₄.rd, u₃.env.rd, wb.rd, u₂.env.rd, wa.rd, u₁.rd]
    · rw [u₅.env.wr, u₄.wr, u₃.env.wr, wb.wr, u₂.env.wr, wa.wr, u₁.wr]
    · rw [u₅.env.sp, u₄.sp, u₃.env.sp, wb.sp, u₂.env.sp, wa.sp, u₁.sp]
    · rw [u₅.mem, u₄.mem, u₃.mem, wb.mem, u₂.mem, wa.mem, u₁.mem]; exact Frame.refl _ _
  refine ⟨hc.core kk ha (by rw [u₅.v, x₄]), kk, ?_, ?_, g⟩
  · rw [u₅.other _ (by decide), u₄.vec, u₃.other _ (by decide), wb.vec, u₂.v]
  · rw [u₅.other _ (by decide), u₄.vec, u₃.v]

/-- The 24 rounds. -/
theorem callCore_ok {p : Addr} {st off : Nat} (h0 : 0 < st) (h16 : st ≤ 16) (hoff : off < 16) {b : VReg}
    (hb : b ∉ scratchVec) (h8 : st % 8 = 0) {s : State} (hp : vdword (s.v b) 0 + BitVec.ofNat 64 off = p)
    {A : Spec.Sha3.State} (hl : Lanes s A)
    (hsp : 32 ≤ s.sp.toNat) (hc : Consts p st 0 s) (ha : Outside p st s.sp) {Q : State → Prop}
    (hQ : ∀ t, Lanes t (keccakF A) → CoreKeep s t → Q t) : WP isa (callCore b st off) s Q := by
  refine WP.loop (M := isa) (fun n t => ∃ k < 12, n = 12 - k ∧ Lanes t ((List.range (2 * k)).foldl rnd A) ∧ CoreKeep s t ∧
    Consts p st (2 * k) t) ?_ 12 s ⟨0, by decide, rfl, hl, .refl s, hc⟩
  rintro n t ⟨k, hk, rfl, l, kt, c⟩
  refine WP.seq (WP.mono (next_ok hk h16 h8 c (by rw [kt.sp]; exact ha)) fun t₁ ⟨c₁, k₁, r0, r1, g₁⟩ => ?_)
  have k₁' := kt.trans k₁
  refine WP.seq (call_ok (k := k) (fun i hi => by rw [g₁ _ (reg_ne 0 (by decide) i hi).1 (reg_ne 0 (by decide) i hi).2.1]; exact l i hi)
    (by rw [k₁'.sp]; exact hsp) r0 r1 fun t₂ l₂ k₂ => ?_)
  have k₂' := k₁'.trans k₂.core
  have c₂ := c₁.core k₂.core (by rw [k₁'.sp]; exact ha) (by rw [k₂.v _ (by decide)]; exact c₁.cur)
  unfold left
  refine wp_umov fun t₃ u₃ => wp_umov fun t₄ u₄ => wp_addImm (by omega) fun t₅ u₅ => wp_sub fun u u₆ => wp_nil ?_
  have ku := ((k₂'.trans (.upd u₃)).trans (.upd u₄)).trans ((CoreKeep.upd u₅).trans (.upd u₆))
  have hv : u.v = t₂.v := by rw [u₆.vec, u₅.vec, u₄.vec, u₃.vec]
  have cu : Consts p st (2 * (k + 1)) u := by
    have hm : u.mem = t₂.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem]
    refine ⟨by rw [hv]; exact c₂.cur, by rw [hm]; exact c₂.rc, ?_⟩
    rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₆.wr, u₅.wr, u₄.wr, u₃.wr]; exact c₂.rd
  have hx : u.gpr .x17 = p + BitVec.ofNat 64 (st * 24) - (p + BitVec.ofNat 64 (st * (2 * (k + 1)))) := by
    rw [u₆.gpr, u₅.gpr, u₄.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, c₂.cur, u₃.vec, k₂'.v b hb, ← hp,
      Nat.mul_comm 24 st, Nat.add_comm (st * 24) off, BitVec.ofNat_add, ← BitVec.add_assoc]
  have lu : Lanes u _ := fun i hi => by
    have hn := reg_ne 0 (by decide) i hi
    rw [u₆.other _ hn.2.1, u₅.other _ hn.2.1, u₄.other _ hn.2.1, u₃.other _ hn.1]; exact l₂ i hi
  have hm : st * (2 * (k + 1)) ≤ st * 24 := Nat.mul_le_mul_left _ (by omega)
  have hb' : st * 24 ≤ 16 * 24 := Nat.mul_le_mul_right _ h16
  have hx' : u.gpr .x17 = BitVec.ofNat 64 (st * 24 - st * (2 * (k + 1))) := by
    rw [hx, ← VG.Proof.Sha3.sub_ofNat hm]; bv_omega
  have hz : isa.eval (.nonzero .x .x17) u = some (decide (k + 1 ≠ 12)) := by
    show VG.AArch64.eval (.nonzero .x .x17) u = _
    rw [eval_nonzero, hx', bne, VG.Proof.Sha3.ofNat_beq_zero (by omega)]
    congr 1
    by_cases h : k + 1 = 12
    · simp [h]
    · have : st * (2 * (k + 1)) < st * 24 := Nat.mul_lt_mul_of_pos_left (by omega) h0
      simp [h]; omega
  have lu' : Lanes u ((List.range (2 * (k + 1))).foldl rnd A) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, foldl_succ, foldl_succ]; exact lu
  by_cases h : k + 1 = 12
  · refine .inl ⟨by rw [hz]; simp [h], hQ u ?_ ku⟩
    rw [h] at lu'; exact lu'
  · exact .inr ⟨by rw [hz]; simp [h], 12 - (k + 1), by omega, k + 1, by omega, rfl, lu', ku, cu⟩

end VG.Proof.Sha3.AArch64.Scalar
