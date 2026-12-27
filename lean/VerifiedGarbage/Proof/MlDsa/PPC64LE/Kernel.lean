module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.PreparedKey.Entry
public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Base
import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallAny
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Impl.Sha3.PPC64LE.Stream
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
public import VerifiedGarbage.Proof.Sha3.PPC64LE.PiecesCT

/-! ### `MlDsa.PPC64LE.Arith.Saving`, which only this module used -/

section

/-!
# ML-DSA on PPC64LE: the frames saving `r14` and `r15`

`saving body` pushes a frame saving `r14`, then one saving `r15`, runs
`body`, and pops them (`Impl/MlDsa/PPC64LE/Arith.lean`). The body runs with
our caller's registers and permissions, the stack pointer 96 bytes down,
and memory changed only below the stack pointer (`body_state`); if it keeps
the other preserved registers, the pops restore `r14`, `r15` and the stack
pointer (`saving_ok`), and memory is as the body left it.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Arith

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.Arith

/-- What the body may assume of the state it starts in. -/
structure BodyStart (s₀ s : State) : Prop where
  gpr : s.gpr = s₀.gpr
  sp : s.sp = s₀.sp - 96
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  lr : s.lr = s₀.lr
  frame : Frame [below s₀.sp 96] s₀.mem s.mem

theorem frame_slot_sub (sp : Addr) {a : Nat} (ha : a = 48 ∨ a = 96) :
    Region.Sub ⟨sp - BitVec.ofNat 64 a + 32, 16⟩ (below sp 96) := by
  rcases ha with rfl | rfl <;> exact fun x hx => by simp only [Region.Contains] at hx ⊢; bv_omega

/-- The frames saving `r14` and `r15` lie in the 96 bytes below the stack
pointer. -/
theorem frame_sub96 (sp : Addr) {a : Nat} (ha : a = 48 ∨ a = 96) :
    Region.Sub ⟨sp - BitVec.ofNat 64 a, 48⟩ (below sp 96) := by
  rcases ha with rfl | rfl <;> exact fun x hx => by simp only [Region.Contains] at hx ⊢; bv_omega

/-- The state the body starts in. -/
theorem body_state {s₀ : State} :
    BodyStart s₀ (framed .r15 (framed .r14 s₀)) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, ?_⟩
  · show s₀.sp - 48 - 48 = s₀.sp - 96
    bv_omega
  · show Frame _ s₀.mem ((((s₀.mem.write (s₀.sp - 48) 8 s₀.sp).write (s₀.sp - 48 + 32) 8 (s₀.gpr .r14)).write
      (s₀.sp - 48 - 48) 8 (s₀.sp - 48)).write (s₀.sp - 48 - 48 + 32) 8 (s₀.gpr .r15))
    have c : ∀ d : Nat, d + 8 ≤ 96 → (below s₀.sp 96).Contains (s₀.sp - 96 + BitVec.ofNat 64 d) 8 := fun d hd =>
      Offset.contains_base _ hd (by omega_using [hd])
    have e1 : s₀.sp - 48 = s₀.sp - 96 + BitVec.ofNat 64 48 := by bv_omega
    have e2 : s₀.sp - 48 + 32 = s₀.sp - 96 + BitVec.ofNat 64 80 := by bv_omega
    have e3 : s₀.sp - 48 - 48 = s₀.sp - 96 + BitVec.ofNat 64 0 := by bv_omega
    have e4 : s₀.sp - 48 - 48 + 32 = s₀.sp - 96 + BitVec.ofNat 64 32 := by bv_omega
    rw [e4, e3, e2, e1]
    exact ((((Frame.refl _ _).write (List.mem_singleton_self _) _ (c 48 (by omega_using []))).write
      (List.mem_singleton_self _) _ (c 80 (by omega_using []))).write (List.mem_singleton_self _) _ (c 0 (by omega_using []))).write
      (List.mem_singleton_self _) _ (c 32 (by omega_using []))

/-- `saving body`: the pops restore `r14`, `r15` and the stack pointer. -/
theorem saving_ok {body : Prog isa} {s₀ : State} {P : Mem → Prop}
    (hsp : 96 ≤ s₀.sp.toNat) (hd : ∀ R ∈ s₀.wr, (below s₀.sp 96).Disjoint R)
    (hn : sdepth body + 96 < 2 ^ 64)
    (hb : WP isa body (framed .r15 (framed .r14 s₀)) fun s' =>
      (∀ r ∈ preserved, r ≠ .r14 → r ≠ .r15 → s'.gpr r = s₀.gpr r) ∧ s'.lr = s₀.lr ∧ P s'.mem)
    (hPf : ∀ m m', Frame [below s₀.sp 96] m m' → P m → P m') :
    WP isa (saving body) s₀ fun s' => (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ s'.sp = s₀.sp ∧
      s'.lr = s₀.lr ∧ P s'.mem := by
  have hsp1 : 48 ≤ (s₀.sp - 48).toNat := by bv_omega
  refine WP.frameRegAny (r := .r14) (by omega_using [hsp]) (fun R hR => (hd R hR).sub_left (frame_slot_sub s₀.sp (.inl rfl)))
    ?_ (by simp only [sdepth, Instr.frameBytes]; omega_using [hn])
  refine WP.frameRegAny (r := .r15) hsp1 (fun R hR => ?_)
    (WP.mono hb fun s' ⟨hk, hlr, hP⟩ m₂ u₂ f₂ m₁ u₁ f₁ => ?_) (by omega_using [hn])
  · have : (framed .r14 s₀).sp = s₀.sp - 48 := rfl
    rw [this, show s₀.sp - 48 - 48 = s₀.sp - BitVec.ofNat 64 96 by bv_omega]
    exact (hd R hR).sub_left (frame_slot_sub s₀.sp (.inr rfl))
  · -- The pops lose the frames' bytes, which `P` does not depend on.
    obtain e : (framed .r14 s₀).sp - 48 = s₀.sp - BitVec.ofNat 64 96 := by
      show s₀.sp - 48 - 48 = _; bv_omega
    rw [e] at f₂
    have hP₁ : P m₁ := hPf _ _ (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact frame_sub96 s₀.sp (a := 48) (.inl rfl)⟩)
      (hPf _ _ (f₂.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact frame_sub96 s₀.sp (.inr rfl)⟩) hP)
    refine ⟨fun r hr => ?_, rfl, hlr, hP₁⟩
    simp only [State.write]
    by_cases h14 : r = .r14
    · subst h14; simp
    · by_cases h15 : r = .r15
      · subst h15; simp [framed]
      · simp only [h14, h15, ite_false]; exact hk r hr h14 h15

end VG.Proof.MlDsa.PPC64LE.Arith

end

end


/-!
# ML-DSA on PPC64LE: the kernels' frames

A kernel with rows (`vg_mldsa*_sign_with_rows`,
`vg_mldsa*_verify_with_rows`) is `saving (mov r14, a; mov r15, b; body)`:
the frames saving `r14` and `r15` (`Arith.saving`), the rows' pointer (in
`a`) and length (in `b`) moved there, and the function's body, which runs
from `kSt a b σ₀`. If the body keeps the registers our caller expects us to
keep, for that state, so does the kernel, and its result and memory are the
body's (`kernel_wp`). Two runs of the kernel leak the same if the runs of
the body from those states do (`kernel_tr`): a frame's push makes its
16 bytes writable, which the body's runs from the states without them
(`framed`) do not need, and a run with more permissions leaks the same
(`relct_frameN`, by `Exec.widen` and determinism).

An entry (`vg_mldsa*_sign`, `vg_mldsa*_sign_prepared_matrix`, …) is `entryCode mv
name code`: the link register saved in a frame (through `r0`), the moves
`mv` of the kernel's extra arguments, a call of the kernel, and the link
register restored. With the kernel verified, the entry keeps what our caller
expects and has the kernel's result and memory (`entry_wp`), and two runs
leak the same if the kernel's preconditions and public data hold of the
calls (`entry_tr`). Its moves are the rows' arguments (`rowArgs_ok`,
`rowArgs_tr`), from the flag and the rows of the key (`rows_held`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE

open VG VG.PPC64LE
open VG.Impl.MlDsa.PPC64LE.Arith (saving)
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-- The state the body starts in, for a kernel entered in `σ₀`. -/
def kSt (a b : Reg) (σ₀ : State) : State :=
  ((framed .r15 (framed .r14 σ₀)).write .r14 (σ₀.gpr a)).write .r15 (σ₀.gpr b)

/-- The moves of the rows' pointer and length. -/
abbrev kMovs (a b : Reg) : List Instr := [mov .r14 a, mov .r15 b]

theorem kMovs_ok {a b : Reg} (ha : a ≠ .r0) (hb : b ≠ .r0) (hb14 : b ≠ .r14) (s : State) :
    WP isa (.block (kMovs a b)) s (· = (s.write .r14 (s.gpr a)).write .r15 (s.gpr b)) := by
  refine WP.cons (exec_addi ha (by decide)) (WP.cons (exec_addi hb (by decide)) (WP.block_nil ?_))
  rw [RegUpd.gpr_write_of_ne _ _ hb14, BitVec.add_zero, BitVec.add_zero]

theorem kSt_gpr {a b : Reg} (σ₀ : State) {r : Reg} (h14 : r ≠ .r14) (h15 : r ≠ .r15) :
    (kSt a b σ₀).gpr r = σ₀.gpr r := by
  unfold kSt; rw [RegUpd.gpr_write_of_ne _ _ h15, RegUpd.gpr_write_of_ne _ _ h14]; rfl

theorem kSt_r14 {a b : Reg} (σ₀ : State) : (kSt a b σ₀).gpr .r14 = σ₀.gpr a := by
  unfold kSt; rw [RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_self]
theorem kSt_r15 {a b : Reg} (σ₀ : State) : (kSt a b σ₀).gpr .r15 = σ₀.gpr b := by
  unfold kSt; rw [RegUpd.gpr_write_self]
theorem kSt_sp {a b : Reg} (σ₀ : State) : (kSt a b σ₀).sp = σ₀.sp - 96 := Arith.body_state.sp
theorem kSt_rd {a b : Reg} (σ₀ : State) : (kSt a b σ₀).rd = σ₀.rd := rfl
theorem kSt_wr {a b : Reg} (σ₀ : State) : (kSt a b σ₀).wr = σ₀.wr := rfl
theorem kSt_mem {a b : Reg} (σ₀ : State) : Frame [below σ₀.sp 96] σ₀.mem (kSt a b σ₀).mem :=
  Arith.body_state.frame

/-- Two runs of a frame saving `r` leak the same if the runs of its body
from the states without the frame's region do, and those runs exist. -/
theorem relct_frameN {r : Reg} {body : Prog isa} {P : State → State → Prop}
    (hsp : ∀ s₁ s₂, P s₁ s₂ → s₁.sp = s₂.sp)
    (hw : ∀ s₁ s₂, P s₁ s₂ → (∃ Q, WP isa body (framed r s₁) Q) ∧ ∃ Q, WP isa body (framed r s₂) Q)
    (hb : RelCT isa (fun u v => ∃ s₁ s₂, P s₁ s₂ ∧ u = framed r s₁ ∧ v = framed r s₂) body fun _ _ => True) :
    RelCT isa P (.frame (.push r) body (.pop r)) fun _ _ => True := by
  refine RelCT.mono (RelCT.frame (R := fun _ _ => True) hsp ?_) (fun _ _ h => h) fun _ _ _ => trivial
  intro u v t₁ t₂ u' v' ⟨s₁, s₂, hp, eu, ev⟩ e₁ e₂
  subst eu ev
  obtain ⟨⟨_, _, _, f₁, _⟩, ⟨_, _, _, f₂, _⟩⟩ := hw s₁ s₂ hp
  have wid : ∀ (s : State) {t : List Leak} {s' : State}, Exec isa body (framed r s) t s' →
      Exec isa body (pushed r s) t (s'.withRegions (pushed r s).rd (pushed r s).wr) := fun s t s' h => by
    have := Exec.widen h (rd := (pushed r s).rd) (wr := (pushed r s).wr)
      (fun a n hi => by
        simp only [framed, pushed] at hi ⊢
        exact InRegions_append_cons (xs := s.rd).mpr (.inr hi))
      (fun a n hi => by
        simp only [framed, pushed] at hi ⊢
        exact InRegions_append_cons (xs := []).mpr (.inr hi))
    exact this
  obtain ⟨rfl, -⟩ := Exec.det e₁ (wid s₁ f₁)
  obtain ⟨rfl, -⟩ := Exec.det e₂ (wid s₂ f₂)
  exact ⟨(hb _ _ _ _ _ _ ⟨s₁, s₂, hp, rfl, rfl⟩ f₁ f₂).1, trivial⟩


section
variable {a b : Reg} (ha : a ≠ .r0) (hb : b ≠ .r0) (hb14 : b ≠ .r14)
include ha hb hb14

/-- The frame saving `r15` around the moves and the body, from the state
after the frame saving `r14`. -/
theorem inner_wp {body : Prog isa} {σ₀ : State} {Q : State → Prop}
    (hsp : 96 ≤ σ₀.sp.toNat) (hd : ∀ X ∈ σ₀.wr, (below σ₀.sp 96).Disjoint X) (hn : sdepth body + 96 < 2 ^ 64)
    (hbody : WP isa body (kSt a b σ₀) fun s' => ∀ m u, Frame [⟨(framed .r14 σ₀).sp - 48, 48⟩] s'.mem m →
      Q { s'.write .r15 ((framed .r14 σ₀).gpr .r15) with sp := (framed .r14 σ₀).sp, mem := m, unknowns := u }) :
    WP isa (.frame (.push .r15) (.seq (.block (kMovs a b)) body) (.pop .r15)) (framed .r14 σ₀) Q := by
  have hsp1 : 48 ≤ (σ₀.sp - 48).toNat := by bv_omega
  refine WP.frameRegAny (r := .r15) hsp1 (fun R hR => ?_)
    (WP.seq (WP.mono (kMovs_ok ha hb hb14 _) fun s e => by subst e; exact hbody))
    (by simp only [sdepth, Nat.zero_max]; omega_using [hn])
  have : (framed .r14 σ₀).sp = σ₀.sp - 48 := rfl
  rw [this, show σ₀.sp - 48 - 48 = σ₀.sp - BitVec.ofNat 64 96 by bv_omega]
  exact (hd R hR).sub_left (Arith.frame_slot_sub σ₀.sp (.inr rfl))

/-- A kernel: the body's result and memory, and the registers kept. -/
theorem kernel_wp {body : Prog isa} {σ₀ : State} {R : Mem → BitVec 64 → Prop}
    (hsp : 96 ≤ σ₀.sp.toNat) (hd : ∀ X ∈ σ₀.wr, (below σ₀.sp 96).Disjoint X) (hn : sdepth body + 96 < 2 ^ 64)
    (hbody : WP isa body (kSt a b σ₀) fun s' =>
      PPC64LE.target.abiPreserved (kSt a b σ₀) s' ∧ R s'.mem (s'.gpr .r3))
    (hRf : ∀ m m' r, Frame [below σ₀.sp 96] m m' → R m r → R m' r) :
    WP isa (saving (.seq (.block (kMovs a b)) body)) σ₀ fun s' =>
      PPC64LE.target.abiPreserved σ₀ s' ∧ R s'.mem (s'.gpr .r3) := by
  refine WP.frameRegAny (r := .r14) (by omega_using [hsp])
    (fun R hR => (hd R hR).sub_left (Arith.frame_slot_sub σ₀.sp (.inl rfl))) ?_
    (by simp only [sdepth, Instr.frameBytes, Nat.zero_max]; omega_using [hn])
  refine inner_wp ha hb hb14 hsp hd hn (WP.mono hbody fun s' ⟨⟨hk, hsp', hlr⟩, hR⟩ m₂ u₂ f₂ m₁ u₁ f₁ =>
    ⟨⟨fun r hr => ?_, rfl, ?_⟩, ?_⟩)
  · simp only [State.write]
    by_cases h14 : r = .r14
    · subst h14; simp
    · by_cases h15 : r = .r15
      · subst h15; simp [framed]
      · simp only [h14, h15, ite_false]
        rw [hk r hr, kSt_gpr σ₀ h14 h15]
  · show s'.lr = σ₀.lr
    rw [hlr]; rfl
  · -- The pops lose the frames' bytes, which `R` does not depend on.
    obtain e : (framed .r14 σ₀).sp - 48 = σ₀.sp - BitVec.ofNat 64 96 := by
      show σ₀.sp - 48 - 48 = _; bv_omega
    rw [e] at f₂
    exact hRf _ _ _ (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Arith.frame_sub96 σ₀.sp (a := 48) (.inl rfl)⟩)
      (hRf _ _ _ (f₂.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact Arith.frame_sub96 σ₀.sp (.inr rfl)⟩) hR)

/-- Two runs of a kernel leak the same if the runs of its body do, and the
body runs from the state each starts in. -/
theorem kernel_tr {body : Prog isa} {P : State → State → Prop} (hsp : ∀ x y, P x y → x.sp = y.sp)
    (hsp' : ∀ x y, P x y → 96 ≤ x.sp.toNat ∧ 96 ≤ y.sp.toNat ∧ (∀ X ∈ x.wr, (below x.sp 96).Disjoint X) ∧
      ∀ X ∈ y.wr, (below y.sp 96).Disjoint X)
    (hn : sdepth body + 96 < 2 ^ 64)
    (hw : ∀ x y, P x y → (∃ Q, WP isa body (kSt a b x) Q) ∧ ∃ Q, WP isa body (kSt a b y) Q)
    (hbody : RelCT isa (fun u v => ∃ x y, P x y ∧ u = kSt a b x ∧ v = kSt a b y) body fun _ _ => True) :
    RelCT isa P (saving (.seq (.block (kMovs a b)) body)) fun _ _ => True := by
  have hwb : ∀ x, 96 ≤ x.sp.toNat → (∀ X ∈ x.wr, (below x.sp 96).Disjoint X) → (∃ Q, WP isa body (kSt a b x) Q) →
      ∃ Q, WP isa (.frame (.push .r15) (.seq (.block (kMovs a b)) body) (.pop .r15)) (framed .r14 x) Q :=
    fun x h1 h2 ⟨Q, hq⟩ => ⟨_, inner_wp ha hb hb14 h1 h2 hn (Q := fun _ => True) (WP.mono hq fun _ _ _ _ _ => trivial)⟩
  refine relct_frameN hsp (fun x y h => ?_) (relct_frameN (fun u v ⟨x, y, h, eu, ev⟩ => by
    subst eu ev; show x.sp - 48 = y.sp - 48; rw [hsp x y h]) (fun u v ⟨x, y, h, eu, ev⟩ => ?_) ?_)
  · obtain ⟨a1, a2, a3, a4⟩ := hsp' x y h
    exact ⟨hwb x a1 a3 (hw x y h).1, hwb y a2 a4 (hw x y h).2⟩
  · subst eu ev
    obtain ⟨⟨Q₁, h₁⟩, ⟨Q₂, h₂⟩⟩ := hw x y h
    exact ⟨⟨_, WP.seq (WP.mono (kMovs_ok ha hb hb14 _) fun s e => by subst e; exact h₁)⟩,
      ⟨_, WP.seq (WP.mono (kMovs_ok ha hb hb14 _) fun s e => by subst e; exact h₂)⟩⟩
  · refine RelCT.seq (RelCT.wpDep (F := fun u u' => u' = (u.write .r14 (u.gpr a)).write .r15 (u.gpr b))
      (VG.Proof.Sha3.PPC64LE.Pieces.relct_noMem rfl)
      fun u v _ => ⟨kMovs_ok ha hb hb14 u, kMovs_ok ha hb hb14 v⟩) (RelCT.mono hbody ?_ fun _ _ h => h)
    rintro u' v' ⟨-, u, v, ⟨u₀, v₀, ⟨x, y, h, ex, ey⟩, eu, ev⟩, e₁, e₂⟩
    subst ex ey eu ev e₁ e₂
    exact ⟨x, y, h, rfl, rfl⟩

end

/-! ## Entries -/

/-- An entry: the moves `mv`, then a call of `code` named `name`, in a frame
saving the link register (in `r0`). -/
abbrev entryCode (mv : List Instr) (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block [.mflr .r0]) (.seq (.frame (.push .r0) (.seq (.block mv) (.call name code)) (.pop .r0))
    (.block [.mtlr .r0]))

/-- The state an entry's moves start in. -/
def eSt (s₀ : State) : State := framed .r0 (s₀.write .r0 s₀.lr)

theorem eSt_gpr (s₀ : State) {r : Reg} (h : r ≠ .r0) : (eSt s₀).gpr r = s₀.gpr r :=
  RegUpd.gpr_write_of_ne _ _ h
theorem eSt_sp (s₀ : State) : (eSt s₀).sp = s₀.sp - 48 := rfl
theorem eSt_rd (s₀ : State) : (eSt s₀).rd = s₀.rd := rfl
theorem eSt_wr (s₀ : State) : (eSt s₀).wr = s₀.wr := rfl

theorem eSt_mem (s₀ : State) : Frame [below s₀.sp 48] s₀.mem (eSt s₀).mem := by
  show Frame _ s₀.mem ((s₀.mem.write (s₀.sp - 48) 8 s₀.sp).write (s₀.sp - 48 + 32) 8 s₀.lr)
  have c : ∀ d : Nat, d + 8 ≤ 48 → (below s₀.sp 48).Contains (s₀.sp - 48 + BitVec.ofNat 64 d) 8 := fun d hd =>
    Offset.contains_base _ hd (by omega_using [hd])
  have e1 : s₀.sp - 48 = s₀.sp - 48 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have e2 : s₀.sp - 48 + 32 = s₀.sp - 48 + BitVec.ofNat 64 32 := rfl
  rw [e2]
  conv => rhs; arg 1; rw [e1]
  exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ (c 0 (by omega_using []))).write
    (List.mem_singleton_self _) _ (c 32 (by omega_using []))

/-- What an entry's moves keep. -/
structure MvOk (F : State → State) : Prop where
  mem : ∀ u, (F u).mem = u.mem
  rd : ∀ u, (F u).rd = u.rd
  wr : ∀ u, (F u).wr = u.wr
  sp : ∀ u, (F u).sp = u.sp
  pres : ∀ u, ∀ r ∈ preserved, (F u).gpr r = u.gpr r

section
variable {mv : List Instr} {name : String} {code : Prog isa} {k : Contract isa}
  (hv : ∀ s, k.pre s → ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ k.post s s')
  (hdc : sdepth code + 48 < 2 ^ 64)
  {F : State → State} (hF : MvOk F)
include hv hdc hF

/-- The frame of an entry, from the state after `mflr`. -/
theorem entry_inner {s₀ : State} (hmv : WP isa (.block mv) (eSt s₀) (· = F (eSt s₀))) {rd wr : List Region}
    {R : Mem → BitVec 64 → Prop}
    (hpre : k.pre ((F (eSt s₀)).callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s₀.rd ++ s₀.wr)) (hw : Covers wr s₀.wr)
    (hQ : ∀ s' : State, k.post ((F (eSt s₀)).callEntry.withRegions rd wr) (s'.withRegions rd wr) →
      R s'.mem (s'.gpr .r3)) :
    WP isa (.seq (.block mv) (.call name code)) (eSt s₀) fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ R s'.mem (s'.gpr .r3) := by
  refine WP.seq (WP.mono hmv fun u e => ?_)
  subst e
  refine WP.callAny hv hpre (by rw [hF.rd, hF.wr]; exact hc) (by rw [hF.wr]; exact hw)
    (fun s' _ _ _ _ hcs hp => ⟨fun r hr => ?_, hQ s' hp⟩) (by omega_using [hdc])
  rw [hcs r hr, hF.pres _ r hr, eSt_gpr s₀ (fun e => by subst e; simp [preserved] at hr)]

/-- An entry: the kernel's result and memory, and the registers kept. -/
theorem entry_wp {s₀ : State} (hmv : WP isa (.block mv) (eSt s₀) (· = F (eSt s₀))) {rd wr : List Region}
    {R : Mem → BitVec 64 → Prop}
    (hsp : 48 ≤ s₀.sp.toNat) (hd : ∀ X ∈ s₀.wr, Region.Disjoint ⟨s₀.sp - 48 + 32, 16⟩ X)
    (hpre : k.pre ((F (eSt s₀)).callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s₀.rd ++ s₀.wr)) (hw : Covers wr s₀.wr)
    (hQ : ∀ s' : State, k.post ((F (eSt s₀)).callEntry.withRegions rd wr) (s'.withRegions rd wr) →
      R s'.mem (s'.gpr .r3))
    (hRf : ∀ m m' r, Frame [below s₀.sp 48] m m' → R m r → R m' r) :
    WP isa (entryCode mv name code) s₀ fun s' => PPC64LE.target.abiPreserved s₀ s' ∧ R s'.mem (s'.gpr .r3) := by
  refine WP.seq (WP.cons exec_mflr (WP.block_nil ?_))
  refine WP.seq (WP.frameRegAny (r := .r0) hsp hd (WP.mono (entry_inner hv hdc hF hmv hpre hc hw hQ)
    fun s' ⟨hp, hR⟩ m _ fl => ?_) (by simp only [sdepth, Nat.zero_max]; omega_using [hdc]))
  refine WP.cons exec_mtlr (WP.block_nil ⟨⟨fun r hr => ?_, rfl, ?_⟩, ?_⟩)
  · show (s'.write .r0 _).gpr r = s₀.gpr r
    rw [RegUpd.gpr_write_of_ne _ _ (fun e => by subst e; simp [preserved] at hr), hp r hr]
  · show (s'.write .r0 ((s₀.write .r0 s₀.lr).gpr .r0)).gpr .r0 = s₀.lr
    rw [RegUpd.gpr_write_self, RegUpd.gpr_write_self]
  · -- The pop loses the frame's bytes, which `R` does not depend on.
    show R m ((s'.write .r0 ((s₀.write .r0 s₀.lr).gpr .r0)).gpr .r3)
    simp only [RegUpd.gpr_write, reduceCtorEq, ite_false]
    exact hRf _ _ _ fl hR

/-- Two runs of an entry leak the same if the kernel's preconditions and
public data hold of their calls. -/
theorem entry_tr (hct : ConstantTime isa k.pre k.pub code) {P : State → State → Prop}
    (hmv : ∀ x : State, (∃ y, P x y ∨ P y x) → WP isa (.block mv) (eSt x) (· = F (eSt x)))
    (hmt : RelCT isa (fun u v => ∃ x y, P x y ∧ u = eSt x ∧ v = eSt y) (.block mv) fun _ _ => True) {rd wr : State → List Region} (hsp : ∀ x y, P x y → x.sp = y.sp)
    (hok : ∀ x : State, (∃ y, P x y ∨ P y x) → 48 ≤ x.sp.toNat ∧ (∀ X ∈ x.wr, Region.Disjoint ⟨x.sp - 48 + 32, 16⟩ X) ∧
      k.pre ((F (eSt x)).callEntry.withRegions (rd x) (wr x)) ∧ Covers (rd x ++ wr x) (x.rd ++ x.wr) ∧
      Covers (wr x) x.wr)
    (hpub : ∀ x y, P x y → k.pub ((F (eSt x)).callEntry.withRegions (rd x) (wr x))
      ((F (eSt y)).callEntry.withRegions (rd y) (wr y))) :
    RelCT isa P (entryCode mv name code) fun _ _ => True := by
  have inner (x : State) (h : (∃ y, P x y ∨ P y x)) :
      ∃ Q, WP isa (.seq (.block mv) (.call name code)) (eSt x) Q := by
    obtain ⟨_, _, a, b, c⟩ := hok x h
    exact ⟨_, entry_inner hv hdc hF (hmv x h) (R := fun _ _ => True) a b c fun _ _ => trivial⟩
  refine RelCT.seq (RelCT.wpDep (F := fun (x x1 : State) => x1 = x.write .r0 x.lr)
    (VG.Proof.Sha3.PPC64LE.Pieces.relct_noMem rfl)
    fun x y _ => ⟨WP.cons exec_mflr (WP.block_nil rfl), WP.cons exec_mflr (WP.block_nil rfl)⟩)
    (RelCT.seq (Q := fun _ _ => True) ?_ (VG.Proof.Sha3.PPC64LE.Pieces.relct_noMem (P := fun _ _ => True) rfl))
  refine relct_frameN (P := fun a b => True ∧ ∃ x y, P x y ∧ a = x.write .r0 x.lr ∧ b = y.write .r0 y.lr)
    (fun a b ⟨_, x, y, h, ea, eb⟩ => by subst ea eb; exact hsp x y h)
    (fun a b ⟨_, x, y, h, ea, eb⟩ => by
      subst ea eb; exact ⟨inner x ⟨y, .inl h⟩, inner y ⟨x, .inr h⟩⟩) ?_
  refine RelCT.seq (RelCT.wpDep (F := fun (u u' : State) => u' = F u)
    (RelCT.mono hmt (fun u v ⟨a', b', ⟨_, x, y, hxy, ea, eb⟩, eu, ev⟩ => by
      subst ea eb eu ev; exact ⟨x, y, hxy, rfl, rfl⟩) fun _ _ h => h)
    fun u v ⟨a', b', ⟨_, x, y, hxy, ea, eb⟩, eu, ev⟩ => by
      subst ea eb eu ev; exact ⟨hmv x ⟨y, .inl hxy⟩, hmv y ⟨x, .inr hxy⟩⟩) (RelCT.callEx hv hct fun a b h => ?_)
  obtain ⟨-, u, v, ⟨a', b', ⟨-, x, y, hxy, ea, eb⟩, eu, ev⟩, e₁, e₂⟩ := h
  subst ea eb eu ev e₁ e₂
  obtain ⟨_, _, px, cx, wx⟩ := hok x ⟨y, .inl hxy⟩
  obtain ⟨_, _, py, cy, wy⟩ := hok y ⟨x, .inr hxy⟩
  exact ⟨rd x, wr x, rd y, wr y, px, py, hpub x y hxy, by rw [hF.rd, hF.wr]; exact cx, by rw [hF.wr]; exact wx,
    by rw [hF.rd, hF.wr]; exact cy, by rw [hF.wr]; exact wy⟩

end


/-! ## The rows' arguments of an entry -/

open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.PPC64LE.PreparedKey (rowArgs rowBytes)
open VG.Spec.MlDsa (Params Poly matrixKeyRows matrixKeyBytes mlDsa44 mlDsa65 mlDsa87)
open VG.Spec.Sha3 (bytesAt)
open VG.PPC64LE.RegUpd (gpr_write_self gpr_write_of_ne)

/-- The flag of the key at `r3`. -/
abbrev flagOf (len : Nat) (kf : KeyForm) (s : State) : BitVec 64 := keyFlag len kf s.mem (s.gpr .r3)

/-- Where the rows are in a key. -/
def rowsOff (len : Nat) : KeyForm → Nat
  | .encoded => 0
  | .matrix => matrixKeyRows len

/-- The rows' length, of a key with the flag `f`. -/
def rowsLen (p : Params) (f : BitVec 64) : BitVec 64 := f * BitVec.ofNat 64 (rowBytes p)

/-- What the proofs use of a parameter set and the length of an encoded key. -/
structure EFacts (p : Params) (len : Nat) : Prop where
  l : len < 2 ^ 15 ∧ len % 4 = 0
  rows : matrixKeyRows len < 2 ^ 15
  bytes : rowBytes p < 2 ^ 31
  pos : 0 < rowBytes p

theorem efacts {p : Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : EFacts p p.skLen ∧ EFacts p p.pkLen := by
  rcases h with rfl | rfl | rfl <;> 
    exact ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- What the proofs use of the registers of the rows' arguments. -/
structure ArgRegs (cp cl : Reg) : Prop where
  cl3 : cl ≠ .r3
  ne : cp ≠ cl
  cp10 : cp ≠ .r10
  cl10 : cl ≠ .r10
  cpP : cp ∉ preserved
  clP : cl ∉ preserved

/-- The state after the rows' arguments. -/
def eF (p : Params) (cp cl : Reg) (len : Nat) (kf : KeyForm) (u : State) : State :=
  match kf with
  | .encoded => (u.write cp (u.gpr .r3 + BitVec.ofNat 64 0)).write cl (BitVec.ofNat 64 0)
  | .matrix => (((u.write cl (flagOf len .matrix u)).write cp (u.gpr .r3 + BitVec.ofNat 64 (matrixKeyRows len))).write
      .r10 (BitVec.ofNat 64 (rowBytes p))).write cl (rowsLen p (flagOf len .matrix u))

section
variable {p : Params} {cp cl : Reg} (hr : ArgRegs cp cl) {len : Nat} (hE : EFacts p len) (kf : KeyForm)
include hr

omit hr in
theorem eF_gpr (u : State) {r : Reg} (h1 : r ≠ cp) (h2 : r ≠ cl) (h3 : r ≠ .r10) :
    (eF p cp cl len kf u).gpr r = u.gpr r := by
  cases kf
  · simp only [eF, gpr_write_of_ne _ _ h1, gpr_write_of_ne _ _ h2]
  · simp only [eF, gpr_write_of_ne _ _ h1, gpr_write_of_ne _ _ h2, gpr_write_of_ne _ _ h3]

theorem eF_cp (u : State) : (eF p cp cl len kf u).gpr cp = u.gpr .r3 + BitVec.ofNat 64 (rowsOff len kf) := by
  cases kf
  · simp only [eF, gpr_write_of_ne _ _ hr.ne, gpr_write_self]; rfl
  · simp only [eF, gpr_write_of_ne _ _ hr.ne, gpr_write_of_ne _ _ hr.cp10, gpr_write_self]; rfl

omit hr in
theorem eF_cl (u : State) : (eF p cp cl len kf u).gpr cl = rowsLen p (flagOf len kf u) := by
  cases kf
  · simp only [eF, gpr_write_self]; exact (BitVec.zero_mul ..).symm
  · simp only [eF, gpr_write_self]

theorem eF_ok : MvOk (eF p cp cl len kf) := by
  refine ⟨fun _ => by cases kf <;> rfl, fun _ => by cases kf <;> rfl, fun _ => by cases kf <;> rfl,
    fun _ => by cases kf <;> rfl, fun u r h => eF_gpr kf u ?_ ?_ ?_⟩
  · exact fun e => hr.cpP (e ▸ h)
  · exact fun e => hr.clP (e ▸ h)
  · exact fun e => absurd (e ▸ h) (by decide)

include hE in
theorem rowArgs_ok (u : State)
    (hin : kf = .matrix → InRegions (u.rd ++ u.wr) (u.gpr .r3 + BitVec.ofNat 64 len) 8) :
    WP isa (.block (rowArgs p cp cl len kf)) u (· = eF p cp cl len kf u) := by
  cases kf with
  | encoded => exact WP.cons (exec_addi (by decide) (by decide)) (WP.cons (exec_li (by decide)) (WP.block_nil rfl))
  | matrix =>
    rw [rowArgs, WP.block_append_iff]
    refine WP.cons (exec_load_d (by decide) hE.l (hin rfl)) (WP.cons (exec_addi (by decide) hE.rows)
      (WP.block_nil ?_))
    rw [WP.block_append_iff]
    refine WP.mono (KeyGen.loadImm_ok .r10 hE.bytes _) fun s₁ e₁ => ?_
    subst e₁
    refine WP.cons exec_mul (WP.block_nil ?_)
    simp only [gpr_write_self, gpr_write_of_ne _ _ hr.cl10, gpr_write_of_ne _ _ hr.ne.symm, gpr_write_of_ne _ _ hr.cl3.symm]
    rfl

omit hr in
/-- A load, then instructions that access no memory, leak the load's address. -/
theorem relct_load {t n : Reg} {off : Nat} {is : List Instr} (h : is.all VG.Proof.Sha3.PPC64LE.Pieces.noMem = true)
    {P : State → State → Prop} (hP : ∀ x y, P x y → x.gpr n = y.gpr n) :
    RelCT isa P (.block (.load .d t n off :: is)) fun _ _ => True := by
  have key : ∀ {x y : State} {l : List Leak}, Exec isa (.block (.load .d t n off :: is)) x l y →
      l = [.addr (x.gpr n + BitVec.ofNat 64 off)] := fun {x y l} f => by
    rw [Exec.block_iff] at f
    simp only [execBlock] at f
    split at f
    · cases f
    · obtain ⟨⟨s'', t'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp f
      cases h₂
      rw [VG.Proof.Sha3.PPC64LE.Pieces.execBlock_noMem h h₁]; rfl
  intro x y _ _ _ _ hp e₁ e₂
  rw [key e₁, key e₂, hP x y hp]
  exact ⟨rfl, trivial⟩

omit hr in
/-- What the rows' arguments leak depends on `r3` alone. -/
theorem rowArgs_tr {P : State → State → Prop} (hP : ∀ x y, P x y → x.gpr .r3 = y.gpr .r3) :
    RelCT isa P (.block (rowArgs p cp cl len kf)) fun _ _ => True := by
  cases kf with
  | encoded => exact VG.Proof.Sha3.PPC64LE.Pieces.relct_noMem rfl
  | matrix => exact relct_load (by rfl) hP

end

/-! ## The key and its rows, below the entry's frame -/

section
variable {p : Params} {len : Nat} (hE : EFacts p len) {kf : KeyForm} {ρ : List Byte} {ts : List Poly} {s : State}

include hE in
/-- The rows' length: none, or all of them. -/
theorem rowsLen_nat (h : KeyHolds p len ρ ts kf s.mem (s.gpr .r3)) :
    flagOf len kf s = 0 ∧ rowsLen p (flagOf len kf s) = 0 ∨
      kf = .matrix ∧ flagOf len kf s ≠ 0 ∧ (rowsLen p (flagOf len kf s)).toNat = rowBytes p := by
  have := hE.bytes
  cases kf
  · exact .inl ⟨rfl, BitVec.zero_mul ..⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · refine .inl ⟨h, ?_⟩
      rw [show flagOf len .matrix s = 0 from h]; exact BitVec.zero_mul ..
    · have h1 : flagOf len .matrix s = 1 := h
      refine .inr ⟨rfl, by rw [h1]; decide, ?_⟩
      rw [h1, rowsLen, show (1 : BitVec 64) * BitVec.ofNat 64 (rowBytes p) = BitVec.ofNat 64 (rowBytes p) from
        BitVec.one_mul _, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [this])]

include hE in
/-- A key with a flag has rows. -/
theorem rowsLen_ne (h : KeyHolds p len ρ ts kf s.mem (s.gpr .r3)) (hz : flagOf len kf s ≠ 0) :
    rowsLen p (flagOf len kf s) ≠ 0 := fun h0 => by
  rcases rowsLen_nat hE h with ⟨e, -⟩ | ⟨-, -, e⟩
  · exact hz e
  · rw [h0] at e; exact absurd e (Nat.ne_of_lt hE.pos)

include hE in
/-- The rows are within the key. -/
theorem rows_in (h : KeyHolds p len ρ ts kf s.mem (s.gpr .r3)) :
    rowsOff len kf + (rowsLen p (flagOf len kf s)).toNat ≤ keySize p len kf := by
  have hrw : keySize p len .matrix = matrixKeyRows len + rowBytes p := by
    show matrixKeyBytes p len = _
    exact MatrixKey.bytes_eq p len
  rcases rowsLen_nat hE h with ⟨-, h0⟩ | ⟨rfl, -, h1⟩
  · rw [h0]
    cases kf
    · exact Nat.zero_le _
    · rw [hrw]; exact Nat.le_add_right _ _
  · rw [h1, hrw]; exact Nat.le_refl _

/-- The key's bytes, below the entry's frame. -/
theorem key_eSt (hk : (s.gpr .r3).toNat + keySize p len kf ≤ 2 ^ 64)
    (hd : (below s.sp 48).Disjoint ⟨s.gpr .r3, keySize p len kf⟩) :
    bytesAt (eSt s).mem (s.gpr .r3) (keySize p len kf) = bytesAt s.mem (s.gpr .r3) (keySize p len kf) :=
  Proof.MlKem.bytesAt_frame (eSt_mem s) (fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact hd.symm) (by omega_using [hk])

theorem flag_eSt (hk : (s.gpr .r3).toNat + keySize p len kf ≤ 2 ^ 64)
    (hd : (below s.sp 48).Disjoint ⟨s.gpr .r3, keySize p len kf⟩) : flagOf len kf (eSt s) = flagOf len kf s := by
  unfold flagOf
  rw [eSt_gpr s (by decide)]
  exact keyFlag_congr (p := p) (key_eSt hk hd)

include hE in
/-- The rows that the kernel is given. -/
theorem rows_held (hk : (s.gpr .r3).toNat + keySize p len kf ≤ 2 ^ 64)
    (hd : (below s.sp 48).Disjoint ⟨s.gpr .r3, keySize p len kf⟩) (h : KeyHolds p len ρ ts kf s.mem (s.gpr .r3)) :
    RowsHeld p ρ ts (eSt s).mem (s.gpr .r3 + BitVec.ofNat 64 (rowsOff len kf)) (rowsLen p (flagOf len kf s)) := by
  rcases rowsLen_nat hE h with ⟨-, h0⟩ | ⟨e, hf, h1⟩
  · exact .inl h0
  · subst e
    refine .inr ⟨h1, (h.congr (key_eSt (p := p) hk hd)).rows ?_⟩
    rw [keyFlag_congr (p := p) (key_eSt hk hd)]; exact hf

/-- An entry may read the flag of its key. -/
theorem flag_in {rs : List Region} (hm : ⟨s.gpr .r3, keySize p len kf⟩ ∈ rs)
    (hk : (s.gpr .r3).toNat + keySize p len kf ≤ 2 ^ 64) :
    kf = .matrix → InRegions rs ((eSt s).gpr .r3 + BitVec.ofNat 64 len) 8 := fun h => by
  subst h
  rw [eSt_gpr s (by decide)]
  exact ⟨_, hm, flag_contains (p := p) hk⟩

end

end VG.Proof.MlDsa.PPC64LE
