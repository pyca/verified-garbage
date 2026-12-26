module

public import VerifiedGarbage.Proof.Sha3.X86_64.Lines.Rounds
public import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Permute
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha3.X86_64.Lines.Lit
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# Keccak-f[1600] on x86-64 with AVX-512, in lines: the whole function

The prologue loads the rows of the state and takes them to the lines
(`protoOk`), each iteration of the loop runs three rounds (`rounds_ok`), and
the epilogue takes the lines back to the rows (`epiOk`) and stores them:
`correct` is `vg_keccak_f1600`'s contract, `permuteX86_64`.
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Lines

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Lines
open VG.X86_64.State (qOn qAddr)
open VG.Spec.Sha3 (Lane rnd RC keccakF stateAt)
open VG.Proof.Sha3.Zmm (KState)
open VG.Proof.Sha3 (laneAddr outState outState_eq foldl_succ)
open VG.Proof.Sha3.X86_64 (Pre pre_of st stR A₀ ea_at)

/-! ## Registers -/

theorem vr_lo : ∀ r < 16, vr r = .lo (xr r) := by decide

theorem vzq_lo (s : State) (x : XReg) (j : Nat) : s.vzqword (.lo x) j = s.zqword x j := rfl

theorem Holds.of_vz {A : KState} {s s' : State} (h : Holds A s) (hv : s'.vz = s.vz) : Holds A s' :=
  ⟨fun r hr x hx => by simp only [State.vzqword, hv]; exact h.lanes r hr x hx,
    fun p hp j hj => by simp only [State.vzqword, hv]; exact h.pins p hp j hj⟩

theorem MasksIn.of_kreg {s s' : State} (h : MasksIn s) (hk : ∀ k, k ≠ KReg.k1 → s'.kreg k = s.kreg k) :
    MasksIn s' := fun k h1 h2 => by
  rw [hk _ (by revert h1 h2; generalize k = k; rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [kr] <;> omega)]
  exact h k h1 h2

/-! ## Steps on general-purpose registers -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `s'` is `s` with `d` set to `v`, and maybe the flags. -/
structure UpdV (s s' : State) (d : Reg) (v : BitVec 64) : Prop extends VG.X86_64.Steps.Upd s s' d v where
  vz : s'.vz = s.vz
  kreg : s'.kreg = s.kreg

theorem wv_movi {d : Reg} {v : BitVec 32} (k : ∀ s', UpdV s s' d (v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.setReg _ _ _, rfl, rfl⟩)

theorem wv_mov {d r : Reg} (k : ∀ s', UpdV s s' d (s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.setReg _ _ _, rfl, rfl⟩)

theorem wv_leaSym {d : Reg} {name : String} (k : ∀ s', UpdV s s' d (s.syms name) → WP isa (.block is) s' Q) :
    WP isa (.block (.leaSym d name :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.setReg _ _ _, rfl, rfl⟩)

theorem wv_addi_zf {d : Reg} {v : BitVec 32}
    (k : ∀ s', UpdV s s' d (s.gpr d + v.signExtend 64) → s'.zf = some (s.gpr d + v.signExtend 64 == 0) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.flags _ _ _ _ _ _, rfl, rfl⟩ rfl)

theorem wv_kmovq {k : Nat}
    (c : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.syms = s.syms →
      s'.vz = s.vz → (∀ k', s'.kreg k' = if k' = kr k then s.gpr .rax else s.kreg k') → WP isa (.block is) s' Q) :
    WP isa (.block (.kop (.kmovq (kr k) .rax) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (c _ rfl rfl rfl rfl rfl rfl fun _ => rfl)

end

/-- The masks of the blends. -/
theorem masks_ok (s : State) :
    WP isa (.block masks) s fun s' => MasksIn s' ∧ (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.syms = s.syms ∧ s'.vz = s.vz := by
  unfold masks setK
  simp only [List.cons_append, List.nil_append]
  refine wv_movi fun s₁ u₁ => wv_kmovq (k := 2) fun s₂ g₂ m₂ rd₂ wr₂ sy₂ v₂ k₂ =>
    wv_movi fun s₃ u₃ => wv_kmovq (k := 3) fun s₄ g₄ m₄ rd₄ wr₄ sy₄ v₄ k₄ =>
    wv_movi fun s₅ u₅ => wv_kmovq (k := 4) fun s₆ g₆ m₆ rd₆ wr₆ sy₆ v₆ k₆ =>
    wv_movi fun s₇ u₇ => wv_kmovq (k := 5) fun s₈ g₈ m₈ rd₈ wr₈ sy₈ v₈ k₈ =>
    WP.block_nil ⟨fun k h1 h2 => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have a₇ := u₇.gpr; have a₅ := u₅.gpr; have a₃ := u₃.gpr; have a₁ := u₁.gpr
    rcases (by omega_using [h1, h2] : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl
    · rw [k₈, ite_eq_right (by decide), u₇.kreg, k₆, ite_eq_right (by decide), u₅.kreg, k₄, ite_eq_right (by decide),
        u₃.kreg, k₂, ite_eq_left rfl, a₁]; decide
    · rw [k₈, ite_eq_right (by decide), u₇.kreg, k₆, ite_eq_right (by decide), u₅.kreg, k₄, ite_eq_left rfl, a₃]
      decide
    · rw [k₈, ite_eq_right (by decide), u₇.kreg, k₆, ite_eq_left rfl, a₅]; decide
    · rw [k₈, ite_eq_left rfl, a₇]; decide
  · rw [g₈, u₇.other _ hr, g₆, u₅.other _ hr, g₄, u₃.other _ hr, g₂, u₁.other _ hr]
  · rw [m₈, u₇.mem, m₆, u₅.mem, m₄, u₃.mem, m₂, u₁.mem]
  · rw [rd₈, u₇.rd, rd₆, u₅.rd, rd₄, u₃.rd, rd₂, u₁.rd]
  · rw [wr₈, u₇.wr, wr₆, u₅.wr, wr₄, u₃.wr, wr₂, u₁.wr]
  · rw [sy₈, u₇.syms, sy₆, u₅.syms, sy₄, u₃.syms, sy₂, u₁.syms]
  · rw [v₈, u₇.vz, v₆, u₅.vz, v₄, u₃.vz, v₂, u₁.vz]

/-! ## Masked loads and stores -/

/-- What a masked load keeps. -/
structure KeepL (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  kreg : ∀ k, k ≠ KReg.k1 → s'.kreg k = s.kreg k

theorem kloadm_ok {s : State} {kr' : Reg} {d : XReg} {m : MemOp} {a : Addr} {k : BitVec 64} (ha : s.ea m = a)
    (hk : s.gpr kr' = k) (hin : ∀ j ∈ qOn k, InRegions (s.rd ++ s.wr) (qAddr a j) 8) :
    ∃ s', exec (.kLoad kr' d m) s = some s' ∧ KeepL s s' ∧
      (∀ v, v ≠ .lo d → ∀ i < 4, s'.vz v i = s.vz v i) ∧
      ∀ j < 8, s'.vzqword (.lo d) j = Zmm.mq s.mem a k j := by
  let v := Zmm.mq s.mem a k 7 ++ Zmm.mq s.mem a k 6 ++ Zmm.mq s.mem a k 5 ++ Zmm.mq s.mem a k 4 ++
    Zmm.mq s.mem a k 3 ++ Zmm.mq s.mem a k 2 ++ Zmm.mq s.mem a k 1 ++ Zmm.mq s.mem a k 0
  have hl : s.loadMasked512 a k = some v := by unfold State.loadMasked512; rw [ite_eq_left hin]; rfl
  refine ⟨(s.setVz (.lo d) (v.extractLsb' (128 * 0) 128) (v.extractLsb' (128 * 1) 128)
    (v.extractLsb' (128 * 2) 128) (v.extractLsb' (128 * 3) 128)).setK .k1 (kmovw k), ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, fun k' hk' => by simp only [State.setK, ite_eq_right hk']; rfl⟩, fun w hw i hi => ?_, fun j hj => ?_⟩
  · simp only [reduceExec, ha, hk, hl, Option.map_some]; rfl
  · show (State.setVz s (.lo d) _ _ _ _).vz w i = _
    rw [vz_setVz _ _ _ (fun i => v.extractLsb' (128 * i) 128) hi, ite_eq_right hw]
  · show (State.setVz s (.lo d) _ _ _ _).vzqword (.lo d) j = _
    rw [vzqword_setVz _ _ _ (fun i => v.extractLsb' (128 * i) 128) hj, ite_eq_left rfl]
    exact (Zmm.ext_ext v j).trans (Zmm.concat8 (Zmm.mq s.mem a k) hj)

theorem kstore_ok {s : State} {x : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hk : s.gpr .rax = 0x1F)
    (hout : ∀ j < 5, InRegions s.wr (qAddr a j) 8) :
    ∃ s', exec (.kStore m .rax x) s = some s' ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.syms = s.syms ∧ s'.vz = s.vz ∧ s'.mem = Zmm.w5 s.mem a (s.zqword x) := by
  have he : exec (.kStore m .rax x) s =
      some ({ s with mem := Zmm.w5 s.mem a fun j => (s.zmm x).extractLsb' (64 * j) 64 }.setK .k1 (kmovw 0x1F)) := by
    simp only [reduceExec, ha, hk, Zmm.store_1f _ hout, Option.map_some]
  refine ⟨_, he, rfl, rfl, rfl, rfl, rfl, ?_⟩
  show Zmm.w5 s.mem a (fun j => (s.zmm x).extractLsb' (64 * j) 64) = Zmm.w5 s.mem a (s.zqword x)
  exact Zmm.w5_congr s.mem a fun j hj => Zmm.zmm_qword s x (by omega_using [hj])

theorem xr_inj : ∀ y < 5, ∀ y' < 5, xr (9 + y') = xr (9 + y) → y' = y := by decide

theorem vr_row : ∀ y < 5, vr (9 + y) = .lo (xr (9 + y)) := by decide

/-! ## The round constants -/

/-- `rcx` in iteration `b`. -/
def rcxAt (b : Nat) : BitVec 64 := BitVec.ofNat 64 (24 * b) - 192

theorem rcx_off : ∀ b < 8, ∀ j < 3,
    (rcxAt b * BitVec.ofNat 64 8 + BitVec.ofInt 64 ((2688 + 64 * j : Nat) : Int)).toNat =
      8 * (144 + 8 * (3 * b + j)) := by decide

theorem rcx_next : ∀ b < 8, rcxAt b + BitVec.signExtend 64 (24 : BitVec 32) = rcxAt (b + 1) := by decide

theorem rcx_zero : ∀ b < 8, (rcxAt (b + 1) == 0) = decide (b + 1 = 8) := by decide

theorem rcx_init : BitVec.signExtend 64 (-192 : BitVec 32) = rcxAt 0 := by decide

theorem rc_tbl : ∀ i < 24, 144 + 8 * i + 8 ≤ tbl.length ∧ tbl.getD (144 + 8 * i) 0 = RC i ∧
    ∀ q < 7, tbl.getD (144 + 8 * i + (q + 1)) 0 = 0 := by lit_decide

theorem iotaAt {s : State} {b j : Nat} (hb : b < 8) (hj : j < 3) (h : s.gpr .rcx = rcxAt b) :
    IotaAt s j (RC (3 * b + j)) := by
  unfold IotaAt; rw [h]
  obtain ⟨h1, h2, h3⟩ := rc_tbl (3 * b + j) (by omega_using [hb, hj])
  refine ⟨144 + 8 * (3 * b + j), rcx_off b hb j hj, h1, h2, fun q hq0 hq8 => ?_⟩
  have := h3 (q - 1) (by omega_using [hq8])
  rw [show q - 1 + 1 = q by omega_using [hq0]] at this
  exact this

/-! ## The loop -/

theorem fold3 (A : KState) (b : Nat) :
    (List.range (3 * (b + 1))).foldl rnd A = rnd (rnd (rnd ((List.range (3 * b)).foldl rnd A) (3 * b + 0))
      (3 * b + 1)) (3 * b + 2) := by
  rw [show 3 * (b + 1) = 3 * b + 2 + 1 by omega_using [], foldl_succ, show 3 * b + 2 = 3 * b + 1 + 1 by omega_using [],
    foldl_succ, show 3 * b + 1 = 3 * b + 0 + 1 by omega_using [], foldl_succ]
  rfl

theorem gen3 (A : KState) (b : Nat) :
    gen A (fun j => RC (3 * b + j)) 3 = rnd (rnd (rnd A (3 * b + 0)) (3 * b + 1)) (3 * b + 2) := by
  simp only [gen, outState_eq]

/-- Before iteration `b` of the loop, which starts from `A` at `s₁`. -/
structure RInv (s₁ : State) (A : KState) (b : Nat) (s : State) : Prop where
  holds : Holds ((List.range (3 * b)).foldl rnd A) s
  masks : MasksIn s
  rcx : s.gpr .rcx = rcxAt b
  gpr : ∀ r, r ≠ .rcx → s.gpr r = s₁.gpr r
  mem : s.mem = s₁.mem
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  syms : s.syms = s₁.syms

/-- An iteration: three rounds. -/
theorem body_ok {s₁ : State} {A : KState} (h₁ : s₁.gpr .r8 = s₁.syms tblName) {b : Nat} (hb : b < 8) {s : State}
    (hI : RInv s₁ A b s) :
    WP isa (.block body) s fun s' => eval .ne s' = some (!decide (b + 1 = 8)) ∧ RInv s₁ A (b + 1) s' := by
  unfold body
  rw [WP.block_append_iff]
  have r8 : s.gpr .r8 = s.syms tblName := by rw [hI.gpr _ (by decide), hI.syms]; exact h₁
  refine WP.mono (rounds_ok (rc := fun j => RC (3 * b + j)) hI.holds r8 hI.masks
    fun j hj => iotaAt hb hj hI.rcx) fun s₂ ⟨h₂, k₂⟩ => ?_
  refine wv_addi_zf fun s₃ u₃ z₃ => WP.block_nil ⟨?_, ?_⟩
  · simp only [eval, z₃, k₂.gpr, hI.rcx, rcx_next b hb, rcx_zero b hb, Option.map_some]
  · rw [gen3] at h₂
    refine ⟨?_, (hI.masks.keep k₂).of_kreg fun k _ => by rw [u₃.kreg], by rw [u₃.gpr, k₂.gpr, hI.rcx, rcx_next b hb],
      fun r h => ?_, by rw [u₃.mem, k₂.mem, hI.mem], by rw [u₃.rd, k₂.rd, hI.rd], by rw [u₃.wr, k₂.wr, hI.wr],
      by rw [u₃.syms, k₂.syms, hI.syms]⟩
    · rw [fold3]; exact h₂.of_vz u₃.vz
    · rw [u₃.other _ h, k₂.gpr]; exact hI.gpr r h

/-- The loop: Keccak-f[1600] of the lanes `A` in the lines, which it leaves there. -/
theorem loop_ok {s : State} {A : KState} (hH : Holds A s) (hM : MasksIn s) (h8 : s.gpr .r8 = s.syms tblName)
    (hc : s.gpr .rcx = rcxAt 0) : WP isa (.loop (.block body) .ne) s (RInv s A 8) := by
  let Inv : Nat → State → Prop := fun n t => ∃ b, n = 8 - b ∧ b < 8 ∧ RInv s A b t
  refine WP.loop (M := isa) Inv (fun n t ⟨b, hn, hb, hI⟩ => ?_) 8 s
    ⟨0, rfl, by decide, hH, hM, hc, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  refine WP.mono (body_ok h8 hb hI) fun s' ⟨he, hl⟩ => ?_
  by_cases hlast : b + 1 = 8
  · exact .inl ⟨by show eval .ne s' = _; rw [he, hlast]; rfl, hlast ▸ hl⟩
  · exact .inr ⟨by show eval .ne s' = _; rw [he]; simp [hlast], 8 - (b + 1), by omega_using [hn, hb, hlast],
      b + 1, rfl, by omega_using [hb, hlast], hl⟩

theorem keccakF_fold (A : KState) : (List.range (3 * 8)).foldl rnd A = keccakF A := rfl

/-! ## The prologue -/

/-- After the prologue (`A = A₀ s₀`) and after the loop (`A = keccakF (A₀ s₀)`). -/
structure BInv (s₀ : State) (A : KState) (s : State) : Prop where
  holds : Holds A s
  masks : MasksIn s
  r8 : s.gpr .r8 = s.syms tblName
  rax : s.gpr .rax = 0x1F
  gpr : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- While the rows are loaded, after `s₃`. -/
structure LInv (s₀ s₃ : State) (y : Nat) (s : State) : Prop where
  keep : KeepL s₃ s
  rows : ∀ y' < y, ∀ j < 5, s.vzqword (vr (9 + y')) j = (A₀ s₀)[j + 5 * y']!

theorem KeepL.refl (s : State) : KeepL s s := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem KeepL.trans {s₁ s₂ s₃ : State} (h₁ : KeepL s₁ s₂) (h₂ : KeepL s₂ s₃) : KeepL s₁ s₃ :=
  ⟨by rw [h₂.gpr, h₁.gpr], by rw [h₂.mem, h₁.mem], by rw [h₂.rd, h₁.rd], by rw [h₂.wr, h₁.wr],
    by rw [h₂.syms, h₁.syms], fun k hk => by rw [h₂.kreg k hk, h₁.kreg k hk]⟩

/-- The lanes of the state may be written. -/
abbrev LanesIn := Zmm.LanesIn

theorem map_flat (f : Nat → Instr) (n : Nat) : (List.range n).map f = (List.range n).flatMap fun y => [f y] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

theorem a0_get' (s₀ : State) {y j : Nat} (hy : y < 5) (hj : j < 5) :
    (A₀ s₀)[j + 5 * y]! = s₀.mem.readW (laneAddr (st s₀) (5 * y + j)) 64 := by
  rw [Nat.add_comm, Zmm.a0_get s₀ (by omega_using [hy, hj])]

theorem loadRows_ok {s₀ s : State} (hp : LanesIn s₀) (hrdi : s.gpr .rdi = st s₀) (hm : s.mem = s₀.mem)
    (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    WP isa (.block loadRows) s fun s' => s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.syms = s.syms ∧
      (∀ k, k ≠ KReg.k1 → s'.kreg k = s.kreg k) ∧ s'.gpr .rax = 0x1F ∧
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ RowsIn (gen (A₀ s₀) fun _ => 0) 0 s' := by
  unfold loadRows
  refine wv_movi fun s₁ u₁ => ?_
  rw [map_flat]
  refine WP.mono (wp_range_flatMap (M := isa) (LInv s₀ s₁) (fun y t hy hI => ?_) 5 (Nat.le_refl _) s₁
    ⟨KeepL.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s' h => ?_
  rotate_left
  · exact ⟨by rw [h.keep.mem, u₁.mem], by rw [h.keep.rd, u₁.rd], by rw [h.keep.wr, u₁.wr],
      by rw [h.keep.syms, u₁.syms], fun k hk => by rw [h.keep.kreg k hk, u₁.kreg], by rw [h.keep.gpr, u₁.gpr]; rfl,
      fun r hr => by rw [h.keep.gpr, u₁.other _ hr], fun y hy x hx => h.rows y hy x hx⟩
  · have ha : t.ea { base := .rdi, disp := ((40 * y : Nat) : Int) } = st s₀ + BitVec.ofNat 64 (40 * y) := by
      rw [← hrdi, ← u₁.other _ (by decide), ← hI.keep.gpr]; exact ea_at t .rdi (40 * y)
    obtain ⟨t', he, kp, hv, hz⟩ := kloadm_ok (d := xr (9 + y)) (k := 0x1F) ha
      (by rw [hI.keep.gpr, u₁.gpr]; decide) fun j hj => by
        rw [Zmm.qOn_1f] at hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rw [Zmm.qAddr_row, hI.keep.rd, hI.keep.wr, u₁.rd, u₁.wr, hrd, hwr]
        exact hp.read (by omega_using [hy, hj])
    refine VG.X86_64.Steps.WP.cons he (WP.block_nil ⟨hI.keep.trans kp, fun y' hy' j hj => ?_⟩)
    by_cases e : y' = y
    · subst e
      rw [vr_row y' hy, hz j (by omega_using [hj]), Zmm.mq, ite_eq_left (show (0x1F : BitVec 64).getLsbD j = true by
          rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
          rfl | rfl | rfl | rfl | rfl <;> decide), Zmm.qAddr_row, hI.keep.mem, u₁.mem, hm,
        a0_get' s₀ hy hj]
    · rw [vr_row y' (by omega_using [hy', hy]), State.vzqword, zqwordOf,
        hv _ (fun h => e ?_) _ (by omega_using [hj]), ← zqwordOf, ← State.vzqword, ← vr_row y' (by omega_using [hy', hy])]
      · exact hI.rows y' (by omega_using [hy', e, hy]) j hj
      · exact xr_inj y hy y' (by omega_using [hy', e, hy]) (VReg.lo.inj h)

theorem prologue_eq :
    prologue = .leaSym .r8 tblName :: (masks ++ (loadRows ++ (toLines ++ pinOps).map Op.instr)) := by
  simp only [prologue, pinOps, List.map_append, List.append_assoc, List.cons_append, List.nil_append]

theorem prologue_ok {s₀ : State} (hp : LanesIn s₀) :
    WP isa (.block prologue) s₀ (BInv s₀ (A₀ s₀)) := by
  rw [prologue_eq]
  refine wv_leaSym fun s₁ u₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (masks_ok s₁) fun s₂ ⟨hM₂, g₂, m₂, rd₂, wr₂, sy₂, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadRows_ok hp (by rw [g₂ _ (by decide), u₁.other _ (by decide)]) (by rw [m₂, u₁.mem])
    (by rw [rd₂, u₁.rd]) (by rw [wr₂, u₁.wr])) fun s₃ ⟨m₃, rd₃, wr₃, sy₃, k₃, rax₃, g₃, rows₃⟩ => ?_
  have r8₃ : s₃.gpr .r8 = s₃.syms tblName := by
    rw [g₃ _ (by decide), g₂ _ (by decide), u₁.gpr, sy₃, sy₂, u₁.syms]
  have hpo := protoOk_eq
  unfold protoOk at hpo
  split at hpo
  · rename_i a ha
    refine WP.mono (absRun_ok (gens (A₀ s₀) fun _ => 0) ha (models_rows rows₃) r8₃ (hM₂.of_kreg k₃)
      fun h => absurd h (by rw [noIota_toLines]; decide)) fun s' ⟨m, kp, _⟩ => ?_
    have g' : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s'.gpr r = s₀.gpr r := fun r h1 _ h3 => by
      rw [kp.gpr, g₃ r h1, g₂ r h1, u₁.other _ h3]
    exact ⟨holds_out hpo m, (hM₂.of_kreg k₃).keep kp, by rw [kp.gpr, kp.syms]; exact r8₃,
      by rw [kp.gpr]; exact rax₃, g', by rw [kp.mem, m₃, m₂, u₁.mem], by rw [kp.rd, rd₃, rd₂, u₁.rd],
      by rw [kp.wr, wr₃, wr₂, u₁.wr]⟩
  · cases hpo

/-! ## The epilogue -/

/-- While the rows of `F` are stored at `p`, after `sₑ`. -/
structure EInv (p : Addr) (sₑ : State) (F : KState) (y : Nat) (s : State) : Prop where
  gpr : s.gpr = sₑ.gpr
  rd : s.rd = sₑ.rd
  wr : s.wr = sₑ.wr
  vz : s.vz = sₑ.vz
  frame : Frame [⟨p, 200⟩] sₑ.mem s.mem
  lanes : ∀ i < 5 * y, s.mem.readW (laneAddr p i) 64 = F[i]!

theorem storeRows_ok {s₁ : State} {F : KState} (hp : LanesIn s₁) (hax : s₁.gpr .rax = 0x1F)
    (hr : RowsIn (gen F fun _ => 0) 0 s₁) :
    WP isa (.block storeRows) s₁ fun s' => s'.gpr = s₁.gpr ∧ s'.rd = s₁.rd ∧ s'.wr = s₁.wr ∧
      Frame [stR s₁] s₁.mem s'.mem ∧ stateAt s'.mem (st s₁) = F := by
  unfold storeRows
  refine wv_movi fun sₑ u => ?_
  have ge : sₑ.gpr = s₁.gpr := by
    funext r
    by_cases h : r = .rax
    · subst h; rw [u.gpr, hax]; decide
    · exact u.other r h
  rw [map_flat]
  refine WP.mono (wp_range_flatMap (M := isa) (EInv (st s₁) sₑ F) (fun y t hy hE => ?_) 5 (Nat.le_refl _) sₑ
    ⟨rfl, rfl, rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t hE => ?_
  · have ha : t.ea { base := .rdi, disp := ((40 * y : Nat) : Int) } = st s₁ + BitVec.ofNat 64 (40 * y) := by
      show _ = s₁.gpr .rdi + _; rw [← ge, ← hE.gpr]; exact ea_at t .rdi (40 * y)
    obtain ⟨t', he, g', rd', wr', -, vz', m'⟩ := kstore_ok (x := xr (9 + y)) ha (by rw [hE.gpr, ge]; exact hax)
      fun j hj => by
        rw [Zmm.qAddr_row, hE.wr, u.wr]
        exact hp _ (by omega_using [hy, hj])
    refine VG.X86_64.Steps.WP.cons he (WP.block_nil (show EInv (st s₁) sₑ F (y + 1) t' from
      ⟨by rw [g', hE.gpr], by rw [rd', hE.rd], by rw [wr', hE.wr], by rw [vz', hE.vz], ?_, ?_⟩)) <;>
      rw [m'] <;> simp only [Zmm.w5, Zmm.qAddr_row]
    all_goals
      have v : ∀ j < 5, t.zqword (xr (9 + y)) j = F[5 * y + j]! := fun j hj => by
        rw [← vzq_lo, ← vr_row y hy, State.vzqword, hE.vz, u.vz, ← State.vzqword, hr y hy j hj, Nat.add_comm]; rfl
      obtain ⟨f1, l1⟩ := Zmm.wstep (n := 5 * y + 0) (by omega_using [hy]) hE.frame
        (fun i hi => hE.lanes i (by omega_using [hi])) (v 0 (by decide))
      obtain ⟨f2, l2⟩ := Zmm.wstep (n := 5 * y + 1) (by omega_using [hy]) f1
        (fun i hi => l1 i (by omega_using [hi])) (v 1 (by decide))
      obtain ⟨f3, l3⟩ := Zmm.wstep (n := 5 * y + 2) (by omega_using [hy]) f2
        (fun i hi => l2 i (by omega_using [hi])) (v 2 (by decide))
      obtain ⟨f4, l4⟩ := Zmm.wstep (n := 5 * y + 3) (by omega_using [hy]) f3
        (fun i hi => l3 i (by omega_using [hi])) (v 3 (by decide))
      obtain ⟨f5, l5⟩ := Zmm.wstep (n := 5 * y + 4) (by omega_using [hy]) f4
        (fun i hi => l4 i (by omega_using [hi])) (v 4 (by decide))
    · exact f5
    · exact fun i hi => l5 i (by omega_using [hi])
  · refine ⟨by rw [hE.gpr, ge], by rw [hE.rd, u.rd], by rw [hE.wr, u.wr], by rw [← u.mem]; exact hE.frame, ?_⟩
    apply Vector.ext
    intro i hi
    simp only [Spec.Sha3.stateAt, Vector.getElem_ofFn]
    rw [← Proof.Sha3.getElem!_eq _ hi]
    exact hE.lanes i (by omega_using [hi])

theorem epilogue_ok {s₁ : State} {F : KState} (hp : LanesIn s₁) (hax : s₁.gpr .rax = 0x1F)
    (h₁ : Holds F s₁) (hM : MasksIn s₁) (h8 : s₁.gpr .r8 = s₁.syms tblName) :
    WP isa (.block epilogue) s₁ fun s' => s'.gpr = s₁.gpr ∧ s'.rd = s₁.rd ∧ s'.wr = s₁.wr ∧
      Frame [stR s₁] s₁.mem s'.mem ∧ stateAt s'.mem (st s₁) = F := by
  unfold epilogue
  rw [WP.block_append_iff]
  have hep := epiOk_eq
  unfold epiOk at hep
  split at hep
  · rename_i a ha
    refine WP.mono (absRun_ok (gens F fun _ => 0) ha (models_lines (g := 0) h₁) h8 hM
      fun h => absurd h (by rw [noIota_toRows]; decide)) fun s₂ ⟨m, kp, _⟩ => ?_
    have hst : st s₂ = st s₁ := by show s₂.gpr .rdi = _; rw [kp.gpr]
    refine WP.mono (storeRows_ok (fun i hi => by rw [kp.wr, hst]; exact hp i hi) (by rw [kp.gpr]; exact hax)
      (rows_out hep m)) fun s' ⟨g', rd', wr', f', e'⟩ => ⟨by rw [g', kp.gpr], by rw [rd', kp.rd], by rw [wr', kp.wr],
        ?_, by rw [← hst]; exact e'⟩
    simp only [stR, hst, kp.mem] at f'; exact f'
  · cases hep

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa permute s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sha3.permuteX86_64.post s₀ s' := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (prologue_ok fun i hi => hp.lane_in (.inl rfl) hi) fun s₁ h₁ => wv_movi fun s₁' u => WP.block_nil ?_
  rotate_left
  refine WP.seq (WP.mono (loop_ok (h₁.holds.of_vz u.vz) (h₁.masks.of_kreg fun k _ => by rw [u.kreg])
    (by rw [u.other _ (by decide), u.syms]; exact h₁.r8) (by rw [u.gpr, rcx_init])) fun s₂ h₂ => ?_)
  have g₂ : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s₂.gpr r = s₀.gpr r :=
    fun r a b c => by rw [h₂.gpr r b, u.other _ b]; exact h₁.gpr r a b c
  have hst : st s₂ = st s₀ := g₂ _ (by decide) (by decide) (by decide)
  refine WP.seq (WP.mono (epilogue_ok (F := keccakF (A₀ s₀)) (fun i hi => ?_)
    (by rw [h₂.gpr _ (by decide), u.other _ (by decide)]; exact h₁.rax) h₂.holds h₂.masks
    (by rw [h₂.gpr _ (by decide), h₂.syms]; exact (by rw [u.other _ (by decide), u.syms]; exact h₁.r8)))
    fun s₃ ⟨g₃, _, _, f₃, e₃⟩ => (Zmm.vzu_ok s₃).mono fun s' ⟨m, g, _, _⟩ => ?_)
  · rw [h₂.wr, u.wr, h₁.wr, hst]; exact hp.lane_in (.inl rfl) hi
  · have hm : s₂.mem = s₀.mem := by rw [h₂.mem, u.mem, h₁.mem]
    have hg : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s'.gpr r = s₀.gpr r := fun r h1 h2 h3 => by
      rw [g, g₃]; exact g₂ r h1 h2 h3
    rw [hst] at e₃
    simp only [stR, hst, hm] at f₃
    refine ⟨⟨fun r hr => ?_, ?_⟩, by rw [m]; exact e₃, hg _ (by decide) (by decide) (by decide),
      hg _ (by decide) (by decide) (by decide)⟩
    · obtain ⟨h1, h2, h3⟩ := Zmm.calleeSaved_ne r hr
      exact hg r h1 h2 h3
    · rw [m]; exact f₃.readW (Region.contains_self _ _) (by simpa using hp.ret_st) (by decide)

theorem permute_correct (s : State) (hs : Proof.Sha3.permuteX86_64.pre s) :
    ∃ t s', Exec isa permute s t s' ∧ abiPreserved s s' ∧ Proof.Sha3.permuteX86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct (pre_of s hs)
  exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he h.1, h.2⟩

theorem permute_nosp : NoSp permute := by
  intro i hi
  have h : ((instrs permute).all fun i => !Taint.clobbers i .rsp) = true := by
    rw [← Code.allInstrs_eq]; lit_decide
  simpa using List.all_eq_true.mp h i hi

theorem permute_depth : permute.depth = 0 := by lit_decide

theorem absorbBlocks_nosp : NoSp absorbBlocks := by
  intro i hi
  have h : ((instrs absorbBlocks).all fun i => !Taint.clobbers i .rsp) = true := by
    rw [← Code.allInstrs_eq]; lit_decide
  simpa using List.all_eq_true.mp h i hi

theorem absorbBlocks_depth : absorbBlocks.depth = 0 := by lit_decide

end VG.Proof.Sha3.X86_64.Lines
