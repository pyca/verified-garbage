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
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.CallBody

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

/-! ## Whole blocks of data -/

open VG.Spec.Sha3 (bytesAt xorBytes laneOfBytes rates)
open VG.Proof.Sha3.X86_64 (blocksOf BlocksOk)

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wv_subi {d : Reg} {v : BitVec 32}
    (k : ∀ s', UpdV s s' d (s.gpr d - v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.flags _ _ _ _ _ _, rfl, rfl⟩)

theorem wv_add {d r : Reg} (k : ∀ s', UpdV s s' d (s.gpr d + s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.flags _ _ _ _ _ _, rfl, rfl⟩)

theorem wv_sub {d r : Reg} (k : ∀ s', UpdV s s' d (s.gpr d - s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.flags _ _ _ _ _ _, rfl, rfl⟩)

theorem wv_shr {d : Reg} {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63)
    (k : ∀ s', UpdV s s' d (s.gpr d >>> n) → WP isa (.block is) s' Q) :
    WP isa (.block (.shift .shr d n :: is)) s Q :=
  VG.X86_64.Steps.WP.cons (by simp only [reduceExec, execShift]; exact ite_eq_left hn)
    (k _ ⟨(Zmm.UpdZ.shift s d (some ((s.gpr d).getLsbD (n - 1))) (if n = 1 then some (s.gpr d).msb else none)
      (some (s.gpr d >>> n == 0)) (some (s.gpr d >>> n).msb) _).toUpd, rfl, rfl⟩)

/-- `s'` is `s` but for the flags. -/
structure SameV (s s' : State) : Prop extends KeepL s s' where
  vz : s'.vz = s.vz
  kreg' : s'.kreg = s.kreg

theorem wv_cmp {d r : Reg} (k : ∀ s', SameV s s' → s'.cf = some (decide ((s.gpr d).toNat < (s.gpr r).toNat)) →
    WP isa (.block is) s' Q) : WP isa (.block (.alu .cmp d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, rfl⟩ rfl)

theorem wv_test {d : Reg} (k : ∀ s', SameV s s' → s'.zf = some (s.gpr d &&& s.gpr d == 0) →
    WP isa (.block is) s' Q) : WP isa (.block (.alu .test d (.reg d) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, rfl⟩ rfl)

end

/-- The lanes of the block of data at `p`, 0 past its end. -/
def dState (m : Mem) (p : Addr) (rate : Nat) : KState := Vector.ofFn fun i => Zmm.dlane m p rate i

theorem dState_get (m : Mem) (p : Addr) (rate : Nat) {i : Nat} (hi : i < 25) :
    (dState m p rate)[i]! = Zmm.dlane m p rate i := by
  rw [Proof.Sha3.getElem!_eq _ hi]; simp only [dState, Vector.getElem_ofFn]

/-- The rows of the block of data at `p` are in `zmm9`–`zmm13`, after `s₀`. -/
structure DInv (p : Addr) (rate : Nat) (s₀ : State) (y : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .r10 → s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  syms : s.syms = s₀.syms
  kreg : ∀ k, k ≠ KReg.k1 → s.kreg k = s₀.kreg k
  vz : ∀ v, (∀ y' < 5, v ≠ vr (9 + y')) → ∀ i < 4, s.vz v i = s₀.vz v i
  rows : ∀ y' < y, ∀ j < 5, s.vzqword (vr (9 + y')) j = Zmm.dlane s₀.mem p rate (5 * y' + j)

theorem loadData_ok {s : State} {p : Addr} {rate : Nat} (hr : rate ∈ rates) (h13 : s.gpr .r13 = p)
    (h11 : s.gpr .r11 = Zmm.maskOf rate) (hd : ∀ i, 8 * i + 8 ≤ rate → InRegions (s.rd ++ s.wr) (laneAddr p i) 8) :
    WP isa (.block ((List.range 5).flatMap fun y =>
      ([.mov .r10 (.reg .r11)] : List Instr) ++ (if y = 0 then ([] : List Instr) else [.shift .shr .r10 (5 * y)]) ++
        ([.kLoad .r10 (xr (9 + y)) { base := .r13, disp := ((40 * y : Nat) : Int) }] : List Instr))) s (DInv p rate s 5) := by
  refine wp_range_flatMap (M := isa) (DInv p rate s) (fun y t hy hI => ?_) 5 (Nat.le_refl _) s
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have load : ∀ t', UpdV t t' .r10 (Zmm.maskOf rate >>> (5 * y)) →
      WP isa (.block [.kLoad .r10 (xr (9 + y)) { base := .r13, disp := ((40 * y : Nat) : Int) }]) t'
        (DInv p rate s (y + 1)) := fun t' u => by
    have hp : t'.gpr .r13 = p := by rw [u.other _ (by decide), hI.gpr _ (by decide), h13]
    have ha : t'.ea { base := .r13, disp := ((40 * y : Nat) : Int) } = p + BitVec.ofNat 64 (40 * y) := by
      rw [← hp]; exact ea_at t' .r13 (40 * y)
    obtain ⟨t₂, he, kp, hv, hz⟩ := kloadm_ok (d := xr (9 + y)) ha u.gpr fun j hj => by
      rw [Zmm.qAddr_row, u.rd, u.wr, hI.rd, hI.wr]
      exact hd _ (Zmm.maskOf_on rate hr y hy j hj)
    refine VG.X86_64.Steps.WP.cons he (WP.block_nil ⟨fun r h => ?_, ?_, ?_, ?_, ?_, fun k hk => ?_,
      fun v hv' i hi => ?_, fun y' hy' j hj => ?_⟩)
    · rw [kp.gpr, u.other _ h, hI.gpr _ h]
    · rw [kp.mem, u.mem, hI.mem]
    · rw [kp.rd, u.rd, hI.rd]
    · rw [kp.wr, u.wr, hI.wr]
    · rw [kp.syms, u.syms, hI.syms]
    · rw [kp.kreg k hk, u.kreg, hI.kreg k hk]
    · rw [hv v (by rw [← vr_row y hy]; exact hv' y hy) i hi, u.vz, hI.vz v hv' i hi]
    · have hj8 : j < 8 := by omega_using [hj]
      by_cases e : y' = y
      · subst e
        rw [vr_row y' hy, hz j hj8, Zmm.mq, Zmm.maskOf_bit rate hr y' hy j hj, Zmm.qAddr_row, u.mem, hI.mem, Zmm.dlane]
        simp only [decide_eq_true_eq]
      · rw [vr_row y' (by omega_using [hy', hy]), State.vzqword, zqwordOf,
          hv _ (fun h => e (xr_inj y hy y' (by omega_using [hy', e, hy]) (VReg.lo.inj h))) _ (by omega_using [hj8]),
          u.vz, ← zqwordOf, ← State.vzqword, ← vr_row y' (by omega_using [hy', hy])]
        exact hI.rows y' (by omega_using [hy', e, hy]) j hj
  have h11' : t.gpr .r11 = Zmm.maskOf rate := by rw [hI.gpr _ (by decide), h11]
  by_cases h0 : y = 0
  · subst h0
    refine wv_mov fun t₁ u₁ => load t₁ ?_
    rw [h11'] at u₁
    exact u₁
  · rw [show (if y = 0 then ([] : List Instr) else [.shift .shr .r10 (5 * y)]) = [.shift .shr .r10 (5 * y)] from
      ite_eq_right h0]
    refine wv_mov fun t₁ u₁ => wv_shr (by omega_using [h0, hy]) fun t₂ u₂ => load t₂ ?_
    rw [u₁.gpr, h11'] at u₂
    exact ⟨⟨u₂.gpr, fun r h => by rw [u₂.other _ h, u₁.other _ h], by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd],
      by rw [u₂.wr, u₁.wr], by rw [u₂.syms, u₁.syms]⟩, by rw [u₂.vz, u₁.vz], by rw [u₂.kreg, u₁.kreg]⟩

/-- The lane of line `r` at quadword `x`. -/
abbrev li (r x : Nat) : Nat := x + 5 * Y r x

/-- While the block's lanes are XORed into the lines of `X`, after `s₀`. -/
structure XInv (X D : KState) (s₀ : State) (r : Nat) (s : State) : Prop where
  keep : Keep s₀ s
  rows : RowsIn (gen D fun _ => 0) 0 s
  pins : ∀ p ∈ pinned, ∀ j < 8, s.vzqword (vr p.1) j = tbl.getD (5 * p.2 + j) 0
  lines : ∀ r' < 5, ∀ x < 5, s.vzqword (vr r') x = if r' < r then X[li r' x]! ^^^ D[li r' x]! else X[li r' x]!

theorem gather_dst (f : Nat → Nat) : ∀ op ∈ gather 14 f, opDst op = 14 := by
  simp [gather, opDst]

theorem pinned_lt : ∀ p ∈ pinned, 5 ≤ p.1 ∧ p.1 < 9 := by decide

theorem xorLines_ok {X D : KState} {s : State} (hH : Holds X s) (hR : RowsIn (gen D fun _ => 0) 0 s)
    (hM : MasksIn s) (h8 : s.gpr .r8 = s.syms tblName) :
    WP isa (.block (((List.range 5).flatMap fun r => (gather 14 fun x => 9 + Y r x) ++ ([.xor r r 14] : List Op)).map Op.instr))
      s (XInv X D s 5) := by
  rw [List.map_flatMap]
  refine wp_range_flatMap (M := isa) (XInv X D s) (fun r t hr hI => ?_) 5 (Nat.le_refl _) s
    ⟨Keep.refl s, hR, hH.pins, fun r' hr' x hx => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact hH.lanes r' hr' x hx⟩
  rw [List.map_append, WP.block_append_iff]
  have hg := gatherOk_eq
  simp only [gatherOk, List.all_eq_true, List.mem_range] at hg
  have hgr := hg r hr
  split at hgr
  · rename_i a ha
    have r8t : t.gpr .r8 = t.syms tblName := by rw [hI.keep.gpr, hI.keep.syms]; exact h8
    refine WP.mono (absRun_ok (gens D fun _ => 0) ha (models_rows hI.rows) r8t (hM.keep hI.keep)
      fun h => absurd h (by rw [noIota_gather r hr]; decide)) fun t₁ ⟨m₁, k₁, v₁⟩ => ?_
    have fr : ∀ q, q ≠ 14 → q < 32 → ∀ j < 8, t₁.vzqword (vr q) j = t.vzqword (vr q) j := fun q hq hq32 j hj => by
      have hne : ∀ op ∈ gather 14 (fun x => 9 + Y r x), vr (opDst op) ≠ vr q := fun op ho e => by
        rw [gather_dst _ op ho] at e
        exact hq (vr_inj _ (by decide) _ hq32 e).symm
      simp only [State.vzqword, zqwordOf]
      rw [v₁ (vr q) hne _ (by omega_using [hj])]
    have z14 : ∀ x < 5, t₁.vzqword (vr 14) x = D[li r x]! := fun x hx => by
      have := m₁.get (show 14 < 32 by decide) (show x < 8 by omega_using [hx])
      simp only [List.all_eq_true, beq_iff_eq, List.mem_range] at hgr
      rw [hgr x hx] at this
      exact atom_den.1 this
    refine VG.X86_64.Steps.WP.cons (exec_xor t₁ r r 14) (WP.block_nil ?_)
    have zx : ∀ q, ∀ j < 8, (t₁.setVz (vr r) (t₁.vz (vr r) 0 ^^^ t₁.vz (vr 14) 0) (t₁.vz (vr r) 1 ^^^ t₁.vz (vr 14) 1)
        (t₁.vz (vr r) 2 ^^^ t₁.vz (vr 14) 2) (t₁.vz (vr r) 3 ^^^ t₁.vz (vr 14) 3)).vzqword q j =
        if q = vr r then t₁.vzqword (vr r) j ^^^ t₁.vzqword (vr 14) j else t₁.vzqword q j := fun q j hj => by
      rw [vzqword_setVz _ _ _ (fun i => t₁.vz (vr r) i ^^^ t₁.vz (vr 14) i) hj]
      split
      · exact Zmm.qword_xor' _ _ _
      · rfl
    have hr32 : r < 32 := by omega_using [hr]
    refine ⟨hI.keep.trans (k₁.trans (Keep.setVz _ _ _ _ _ _)), fun y hy x hx => ?_, fun p hp j hj => ?_,
      fun r' hr' x hx => ?_⟩
    · rw [zx _ x (by omega_using [hx]), ite_eq_right (fun e => by
        have := vr_inj _ (by omega_using [hy]) _ hr32 e; omega_using [this, hr]),
        fr _ (by omega_using [hy]) (by omega_using [hy]) x (by omega_using [hx])]
      exact hI.rows y hy x hx
    · obtain ⟨p1, p2⟩ := pinned_lt p hp
      rw [zx _ j hj, ite_eq_right (fun e => by
        have := vr_inj _ (by omega_using [p2]) _ hr32 e; omega_using [this, hr, p1]),
        fr _ (by omega_using [p2]) (by omega_using [p2]) j hj]
      exact hI.pins p hp j hj
    · have hx8 : x < 8 := by omega_using [hx]
      rw [zx _ x hx8]
      by_cases e : r' = r
      · subst e
        rw [ite_eq_left rfl, fr _ (by omega_using [hr']) hr32 x hx8, z14 x hx, hI.lines r' hr' x hx,
          ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      · rw [ite_eq_right (fun h => e (vr_inj _ (by omega_using [hr']) _ hr32 h)),
          fr _ (by omega_using [hr']) (by omega_using [hr']) x hx8, hI.lines r' hr' x hx]
        by_cases h : r' < r
        · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
        · rw [ite_eq_right h, ite_eq_right (by omega_using [h, e])]
  · cases hgr

theorem li_lt : ∀ r < 5, ∀ x < 5, li r x < 25 := by decide

theorem vzq_frame {s s' : State} {v : VReg} (h : ∀ i < 4, s'.vz v i = s.vz v i) {j : Nat} (hj : j < 8) :
    s'.vzqword v j = s.vzqword v j := by
  simp only [State.vzqword, zqwordOf]; rw [h _ (by omega_using [hj])]

theorem lines_not_rows : ∀ r < 9, ∀ y' < 5, vr r ≠ vr (9 + y') := by decide

/-- A block of data into the lines. -/
theorem absorbBlock_ok {s : State} {p : Addr} {rate len : Nat} {X : KState} (hr : rate ∈ rates) (hlen : rate ≤ len)
    (h13 : s.gpr .r13 = p) (h14 : s.gpr .r14 = BitVec.ofNat 64 len) (h15 : s.gpr .r15 = BitVec.ofNat 64 rate)
    (h11 : s.gpr .r11 = Zmm.maskOf rate)
    (hd : ∀ i, 8 * i + 8 ≤ rate → InRegions (s.rd ++ s.wr) (laneAddr p i) 8)
    (hH : Holds X s) (hM : MasksIn s) (h8 : s.gpr .r8 = s.syms tblName) :
    WP isa (.block absorbBlock) s fun s' =>
      Holds (xorBytes X (bytesAt s.mem p rate)) s' ∧ MasksIn s' ∧ s'.gpr .rcx = rcxAt 0 ∧
      s'.gpr .r13 = p + BitVec.ofNat 64 rate ∧ s'.gpr .r14 = BitVec.ofNat 64 (len - rate) ∧
      (∀ r, r ≠ .rcx → r ≠ .r10 → r ≠ .r13 → r ≠ .r14 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.syms = s.syms := by
  unfold absorbBlock xorBlock
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (loadData_ok hr h13 h11 hd) fun s₁ h₁ => ?_
  have H₁ : Holds X s₁ := ⟨fun r hr' x hx => by
      rw [vzq_frame (h₁.vz _ (lines_not_rows r (by omega_using [hr']))) (by omega_using [hx])]
      exact hH.lanes r hr' x hx,
    fun q hq j hj => by
      obtain ⟨_, q2⟩ := pinned_lt q hq
      rw [vzq_frame (h₁.vz _ (lines_not_rows _ q2)) hj]
      exact hH.pins q hq j hj⟩
  have R₁ : RowsIn (gen (dState s.mem p rate) fun _ => 0) 0 s₁ := fun y hy x hx => by
    rw [h₁.rows y hy x hx]
    show _ = (dState s.mem p rate)[x + 5 * y]!
    rw [dState_get _ _ _ (by omega_using [hy, hx]), Nat.add_comm]
  refine WP.mono (xorLines_ok H₁ R₁ (hM.of_kreg h₁.kreg) (by rw [h₁.gpr _ (by decide), h₁.syms]; exact h8))
    fun s₂ h₂ => ?_
  refine wv_add fun s₃ u₃ => wv_sub fun s₄ u₄ => wv_movi fun s₅ u₅ => WP.block_nil
    ⟨⟨fun r hr' x hx => ?_, fun q hq j hj => ?_⟩, ?_, ?_, ?_, ?_, fun r a1 a2 a3 a4 => ?_, ?_, ?_, ?_, ?_⟩
  · have hl := li_lt r hr' x hx
    simp only [State.vzqword, u₅.vz, u₄.vz, u₃.vz]
    refine (h₂.lines r hr' x hx).trans ?_
    rw [ite_eq_left hr', dState_get _ _ _ hl, Zmm.dlane_eq _ _ (Zmm.rate_mod rate hr).1,
      Proof.Sha3.getElem!_eq _ hl, Proof.Sha3.getElem!_eq _ hl, xorBytes, Vector.getElem_ofFn]
    rfl
  · simp only [State.vzqword, u₅.vz, u₄.vz, u₃.vz]; exact h₂.pins q hq j hj
  · exact ((hM.of_kreg h₁.kreg).keep h₂.keep).of_kreg fun k _ => by rw [u₅.kreg, u₄.kreg, u₃.kreg]
  · rw [u₅.gpr, rcx_init]
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, h₂.keep.gpr, h₁.gpr _ (by decide),
      h₁.gpr _ (by decide), h13, h15]
  · rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₃.other _ (by decide), h₂.keep.gpr,
      h₁.gpr _ (by decide), h₁.gpr _ (by decide), h14, h15]
    exact VG.Proof.Sha3.sub_ofNat hlen
  · rw [u₅.other _ a1, u₄.other _ a4, u₃.other _ a3, h₂.keep.gpr, h₁.gpr _ a2]
  · rw [u₅.mem, u₄.mem, u₃.mem, h₂.keep.mem, h₁.mem]
  · rw [u₅.rd, u₄.rd, u₃.rd, h₂.keep.rd, h₁.rd]
  · rw [u₅.wr, u₄.wr, u₃.wr, h₂.keep.wr, h₁.wr]
  · rw [u₅.syms, u₄.syms, u₃.syms, h₂.keep.syms, h₁.syms]

/-- With `n` blocks of the data absorbed, `X` in the lines, and its rounds still to run. -/
structure BlkInv (s₀ : State) (dp : Addr) (rate len n : Nat) (X : KState) (s : State) : Prop where
  holds : Holds X s
  masks : MasksIn s
  n_le : n * rate ≤ len
  r8 : s.gpr .r8 = s.syms tblName
  rax : s.gpr .rax = 0x1F
  r11 : s.gpr .r11 = Zmm.maskOf rate
  r13 : s.gpr .r13 = dp + BitVec.ofNat 64 (n * rate)
  r14 : s.gpr .r14 = BitVec.ofNat 64 (len - n * rate)
  gpr : ∀ r ∉ Zmm.blocksRegs, s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem BlkInv.same {s₀ : State} {dp : Addr} {rate len n : Nat} {X : KState} {s s' : State}
    (h : BlkInv s₀ dp rate len n X s) (e : SameV s s') : BlkInv s₀ dp rate len n X s' where
  holds := h.holds.of_vz e.vz
  masks := h.masks.of_kreg fun k _ => by rw [e.kreg']
  n_le := h.n_le
  r8 := by rw [e.gpr, e.syms]; exact h.r8
  rax := by rw [e.gpr]; exact h.rax
  r11 := by rw [e.gpr]; exact h.r11
  r13 := by rw [e.gpr]; exact h.r13
  r14 := by rw [e.gpr]; exact h.r14
  gpr := by rw [e.gpr]; exact h.gpr
  mem := by rw [e.mem]; exact h.mem
  rd := by rw [e.rd]; exact h.rd
  wr := by rw [e.wr]; exact h.wr

/-- The rounds, and the next block if there is one. -/
theorem blocksBody_ok {s₀ : State} {dp : Addr} {rate len n : Nat} {X : KState} (hr : rate ∈ rates)
    (hlen : len < 2 ^ 64) (h15 : s₀.gpr .r15 = BitVec.ofNat 64 rate)
    (hd : ∀ i, 8 * i + 8 ≤ len → InRegions (s₀.rd ++ s₀.wr) (laneAddr dp i) 8) {s : State}
    (hI : BlkInv s₀ dp rate len n X s) (hc : s.gpr .rcx = rcxAt 0)
    (hX : keccakF X = blocksOf s₀.mem dp rate n (keccakF (A₀ s₀))) :
    WP isa blocksBody s fun s' =>
      (eval .ne s' = some false ∧ BlkInv s₀ dp rate len n (blocksOf s₀.mem dp rate n (keccakF (A₀ s₀))) s') ∨
      (eval .ne s' = some true ∧ s'.gpr .rcx = rcxAt 0 ∧ ∃ X', BlkInv s₀ dp rate len (n + 1) X' s' ∧
        keccakF X' = blocksOf s₀.mem dp rate (n + 1) (keccakF (A₀ s₀))) := by
  obtain ⟨r8m, r72, r168⟩ := Zmm.rate_mod rate hr
  have hnl := hI.n_le
  refine WP.seq (WP.mono (loop_ok hI.holds hI.masks hI.r8 hc) fun s₁ h₁ => ?_)
  have g₁ : ∀ r, r ≠ .rcx → s₁.gpr r = s.gpr r := h₁.gpr
  have r15₁ : s₁.gpr .r15 = BitVec.ofNat 64 rate := by rw [g₁ _ (by decide), hI.gpr _ (by decide), h15]
  have r14₁ : s₁.gpr .r14 = BitVec.ofNat 64 (len - n * rate) := by rw [g₁ _ (by decide), hI.r14]
  have b₁ : BlkInv s₀ dp rate len n (keccakF X) s₁ :=
    { holds := h₁.holds, masks := h₁.masks, n_le := hnl
      r8 := by rw [g₁ _ (by decide), h₁.syms]; exact hI.r8
      rax := by rw [g₁ _ (by decide)]; exact hI.rax
      r11 := by rw [g₁ _ (by decide)]; exact hI.r11
      r13 := by rw [g₁ _ (by decide)]; exact hI.r13
      r14 := r14₁
      gpr := fun r h => by rw [g₁ _ (Zmm.BlkInv.of_ne h).2.1]; exact hI.gpr r h
      mem := by rw [h₁.mem]; exact hI.mem
      rd := by rw [h₁.rd]; exact hI.rd
      wr := by rw [h₁.wr]; exact hI.wr }
  refine WP.seq (wv_cmp fun s₂ e₂ c₂ => WP.block_nil ?_)
  rw [r14₁, r15₁, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hlen]),
    Nat.mod_eq_of_lt (by omega_using [r168])] at c₂
  have b₂ := b₁.same e₂
  have x₂ : s₂.gpr .rcx = rcxAt 8 := by rw [e₂.gpr]; exact h₁.rcx
  refine WP.seq (WP.ite (decide (len - n * rate < rate)) c₂
    (Q := fun s₃ : State => (s₃.gpr .rcx = rcxAt 8 ∧ BlkInv s₀ dp rate len n (keccakF X) s₃) ∨
      (s₃.gpr .rcx = rcxAt 0 ∧ ∃ X', BlkInv s₀ dp rate len (n + 1) X' s₃ ∧
        keccakF X' = blocksOf s₀.mem dp rate (n + 1) (keccakF (A₀ s₀)))) (fun _ => ?_) (fun hb => ?_) |>.mono
      fun s₃ h₃ => ?_)
  · exact WP.block_nil (.inl ⟨x₂, b₂⟩)
  · have hge : rate ≤ len - n * rate := by simpa using hb
    refine WP.mono (absorbBlock_ok hr hge b₂.r13 b₂.r14 (by rw [b₂.gpr _ (by decide), h15]) b₂.r11
      (fun i hi => ?_) b₂.holds b₂.masks b₂.r8)
      fun s₃ ⟨h₃, m₃', x₃, r13₃, r14₃, g₃, m₃, rd₃, wr₃, sy₃⟩ => .inr ⟨x₃, _,
        { holds := h₃, masks := m₃', n_le := by rw [Nat.succ_mul]; omega_using [hge, hnl, r72]
          r8 := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide), sy₃]; exact b₂.r8
          rax := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide)]; exact b₂.rax
          r11 := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide)]; exact b₂.r11
          r13 := by rw [r13₃, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]
          r14 := by rw [r14₃, Nat.sub_sub, Nat.succ_mul]
          gpr := fun r h => by
            obtain ⟨_, a2, _, a4, _, a6, a7⟩ := Zmm.BlkInv.of_ne h
            rw [g₃ r a2 a4 a6 a7]; exact b₂.gpr r h
          mem := by rw [m₃]; exact b₂.mem
          rd := by rw [rd₃]; exact b₂.rd
          wr := by rw [wr₃]; exact b₂.wr }, ?_⟩
    · have e : laneAddr (dp + BitVec.ofNat 64 (n * rate)) i = laneAddr dp (n * (rate / 8) + i) := by
        simp only [laneAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero r8m)]
      rw [e, b₂.rd, b₂.wr]
      refine hd _ ?_
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero r8m)]
      omega_using [hi, hge, hnl, r72]
    · rw [blocksOf, ← hX, b₂.mem]
  · rcases h₃ with ⟨x₃, b₃⟩ | ⟨x₃, X', b₃, e₃⟩
    · refine wv_test fun s₄ e₄ z₄ => WP.block_nil (.inl ⟨?_, ?_⟩)
      · simp only [eval, z₄, x₃]; rfl
      · rw [← hX]; exact b₃.same e₄
    · refine wv_test fun s₄ e₄ z₄ => WP.block_nil (.inr ⟨?_, by rw [e₄.gpr]; exact x₃, X', b₃.same e₄, e₃⟩)
      simp only [eval, z₄, x₃]; rfl

theorem absorbBlocks_wp {s₀ : State} {dp : Addr} {rate len : Nat} (hp : LanesIn s₀) (hr : rate ∈ rates)
    (hlen : len < 2 ^ 64) (h13 : s₀.gpr .r13 = dp) (h14 : s₀.gpr .r14 = BitVec.ofNat 64 len)
    (h15 : s₀.gpr .r15 = BitVec.ofNat 64 rate)
    (hd : ∀ i, 8 * i + 8 ≤ len → InRegions (s₀.rd ++ s₀.wr) (laneAddr dp i) 8) :
    WP isa absorbBlocks s₀ fun s' => ∃ n, n * rate ≤ len ∧ s'.rd = s₀.rd ∧ s'.wr = s₀.wr ∧
      (∀ r ∉ Zmm.blocksRegs, s'.gpr r = s₀.gpr r) ∧
      s'.gpr .r13 = dp + BitVec.ofNat 64 (n * rate) ∧ s'.gpr .r14 = BitVec.ofNat 64 (len - n * rate) ∧
      Frame [stR s₀] s₀.mem s'.mem ∧
      stateAt s'.mem (st s₀) = blocksOf s₀.mem dp rate n (keccakF (A₀ s₀)) := by
  obtain ⟨-, r72, -⟩ := Zmm.rate_mod rate hr
  refine WP.seq (WP.mono (Zmm.laneMask_ok h15 hr) fun s₁ ⟨r11₁, g₁, m₁, rd₁, wr₁⟩ => ?_)
  have hst : st s₁ = st s₀ := g₁ _ (by decide) (by decide)
  have hA : A₀ s₁ = A₀ s₀ := by simp only [A₀, hst, m₁]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (prologue_ok (s₀ := s₁) fun i hi => by rw [wr₁, hst]; exact hp i hi) fun s₂ h₂ =>
    wv_movi fun s₂' u => WP.block_nil ?_
  rotate_left
  have b₂ : BlkInv s₀ dp rate len 0 (A₀ s₀) s₂' :=
    { holds := by rw [← hA]; exact h₂.holds.of_vz u.vz
      masks := h₂.masks.of_kreg fun k _ => by rw [u.kreg]
      n_le := by rw [Nat.zero_mul]; exact Nat.zero_le _
      r8 := by rw [u.other _ (by decide), u.syms]; exact h₂.r8
      rax := by rw [u.other _ (by decide)]; exact h₂.rax
      r11 := by rw [u.other _ (by decide), h₂.gpr _ (by decide) (by decide) (by decide)]; exact r11₁
      r13 := by
        rw [u.other _ (by decide), h₂.gpr _ (by decide) (by decide) (by decide), g₁ _ (by decide) (by decide), h13,
          Nat.zero_mul]; simp
      r14 := by
        rw [u.other _ (by decide), h₂.gpr _ (by decide) (by decide) (by decide), g₁ _ (by decide) (by decide), h14,
          Nat.zero_mul, Nat.sub_zero]
      gpr := fun r h => by
        obtain ⟨a1, a2, a3, _, a5, _, _⟩ := Zmm.BlkInv.of_ne h
        rw [u.other _ a2, h₂.gpr r a1 a2 a3, g₁ r a5 a2]
      mem := by rw [u.mem, h₂.mem, m₁]
      rd := by rw [u.rd, h₂.rd, rd₁]
      wr := by rw [u.wr, h₂.wr, wr₁] }
  have c₂ : s₂'.gpr .rcx = rcxAt 0 := by rw [u.gpr, rcx_init]
  let Inv : Nat → State → Prop := fun v t => ∃ n X, v = len - n * rate ∧ BlkInv s₀ dp rate len n X t ∧
    t.gpr .rcx = rcxAt 0 ∧ keccakF X = blocksOf s₀.mem dp rate n (keccakF (A₀ s₀))
  refine WP.seq (WP.mono (WP.loop (M := isa) (Q := fun t => ∃ n, BlkInv s₀ dp rate len n
      (blocksOf s₀.mem dp rate n (keccakF (A₀ s₀))) t) Inv (fun v t ⟨n, X, hv, hI, hc, hX⟩ => ?_) (len - 0 * rate) s₂'
      ⟨0, _, rfl, b₂, c₂, rfl⟩) fun s₃ ⟨n, b₃⟩ => ?_)
  · refine WP.mono (blocksBody_ok hr hlen h15 hd hI hc hX) fun t' h => ?_
    rcases h with ⟨he, hb⟩ | ⟨he, hc', X', hb, hX'⟩
    · exact .inl ⟨he, n, hb⟩
    · refine .inr ⟨he, len - (n + 1) * rate, ?_, n + 1, X', rfl, hb, hc', hX'⟩
      have := hb.n_le
      rw [Nat.succ_mul] at this ⊢
      omega_using [hv, this, r72]
  · have hst₃ : st s₃ = st s₀ := b₃.gpr _ (by decide)
    refine WP.seq (WP.mono (epilogue_ok (fun i hi => by rw [b₃.wr, hst₃]; exact hp i hi) b₃.rax b₃.holds b₃.masks
      b₃.r8) fun s₄ ⟨g₄, rd₄, wr₄, f₄, e₄⟩ => (Zmm.vzu_ok s₄).mono fun s' ⟨m, g, rd', wr'⟩ => ⟨n, b₃.n_le,
        by rw [rd', rd₄]; exact b₃.rd, by rw [wr', wr₄]; exact b₃.wr, fun r h => by
        rw [g, g₄]; exact b₃.gpr r h, by rw [g, g₄]; exact b₃.r13, by rw [g, g₄]; exact b₃.r14, ?_, ?_⟩)
    · rw [m, ← b₃.mem]; simp only [stR, hst₃] at f₄; exact f₄
    · rw [m, ← hst₃]; exact e₄

/-- `absorb`'s calls of `absorbBlocks`. -/
theorem absorbBlocks_ok : BlocksOk absorbBlocks := by
  intro name s st scr dp rate len hdi hsi h13 h14 h15 hlen hrate _ d₂ _ d₄ hw hd Q hQ
  obtain ⟨r8m, r72, r168⟩ := Zmm.rate_mod rate hrate
  have ge : ∀ {r : Reg}, r ≠ .rsp → s.callEntry.gpr r = s.gpr r := fun h => State.callEntry_gpr s h
  have hst : Sha3.X86_64.st s.callEntry = st := (ge (by decide)).trans hdi
  have fe : Frame [below (s.gpr .rsp) 8] s.mem s.callEntry.mem := by
    rw [State.callEntry_mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hA : A₀ s.callEntry = stateAt s.mem st := by
    simp only [A₀, hst]
    exact Proof.Sha3.stateAt_congr fun i hi => fe.bytes (R := ⟨st, 200⟩)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact d₂.symm) (by show 200 ≤ 2 ^ 64; decide) hi
  have hB : ∀ n, n * rate ≤ len → ∀ A, blocksOf s.callEntry.mem dp rate n A = blocksOf s.mem dp rate n A := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hn A
      rw [Nat.succ_mul] at hn
      have e : bytesAt s.callEntry.mem (dp + BitVec.ofNat 64 (n * rate)) rate =
          bytesAt s.mem (dp + BitVec.ofNat 64 (n * rate)) rate := by
        simp only [bytesAt]
        refine List.map_congr_left fun i hi => ?_
        have hi := List.mem_range.mp hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact fe.bytes (R := ⟨dp, len⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact d₄.symm)
          (Nat.le_of_lt hlen) (by show n * rate + i < len; omega_using [hn, hi])
      rw [blocksOf, blocksOf, ih (by omega_using [hn]), e]
  refine WP.callBody (WP.mono (absorbBlocks_wp (dp := dp) (rate := rate) (len := len) (fun i hi => ?_) hrate hlen
    ((ge (by decide)).trans h13) ((ge (by decide)).trans h14) ((ge (by decide)).trans h15) fun i hi => ?_)
    fun u ⟨n, hn, rd', wr', g', i', j', f', e'⟩ => ?_)
  · rw [hst]; exact hw _ _ ⟨⟨st, 200⟩, by simp, lane_contains st hi⟩
  · exact hd _ _ ⟨⟨dp, len⟩, by simp, VG.Offset.contains_base dp hi (by omega_using [hi, hlen])⟩
  · have rsp : u.gpr .rsp = s.gpr .rsp - 8 := by rw [g' _ (by decide), State.callEntry_rsp]
    simp only [stR, hst] at f'
    refine ⟨rsp, ?_, hQ _ n hn rd' wr' (fun r hr h1 h2 => ?_) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [f'.readW (Region.contains_self _ _) (by simpa using d₂) (by decide), State.callEntry_mem,
        Mem.readW_writeW_self64]
    · by_cases h : r = .rsp
      · subst h; simp [State.setReg]
      · rw [RegUpd.gpr_setReg_of_ne _ _ h, g' r (Zmm.saved_ne r hr h1 h2), ge h]
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact i'
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact j'
    · exact (fe.mono (by simp)).trans (f'.mono (by simp))
    · show stateAt u.mem st = _
      rw [hst, hA, hB n hn] at e'; exact e'
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), g' _ (by decide), ge (by decide)]; exact hdi
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), g' _ (by decide), ge (by decide)]; exact hsi

end VG.Proof.Sha3.X86_64.Lines
