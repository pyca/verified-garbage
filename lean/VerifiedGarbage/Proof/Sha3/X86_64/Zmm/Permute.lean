module

public import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Rounds
public import VerifiedGarbage.Proof.Sha3.X86_64.Permute
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Lit

/-!
# Keccak-f[1600] on x86-64 with AVX-512: the whole function

The prologue loads the rows of the state (`rows`) and moves their lanes to
where the first round of a block finds them (`layout 0`, `gather_ok`), each
block of three rounds leaves them there (`round_ok`, `body_ok`, `loop_ok`),
and the epilogue moves them back to rows (`scatter_ok`) and stores them:
`correct` is `vg_keccak_f1600`'s contract, `permuteX86_64`.
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Zmm

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Zmm
open VG.X86_64.State (qOn qAddr)
open VG.Spec.Sha3 (Lane rnd RC keccakF stateAt)
open VG.Proof.Sha3.Zmm (KState)
open VG.Proof.Sha3 (laneAddr lane_contains lane_sep outState outState_eq foldl_succ)
open VG.Proof.Sha3.X86_64 (Pre pre_of st scr stR scrR A₀ ea_at)

/-! ## Quadwords of 512 bits -/

theorem ext_ext {w : Nat} (x : BitVec w) (j : Nat) :
    (x.extractLsb' (128 * (j / 2)) 128).extractLsb' (64 * (j % 2)) 64 = x.extractLsb' (64 * j) 64 := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  have : 64 * (j % 2) + i < 128 := by omega_using [hi]
  simp only [this, decide_true, Bool.true_and]
  congr 1; omega_using []

theorem concat8 (q : Nat → BitVec 64) {j : Nat} (hj : j < 8) :
    (q 7 ++ q 6 ++ q 5 ++ q 4 ++ q 3 ++ q 2 ++ q 1 ++ q 0).extractLsb' (64 * j) 64 = q j := by
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (disch := decide) only [Nat.mul_zero, Nat.mul_one, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_right, Nat.reduceSub, Nat.reduceMul, BitVec.extractLsb'_eq_self]

theorem zmm_qword' (s : State) (r : XReg) {l q : Nat} (hl : l < 4) (hq : q < 2) :
    (s.zmm r).extractLsb' (64 * (2 * l + q)) 64 = qword (s.zlane r l) q := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [State.zmm, State.ymm, State.zlane, State.lane, qword, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, decide_eq_true hj, Bool.true_and]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  · simp only [show 64 * (2 * 0 + q) + j < 256 by omega_using [hq, hj],
      show 64 * (2 * 0 + q) + j < 128 by omega_using [hq, hj], ite_true, show (0 : Nat) < 2 by decide]
    exact congrArg _ (by omega_using [])
  · simp only [show 64 * (2 * 1 + q) + j < 256 by omega_using [hq, hj],
      show ¬ 64 * (2 * 1 + q) + j < 128 by omega_using [], ite_true, ite_false, show (1 : Nat) < 2 by decide,
      show (1 : Nat) ≠ 0 by decide]
    exact congrArg _ (by omega_using [])
  · simp only [show ¬ 64 * (2 * 2 + q) + j < 256 by omega_using [], ite_false, show ¬ (2 : Nat) < 2 by decide,
      BitVec.getLsbD_extractLsb', decide_eq_true (show 64 * q + j < 128 by omega_using [hq, hj]), Bool.true_and]
    exact congrArg _ (by omega_using [])
  · simp only [show ¬ 64 * (2 * 3 + q) + j < 256 by omega_using [], ite_false, show ¬ (3 : Nat) < 2 by decide,
      BitVec.getLsbD_extractLsb', decide_eq_true (show 64 * q + j < 128 by omega_using [hq, hj]), Bool.true_and]
    exact congrArg _ (by omega_using [])

theorem zmm_qword (s : State) (x : XReg) {j : Nat} (hj : j < 8) :
    (s.zmm x).extractLsb' (64 * j) 64 = s.zqword x j := by
  have := zmm_qword' s x (l := j / 2) (q := j % 2) (by omega_using [hj]) (Nat.mod_lt _ (by decide))
  rw [show 2 * (j / 2) + j % 2 = j by omega_using []] at this
  exact this

theorem qOn_1f : qOn (0x1F : BitVec 64) = [0, 1, 2, 3, 4] := by decide

/-! ## Steps -/

theorem wp_movi {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', VG.X86_64.Steps.Upd s s' d (v.signExtend 64) → (∀ r j, s'.zqword r j = s.zqword r j) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ (VG.X86_64.Steps.Upd.setReg _ _ _) fun _ _ => rfl)

theorem wp_leaSym {d : Reg} {name : String} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', VG.X86_64.Steps.Upd s s' d (s.syms name) → (∀ r j, s'.zqword r j = s.zqword r j) → WP isa (.block is) s' Q) :
    WP isa (.block (.leaSym d name :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ (VG.X86_64.Steps.Upd.setReg _ _ _) fun _ _ => rfl)

theorem wp_addi_zf' {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', VG.X86_64.Steps.Upd s s' d (s.gpr d + v.signExtend 64) → s'.zf = some (s.gpr d + v.signExtend 64 == 0) →
      (∀ r j, s'.zqword r j = s.zqword r j) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ (VG.X86_64.Steps.Upd.flags _ _ _ _ _ _) rfl fun _ _ => rfl)

/-- Quadword `j` of a masked load of the five quadwords at `a`. -/
def kq (m : Mem) (a : Addr) (j : Nat) : BitVec 64 :=
  if (0x1F : BitVec 64).getLsbD j then m.readW (qAddr a j) 64 else 0

theorem kq_lt (m : Mem) (a : Addr) {j : Nat} (hj : j < 5) : kq m a j = m.readW (qAddr a j) 64 := by
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem load_1f {s : State} {a : Addr} (hin : ∀ j < 5, InRegions (s.rd ++ s.wr) (qAddr a j) 8) :
    s.loadMasked512 a 0x1F =
      some (kq s.mem a 7 ++ kq s.mem a 6 ++ kq s.mem a 5 ++ kq s.mem a 4 ++ kq s.mem a 3 ++ kq s.mem a 2 ++
        kq s.mem a 1 ++ kq s.mem a 0) := by
  have h : ∀ j ∈ qOn (0x1F : BitVec 64), InRegions (s.rd ++ s.wr) (qAddr a j) 8 := by
    rw [qOn_1f]; intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact hin j (by omega_using [hj])
  unfold State.loadMasked512
  rw [ite_eq_left h]
  rfl

theorem kload_ok {s : State} {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hk : s.gpr .rax = 0x1F)
    (hin : ∀ j < 5, InRegions (s.rd ++ s.wr) (qAddr a j) 8) :
    ∃ s', exec (.kLoad .rax d m) s = some s' ∧ Keep s s' ∧
      ∀ r, ∀ j < 8, s'.zqword r j = if r = d then kq s.mem a j else s.zqword r j := by
  let v := kq s.mem a 7 ++ kq s.mem a 6 ++ kq s.mem a 5 ++ kq s.mem a 4 ++ kq s.mem a 3 ++ kq s.mem a 2 ++
    kq s.mem a 1 ++ kq s.mem a 0
  refine ⟨(s.setZ d (v.extractLsb' (128 * 0) 128) (v.extractLsb' (128 * 1) 128) (v.extractLsb' (128 * 2) 128)
    (v.extractLsb' (128 * 3) 128)).setK .k1 (kmovw 0x1F), ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r j hj => ?_⟩
  · simp only [reduceExec, ha, hk, load_1f hin, Option.map_some]
    rfl
  · refine (zqword_setZ s d r (fun i => v.extractLsb' (128 * i) 128) hj).trans ?_
    split
    · exact (ext_ext v j).trans (concat8 (kq s.mem a) hj)
    · rfl

/-- Writes of `f 0` … `f 4` to the five quadwords at `a`. -/
def w5 (m : Mem) (a : Addr) (f : Nat → BitVec 64) : Mem :=
  ((((m.writeW (qAddr a 0) (f 0)).writeW (qAddr a 1) (f 1)).writeW (qAddr a 2) (f 2)).writeW (qAddr a 3)
    (f 3)).writeW (qAddr a 4) (f 4)

theorem w5_congr (m : Mem) (a : Addr) {f g : Nat → BitVec 64} (h : ∀ j < 5, f j = g j) : w5 m a f = w5 m a g := by
  simp only [w5, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

theorem store_1f {s : State} {a : Addr} (v : BitVec 512) (hout : ∀ j < 5, InRegions s.wr (qAddr a j) 8) :
    s.storeMasked512 a 0x1F v = some { s with mem := w5 s.mem a fun j => v.extractLsb' (64 * j) 64 } := by
  have h : ∀ j ∈ qOn (0x1F : BitVec 64), InRegions s.wr (qAddr a j) 8 := by
    rw [qOn_1f]; intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact hout j (by omega_using [hj])
  unfold State.storeMasked512
  rw [ite_eq_left h, qOn_1f]
  rfl

theorem kstore_ok {s : State} {x : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hk : s.gpr .rax = 0x1F)
    (hout : ∀ j < 5, InRegions s.wr (qAddr a j) 8) :
    ∃ s', exec (.kStore m .rax x) s = some s' ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.syms = s.syms ∧ (∀ r j, s'.zqword r j = s.zqword r j) ∧ s'.mem = w5 s.mem a (s.zqword x) := by
  have he : exec (.kStore m .rax x) s =
      some ({ s with mem := w5 s.mem a fun j => (s.zmm x).extractLsb' (64 * j) 64 }.setK .k1 (kmovw 0x1F)) := by
    simp only [reduceExec, ha, hk, store_1f _ hout, Option.map_some]
  refine ⟨_, he, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
  show w5 s.mem a (fun j => (s.zmm x).extractLsb' (64 * j) 64) = w5 s.mem a (s.zqword x)
  exact w5_congr s.mem a fun j hj => zmm_qword s x (by omega_using [hj])

/-! ## Lanes in memory -/

theorem qAddr_row (p : Addr) (y j : Nat) : qAddr (p + BitVec.ofNat 64 (40 * y)) j = laneAddr p (5 * y + j) := by
  simp only [qAddr, laneAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega_using []

theorem a0_get (s₀ : State) {i : Nat} (hi : i < 25) : (A₀ s₀)[i]! = s₀.mem.readW (laneAddr (st s₀) i) 64 := by
  rw [Proof.Sha3.getElem!_eq _ hi]
  simp only [A₀, Spec.Sha3.stateAt, Vector.getElem_ofFn, laneAddr]

theorem wstep {p : Addr} {F : KState} {m₀ m : Mem} {n : Nat} (hn : n < 25)
    (hf : Frame [⟨p, 200⟩] m₀ m) (hl : ∀ i < n, m.readW (laneAddr p i) 64 = F[i]!) {v : Lane}
    (hv : v = F[n]!) :
    Frame [⟨p, 200⟩] m₀ (m.writeW (laneAddr p n) v) ∧
      ∀ i < n + 1, (m.writeW (laneAddr p n) v).readW (laneAddr p i) 64 = F[i]! := by
  refine ⟨hf.writeW (List.mem_singleton_self _) _ (lane_contains p hn), fun i hi => ?_⟩
  by_cases e : i = n
  · subst e; rw [Mem.readW_writeW_self64, hv]
  · rw [Mem.readW_writeW_sep (lane_sep p (by omega_using [hi, hn]) hn e) (by decide)]
    exact hl i (by omega_using [hi, e])

/-! ## The round constants -/

/-- `rcx` in block `b`. -/
def rcxAt (b : Nat) : BitVec 64 := BitVec.ofNat 64 (96 * b) - 768

theorem rcx_off : ∀ b < 8, ∀ k < 3,
    (rcxAt b + BitVec.ofInt 64 ((768 + 32 * k : Nat) : Int)).toNat = 8 * (4 * (3 * b + k)) := by decide

theorem rcx_next : ∀ b < 8, rcxAt b + BitVec.signExtend 64 (96 : BitVec 32) = rcxAt (b + 1) := by decide

theorem rcx_zero : ∀ b < 8, (rcxAt (b + 1) == 0) = decide (b + 1 = 8) := by decide

theorem rcx_init : BitVec.signExtend 64 (-768 : BitVec 32) = rcxAt 0 := by decide

theorem rc_tbl : ∀ i < 24, 4 * i + 4 ≤ tbl.length ∧ tbl.getD (4 * i) 0 = RC i ∧ tbl.getD (4 * i + 1) 0 = 0 ∧
    tbl.getD (4 * i + 2) 0 = 0 ∧ tbl.getD (4 * i + 3) 0 = 0 := by lit_decide

theorem rcAt {s : State} {b k : Nat} (hb : b < 8) (hk : k < 3) (h : s.gpr .rcx = rcxAt b) :
    RcAt s k (RC (3 * b + k)) := by
  unfold RcAt; rw [h]
  obtain ⟨h1, h2, h3, h4, h5⟩ := rc_tbl (3 * b + k) (by omega_using [hb, hk])
  exact ⟨4 * (3 * b + k), rcx_off b hb k hk, h1, h2, h3, h4, h5⟩

/-! ## The rounds -/

theorem Holds.of_zq {P L : List (Nat × Nat)} {A : KState} {s s' : State} (h : Holds P L A s)
    (hz : ∀ r j, s'.zqword r j = s.zqword r j) : Holds P L A s' :=
  ⟨fun i hi => by rw [hz]; exact h.lanes i hi, fun p hp j hj => by rw [hz]; exact h.pins p hp j hj⟩

theorem fold3 (A : KState) (b : Nat) :
    (List.range (3 * (b + 1))).foldl rnd A =
      rnd (rnd (rnd ((List.range (3 * b)).foldl rnd A) (3 * b + 0)) (3 * b + 1)) (3 * b + 2) := by
  rw [show 3 * (b + 1) = 3 * b + 2 + 1 by omega_using [], foldl_succ, show 3 * b + 2 = 3 * b + 1 + 1 by omega_using [],
    foldl_succ, show 3 * b + 1 = 3 * b + 0 + 1 by omega_using [], foldl_succ]
  rfl

/-- Before block `b` of the rounds, which start from `A` at `s₁`. -/
structure RInv (s₁ : State) (A : KState) (b : Nat) (s : State) : Prop where
  holds : Holds pinned (layout 0) ((List.range (3 * b)).foldl rnd A) s
  rcx : s.gpr .rcx = rcxAt b
  gpr : ∀ r, r ≠ .rcx → s.gpr r = s₁.gpr r
  mem : s.mem = s₁.mem
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  syms : s.syms = s₁.syms

/-- A block of three rounds. -/
theorem body_ok {s₀ : State} {A : KState} (h₀ : s₀.gpr .r8 = s₀.syms tblName) {b : Nat} (hb : b < 8) {s : State}
    (hI : RInv s₀ A b s) :
    WP isa (.block body) s fun s' => eval .ne s' = some (!decide (b + 1 = 8)) ∧ RInv s₀ A (b + 1) s' := by
  unfold body
  simp only [List.map_append]
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  have r8 : s.gpr .r8 = s.syms tblName := by rw [hI.gpr _ (by decide), hI.syms]; exact h₀
  refine WP.mono (round_ok roundOk_0 (rcw := RC (3 * b + 0)) hI.holds r8 (rcAt hb (by decide) hI.rcx))
    fun s₁ ⟨h₁, k₁⟩ => ?_
  have r8₁ : s₁.gpr .r8 = s₁.syms tblName := by rw [k₁.gpr, k₁.syms]; exact r8
  have rc₁ : s₁.gpr .rcx = rcxAt b := by rw [k₁.gpr]; exact hI.rcx
  refine WP.mono (round_ok roundOk_1 (rcw := RC (3 * b + 1)) h₁ r8₁ (rcAt hb (by decide) rc₁))
    fun s₂ ⟨h₂, k₂⟩ => ?_
  have r8₂ : s₂.gpr .r8 = s₂.syms tblName := by rw [k₂.gpr, k₂.syms]; exact r8₁
  have rc₂ : s₂.gpr .rcx = rcxAt b := by rw [k₂.gpr]; exact rc₁
  refine WP.mono (round_ok roundOk_2 (rcw := RC (3 * b + 2)) h₂ r8₂ (rcAt hb (by decide) rc₂))
    fun s₃ ⟨h₃, k₃⟩ => ?_
  have kk := k₁.trans (k₂.trans k₃)
  have rc₃ : s₃.gpr .rcx = rcxAt b := by rw [k₃.gpr]; exact rc₂
  refine wp_addi_zf' fun s₄ u₄ z₄ v₄ => WP.block_nil ⟨?_, ?_⟩
  · simp only [eval, z₄, rc₃, rcx_next b hb, rcx_zero b hb, Option.map_some]
  · simp only [outState_eq] at h₃
    refine ⟨?_, by rw [u₄.gpr, rc₃, rcx_next b hb], fun r h1 => ?_, by rw [u₄.mem, kk.mem, hI.mem],
      by rw [u₄.rd, kk.rd, hI.rd], by rw [u₄.wr, kk.wr, hI.wr], by rw [u₄.syms, kk.syms, hI.syms]⟩
    · rw [fold3]; exact h₃.of_zq v₄
    · rw [u₄.other _ h1, kk.gpr]; exact hI.gpr r h1

/-- The rounds: Keccak-f[1600] of the lanes `A` in the lines, which it leaves there. -/
theorem loop_ok {s : State} {A : KState} (hH : Holds pinned (layout 0) A s) (h8 : s.gpr .r8 = s.syms tblName)
    (hc : s.gpr .rcx = rcxAt 0) : WP isa (.loop (.block body) .ne) s (RInv s A 8) := by
  let Inv : Nat → State → Prop := fun n t => ∃ b, n = 8 - b ∧ b < 8 ∧ RInv s A b t
  refine WP.loop (M := isa) Inv (fun n t ⟨b, hn, hb, hI⟩ => ?_) 8 s
    ⟨0, rfl, by decide, hH, hc, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  refine WP.mono (body_ok h8 hb hI) fun s' ⟨he, hl⟩ => ?_
  by_cases hlast : b + 1 = 8
  · exact .inl ⟨by show eval .ne s' = _; rw [he, hlast]; rfl, hlast ▸ hl⟩
  · exact .inr ⟨by show eval .ne s' = _; rw [he]; simp [hlast], 8 - (b + 1), by omega_using [hn, hb, hlast],
      b + 1, rfl, by omega_using [hb, hlast], hl⟩

/-! ## The prologue -/

theorem row_inj : ∀ y < 5, ∀ y' < 5, zr (5 + y') = zr (5 + y) → y' = y := by decide

theorem rows_get : ∀ i < 25, rows.getD i (0, 0) = (5 + i / 5, i % 5) := by decide

/-- Before (`A = A₀ s₀`) and after (`A = keccakF (A₀ s₀)`) the rounds. -/
structure BInv (s₀ : State) (A : KState) (s : State) : Prop where
  holds : Holds pinned (layout 0) A s
  r8 : s.gpr .r8 = s.syms tblName
  rax : s.gpr .rax = 0x1F
  gpr : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- While the rows are loaded, after `s₄`. -/
structure LInv (s₀ s₄ : State) (y : Nat) (s : State) : Prop where
  keep : Keep s₄ s
  rows : ∀ y' < y, ∀ j < 5, s.zqword (zr (5 + y')) j = (A₀ s₀)[5 * y' + j]!

theorem prologue_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block prologue) s₀ fun s => BInv s₀ (A₀ s₀) s ∧ s.gpr .rcx = rcxAt 0 := by
  unfold prologue
  rw [WP.block_append_iff, WP.block_append_iff]
  refine wp_movi fun s₁ u₁ _ => wp_leaSym fun s₂ u₂ _ => wp_movi fun s₃ u₃ _ => WP.block_nil ?_
  have h8 : s₃.gpr .r8 = s₃.syms tblName := by rw [u₃.other _ (by decide), u₂.gpr, u₃.syms, u₂.syms, u₁.syms]
  have hrcx : s₃.gpr .rcx = rcxAt 0 := by rw [u₃.gpr, rcx_init]
  have g₃ : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s₃.gpr r = s₀.gpr r := fun r h1 h2 h3 => by
    rw [u₃.other _ h2, u₂.other _ h3, u₁.other _ h1]
  have m₃ : s₃.mem = s₀.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have rd₃ : s₃.rd = s₀.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  have wr₃ : s₃.wr = s₀.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  have rax₃ : s₃.gpr .rax = 0x1F := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl
  have rdi₃ : s₃.gpr .rdi = st s₀ := g₃ _ (by decide) (by decide) (by decide)
  refine WP.mono (wp_range_flatMap (M := isa) (LInv s₀ s₃) (fun y s hy hI => ?_) 5 (Nat.le_refl _) s₃
    ⟨Keep.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₄ h₄ => ?_
  · have ha : s.ea { base := .rdi, disp := ((40 * y : Nat) : Int) } = st s₀ + BitVec.ofNat 64 (40 * y) := by
      rw [← rdi₃, ← hI.keep.gpr]; exact ea_at s .rdi (40 * y)
    obtain ⟨s', he, kp, hz⟩ := kload_ok ha (by rw [hI.keep.gpr]; exact rax₃) fun j hj => by
      rw [qAddr_row, hI.keep.rd, hI.keep.wr, rd₃, wr₃]
      exact hp.in_all (hp.lane_in (.inl rfl) (by omega_using [hy, hj]))
    refine VG.X86_64.Steps.WP.cons he (WP.block_nil (show LInv s₀ s₃ (y + 1) s' from
      ⟨hI.keep.trans kp, fun y' hy' j hj => ?_⟩))
    rw [hz _ j (by omega_using [hj])]
    by_cases e : y' = y
    · subst e
      rw [ite_eq_left rfl, kq_lt _ _ hj, qAddr_row, hI.keep.mem, m₃, a0_get s₀ (by omega_using [hy, hj])]
    · rw [ite_eq_right (fun h => e (row_inj y hy y' (by omega_using [hy', hy]) h))]
      exact hI.rows y' (by omega_using [hy', e]) j hj
  · have hH : Holds [] rows (A₀ s₀) s₄ := by
      refine ⟨fun i hi => ?_, fun _ h => absurd h List.not_mem_nil⟩
      rw [rows_get i hi]
      have := h₄.rows (i / 5) (by omega_using [hi]) (i % 5) (Nat.mod_lt _ (by decide))
      rw [show 5 * (i / 5) + i % 5 = i by omega_using []] at this
      exact this
    refine WP.mono (gather_ok hH (by rw [h₄.keep.gpr, h₄.keep.syms]; exact h8)) fun s₅ ⟨h₅, k₅⟩ => ?_
    have kk := h₄.keep.trans k₅
    exact ⟨⟨h₅, by rw [kk.gpr, kk.syms]; exact h8, by rw [kk.gpr]; exact rax₃,
      fun r h1 h2 h3 => by rw [kk.gpr]; exact g₃ r h1 h2 h3, by rw [kk.mem]; exact m₃, by rw [kk.rd]; exact rd₃,
      by rw [kk.wr]; exact wr₃⟩, by rw [kk.gpr]; exact hrcx⟩

/-! ## The epilogue -/

theorem row_val {F : KState} {s : State} (hH : Holds pinned rows F s) {y j : Nat} (hy : y < 5) (hj : j < 5) :
    s.zqword (zr (5 + y)) j = F[5 * y + j]! := by
  have := hH.lanes (5 * y + j) (by omega_using [hy, hj])
  rw [rows_get _ (by omega_using [hy, hj]), show (5 * y + j) / 5 = y by omega_using [hj],
    show (5 * y + j) % 5 = j by omega_using [hj]] at this
  exact this

/-- While the rows are stored, after `sₑ`. -/
structure EInv (s₀ sₑ : State) (F : KState) (y : Nat) (s : State) : Prop where
  gpr : s.gpr = sₑ.gpr
  rd : s.rd = sₑ.rd
  wr : s.wr = sₑ.wr
  zq : ∀ r j, s.zqword r j = sₑ.zqword r j
  frame : Frame [stR s₀] s₀.mem s.mem
  lanes : ∀ i < 5 * y, s.mem.readW (laneAddr (st s₀) i) 64 = F[i]!

theorem calleeSaved_ne : ∀ r ∈ calleeSaved, r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .r8 := by decide

theorem epilogue_ok {s₀ : State} (hp : Pre s₀) {s₁ : State} (hI₁ : BInv s₀ (keccakF (A₀ s₀)) s₁) :
    WP isa (.block epilogue) s₁ fun s' => gprPreserved s₀ s' ∧ Proof.Sha3.permuteX86_64.post s₀ s' := by
  unfold epilogue
  rw [WP.block_append_iff]
  refine WP.mono (scatter_ok hI₁.holds hI₁.r8) fun s ⟨hH, kp⟩ => ?_
  have hI : (s.gpr .rax = 0x1F) ∧ (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s.gpr r = s₀.gpr r) ∧ s.mem = s₀.mem ∧
      s.wr = s₀.wr := by
    rw [kp.gpr, kp.mem, kp.wr]; exact ⟨hI₁.rax, hI₁.gpr, hI₁.mem, hI₁.wr⟩
  obtain ⟨Irax, Igpr, Imem, Iwr⟩ := hI
  have rdi : s.gpr .rdi = st s₀ := Igpr _ (by decide) (by decide) (by decide)
  refine WP.mono (wp_range_flatMap (M := isa) (EInv s₀ s (keccakF (A₀ s₀))) (fun y t hy hE => ?_) 5 (Nat.le_refl _) s
    ⟨rfl, rfl, rfl, fun _ _ => rfl, by rw [Imem]; exact Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun t hE => ?_
  · have ha : t.ea { base := .rdi, disp := ((40 * y : Nat) : Int) } = st s₀ + BitVec.ofNat 64 (40 * y) := by
      rw [← rdi, ← hE.gpr]; exact ea_at t .rdi (40 * y)
    obtain ⟨t', he, g', rd', wr', -, zq', m'⟩ := kstore_ok (x := zr (5 + y)) ha (by rw [hE.gpr]; exact Irax)
      fun j hj => by
        rw [qAddr_row, hE.wr, Iwr]
        exact hp.lane_in (.inl rfl) (by omega_using [hy, hj])
    refine VG.X86_64.Steps.WP.cons he (WP.block_nil (show EInv s₀ s (keccakF (A₀ s₀)) (y + 1) t' from ⟨by rw [g', hE.gpr], by rw [rd', hE.rd], by rw [wr', hE.wr],
      fun r j => by rw [zq', hE.zq], ?_, ?_⟩)) <;> rw [m'] <;> simp only [w5, qAddr_row]
    all_goals
      have v : ∀ j < 5, t.zqword (zr (5 + y)) j = (keccakF (A₀ s₀))[5 * y + j]! := fun j hj => by
        rw [hE.zq]; exact row_val hH hy hj
      obtain ⟨f1, l1⟩ := wstep (n := 5 * y + 0) (by omega_using [hy]) hE.frame
        (fun i hi => hE.lanes i (by omega_using [hi])) (v 0 (by decide))
      obtain ⟨f2, l2⟩ := wstep (n := 5 * y + 1) (by omega_using [hy]) f1
        (fun i hi => l1 i (by omega_using [hi])) (v 1 (by decide))
      obtain ⟨f3, l3⟩ := wstep (n := 5 * y + 2) (by omega_using [hy]) f2
        (fun i hi => l2 i (by omega_using [hi])) (v 2 (by decide))
      obtain ⟨f4, l4⟩ := wstep (n := 5 * y + 3) (by omega_using [hy]) f3
        (fun i hi => l3 i (by omega_using [hi])) (v 3 (by decide))
      obtain ⟨f5, l5⟩ := wstep (n := 5 * y + 4) (by omega_using [hy]) f4
        (fun i hi => l4 i (by omega_using [hi])) (v 4 (by decide))
    · exact f5
    · exact fun i hi => l5 i (by omega_using [hi])
  · have hg : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → t.gpr r = s₀.gpr r := fun r h1 h2 h3 => by
      rw [hE.gpr]; exact Igpr r h1 h2 h3
    refine ⟨⟨fun r hr => ?_, ?_⟩, ?_, hg _ (by decide) (by decide) (by decide), hg _ (by decide) (by decide) (by decide)⟩
    · obtain ⟨h1, h2, h3⟩ := calleeSaved_ne r hr
      exact hg r h1 h2 h3
    · exact hE.frame.readW (Region.contains_self _ _) (by simpa using hp.ret_st) (by decide)
    · apply Vector.ext
      intro i hi
      simp only [Spec.Sha3.stateAt, Vector.getElem_ofFn]
      rw [← Proof.Sha3.getElem!_eq _ hi]
      exact hE.lanes i (by omega_using [hi])

/-- `vzeroupper` keeps the memory and the general-purpose registers. -/
theorem vzu_ok (s : State) :
    WP isa (.block [.vop .vzeroupper]) s fun t => t.mem = s.mem ∧ t.gpr = s.gpr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left',
    VOp.exec_mem, VOp.exec_gpr]
  exact ⟨trivial, trivial⟩

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa permute s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sha3.permuteX86_64.post s₀ s' := by
  refine WP.seq (WP.mono (prologue_ok hp) fun s₁ ⟨h₁, hc⟩ => ?_)
  refine WP.seq (WP.mono (loop_ok h₁.holds h₁.r8 hc) fun s₂ h₂ => ?_)
  have h₂ : BInv s₀ (keccakF (A₀ s₀)) s₂ :=
    ⟨h₂.holds, by rw [h₂.gpr _ (by decide), h₂.syms]; exact h₁.r8, by rw [h₂.gpr _ (by decide)]; exact h₁.rax,
      fun r a b c => by rw [h₂.gpr r b]; exact h₁.gpr r a b c, by rw [h₂.mem]; exact h₁.mem,
      by rw [h₂.rd]; exact h₁.rd, by rw [h₂.wr]; exact h₁.wr⟩
  exact WP.seq (WP.mono (epilogue_ok hp h₂) fun s₃ ⟨⟨g₁, g₂⟩, p₁, p₂, p₃⟩ =>
    (vzu_ok s₃).mono fun s' ⟨m, g⟩ => ⟨⟨by rw [g]; exact g₁, by rw [m]; exact g₂⟩, by rw [m]; exact p₁,
      by rw [g]; exact p₂, by rw [g]; exact p₃⟩)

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

end VG.Proof.Sha3.X86_64.Zmm
