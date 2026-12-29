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
import VerifiedGarbage.Proof.Sha3.RcLit
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# Keccak-f[1600] on x86-64 with AVX-512: the whole function

The prologue loads the rows of the state into the registers where the first
round of a block finds them (`layout 0`), each block of six rounds leaves
them there (`round_ok`, `body_ok`), and the epilogue stores them back:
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
def rcxAt (b : Nat) : BitVec 64 := BitVec.ofNat 64 (192 * b) - 768

theorem rcx_off : ∀ b < 4, ∀ k < 6,
    (rcxAt b + BitVec.ofInt 64 ((768 + 32 * k : Nat) : Int)).toNat = 8 * (4 * (6 * b + k)) := by decide

theorem rcx_next : ∀ b < 4, rcxAt b + BitVec.signExtend 64 (192 : BitVec 32) = rcxAt (b + 1) := by decide

theorem rcx_zero : ∀ b < 4, (rcxAt (b + 1) == 0) = decide (b + 1 = 4) := by decide

theorem rcx_init : BitVec.signExtend 64 (-768 : BitVec 32) = rcxAt 0 := by decide

theorem rc_tbl : ∀ i < 24, 4 * i + 4 ≤ tbl.length ∧ tbl.getD (4 * i) 0 = RC i ∧ tbl.getD (4 * i + 1) 0 = 0 ∧
    tbl.getD (4 * i + 2) 0 = 0 ∧ tbl.getD (4 * i + 3) 0 = 0 := by lit_decide

theorem rcAt {s : State} {b k : Nat} (hb : b < 4) (hk : k < 6) (h : s.gpr .rcx = rcxAt b) :
    RcAt s k (RC (6 * b + k)) := by
  unfold RcAt; rw [h]
  obtain ⟨h1, h2, h3, h4, h5⟩ := rc_tbl (6 * b + k) (by omega_using [hb, hk])
  exact ⟨4 * (6 * b + k), rcx_off b hb k hk, h1, h2, h3, h4, h5⟩

/-! ## The rounds -/

theorem Holds.of_zq {L : List (Nat × Nat)} {A : KState} {s s' : State} (h : Holds L A s)
    (hz : ∀ r j, s'.zqword r j = s.zqword r j) : Holds L A s' :=
  ⟨fun i hi => by rw [hz]; exact h.lanes i hi, fun p hp j hj => by rw [hz]; exact h.pins p hp j hj⟩

theorem fold6 (A : KState) (b : Nat) :
    (List.range (6 * (b + 1))).foldl rnd A =
      rnd (rnd (rnd (rnd (rnd (rnd ((List.range (6 * b)).foldl rnd A) (6 * b + 0)) (6 * b + 1)) (6 * b + 2))
        (6 * b + 3)) (6 * b + 4)) (6 * b + 5) := by
  rw [show 6 * (b + 1) = 6 * b + 5 + 1 by omega_using [], foldl_succ, show 6 * b + 5 = 6 * b + 4 + 1 by omega_using [],
    foldl_succ, show 6 * b + 4 = 6 * b + 3 + 1 by omega_using [], foldl_succ,
    show 6 * b + 3 = 6 * b + 2 + 1 by omega_using [], foldl_succ, show 6 * b + 2 = 6 * b + 1 + 1 by omega_using [],
    foldl_succ, show 6 * b + 1 = 6 * b + 0 + 1 by omega_using [], foldl_succ]
  rfl

/-- Before block `b` of the rounds, which start from `A` at `s₁`. -/
structure RInv (s₁ : State) (A : KState) (b : Nat) (s : State) : Prop where
  holds : Holds (layout 0) ((List.range (6 * b)).foldl rnd A) s
  rcx : s.gpr .rcx = rcxAt b
  gpr : ∀ r, r ≠ .rcx → s.gpr r = s₁.gpr r
  mem : s.mem = s₁.mem
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  syms : s.syms = s₁.syms

/-- A block of six rounds. -/
theorem body_ok {s₀ : State} {A : KState} (h₀ : s₀.gpr .r8 = s₀.syms tblName) {b : Nat} (hb : b < 4) {s : State}
    (hI : RInv s₀ A b s) :
    WP isa (.block body) s fun s' => eval .ne s' = some (!decide (b + 1 = 4)) ∧ RInv s₀ A (b + 1) s' := by
  unfold body
  simp only [List.map_append]
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff,
    WP.block_append_iff]
  have r8₀ : s.gpr .r8 = s.syms tblName := by rw [hI.gpr _ (by decide), hI.syms]; exact h₀
  refine WP.mono (round_ok roundOk_0 (rcw := RC (6 * b + 0)) hI.holds r8₀ (rcAt hb (by decide) hI.rcx))
    fun s₁ ⟨h₁, k₁⟩ => ?_
  have r8₁ : s₁.gpr .r8 = s₁.syms tblName := by rw [k₁.gpr, k₁.syms]; exact r8₀
  have rc₁ : s₁.gpr .rcx = rcxAt b := by rw [k₁.gpr]; exact hI.rcx
  refine WP.mono (round_ok roundOk_1 (rcw := RC (6 * b + 1)) h₁ r8₁ (rcAt hb (by decide) rc₁))
    fun s₂ ⟨h₂, k₂⟩ => ?_
  have r8₂ : s₂.gpr .r8 = s₂.syms tblName := by rw [k₂.gpr, k₂.syms]; exact r8₁
  have rc₂ : s₂.gpr .rcx = rcxAt b := by rw [k₂.gpr]; exact rc₁
  refine WP.mono (round_ok roundOk_2 (rcw := RC (6 * b + 2)) h₂ r8₂ (rcAt hb (by decide) rc₂))
    fun s₃ ⟨h₃, k₃⟩ => ?_
  have r8₃ : s₃.gpr .r8 = s₃.syms tblName := by rw [k₃.gpr, k₃.syms]; exact r8₂
  have rc₃ : s₃.gpr .rcx = rcxAt b := by rw [k₃.gpr]; exact rc₂
  refine WP.mono (round_ok roundOk_3 (rcw := RC (6 * b + 3)) h₃ r8₃ (rcAt hb (by decide) rc₃))
    fun s₄ ⟨h₄, k₄⟩ => ?_
  have r8₄ : s₄.gpr .r8 = s₄.syms tblName := by rw [k₄.gpr, k₄.syms]; exact r8₃
  have rc₄ : s₄.gpr .rcx = rcxAt b := by rw [k₄.gpr]; exact rc₃
  refine WP.mono (round_ok roundOk_4 (rcw := RC (6 * b + 4)) h₄ r8₄ (rcAt hb (by decide) rc₄))
    fun s₅ ⟨h₅, k₅⟩ => ?_
  have r8₅ : s₅.gpr .r8 = s₅.syms tblName := by rw [k₅.gpr, k₅.syms]; exact r8₄
  have rc₅ : s₅.gpr .rcx = rcxAt b := by rw [k₅.gpr]; exact rc₄
  refine WP.mono (round_ok roundOk_5 (rcw := RC (6 * b + 5)) h₅ r8₅ (rcAt hb (by decide) rc₅))
    fun s₆ ⟨h₆, k₆⟩ => ?_
  have kk := k₁.trans (k₂.trans (k₃.trans (k₄.trans (k₅.trans k₆))))
  have rc₆ : s₆.gpr .rcx = rcxAt b := by rw [k₆.gpr]; exact rc₅
  refine wp_addi_zf' fun s₇ u₇ z₇ v₇ => WP.block_nil ⟨?_, ?_⟩
  · simp only [eval, z₇, rc₆, rcx_next b hb, rcx_zero b hb, Option.map_some]
  · simp only [outState_eq] at h₆
    refine ⟨?_, by rw [u₇.gpr, rc₆, rcx_next b hb], fun r h1 => ?_, by rw [u₇.mem, kk.mem, hI.mem],
      by rw [u₇.rd, kk.rd, hI.rd], by rw [u₇.wr, kk.wr, hI.wr], by rw [u₇.syms, kk.syms, hI.syms]⟩
    · rw [fold6]; exact h₆.of_zq v₇
    · rw [u₇.other _ h1, kk.gpr]; exact hI.gpr r h1

/-- The rounds: Keccak-f[1600] of the lanes `A` in the rows' registers, which it leaves there. -/
theorem loop_ok {s : State} {A : KState} (hH : Holds (layout 0) A s) (h8 : s.gpr .r8 = s.syms tblName)
    (hc : s.gpr .rcx = rcxAt 0) : WP isa (.loop (.block body) .ne) s (RInv s A 4) := by
  let Inv : Nat → State → Prop := fun n t => ∃ b, n = 4 - b ∧ b < 4 ∧ RInv s A b t
  refine WP.loop (M := isa) Inv (fun n t ⟨b, hn, hb, hI⟩ => ?_) 4 s
    ⟨0, rfl, by decide, hH, hc, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  refine WP.mono (body_ok h8 hb hI) fun s' ⟨he, hl⟩ => ?_
  by_cases hlast : b + 1 = 4
  · exact .inl ⟨by show eval .ne s' = _; rw [he, hlast]; rfl, hlast ▸ hl⟩
  · exact .inr ⟨by show eval .ne s' = _; rw [he]; simp [hlast], 4 - (b + 1), by omega_using [hn, hb, hlast],
      b + 1, rfl, by omega_using [hb, hlast], hl⟩

/-! ## The prologue -/

/-- Nothing known of any quadword. -/
def junkAS : AS := (List.range 16).map fun _ => lanes fun _ => .junk

theorem junkAS_get : ∀ r < 16, ∀ j < 8, junkAS.get r j = .junk := by decide

theorem models_junk (A : KState) (rcw : Lane) (s : State) : Models A rcw junkAS s :=
  ⟨by simp [junkAS], fun r hr j hj => by rw [junkAS_get r hr j hj]; trivial⟩

/-- The loads of the constants kept in registers leave them there. -/
def pinOk : Bool :=
  match absRun 0 (pinned.map fun p => Op.ldc p.1 p.2) junkAS with
  | some a => pinned.all fun p =>
    decide (p.1 < 16) && (List.range 8).all fun j => decide (a.get p.1 j = .cst (tbl.getD (cAt p.2 + j) 0).toNat)
  | none => false

theorem pinOk_eq : pinOk = true := by lit_decide

theorem pins_ok {A : KState} {rcw : Lane} {s : State} (h8 : s.gpr .r8 = s.syms tblName) (hrc : RcAt s 0 rcw) :
    WP isa (.block ((pinned.map fun p => Op.ldc p.1 p.2).map Op.instr)) s fun s' =>
      Keep s s' ∧ ∀ p ∈ pinned, ∀ j < 8, s'.zqword (zr p.1) j = tbl.getD (cAt p.2 + j) 0 := by
  have hp := pinOk_eq
  unfold pinOk at hp
  split at hp
  · rename_i a ha
    refine WP.mono (absRun_ok (A := A) (rcw := rcw) ha (models_junk A rcw s) h8 hrc) fun s' ⟨hm, kp⟩ =>
      ⟨kp, fun p hp' j hj => ?_⟩
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hp
    obtain ⟨h1, h2⟩ := hp p hp'
    have := hm.get h1 hj
    rw [h2 j hj] at this
    simpa only [AL.Den, ofNat_toNat'] using this
  · cases hp

theorem pin_inj : ∀ y < 5, ∀ y' < 5, zr (pin y') = zr (pin y) → y' = y := by decide

theorem pin_ne_pinned : ∀ y < 5, ∀ p ∈ pinned, ¬zr p.1 = zr (pin y) := by decide

theorem layout0 : ∀ i < 25, (layout 0).getD i (0, 0) = (pin (i / 5), i % 5) := by decide

/-- Before (`A = A₀ s₀`) and after (`A = keccakF (A₀ s₀)`) the rounds. -/
structure BInv (s₀ : State) (A : KState) (s : State) : Prop where
  holds : Holds (layout 0) A s
  r8 : s.gpr .r8 = s.syms tblName
  rax : s.gpr .rax = 0x1F
  gpr : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- While the rows are loaded, after `s₄`. -/
structure LInv (s₀ s₄ : State) (y : Nat) (s : State) : Prop where
  keep : Keep s₄ s
  pins : ∀ p ∈ pinned, ∀ j < 8, s.zqword (zr p.1) j = tbl.getD (cAt p.2 + j) 0
  rows : ∀ y' < y, ∀ j < 5, s.zqword (zr (pin y')) j = (A₀ s₀)[5 * y' + j]!

/-- The lanes of the state may be written. -/
def LanesIn (s₀ : State) : Prop := ∀ i < 25, InRegions s₀.wr (laneAddr (st s₀) i) 8

theorem LanesIn.read {s₀ : State} (hp : LanesIn s₀) {i : Nat} (hi : i < 25) :
    InRegions (s₀.rd ++ s₀.wr) (laneAddr (st s₀) i) 8 :=
  let ⟨r, hr, hc⟩ := hp i hi
  ⟨r, List.mem_append_right _ hr, hc⟩

theorem prologue_ok {s₀ : State} (hp : LanesIn s₀) :
    WP isa (.block prologue) s₀ fun s => BInv s₀ (A₀ s₀) s ∧ s.gpr .rcx = rcxAt 0 := by
  unfold prologue
  rw [WP.block_append_iff, WP.block_append_iff]
  refine wp_movi fun s₁ u₁ _ => wp_leaSym fun s₂ u₂ _ => wp_movi fun s₃ u₃ _ => WP.block_nil ?_
  have h8 : s₃.gpr .r8 = s₃.syms tblName := by rw [u₃.other _ (by decide), u₂.gpr, u₃.syms, u₂.syms, u₁.syms]
  have hrcx : s₃.gpr .rcx = rcxAt 0 := by rw [u₃.gpr, rcx_init]
  refine WP.mono (pins_ok (A := A₀ s₀) h8 (rcAt (b := 0) (k := 0) (by decide) (by decide) hrcx))
    fun s₄ ⟨k₄, p₄⟩ => ?_
  have g₃ : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s₃.gpr r = s₀.gpr r := fun r h1 h2 h3 => by
    rw [u₃.other _ h2, u₂.other _ h3, u₁.other _ h1]
  have m₄ : s₄.mem = s₀.mem := by rw [k₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have rd₄ : s₄.rd = s₀.rd := by rw [k₄.rd, u₃.rd, u₂.rd, u₁.rd]
  have wr₄ : s₄.wr = s₀.wr := by rw [k₄.wr, u₃.wr, u₂.wr, u₁.wr]
  have rax₄ : s₄.gpr .rax = 0x1F := by rw [k₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl
  have rdi₄ : s₄.gpr .rdi = st s₀ := by rw [k₄.gpr]; exact g₃ _ (by decide) (by decide) (by decide)
  refine WP.mono (wp_range_flatMap (LInv s₀ s₄) (fun y s hy hI => ?_) 5 (Nat.le_refl _) s₄
    ⟨Keep.refl _, p₄, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₅ h₅ => ?_
  · have ha : s.ea { base := .rdi, disp := ((40 * y : Nat) : Int) } = st s₀ + BitVec.ofNat 64 (40 * y) := by
      rw [← rdi₄, ← hI.keep.gpr]; exact ea_at s .rdi (40 * y)
    obtain ⟨s', he, kp, hz⟩ := kload_ok ha (by rw [hI.keep.gpr]; exact rax₄) fun j hj => by
      rw [qAddr_row, hI.keep.rd, hI.keep.wr, rd₄, wr₄]
      exact hp.read (by omega_using [hy, hj])
    refine VG.X86_64.Steps.WP.cons he (WP.block_nil ⟨hI.keep.trans kp, fun p hp' j hj => ?_, fun y' hy' j hj => ?_⟩)
    · rw [hz _ j hj, ite_eq_right (pin_ne_pinned y hy p hp')]; exact hI.pins p hp' j hj
    · rw [hz _ j (by omega_using [hj])]
      by_cases e : y' = y
      · subst e
        rw [ite_eq_left rfl, kq_lt _ _ hj, qAddr_row, hI.keep.mem, m₄, a0_get s₀ (by omega_using [hy, hj])]
      · rw [ite_eq_right (fun h => e (pin_inj y hy y' (by omega_using [hy', hy]) h))]
        exact hI.rows y' (by omega_using [hy', e]) j hj
  · refine ⟨⟨⟨fun i hi => ?_, h₅.pins⟩, ?_, ?_, fun r h1 h2 h3 => ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [layout0 i hi]
      have := h₅.rows (i / 5) (by omega_using [hi]) (i % 5) (Nat.mod_lt _ (by decide))
      rw [show 5 * (i / 5) + i % 5 = i by omega_using []] at this
      exact this
    · rw [h₅.keep.gpr, h₅.keep.syms, k₄.gpr, k₄.syms]; exact h8
    · rw [h₅.keep.gpr]; exact rax₄
    · rw [h₅.keep.gpr, k₄.gpr]; exact g₃ r h1 h2 h3
    · rw [h₅.keep.mem]; exact m₄
    · rw [h₅.keep.rd]; exact rd₄
    · rw [h₅.keep.wr]; exact wr₄
    · rw [h₅.keep.gpr, k₄.gpr]; exact hrcx

/-! ## The epilogue -/

theorem row_val {F : KState} {s : State} (hH : Holds (layout 0) F s) {y j : Nat} (hy : y < 5) (hj : j < 5) :
    s.zqword (zr (pin y)) j = F[5 * y + j]! := by
  have := hH.lanes (5 * y + j) (by omega_using [hy, hj])
  rw [layout0 _ (by omega_using [hy, hj]), show (5 * y + j) / 5 = y by omega_using [hj],
    show (5 * y + j) % 5 = j by omega_using [hj]] at this
  exact this

/-- While the rows of `F` are stored at `p`, after `sₑ`. -/
structure EInv (p : Addr) (sₑ : State) (F : KState) (y : Nat) (s : State) : Prop where
  gpr : s.gpr = sₑ.gpr
  rd : s.rd = sₑ.rd
  wr : s.wr = sₑ.wr
  zq : ∀ r j, s.zqword r j = sₑ.zqword r j
  frame : Frame [⟨p, 200⟩] sₑ.mem s.mem
  lanes : ∀ i < 5 * y, s.mem.readW (laneAddr p i) 64 = F[i]!

theorem epilogue_ok {s₁ : State} {F : KState} (hp : LanesIn s₁) (hax : s₁.gpr .rax = 0x1F)
    (h₁ : Holds (layout 0) F s₁) :
    WP isa (.block epilogue) s₁ fun s' => s'.gpr = s₁.gpr ∧ s'.rd = s₁.rd ∧ s'.wr = s₁.wr ∧
      Frame [stR s₁] s₁.mem s'.mem ∧ stateAt s'.mem (st s₁) = F := by
  unfold epilogue
  refine WP.mono (wp_range_flatMap (M := isa) (EInv (st s₁) s₁ F) (fun y t hy hE => ?_) 5 (Nat.le_refl _) s₁
    ⟨rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun t hE => ?_
  · have ha : t.ea { base := .rdi, disp := ((40 * y : Nat) : Int) } = st s₁ + BitVec.ofNat 64 (40 * y) := by
      show _ = s₁.gpr .rdi + _; rw [← hE.gpr]; exact ea_at t .rdi (40 * y)
    obtain ⟨t', he, g', rd', wr', -, zq', m'⟩ := kstore_ok (x := zr (pin y)) ha (by rw [hE.gpr]; exact hax)
      fun j hj => by
        rw [qAddr_row, hE.wr]
        exact hp _ (by omega_using [hy, hj])
    refine VG.X86_64.Steps.WP.cons he (WP.block_nil (show EInv (st s₁) s₁ F (y + 1) t' from
      ⟨by rw [g', hE.gpr], by rw [rd', hE.rd], by rw [wr', hE.wr],
      fun r j => by rw [zq', hE.zq], ?_, ?_⟩)) <;> rw [m'] <;> simp only [w5, qAddr_row]
    all_goals
      have v : ∀ j < 5, t.zqword (zr (pin y)) j = F[5 * y + j]! := fun j hj => by
        rw [hE.zq]; exact row_val h₁ hy hj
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
  · refine ⟨hE.gpr, hE.rd, hE.wr, hE.frame, ?_⟩
    apply Vector.ext
    intro i hi
    simp only [Spec.Sha3.stateAt, Vector.getElem_ofFn]
    rw [← Proof.Sha3.getElem!_eq _ hi]
    exact hE.lanes i (by omega_using [hi])

/-- `vzeroupper` keeps the memory, its regions and the general-purpose registers. -/
theorem vzu_ok (s : State) :
    WP isa (.block [.vop .vzeroupper]) s fun t => t.mem = s.mem ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left',
    VOp.exec_mem, VOp.exec_gpr, VOp.exec_rd, VOp.exec_wr]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-! ## The whole function -/

theorem calleeSaved_ne : ∀ r ∈ calleeSaved, r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .r8 := by decide

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa permute s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sha3.permuteX86_64.post s₀ s' := by
  refine WP.seq (WP.mono (prologue_ok fun i hi => hp.lane_in (.inl rfl) hi) fun s₁ ⟨h₁, hc⟩ => ?_)
  refine WP.seq (WP.mono (loop_ok h₁.holds h₁.r8 hc) fun s₂ h₂ => ?_)
  have g₂ : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s₂.gpr r = s₀.gpr r :=
    fun r a b c => by rw [h₂.gpr r b]; exact h₁.gpr r a b c
  have hst : st s₂ = st s₀ := g₂ _ (by decide) (by decide) (by decide)
  refine WP.seq (WP.mono (epilogue_ok (F := keccakF (A₀ s₀)) (fun i hi => ?_)
    (by rw [h₂.gpr _ (by decide)]; exact h₁.rax) h₂.holds)
    fun s₃ ⟨g₃, _, _, f₃, e₃⟩ => (vzu_ok s₃).mono fun s' ⟨m, g, _, _⟩ => ?_)
  · rw [h₂.wr, h₁.wr, hst]; exact hp.lane_in (.inl rfl) hi
  · have hm : s₂.mem = s₀.mem := by rw [h₂.mem, h₁.mem]
    have hg : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s'.gpr r = s₀.gpr r := fun r h1 h2 h3 => by
      rw [g, g₃]; exact g₂ r h1 h2 h3
    rw [hst] at e₃
    simp only [stR, hst, hm] at f₃
    refine ⟨⟨fun r hr => ?_, ?_⟩, by rw [m]; exact e₃, hg _ (by decide) (by decide) (by decide),
      hg _ (by decide) (by decide) (by decide)⟩
    · obtain ⟨h1, h2, h3⟩ := calleeSaved_ne r hr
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

/-- `Upd`, which keeps the vector registers too. -/
structure UpdZ (s s' : State) (d : Reg) (v : BitVec 64) : Prop extends VG.X86_64.Steps.Upd s s' d v where
  zq : ∀ r j, s'.zqword r j = s.zqword r j

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wpz_movi {d : Reg} {v : BitVec 32} (k : ∀ s', UpdZ s s' d (v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.imm v) :: is)) s Q :=
  wp_movi fun s' u z => k s' ⟨u, z⟩

theorem wpz_mov {d r : Reg} (k : ∀ s', UpdZ s s' d (s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.setReg _ _ _, fun _ _ => rfl⟩)

theorem wpz_subi {d : Reg} {v : BitVec 32}
    (k : ∀ s', UpdZ s s' d (s.gpr d - v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.flags _ _ _ _ _ _, fun _ _ => rfl⟩)

theorem wpz_add {d r : Reg} (k : ∀ s', UpdZ s s' d (s.gpr d + s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.flags _ _ _ _ _ _, fun _ _ => rfl⟩)

theorem wpz_sub {d r : Reg} (k : ∀ s', UpdZ s s' d (s.gpr d - s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨VG.X86_64.Steps.Upd.flags _ _ _ _ _ _, fun _ _ => rfl⟩)

/-- `s'` is `s` but for the flags. -/
structure Same (s s' : State) : Prop extends Keep s s' where
  zq : ∀ r j, s'.zqword r j = s.zqword r j

theorem wpz_cmp {d r : Reg} (k : ∀ s', Same s s' → s'.cf = some (decide ((s.gpr d).toNat < (s.gpr r).toNat)) →
    WP isa (.block is) s' Q) : WP isa (.block (.alu .cmp d (.reg r) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ rfl)

theorem wpz_test {d : Reg} (k : ∀ s', Same s s' → s'.zf = some (s.gpr d &&& s.gpr d == 0) →
    WP isa (.block is) s' Q) : WP isa (.block (.alu .test d (.reg d) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ rfl)

theorem UpdZ.shift (s : State) (d : Reg) (c o z n : Option Bool) (v : BitVec 64) :
    UpdZ s ((s.setFlags c o z n).setReg d v) d v :=
  ⟨⟨by simp [State.setReg], fun r h => by simp [State.setReg, State.setFlags, h], rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem wpz_shr {d : Reg} {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63)
    (k : ∀ s', UpdZ s s' d (s.gpr d >>> n) → WP isa (.block is) s' Q) :
    WP isa (.block (.shift .shr d n :: is)) s Q :=
  VG.X86_64.Steps.WP.cons (by simp only [reduceExec, execShift]; exact ite_eq_left hn) (k _ (UpdZ.shift _ _ _ _ _ _ _))

theorem wpz_shlCl {d : Reg} (k : ∀ s', UpdZ s s' d (s.gpr d <<< ((s.gpr .rcx).toNat % 64)) → WP isa (.block is) s' Q) :
    WP isa (.block (.shiftCl .shl d :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ (UpdZ.shift _ _ _ _ _ _ _))

end

/-- What `r11` holds: a bit for each lane of a block. -/
def maskOf (rate : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ (rate / 8) - 1)

theorem maskOf_eq : ∀ rate ∈ rates, BitVec.signExtend 64 (1 : BitVec 32) <<<
    ((BitVec.ofNat 64 rate >>> 3).toNat % 64) - BitVec.signExtend 64 (1 : BitVec 32) = maskOf rate := by decide

theorem maskOf_on : ∀ rate ∈ rates, ∀ y < 5, ∀ j ∈ qOn (maskOf rate >>> (5 * y)), 8 * (5 * y + j) + 8 ≤ rate := by
  decide

theorem maskOf_bit : ∀ rate ∈ rates, ∀ y < 5, ∀ j < 5,
    (maskOf rate >>> (5 * y)).getLsbD j = decide (8 * (5 * y + j) + 8 ≤ rate) := by decide

theorem rate_mod : ∀ rate ∈ rates, rate % 8 = 0 ∧ 72 ≤ rate ∧ rate ≤ 168 := by decide

theorem laneMask_ok {s : State} {rate : Nat} (h15 : s.gpr .r15 = BitVec.ofNat 64 rate) (hr : rate ∈ rates) :
    WP isa (.block laneMask) s fun s' => s'.gpr .r11 = maskOf rate ∧ (∀ r, r ≠ .r11 → r ≠ .rcx → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine wpz_movi fun s₁ u₁ => wpz_mov fun s₂ u₂ => wpz_shr (by decide) fun s₃ u₃ => wpz_shlCl fun s₄ u₄ =>
    wpz_subi fun s₅ u₅ => WP.block_nil ⟨?_, fun r h1 h2 => ?_, ?_, ?_, ?_⟩
  · rw [u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr,
      u₁.other _ (by decide), h15]
    exact maskOf_eq rate hr
  · rw [u₅.other _ h1, u₄.other _ h1, u₃.other _ h2, u₂.other _ h2, u₁.other _ h1]
  · rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  · rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]

/-- Quadword `j` of a masked load at `a`. -/
def mq (m : Mem) (a : Addr) (k : BitVec 64) (j : Nat) : BitVec 64 :=
  if k.getLsbD j then m.readW (qAddr a j) 64 else 0

theorem kloadm_ok {s : State} {d : XReg} {m : MemOp} {a : Addr} {k : BitVec 64} (ha : s.ea m = a)
    (hk : s.gpr .r10 = k) (hin : ∀ j ∈ qOn k, InRegions (s.rd ++ s.wr) (qAddr a j) 8) :
    ∃ s', exec (.kLoad .r10 d m) s = some s' ∧ Keep s s' ∧
      ∀ r, ∀ j < 8, s'.zqword r j = if r = d then mq s.mem a k j else s.zqword r j := by
  let v := mq s.mem a k 7 ++ mq s.mem a k 6 ++ mq s.mem a k 5 ++ mq s.mem a k 4 ++ mq s.mem a k 3 ++ mq s.mem a k 2 ++
    mq s.mem a k 1 ++ mq s.mem a k 0
  have hl : s.loadMasked512 a k = some v := by unfold State.loadMasked512; rw [ite_eq_left hin]; rfl
  refine ⟨(s.setZ d (v.extractLsb' (128 * 0) 128) (v.extractLsb' (128 * 1) 128) (v.extractLsb' (128 * 2) 128)
    (v.extractLsb' (128 * 3) 128)).setK .k1 (kmovw k), ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r j hj => ?_⟩
  · simp only [reduceExec, ha, hk, hl, Option.map_some]
  · refine (zqword_setZ s d r (fun i => v.extractLsb' (128 * i) 128) hj).trans ?_
    split
    · exact (ext_ext v j).trans (concat8 (mq s.mem a k) hj)
    · rfl

/-- Lane `i` of the block of data at `p`, 0 past its end. -/
def dlane (m : Mem) (p : Addr) (rate i : Nat) : Lane :=
  if 8 * i + 8 ≤ rate then m.readW (laneAddr p i) 64 else 0

theorem dlane_eq (m : Mem) (p : Addr) {rate : Nat} (hr : rate % 8 = 0) (i : Nat) :
    dlane m p rate i = laneOfBytes fun k => (bytesAt m p rate).getD (8 * i + k) 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have e : ∀ x : Lane, x.getLsbD b = (x.extractLsb' (8 * (b / 8)) 8).getLsbD (b % 8) := fun x => by
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega_using []), Bool.true_and]
    exact congrArg _ (by omega_using [])
  rw [e, e, Proof.Sha3.extractLsb'_laneOfBytes _ (by omega_using [hb])]
  congr 1
  have hk : b / 8 < 8 := by omega_using [hb]
  generalize b / 8 = k at hk
  rw [dlane, bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · rw [List.getElem?_range (by omega_using [hk, ‹8 * i + 8 ≤ rate›])]
    simp only [Option.map_some, Option.getD_some, laneAddr]
    simp only [Mem.readW]
    rw [show (m.read (p + BitVec.ofNat 64 (8 * i)) (64 / 8)).setWidth 64 = m.read (p + BitVec.ofNat 64 (8 * i)) 8 from
      BitVec.setWidth_eq _, Mem.extractLsb'_read m _ hk, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega_using [hr, hk, ‹¬ 8 * i + 8 ≤ rate›])]
    simp

/-- While the block of data at `p` is XORed into the rows of `X`, after `s₀`. -/
structure DInv (p : Addr) (rate : Nat) (X : KState) (s₀ : State) (y : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .r10 → s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  syms : s.syms = s₀.syms
  pins : ∀ q ∈ pinned, ∀ j < 8, s.zqword (zr q.1) j = tbl.getD (cAt q.2 + j) 0
  rows : ∀ y' < 5, ∀ j < 5, s.zqword (zr (pin y')) j =
    if y' < y then X[5 * y' + j]! ^^^ dlane s₀.mem p rate (5 * y' + j) else X[5 * y' + j]!

theorem zr5_ne : (∀ y < 5, zr (pin y) ≠ zr 5) ∧ ∀ q ∈ pinned, zr q.1 ≠ zr 5 := by decide

theorem xorRows_ok {s : State} {p : Addr} {rate : Nat} {X : KState} (hr : rate ∈ rates) (h13 : s.gpr .r13 = p)
    (h11 : s.gpr .r11 = maskOf rate) (hd : ∀ i, 8 * i + 8 ≤ rate → InRegions (s.rd ++ s.wr) (laneAddr p i) 8)
    (hH : Holds (layout 0) X s) : WP isa (.block xorRows) s (DInv p rate X s 5) := by
  refine wp_range_flatMap (M := isa) (DInv p rate X s) (fun y t hy hI => ?_) 5 (Nat.le_refl _) s
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, hH.pins, fun y' hy' j hj => by
      rw [ite_eq_right (Nat.not_lt_zero _)]; exact row_val hH hy' hj⟩
  -- The load and the XOR, once `r10` is the row's mask.
  have load : ∀ t', UpdZ t t' .r10 (maskOf rate >>> (5 * y)) →
      WP isa (.block [.kLoad .r10 (zr 5) { base := .r13, disp := ((40 * y : Nat) : Int) },
        Op.instr (.xor (pin y) (pin y) 5)]) t' (DInv p rate X s (y + 1)) := fun t' u => by
    have hp : t'.gpr .r13 = p := by rw [u.other _ (by decide), hI.gpr _ (by decide), h13]
    have ha : t'.ea { base := .r13, disp := ((40 * y : Nat) : Int) } = p + BitVec.ofNat 64 (40 * y) := by
      rw [← hp]; exact ea_at t' .r13 (40 * y)
    obtain ⟨t₂, he, kp, hz⟩ := kloadm_ok (d := zr 5) ha u.gpr fun j hj => by
      rw [qAddr_row, u.rd, u.wr, hI.rd, hI.wr]
      exact hd _ (maskOf_on rate hr y hy j hj)
    refine VG.X86_64.Steps.WP.cons he (VG.X86_64.Steps.WP.cons (exec_xor t₂ (pin y) (pin y) 5) (WP.block_nil ?_))
    have kx := kp.trans (Keep.setZ t₂ (zr (pin y)) (xorLn t₂ (pin y) 5 0) (xorLn t₂ (pin y) 5 1)
      (xorLn t₂ (pin y) 5 2) (xorLn t₂ (pin y) 5 3))
    have zx : ∀ r, ∀ j < 8, (t₂.setZ (zr (pin y)) (xorLn t₂ (pin y) 5 0) (xorLn t₂ (pin y) 5 1)
        (xorLn t₂ (pin y) 5 2) (xorLn t₂ (pin y) 5 3)).zqword r j =
        if r = zr (pin y) then t₂.zqword (zr (pin y)) j ^^^ t₂.zqword (zr 5) j else t₂.zqword r j := fun r j hj => by
      refine (zqword_setZ t₂ (zr (pin y)) r (xorLn t₂ (pin y) 5) hj).trans ?_
      split
      · exact qword_xor' _ _ _
      · rfl
    refine ⟨fun r h => ?_, ?_, ?_, ?_, ?_, fun q hq j hj => ?_, fun y' hy' j hj => ?_⟩
    · rw [kx.gpr, u.other _ h, hI.gpr _ h]
    · rw [kx.mem, u.mem, hI.mem]
    · rw [kx.rd, u.rd, hI.rd]
    · rw [kx.wr, u.wr, hI.wr]
    · rw [kx.syms, u.syms, hI.syms]
    · rw [zx _ j hj, ite_eq_right (pin_ne_pinned y hy q hq), hz _ j hj, ite_eq_right (zr5_ne.2 q hq), u.zq]
      exact hI.pins q hq j hj
    · have hj8 : j < 8 := by omega_using [hj]
      rw [zx _ j hj8]
      by_cases e : y' = y
      · subst e
        rw [ite_eq_left rfl, hz _ j hj8, hz _ j hj8, ite_eq_right (zr5_ne.1 y' hy'), ite_eq_left rfl, u.zq,
          hI.rows y' hy' j hj, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), mq,
          maskOf_bit rate hr y' hy j hj, qAddr_row, u.mem, hI.mem, dlane]
        simp only [decide_eq_true_eq]
      · rw [ite_eq_right (fun h => e (pin_inj y hy y' hy' h)), hz _ j hj8, ite_eq_right (zr5_ne.1 y' hy'), u.zq,
          hI.rows y' hy' j hj]
        by_cases h : y' < y
        · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
        · rw [ite_eq_right h, ite_eq_right (by omega_using [h, e])]
  have h11' : t.gpr .r11 = maskOf rate := by rw [hI.gpr _ (by decide), h11]
  by_cases h0 : y = 0
  · subst h0
    refine wpz_mov fun t₁ u₁ => load t₁ ?_
    rw [h11'] at u₁
    exact u₁
  · rw [show (if y = 0 then ([] : List Instr) else [.shift .shr .r10 (5 * y)]) = [.shift .shr .r10 (5 * y)] from
      ite_eq_right h0]
    refine wpz_mov fun t₁ u₁ => wpz_shr (by omega_using [h0, hy]) fun t₂ u₂ => load t₂ ?_
    rw [u₁.gpr, h11'] at u₂
    exact ⟨⟨u₂.gpr, fun r h => by rw [u₂.other _ h, u₁.other _ h], by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd],
      by rw [u₂.wr, u₁.wr], by rw [u₂.syms, u₁.syms]⟩, fun r j => by rw [u₂.zq, u₁.zq]⟩

/-- A block of data into the rows of the state. -/
theorem absorbBlock_ok {s : State} {p : Addr} {rate len : Nat} {X : KState} (hr : rate ∈ rates) (hlen : rate ≤ len)
    (h13 : s.gpr .r13 = p) (h14 : s.gpr .r14 = BitVec.ofNat 64 len) (h15 : s.gpr .r15 = BitVec.ofNat 64 rate)
    (h11 : s.gpr .r11 = maskOf rate)
    (hd : ∀ i, 8 * i + 8 ≤ rate → InRegions (s.rd ++ s.wr) (laneAddr p i) 8)
    (hH : Holds (layout 0) X s) :
    WP isa (.block absorbBlock) s fun s' =>
      Holds (layout 0) (xorBytes X (bytesAt s.mem p rate)) s' ∧ s'.gpr .rcx = rcxAt 0 ∧
      s'.gpr .r13 = p + BitVec.ofNat 64 rate ∧ s'.gpr .r14 = BitVec.ofNat 64 (len - rate) ∧
      (∀ r, r ≠ .rcx → r ≠ .r10 → r ≠ .r13 → r ≠ .r14 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.syms = s.syms := by
  unfold absorbBlock
  rw [WP.block_append_iff]
  refine WP.mono (xorRows_ok hr h13 h11 hd hH) fun s₂ h₂ => ?_
  have g₂ := h₂.gpr
  refine wpz_add fun s₃ u₃ => wpz_sub fun s₄ u₄ => wpz_movi fun s₅ u₅ => WP.block_nil
    ⟨⟨fun i hi => ?_, fun q hq j hj => ?_⟩, ?_, ?_, ?_, fun r a1 a2 a3 a4 => ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₅.zq, u₄.zq, u₃.zq, layout0 i hi]
    refine (h₂.rows (i / 5) (by omega_using [hi]) (i % 5) (Nat.mod_lt _ (by decide))).trans ?_
    rw [ite_eq_left (by omega_using [hi]), show 5 * (i / 5) + i % 5 = i by omega_using [],
      dlane_eq _ _ (rate_mod rate hr).1, Proof.Sha3.getElem!_eq _ hi, Proof.Sha3.getElem!_eq _ hi, xorBytes,
      Vector.getElem_ofFn]
    rfl
  · rw [u₅.zq, u₄.zq, u₃.zq]; exact h₂.pins q hq j hj
  · rw [u₅.gpr, rcx_init]
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, g₂ _ (by decide), g₂ _ (by decide), h13, h15]
  · rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₃.other _ (by decide), g₂ _ (by decide),
      g₂ _ (by decide), h14, h15]
    exact VG.Proof.Sha3.sub_ofNat hlen
  · rw [u₅.other _ a1, u₄.other _ a4, u₃.other _ a3, g₂ _ a2]
  · rw [u₅.mem, u₄.mem, u₃.mem, h₂.mem]
  · rw [u₅.rd, u₄.rd, u₃.rd, h₂.rd]
  · rw [u₅.wr, u₄.wr, u₃.wr, h₂.wr]
  · rw [u₅.syms, u₄.syms, u₃.syms, h₂.syms]

/-- The registers that `absorbBlocks` writes. -/
def blocksRegs : List Reg := [.rax, .rcx, .r8, .r10, .r11, .r13, .r14]

/-- With `n` blocks of the data absorbed, `X` in the registers, and its rounds still to run. -/
structure BlkInv (s₀ : State) (dp : Addr) (rate len n : Nat) (X : KState) (s : State) : Prop where
  holds : Holds (layout 0) X s
  n_le : n * rate ≤ len
  r8 : s.gpr .r8 = s.syms tblName
  rax : s.gpr .rax = 0x1F
  r11 : s.gpr .r11 = maskOf rate
  r13 : s.gpr .r13 = dp + BitVec.ofNat 64 (n * rate)
  r14 : s.gpr .r14 = BitVec.ofNat 64 (len - n * rate)
  gpr : ∀ r ∉ blocksRegs, s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem BlkInv.of_ne {r : Reg} (h : r ∉ blocksRegs) :
    r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .r8 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r13 ∧ r ≠ .r14 := by
  revert h; cases r <;> decide

theorem BlkInv.same {s₀ : State} {dp : Addr} {rate len n : Nat} {X : KState} {s s' : State}
    (h : BlkInv s₀ dp rate len n X s) (e : Same s s') : BlkInv s₀ dp rate len n X s' where
  holds := h.holds.of_zq e.zq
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
  obtain ⟨r8m, r72, r168⟩ := rate_mod rate hr
  have hnl := hI.n_le
  refine WP.seq (WP.mono (loop_ok hI.holds hI.r8 hc) fun s₁ h₁ => ?_)
  have g₁ : ∀ r, r ≠ .rcx → s₁.gpr r = s.gpr r := h₁.gpr
  have r15₁ : s₁.gpr .r15 = BitVec.ofNat 64 rate := by rw [g₁ _ (by decide), hI.gpr _ (by decide), h15]
  have r14₁ : s₁.gpr .r14 = BitVec.ofNat 64 (len - n * rate) := by rw [g₁ _ (by decide), hI.r14]
  have b₁ : BlkInv s₀ dp rate len n (keccakF X) s₁ :=
    { holds := h₁.holds, n_le := hnl
      r8 := by rw [g₁ _ (by decide), h₁.syms]; exact hI.r8
      rax := by rw [g₁ _ (by decide)]; exact hI.rax
      r11 := by rw [g₁ _ (by decide)]; exact hI.r11
      r13 := by rw [g₁ _ (by decide)]; exact hI.r13
      r14 := r14₁
      gpr := fun r h => by rw [g₁ _ (BlkInv.of_ne h).2.1]; exact hI.gpr r h
      mem := by rw [h₁.mem]; exact hI.mem
      rd := by rw [h₁.rd]; exact hI.rd
      wr := by rw [h₁.wr]; exact hI.wr }
  refine WP.seq (wpz_cmp fun s₂ e₂ c₂ => WP.block_nil ?_)
  rw [r14₁, r15₁, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hlen]),
    Nat.mod_eq_of_lt (by omega_using [r168])] at c₂
  have b₂ := b₁.same e₂
  have x₂ : s₂.gpr .rcx = rcxAt 4 := by rw [e₂.gpr]; exact h₁.rcx
  refine WP.seq (WP.ite (decide (len - n * rate < rate)) c₂
    (Q := fun s₃ : State => (s₃.gpr .rcx = rcxAt 4 ∧ BlkInv s₀ dp rate len n (keccakF X) s₃) ∨
      (s₃.gpr .rcx = rcxAt 0 ∧ ∃ X', BlkInv s₀ dp rate len (n + 1) X' s₃ ∧
        keccakF X' = blocksOf s₀.mem dp rate (n + 1) (keccakF (A₀ s₀)))) (fun _ => ?_) (fun hb => ?_) |>.mono
      fun s₃ h₃ => ?_)
  · exact WP.block_nil (.inl ⟨x₂, b₂⟩)
  · have hge : rate ≤ len - n * rate := by simpa using hb
    refine WP.mono (absorbBlock_ok hr hge b₂.r13 b₂.r14 (by rw [b₂.gpr _ (by decide), h15]) b₂.r11
      (fun i hi => ?_) b₂.holds) fun s₃ ⟨h₃, x₃, r13₃, r14₃, g₃, m₃, rd₃, wr₃, sy₃⟩ => .inr ⟨x₃, _,
        { holds := h₃, n_le := by rw [Nat.succ_mul]; omega_using [hge, hnl, r72]
          r8 := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide), sy₃]; exact b₂.r8
          rax := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide)]; exact b₂.rax
          r11 := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide)]; exact b₂.r11
          r13 := by rw [r13₃, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]
          r14 := by rw [r14₃, Nat.sub_sub, Nat.succ_mul]
          gpr := fun r h => by
            obtain ⟨_, a2, _, a4, _, a6, a7⟩ := BlkInv.of_ne h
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
    · refine wpz_test fun s₄ e₄ z₄ => WP.block_nil (.inl ⟨?_, ?_⟩)
      · simp only [eval, z₄, x₃]; rfl
      · rw [← hX]; exact b₃.same e₄
    · refine wpz_test fun s₄ e₄ z₄ => WP.block_nil (.inr ⟨?_, by rw [e₄.gpr]; exact x₃, X', b₃.same e₄, e₃⟩)
      simp only [eval, z₄, x₃]; rfl

theorem absorbBlocks_wp {s₀ : State} {dp : Addr} {rate len : Nat} (hp : LanesIn s₀) (hr : rate ∈ rates)
    (hlen : len < 2 ^ 64) (h13 : s₀.gpr .r13 = dp) (h14 : s₀.gpr .r14 = BitVec.ofNat 64 len)
    (h15 : s₀.gpr .r15 = BitVec.ofNat 64 rate)
    (hd : ∀ i, 8 * i + 8 ≤ len → InRegions (s₀.rd ++ s₀.wr) (laneAddr dp i) 8) :
    WP isa absorbBlocks s₀ fun s' => ∃ n, n * rate ≤ len ∧ s'.rd = s₀.rd ∧ s'.wr = s₀.wr ∧
      (∀ r ∉ blocksRegs, s'.gpr r = s₀.gpr r) ∧
      s'.gpr .r13 = dp + BitVec.ofNat 64 (n * rate) ∧ s'.gpr .r14 = BitVec.ofNat 64 (len - n * rate) ∧
      Frame [stR s₀] s₀.mem s'.mem ∧
      stateAt s'.mem (st s₀) = blocksOf s₀.mem dp rate n (keccakF (A₀ s₀)) := by
  obtain ⟨-, r72, -⟩ := rate_mod rate hr
  refine WP.seq (WP.mono (laneMask_ok h15 hr) fun s₁ ⟨r11₁, g₁, m₁, rd₁, wr₁⟩ => ?_)
  have hst : st s₁ = st s₀ := g₁ _ (by decide) (by decide)
  have hA : A₀ s₁ = A₀ s₀ := by simp only [A₀, hst, m₁]
  refine WP.seq (WP.mono (prologue_ok (s₀ := s₁) fun i hi => by rw [wr₁, hst]; exact hp i hi) fun s₂ ⟨h₂, c₂⟩ => ?_)
  have b₂ : BlkInv s₀ dp rate len 0 (A₀ s₀) s₂ :=
    { holds := by rw [← hA]; exact h₂.holds
      n_le := by rw [Nat.zero_mul]; exact Nat.zero_le _
      r8 := h₂.r8, rax := h₂.rax
      r11 := by rw [h₂.gpr _ (by decide) (by decide) (by decide)]; exact r11₁
      r13 := by
        rw [h₂.gpr _ (by decide) (by decide) (by decide), g₁ _ (by decide) (by decide), h13, Nat.zero_mul]; simp
      r14 := by
        rw [h₂.gpr _ (by decide) (by decide) (by decide), g₁ _ (by decide) (by decide), h14, Nat.zero_mul, Nat.sub_zero]
      gpr := fun r h => by
        obtain ⟨a1, a2, a3, _, a5, _, _⟩ := BlkInv.of_ne h
        rw [h₂.gpr r a1 a2 a3, g₁ r a5 a2]
      mem := by rw [h₂.mem, m₁]
      rd := by rw [h₂.rd, rd₁]
      wr := by rw [h₂.wr, wr₁] }
  let Inv : Nat → State → Prop := fun v t => ∃ n X, v = len - n * rate ∧ BlkInv s₀ dp rate len n X t ∧
    t.gpr .rcx = rcxAt 0 ∧ keccakF X = blocksOf s₀.mem dp rate n (keccakF (A₀ s₀))
  refine WP.seq (WP.mono (WP.loop (M := isa) (Q := fun t => ∃ n, BlkInv s₀ dp rate len n
      (blocksOf s₀.mem dp rate n (keccakF (A₀ s₀))) t) Inv (fun v t ⟨n, X, hv, hI, hc, hX⟩ => ?_) (len - 0 * rate) s₂
      ⟨0, _, rfl, b₂, c₂, rfl⟩) fun s₃ ⟨n, b₃⟩ => ?_)
  · refine WP.mono (blocksBody_ok hr hlen h15 hd hI hc hX) fun t' h => ?_
    rcases h with ⟨he, hb⟩ | ⟨he, hc', X', hb, hX'⟩
    · exact .inl ⟨he, n, hb⟩
    · refine .inr ⟨he, len - (n + 1) * rate, ?_, n + 1, X', rfl, hb, hc', hX'⟩
      have := hb.n_le
      rw [Nat.succ_mul] at this ⊢
      omega_using [hv, this, r72]
  · have hst₃ : st s₃ = st s₀ := b₃.gpr _ (by decide)
    refine WP.seq (WP.mono (epilogue_ok (fun i hi => by rw [b₃.wr, hst₃]; exact hp i hi) b₃.rax b₃.holds)
      fun s₄ ⟨g₄, rd₄, wr₄, f₄, e₄⟩ => (vzu_ok s₄).mono fun s' ⟨m, g, rd', wr'⟩ => ⟨n, b₃.n_le,
        by rw [rd', rd₄]; exact b₃.rd, by rw [wr', wr₄]; exact b₃.wr, fun r h => by
        rw [g, g₄]; exact b₃.gpr r h, by rw [g, g₄]; exact b₃.r13, by rw [g, g₄]; exact b₃.r14, ?_, ?_⟩)
    · rw [m, ← b₃.mem]; simp only [stR, hst₃] at f₄; exact f₄
    · rw [m, ← hst₃]; exact e₄

theorem saved_ne : ∀ r ∈ calleeSaved, r ≠ .r13 → r ≠ .r14 → r ∉ blocksRegs := by decide

/-- `absorb`'s calls of `absorbBlocks`. -/
theorem absorbBlocks_ok : BlocksOk absorbBlocks := by
  intro name s st scr dp rate len hdi hsi h13 h14 h15 hlen hrate _ d₂ _ d₄ hw hd Q hQ
  obtain ⟨r8m, r72, r168⟩ := rate_mod rate hrate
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
      · rw [RegUpd.gpr_setReg_of_ne _ _ h, g' r (saved_ne r hr h1 h2), ge h]
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact i'
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact j'
    · exact (fe.mono (by simp)).trans (f'.mono (by simp))
    · show stateAt u.mem st = _
      rw [hst, hA, hB n hn] at e'; exact e'
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), g' _ (by decide), ge (by decide)]; exact hdi
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), g' _ (by decide), ge (by decide)]; exact hsi

end VG.Proof.Sha3.X86_64.Zmm
