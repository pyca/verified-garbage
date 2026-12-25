module
-- separate module: the inverse's proof is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.Inv
public import VerifiedGarbage.Proof.Mont.PPC64LE.Words
public import VerifiedGarbage.Proof.Divstep.PackedDef
public import VerifiedGarbage.Proof.Divstep.BatchBasic
import VerifiedGarbage.Proof.Divstep.Packed
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
public import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Inversion by divsteps on PPC64LE: packed divsteps

A packed step's block computes `Proof/Divstep/PackedDef.lean`'s `pstep`
(`pstepCode_ok`), and a chunk's steps its `psteps` (`pstepsCode_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Divstep (pstep)

/-- The registers a chunk's steps write. -/
abbrev pRegs : List Reg := [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11]

theorem z64 : (0 : BitVec 64).toNat = 0 := rfl
theorem m1_64 : (0 : BitVec 64) - BitVec.ofNat 64 1 = BitVec.allOnes 64 := by decide
theorem m0_64 : (0 : BitVec 64) - BitVec.ofNat 64 0 = 0 := by decide
theorem ones64 : BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 := by decide
theorem full64 : BitVec.ofNat 64 (2 ^ 64) = 0 := by decide

/-- `(x ⊕ m) - m` for the masks `m = 0` and `m = -1`. -/
theorem xsub_ones (x : BitVec 64) : (x ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = -x := by
  rw [BitVec.xor_allOnes, show BitVec.allOnes 64 = -1 by decide]; bv_omega

theorem o0_64 : BitVec.ofNat 64 0 = 0 := rfl
theorem xz64 (x : BitVec 64) : x ^^^ 0 = x := by simp
theorem az64 (x : BitVec 64) : x &&& 0 = 0 := by simp
theorem sz64 (x : BitVec 64) : x - 0 = x := by simp
theorem pz64 (x : BitVec 64) : x + 0 = x := by simp

theorem xor_xor_self (F G : BitVec 64) : F ^^^ (F ^^^ G) = G := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem pstepCode_ok (s : State) {j : Nat} (hj : j ≤ 62) {g t : Reg}
    (hg : g = .r9 ∧ t = .r10 ∨ g = .r10 ∧ t = .r9) (h12 : s.gpr .r12 = 0) :
    WP isa (.block (pstepCode j g t)) s fun s' =>
      (s'.gpr .r11, s'.gpr .r8, s'.gpr t) = pstep j (s.gpr .r11, s.gpr .r8, s.gpr g) ∧ s'.mem = s.mem ∧
        Kp pRegs s s' := by
  obtain h63 : 63 - j < 64 := by omega
  obtain ⟨E, hE⟩ : ∃ E, s.gpr .r11 = E := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, s.gpr .r8 = F := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, s.gpr g = G := ⟨_, rfl⟩
  rw [hE, hF, hG]
  unfold pstep
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · apply WP.of_runBlock
    set_option linter.unusedSimpArgs false in
    simp only [pstepCode, runBlock_cons, runStep_some, runBlock_nil, exec_lsl h63, exec_addc, exec_adde, exec_subc,
      exec_sube, exec_add, exec_sub, exec_logic, exec_subi (by decide : Reg.r11 ≠ .r0) (by decide : 2 ≤ 2 ^ 15),
      RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, Bignum.PPC64LE.gpr_write, Option.some.injEq,
      exists_eq_left', ite_true, ite_false, reduceCtorEq, ↓reduceIte, h12, z64, Nat.zero_add,
      Nat.sub_zero, hE, hF, hG, RegUpd.mem_writeCarry, Bignum.PPC64LE.mem_write]
    refine ⟨?_, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    rotate_left
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h0, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hr
      simp only [RegUpd.gpr_writeCarry, Bignum.PPC64LE.gpr_write, h0, h4, h5, h6, h7, h8, h9, h10, h11, ite_false]
    by_cases hsw : 2 ^ 64 ≤ (G <<< (63 - j)).toNat + E.toNat
    · have hz : ¬ 2 ^ 64 ≤ 2 ^ 64 - 1 - (G <<< (63 - j)).toNat + 1 := by have := E.isLt; omega
      simp only [hsw, hz, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, ite_true, Nat.add_zero,
        m1_64, ones64, BitVec.and_allOnes, xsub_ones, Prod.mk.injEq, xor_xor_self]
      exact ⟨by bv_omega, by bv_omega⟩
    · simp only [hsw, decide_false, Bool.toNat_false, ite_false, o0_64, m0_64, xz64, sz64, az64, pz64]
      by_cases hz0 : G <<< (63 - j) = 0
      · have hz : 2 ^ 64 ≤ 2 ^ 64 - 1 - (G <<< (63 - j)).toNat + 1 := by rw [hz0]; decide
        simp only [hz0, hz, z64, decide_true, Bool.toNat_true, ite_true, show 2 ^ 64 - 1 + 1 = 2 ^ 64 from rfl, full64,
          az64, pz64, Nat.sub_zero, xor_xor_self, Prod.mk.injEq, and_true]
        exact ⟨rfl, trivial, by
          rw [show BitVec.ofNat 64 (2 ^ 64 - 1 + (decide (2 ^ 64 ≤ 2 ^ 64)).toNat) = 0 by decide, az64, pz64]⟩
      · have hz : ¬ 2 ^ 64 ≤ 2 ^ 64 - 1 - (G <<< (63 - j)).toNat + 1 := by
          have : (G <<< (63 - j)).toNat ≠ 0 := fun h => hz0 (BitVec.eq_of_toNat_eq h)
          omega
        simp only [hz0, hz, decide_false, Bool.toNat_false, ite_false, Nat.add_zero, ones64, BitVec.and_allOnes,
          xor_xor_self, Prod.mk.injEq, and_true]
        rfl

theorem gReg_cases (j : Nat) : gReg j = .r9 ∧ gReg (j + 1) = .r10 ∨ gReg j = .r10 ∧ gReg (j + 1) = .r9 := by
  unfold gReg
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · left; exact ⟨ite_eq_left h, ite_eq_right (by omega)⟩
  · right; exact ⟨ite_eq_right (by omega), ite_eq_left (by omega)⟩

/-- Steps `0 … n - 1`, the `g` row in `gReg n`. -/
theorem pstepsList_ok (s : State) (h12 : s.gpr .r12 = 0) : ∀ n ≤ 63,
    WP isa (.block ((List.range n).flatMap fun j => pstepCode j (gReg j) (gReg (j + 1)))) s fun s' =>
      (s'.gpr .r11, s'.gpr .r8, s'.gpr (gReg n)) = Divstep.psteps n (s.gpr .r11, s.gpr .r8, s.gpr .r9) ∧
        s'.mem = s.mem ∧ Kp pRegs s s'
  | 0, _ => WP.block_nil ⟨rfl, rfl, Kp.refl _ _⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (pstepsList_ok s h12 n (by omega)) fun s₁ ⟨e₁, m₁, k₁⟩ => ?_
    refine WP.mono (pstepCode_ok s₁ (j := n) (by omega) (gReg_cases n) (by rw [k₁.g]; exact h12))
      fun s₂ ⟨e₂, m₂, k₂⟩ => ⟨?_, m₂.trans m₁, k₁.trans k₂⟩
    rw [e₂, Divstep.psteps, ← e₁]

/-- A chunk's `n ≤ 15` steps, the `g` row back in `r9`. -/
theorem pstepsCode_ok (s : State) {n : Nat} (hn : n ≤ 15) (h12 : s.gpr .r12 = 0) :
    WP isa (.block (pstepsCode n)) s fun s' =>
      (s'.gpr .r11, s'.gpr .r8, s'.gpr .r9) = Divstep.psteps n (s.gpr .r11, s.gpr .r8, s.gpr .r9) ∧
        s'.mem = s.mem ∧ Kp pRegs s s' := by
  rw [pstepsCode, WP.block_append_iff]
  refine WP.mono (pstepsList_ok s h12 n (by omega)) fun s₁ ⟨e₁, m₁, k₁⟩ => ?_
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_eq_right (by omega)]
    obtain hg : gReg n = .r9 := ite_eq_left h
    rw [hg] at e₁
    exact WP.block_nil ⟨e₁, m₁, k₁⟩
  · rw [ite_eq_left h]
    obtain hg : gReg n = .r10 := ite_eq_right (by omega)
    rw [hg] at e₁
    refine wp_step exec_logic (WP.block_nil ⟨?_, m₁, k₁.trans (Kp.write _ _ (by decide))⟩)
    simp only [write_gpr, reduceCtorEq, ite_false, ite_true, BitVec.or_self]
    exact e₁

/-! ## A chunk's rows and matrix -/

open VG.Proof.Bignum.PPC64LE (Scr Keep WP.keep)
open VG.Proof.Mont (word off Outside wordsVal)
open VG.Proof.Weierstrass.PPC64LE (std0_ok)

theorem lo15 (x : BitVec 64) : (x <<< 49) >>> 49 = BitVec.ofNat 64 (x.toNat % 2 ^ 15) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- A row's start as an integer: the low 15 bits, plus `2^k`. -/
theorem row_int (x : BitVec 64) (k : Nat) :
    BitVec.ofNat 64 (x.toNat % 32768) + (1 : BitVec 64) <<< k =
      BitVec.ofInt 64 (((x.toNat % 32768 : Nat) : Int) + 2 ^ k) := by
  have e1 : (1 : BitVec 64) <<< k = BitVec.ofNat 64 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.one_mul]
  rw [e1, ← BitVec.ofNat_add, show ((x.toNat % 32768 : Nat) : Int) + 2 ^ k = ((x.toNat % 32768 + 2 ^ k : Nat) : Int)
    by push_cast; rfl, BitVec.ofInt_natCast]

/-! ### Loads and stores in symbolic execution

`ldw` and `stw` run a load or store at an offset of the working space by `simp`,
which discharges their hypotheses on the state reached through `ws_write`,
`ws_writeCarry`, `ws_store` and the reads of `r3`. -/

theorem ws_write {s : State} {base : Addr} {size : Nat} (d : Reg) (v : BitVec 64) :
    Ws (s.write d v) base size ↔ Ws s base size := ⟨fun h => h.of_wr rfl, fun h => h.of_wr rfl⟩
theorem ws_writeCarry {s : State} {base : Addr} {size : Nat} (d : Reg) (v : Nat) :
    Ws (s.writeCarry d v) base size ↔ Ws s base size := ⟨fun h => h.of_wr rfl, fun h => h.of_wr rfl⟩
theorem ws_store {s : State} {base : Addr} {size : Nat} (m : Mem) :
    Ws { s with mem := m } base size ↔ Ws s base size := ⟨fun h => h.of_wr rfl, fun h => h.of_wr rfl⟩

/-- The state with memory `m`, a store's, kept folded so that `simp` reads
through it with the lemmas below. -/
def wm (s : State) (m : Mem) : State := { s with mem := m }

@[simp] theorem gpr_wm (s : State) (m : Mem) : (wm s m).gpr = s.gpr := rfl
@[simp] theorem mem_wm (s : State) (m : Mem) : (wm s m).mem = m := rfl
@[simp] theorem wr_wm (s : State) (m : Mem) : (wm s m).wr = s.wr := rfl
@[simp] theorem rd_wm (s : State) (m : Mem) : (wm s m).rd = s.rd := rfl
@[simp] theorem sp_wm (s : State) (m : Mem) : (wm s m).sp = s.sp := rfl
@[simp] theorem lr_wm (s : State) (m : Mem) : (wm s m).lr = s.lr := rfl
@[simp] theorem ca_wm (s : State) (m : Mem) : (wm s m).ca = s.ca := rfl
theorem ws_wm {s : State} {base : Addr} {size : Nat} (m : Mem) :
    Ws (wm s m) base size ↔ Ws s base size := ⟨fun h => h.of_wr rfl, fun h => h.of_wr rfl⟩

theorem ldw {base : Addr} {size : Nat} {s : State} {t : Reg} {d : Nat} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hd4 : d % 4 = 0) (hd : d + 8 ≤ size) :
    exec (.load .d t .r3 d) s = some (s.write t (word s.mem base d)) :=
  ld0_ok hs h3 (by decide) hd4 hd

theorem stw {base : Addr} {size : Nat} {s : State} {t : Reg} {d : Nat} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hd4 : d % 4 = 0) (hd : d + 8 ≤ size) :
    exec (.store .d t .r3 d) s = some (wm s (s.mem.writeW (off base d) (s.gpr t))) :=
  std0_ok hs h3 (by decide) hd4 hd

/-- The lemmas that run loads and stores of the working space at `base`. -/
macro "wsrun" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  prun [Impl.Weierstrass.PPC64LE.wb, ws_write, ws_writeCarry, ws_wm, gpr_wm, mem_wm, wr_wm, rd_wm,
    sp_wm, lr_wm, ca_wm, $ls,*])

/-- The rows' start: `r8 = [t] mod 2^15 + 2^31`, `r9 = [t + 8] mod 2^15 + 2^47`, `r12 = 0`. -/
theorem pset_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {t : Nat} (ht : t + 16 ≤ size) (ht4 : t % 4 = 0) (htl : t + 8 < 2 ^ 15) :
    WP isa (.block (pset t)) s fun s' =>
      s'.gpr .r8 = BitVec.ofInt 64 ((((word s.mem base t).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 31) ∧
      s'.gpr .r9 = BitVec.ofInt 64 ((((word s.mem base (t + 8)).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 47) ∧
      s'.gpr .r12 = 0 ∧ s'.mem = s.mem ∧ Keep [.r0, .r8, .r9, .r12] s s' := by
  refine WP.mono (WP.keep [.r0, .r8, .r9, .r12] (Q := fun s' =>
    s'.gpr .r8 = BitVec.ofInt 64 ((((word s.mem base t).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 31) ∧
      s'.gpr .r9 = BitVec.ofInt 64 ((((word s.mem base (t + 8)).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 47) ∧
      s'.gpr .r12 = 0 ∧ s'.mem = s.mem) ?_ rfl) fun s' ⟨⟨a, b, c, d⟩, k⟩ => ⟨a, b, c, d, k⟩
  have l1 : t < 2 ^ 15 ∧ t % 4 = 0 := ⟨by omega, ht4⟩
  have l2 : t + 8 < 2 ^ 15 ∧ (t + 8) % 4 = 0 := ⟨htl, by omega⟩
  have d1 : t % 4 = 0 := ht4
  have d2 : (t + 8) % 4 = 0 := by omega
  have b1 : t + 8 ≤ size := by omega
  have b2 : t + 8 + 8 ≤ size := by omega
  wsrun [pset, ldw (base := base) (size := size), hs, h3, d1, d2, b1, b2, lo15, BitVec.zero_add]
  refine ⟨?_, ?_, rfl⟩
  · exact row_int _ 31
  · rw [show (1#64 <<< 31) <<< 16 = (1 : BitVec 64) <<< 47 by decide]; exact row_int _ 47

/-- The matrix from the rows: `u, v, q, r` into `r8`, `r4`, `r9`, `r6`. -/
theorem pext_ok (s : State) :
    WP isa (.block pext) s fun s' =>
      s'.gpr .r8 = Divstep.pextLo (s.gpr .r8) ∧ s'.gpr .r4 = Divstep.pextHi (s.gpr .r8) ∧
      s'.gpr .r9 = Divstep.pextLo (s.gpr .r9) ∧ s'.gpr .r6 = Divstep.pextHi (s.gpr .r9) ∧
      s'.mem = s.mem ∧ Keep [.r4, .r6, .r7, .r8, .r9] s s' := by
  refine WP.mono (WP.keep [.r4, .r6, .r7, .r8, .r9] (Q := fun s' =>
    s'.gpr .r8 = Divstep.pextLo (s.gpr .r8) ∧ s'.gpr .r4 = Divstep.pextHi (s.gpr .r8) ∧
      s'.gpr .r9 = Divstep.pextLo (s.gpr .r9) ∧ s'.gpr .r6 = Divstep.pextHi (s.gpr .r9) ∧
      s'.mem = s.mem) ?_ (by decide)) fun s' ⟨⟨a, b, c, d, e⟩, k⟩ => ⟨a, b, c, d, e, k⟩
  have hc : (((0x2000 : BitVec 16) ++ (0 : BitVec 16)).signExtend 64 ||| (0x2000 : BitVec 16).setWidth 64) <<< 32 |||
      (0x4000 : BitVec 16).setWidth 64 <<< 16 = Divstep.pextC := by decide
  prun [pext, exec_lis, exec_ori, exec_oris, hc, Divstep.pextLo, Divstep.pextHi]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## A chunk's low words and matrix -/

/-- A column of words times the chunk's matrix (`u, v, q, r` in `r8`, `r4`, `r9`,
`r6`), shifted right by `n`. -/
theorem plow_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {n t : Nat} (hn : n < 64) (ht4 : t % 4 = 0) (ht : t + 16 ≤ size) :
    WP isa (.block (plow n t)) s fun s' =>
      s'.mem = (s.mem.writeW (off base t)
          ((s.gpr .r8 * word s.mem base t + s.gpr .r4 * word s.mem base (t + 8)) >>> n)).writeW (off base (t + 8))
          ((s.gpr .r9 * word s.mem base t + s.gpr .r6 * word s.mem base (t + 8)) >>> n) ∧
        Keep [.r0, .r5, .r7, .r10] s s' := by
  refine WP.keep [.r0, .r5, .r7, .r10] ?_ rfl
  have d1 : t % 4 = 0 := ht4
  have d2 : (t + 8) % 4 = 0 := by omega
  have b1 : t + 8 ≤ size := by omega
  have b2 : t + 8 + 8 ≤ size := by omega
  wsrun [plow, pcolBy, ldw (base := base) (size := size), stw (base := base) (size := size), hs, 
    h3, d1, d2, b1, b2, hn]

/-- A column of the batch's matrix at `[x]`, `[y]` times the chunk's. -/
theorem pcol0_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {x y : Nat} (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hx : x + 8 ≤ size) (hy : y + 8 ≤ size) :
    WP isa (.block (pcolBy x y [])) s fun s' =>
      s'.mem = (s.mem.writeW (off base x)
          (s.gpr .r8 * word s.mem base x + s.gpr .r4 * word s.mem base y)).writeW (off base y)
          (s.gpr .r9 * word s.mem base x + s.gpr .r6 * word s.mem base y) ∧
        Keep [.r0, .r5, .r7, .r10] s s' := by
  refine WP.keep [.r0, .r5, .r7, .r10] ?_ rfl
  wsrun [pcolBy, ldw (base := base) (size := size), stw (base := base) (size := size), hs, 
    h3, hx4, hy4, hx, hy]

/-- The first chunk's matrix stored as the batch's. -/
theorem pfirst_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {m : Nat} (hm4 : m % 4 = 0) (hm : m + 32 ≤ size) :
    WP isa (.block (pfirst m)) s fun s' =>
      s'.mem = (((s.mem.writeW (off base m) (s.gpr .r8)).writeW (off base (m + 8)) (s.gpr .r4)).writeW
        (off base (m + 16)) (s.gpr .r9)).writeW (off base (m + 24)) (s.gpr .r6) ∧ Keep [] s s' := by
  refine WP.keep [] ?_ rfl
  have d1 : (m + 8) % 4 = 0 := by omega
  have d2 : (m + 16) % 4 = 0 := by omega
  have d3 : (m + 24) % 4 = 0 := by omega
  have b0 : m + 8 ≤ size := by omega
  have b1 : m + 8 + 8 ≤ size := by omega
  have b2 : m + 16 + 8 ≤ size := by omega
  have b3 : m + 24 + 8 ≤ size := by omega
  wsrun [pfirst, stw (base := base) (size := size), hs, h3, hm4, d1, d2, d3, b0, b1, b2, b3]

theorem _root_.VG.Proof.Mont.PPC64LE.Kp.keep {rs : List Reg} {s s' : State} (h : Kp rs s s') : Keep rs s s' := ⟨h.gpr, h.rd, h.wr, h.sp, h.lr⟩
theorem _root_.VG.Proof.Bignum.PPC64LE.Keep.kp {rs : List Reg} {s s' : State} (h : Keep rs s s') : Kp rs s s' := ⟨h.gpr, h.rd, h.wr, h.sp, h.lr⟩

/-- A word apart from one written. -/
theorem word_apart (m : Mem) (base : Addr) {d e : Nat} (v : BitVec 64) (h : d + 8 ≤ e ∨ e + 8 ≤ d)
    (hd : d + 8 ≤ 2 ^ 64) (he : e + 8 ≤ 2 ^ 64) : word (m.writeW (off base e) v) base d = word m base d :=
  (Proof.Mont.writeW_outside m base v he).word h hd

/-! ## A chunk -/

open VG.Proof.Divstep (MSt msteps)

/-- The registers a chunk writes. -/
abbrev chunkRegs : List Reg := [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]

/-- The state at a chunk's start for the batch's state `T` so far: `E = ~d` in
`r11`, the low words of `f` and `g` at `[t]`, `[t + 8]` modulo `2^K`, and (but
for the first chunk, whose `T` has the identity) the matrix at `[m]`. -/
structure ChunkAt (base : Addr) (t m K : Nat) (first : Bool) (T : MSt) (s : State) : Prop where
  d : s.gpr .r11 = ~~~BitVec.ofInt 64 T.d
  f : ((word s.mem base t).toNat : Int) % 2 ^ K = T.f % 2 ^ K
  g : ((word s.mem base (t + 8)).toNat : Int) % 2 ^ K = T.g % 2 ^ K
  id : first = true → T.u = 1 ∧ T.v = 0 ∧ T.q = 0 ∧ T.r = 1
  mat : first = false → word s.mem base m = BitVec.ofInt 64 T.u ∧ word s.mem base (m + 8) = BitVec.ofInt 64 T.v ∧
    word s.mem base (m + 16) = BitVec.ofInt 64 T.q ∧ word s.mem base (m + 24) = BitVec.ofInt 64 T.r

/-- A row's start is congruent to the low word modulo `2^n`, `n ≤ 15`. -/
theorem prow_mod {w : BitVec 64} {F : Int} {K n k : Nat} (hn : n ≤ 15) (hK : n ≤ K) (hk : 15 ≤ k)
    (h : (w.toNat : Int) % 2 ^ K = F % 2 ^ K) :
    (((w.toNat % 2 ^ 15 : Nat) : Int) + 2 ^ k) % 2 ^ n = F % 2 ^ n := by
  obtain d1 : (2 : Int) ^ n ∣ 2 ^ 15 := pow_dvd_pow 2 hn
  obtain d2 : (2 : Int) ^ n ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
  obtain d3 : (2 : Int) ^ n ∣ 2 ^ K := pow_dvd_pow 2 hK
  rw [Int.natCast_emod, Nat.cast_pow, Nat.cast_ofNat, Int.add_emod, Int.emod_eq_zero_of_dvd d2, add_zero,
    Int.emod_emod_of_dvd _ d1, Int.emod_emod, ← Int.emod_emod_of_dvd _ d3, h, Int.emod_emod_of_dvd _ d3]

/-- A chunk of `n` steps from the batch's state `T` so far: `T`'s `n` steps. -/
theorem pchunk_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {t m n K : Nat} {first last : Bool} (hn : 1 ≤ n ∧ n ≤ 15) (hK : n ≤ K ∧ K ≤ 64) (ht4 : t % 4 = 0)
    (hm4 : m % 4 = 0) (htm : t + 16 ≤ m) (hm : m + 32 ≤ size) {T : MSt} (hf : T.f % 2 = 1)
    (hd : |T.d| + 2 * n < 2 ^ 62) (hI : ChunkAt base t m K first T s) :
    WP isa (.block (pchunk t m n first last)) s fun s' =>
      s'.gpr .r11 = ~~~BitVec.ofInt 64 (msteps n T).d ∧
      word s'.mem base m = BitVec.ofInt 64 (msteps n T).u ∧ word s'.mem base (m + 8) = BitVec.ofInt 64 (msteps n T).v ∧
      word s'.mem base (m + 16) = BitVec.ofInt 64 (msteps n T).q ∧
      word s'.mem base (m + 24) = BitVec.ofInt 64 (msteps n T).r ∧
      (last = false → ((word s'.mem base t).toNat : Int) % 2 ^ (K - n) = (msteps n T).f % 2 ^ (K - n) ∧
        ((word s'.mem base (t + 8)).toNat : Int) % 2 ^ (K - n) = (msteps n T).g % 2 ^ (K - n)) ∧
      Keep chunkRegs s s' ∧ Outside base t (m + 32 - t) s.mem s'.mem := by
  have hsm := hs.small
  obtain hmat := Divstep.msteps_mat (d := T.d) (g := T.g) hf n
  obtain bnd := Divstep.msteps_bnd T.d T.f T.g n
  obtain lo := Divstep.msteps_lo T.d T.f T.g n
  obtain hrel := Divstep.psteps_rel (d := T.d) (f := T.f) (g := T.g)
    (P := (((word s.mem base t).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 31)
    (Q := (((word s.mem base (t + 8)).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 47) (n := n) (by omega) hf hd
    (prow_mod hn.2 hK.1 (by norm_num) hI.f) (prow_mod hn.2 hK.1 (by norm_num) hI.g) n le_rfl
  rw [Divstep.msteps_gen n T]
  simp only
  set mm := msteps n (MSt.init T.d T.f T.g) with hmm
  simp only [pchunk, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (pset_ok hs h3 (t := t) (by omega) ht4 (by omega)) fun s₁ ⟨r8₁, r9₁, r12₁, mem₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pstepsCode_ok s₁ hn.2 r12₁) fun s₂ ⟨e₂, mem₂, k₂⟩ => ?_
  rw [r8₁, r9₁, k₁.gpr .r11 (by decide), hI.d, hrel] at e₂
  simp only [Prod.mk.injEq] at e₂
  obtain ⟨d₂, f₂, g₂⟩ := e₂
  rw [WP.block_append_iff]
  refine WP.mono (pext_ok s₂) fun s₃ ⟨u₃, v₃, q₃, r₃, mem₃, k₃⟩ => ?_
  obtain p15 : (2 : Int) ^ n ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) hn.2
  obtain ha : (word s.mem base t).toNat % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by norm_num)
  obtain hb : (word s.mem base (t + 8)).toNat % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by norm_num)
  obtain ⟨eu, ev⟩ := Divstep.pext_rel ha hb (u := mm.u) (v := mm.v) (by linarith [lo.1]) (by linarith [lo.2.1])
    (by linarith [bnd.1])
  obtain ⟨eq, er⟩ := Divstep.pext_rel ha hb (u := mm.q) (v := mm.r) (by linarith [lo.2.2.1])
    (by linarith [lo.2.2.2.1]) (by linarith [bnd.2])
  rw [f₂, eu] at u₃
  rw [f₂, ev] at v₃
  rw [g₂, eq] at q₃
  rw [g₂, er] at r₃
  obtain hs₃ : Ws s₃ base size := (k₃.kp.ws (k₂.ws (k₁.kp.ws hs)))
  obtain h3₃ : s₃.gpr .r3 = off base 0 := by rw [k₃.gpr .r3 (by decide), k₂.gpr .r3 (by decide), k₁.gpr .r3 (by decide), h3]
  obtain memS₃ : s₃.mem = s.mem := by rw [mem₃, mem₂, mem₁]
  obtain k13 : Keep chunkRegs s s₃ := ((k₁.mono (by decide)).trans' (k₂.keep.mono (by decide))).trans' (k₃.mono (by decide))
  have uR : s₃.gpr .r8 = BitVec.ofInt 64 mm.u := u₃
  have vR : s₃.gpr .r4 = BitVec.ofInt 64 mm.v := v₃
  have qR : s₃.gpr .r9 = BitVec.ofInt 64 mm.q := q₃
  have rR : s₃.gpr .r6 = BitVec.ofInt 64 mm.r := r₃
  have r11₃ : s₃.gpr .r11 = ~~~BitVec.ofInt 64 mm.d := by rw [k₃.gpr .r11 (by decide), d₂]
  clear u₃ v₃ q₃ r₃ d₂ f₂ g₂ hrel
  obtain ow : ∀ (mem : Mem) (e : Nat) (v : BitVec 64), t ≤ e → e + 8 ≤ m + 32 →
      Outside base t (m + 32 - t) mem (mem.writeW (off base e) v) := fun mem e v h1 h2 =>
    (Proof.Mont.writeW_outside mem base v (by omega)).mono h1 (by omega)
  obtain ap : ∀ (mem : Mem) (d e : Nat) (v : BitVec 64), d + 8 ≤ e ∨ e + 8 ≤ d → d + 8 ≤ size → e + 8 ≤ size →
      word (mem.writeW (off base e) v) base d = word mem base d := fun mem d e v h hd he =>
    word_apart mem base v h (by omega) (by omega)
  rw [WP.block_append_iff]
  obtain hlow : WP isa (.block (if last = true then [] else plow n t)) s₃ fun s₄ =>
      (∀ r ∈ [Reg.r3, .r4, .r6, .r8, .r9, .r11], s₄.gpr r = s₃.gpr r) ∧
      (last = false → ((word s₄.mem base t).toNat : Int) % 2 ^ (K - n) = mm.f % 2 ^ (K - n) ∧
        ((word s₄.mem base (t + 8)).toNat : Int) % 2 ^ (K - n) = mm.g % 2 ^ (K - n)) ∧
      (∀ d, d + 8 ≤ t ∨ t + 16 ≤ d → d + 8 ≤ size → word s₄.mem base d = word s₃.mem base d) ∧
      Outside base t (m + 32 - t) s₃.mem s₄.mem ∧ Keep [.r0, .r5, .r7, .r10] s₃ s₄ := by
    cases last
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine WP.mono (plow_ok hs₃ h3₃ (n := n) (by omega) ht4 (by omega)) fun s₄ ⟨m₄, k₄⟩ =>
        ⟨fun r hr => k₄.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h | h | h | h <;> subst h <;> decide), fun _ => ⟨?_, ?_⟩, fun d hd hds => ?_, ?_, k₄⟩
      · rw [m₄, ap _ _ _ _ (by omega) (by omega) (by omega), Proof.Mont.word_writeW_self, memS₃, uR, vR,
          BitVec.mul_comm, BitVec.mul_comm (BitVec.ofInt 64 mm.v)]
        exact Divstep.low_upd hK.2 hK.1 hI.f hI.g hmat.1
      · rw [m₄, Proof.Mont.word_writeW_self, memS₃, qR, rR, BitVec.mul_comm, BitVec.mul_comm (BitVec.ofInt 64 mm.r)]
        exact Divstep.low_upd hK.2 hK.1 hI.f hI.g hmat.2
      · rw [m₄, ap _ _ _ _ (by omega) (by omega) (by omega), ap _ _ _ _ (by omega) (by omega) (by omega)]
      · rw [m₄]; exact (ow _ t _ le_rfl (by omega)).trans (ow _ (t + 8) _ (by omega) (by omega))
    · simp only [↓reduceIte]
      exact WP.block_nil ⟨fun _ _ => rfl, fun h => absurd h (by decide), fun _ _ _ => rfl, Outside.refl _ _ _ _,
        Keep.refl _ _⟩
  refine WP.mono hlow fun s₄ ⟨R₄, w₄, a₄, o₄, k₄⟩ => ?_
  obtain hs₄ : Ws s₄ base size := k₄.kp.ws hs₃
  obtain h3₄ : s₄.gpr .r3 = off base 0 := by rw [R₄ .r3 (by simp), h3₃]
  obtain k14 : Keep chunkRegs s s₄ := k13.trans' (k₄.mono (by decide))
  obtain mw : ∀ i < 4, word s₄.mem base (m + 8 * i) = word s.mem base (m + 8 * i) := fun i hi => by
    rw [a₄ _ (by omega) (by omega), memS₃]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨M0, M1, M2, M3⟩ := hI.mat rfl
    rw [pcomp, WP.block_append_iff]
    refine WP.mono (pcol0_ok hs₄ h3₄ (x := m) (y := m + 16) hm4 (by omega) (by omega) (by omega))
      fun s₅ ⟨m₅, k₅⟩ => ?_
    refine WP.mono (pcol0_ok (k₅.kp.ws hs₄) (by rw [k₅.gpr .r3 (by decide), h3₄]) (x := m + 8) (y := m + 24)
      (by omega) (by omega) (by omega) hm) fun s₆ ⟨m₆, k₆⟩ => ?_
    have g5 : ∀ r ∈ [Reg.r4, .r6, .r8, .r9, .r11], s₅.gpr r = s₃.gpr r := by
      intro r hr
      have h1 : r ∉ [Reg.r0, .r5, .r7, .r10] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h <;> subst h <;> decide
      have h2 : r ∈ [Reg.r3, .r4, .r6, .r8, .r9, .r11] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h | h <;> subst h <;> decide
      rw [k₅.gpr r h1, R₄ r h2]
    have g4 : ∀ r ∈ [Reg.r4, .r6, .r8, .r9], s₄.gpr r = s₃.gpr r := by
      intro r hr
      have h2 : r ∈ [Reg.r3, .r4, .r6, .r8, .r9, .r11] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h <;> subst h <;> decide
      exact R₄ r h2
    have W0 : word s₄.mem base m = BitVec.ofInt 64 T.u := by
      rw [show m = m + 8 * 0 from rfl, mw 0 (by omega)]; exact M0
    have W1 : word s₄.mem base (m + 8) = BitVec.ofInt 64 T.v := by
      rw [show m + 8 = m + 8 * 1 from rfl, mw 1 (by omega)]; exact M1
    have W2 : word s₄.mem base (m + 16) = BitVec.ofInt 64 T.q := by
      rw [show m + 16 = m + 8 * 2 from rfl, mw 2 (by omega)]; exact M2
    have W3 : word s₄.mem base (m + 24) = BitVec.ofInt 64 T.r := by
      rw [show m + 24 = m + 8 * 3 from rfl, mw 3 (by omega)]; exact M3
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => ?_, k14.trans' ((k₅.mono (by decide)).trans' (k₆.mono (by decide))), ?_⟩
    · rw [k₆.gpr .r11 (by decide), g5 .r11 (by simp), r11₃]
    all_goals try (rw [m₆, m₅]; simp (disch := omega) only [ap, Proof.Mont.word_writeW_self])
    · rw [g4 .r8 (by simp), g4 .r4 (by simp), uR, vR, W0, W2, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add]
    · rw [g5 .r8 (by simp), g5 .r4 (by simp), uR, vR, W1, W3, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add]
    · rw [g4 .r9 (by simp), g4 .r6 (by simp), qR, rR, W0, W2, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add]
    · rw [g5 .r9 (by simp), g5 .r6 (by simp), qR, rR, W1, W3, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add]
    · exact w₄ h
    · rw [← memS₃]
      exact (((o₄.trans (ow _ m _ (by omega) (by omega))).trans (ow _ (m + 16) _ (by omega) (by omega))).trans
        (ow _ (m + 8) _ (by omega) (by omega))).trans (ow _ (m + 24) _ (by omega) (by omega))
  · simp only [↓reduceIte]
    obtain ⟨i1, i2, i3, i4⟩ := hI.id rfl
    refine WP.mono (pfirst_ok hs₄ h3₄ hm4 hm) fun s₅ ⟨m₅, k₅⟩ =>
      ⟨?_, ?_, ?_, ?_, ?_, fun h => ?_, k14.trans' (k₅.mono (by decide)), ?_⟩
    · rw [k₅.gpr .r11 (by decide), R₄ .r11 (by simp), r11₃]
    all_goals try (rw [m₅]; simp (disch := omega) only [ap, Proof.Mont.word_writeW_self])
    · rw [R₄ .r8 (by simp), uR, i1, i3]; congr 1; ring
    · rw [R₄ .r4 (by simp), vR, i2, i4]; congr 1; ring
    · rw [R₄ .r9 (by simp), qR, i1, i3]; congr 1; ring
    · rw [R₄ .r6 (by simp), rR, i2, i4]; congr 1; ring
    · exact w₄ h
    · rw [m₅, ← memS₃]
      exact (((o₄.trans (ow _ m _ (by omega) (by omega))).trans (ow _ (m + 8) _ (by omega) (by omega))).trans
        (ow _ (m + 16) _ (by omega) (by omega))).trans (ow _ (m + 24) _ (by omega) (by omega))

end VG.Proof.Weierstrass.PPC64LE
