module

public import VerifiedGarbage.Spec.SlhDsa
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Arm.Steps
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Bytes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7: the blocks of the code above `thash4`

The steps of the ARMv7 instructions the SLH-DSA code uses that
`Proof/Framework/Arm/Steps.lean` lacks, in its style (`Upd`, `Mupd`, `Fl`),
and the blocks of `Impl/SlhDsa/Arm/Layout.lean` the functions are built
from: the constants and address arithmetic (`movI`, `lea`, `addI`, `subsI`,
`subChunks`), the multiplication by `n` (`mulN`) and the mask of a
comparison (`maskZero`), which write registers alone; the saved registers
(`saveRegsAt`, `restoreRegsAt`); and the blocks that write memory, as the
bytes they write and the range they change (`Frame`): a field of an address
(`setField`, `setFieldR`: its value's four bytes big-endian, `toByte`), a
copy of words (`copyWords`), zeros (`zeroWords`), and the masked copies of
the captures (`selWord`, `xorWord`). As AArch64's
(`Proof/SlhDsa/AArch64/Blocks.lean`).

Registers are 32 bits, and a load or store `[b, #d]` accesses
`State.addr (b + d)`: the lemmas state their addresses as `at' (s.gpr b) d`
(64-bit, `State.addr b + d`), with a hypothesis that `b + d` does not wrap.
Every block here keeps `sp`, `rd`, `wr`, `syms` and the flags Z and C
(`Keep`), but `subsI`, which sets the flags.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Blocks

open VG VG.Arm VG.Arm.Steps
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm
open VG.Proof.SlhDsa.Arm (at')

/-! ## Instructions -/

/-- What every block here keeps. -/
structure Keep (s s' : State) : Prop where
  sp : s'.sp = s.sp
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  z : s'.z = s.z
  c : s'.c = s.c

theorem Keep.refl (s : State) : Keep s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {s₁ s₂ s₃ : State} (h₁ : Keep s₁ s₂) (h₂ : Keep s₂ s₃) : Keep s₁ s₃ :=
  ⟨h₂.sp.trans h₁.sp, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.syms.trans h₁.syms, h₂.z.trans h₁.z,
    h₂.c.trans h₁.c⟩

theorem upd_keep {s s' : State} {d : Reg} {v : BitVec 32} (h : Upd s s' d v) : Keep s s' :=
  ⟨h.sp, h.rd, h.wr, h.syms, h.z, h.c⟩

theorem mupd_keep {s s' : State} {m : Mem} (h : Mupd s s' m) : Keep s s' :=
  ⟨h.sp, h.rd, h.wr, h.syms, h.z, h.c⟩

theorem upd_self (s : State) (d : Reg) : Upd s s d (s.gpr d) :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem upd_congr {s s' : State} {d : Reg} {v w : BitVec 32} (h : Upd s s' d v) (e : v = w) : Upd s s' d w :=
  e ▸ h

/-- Two writes of the same register. -/
theorem upd_trans {s s₁ s₂ : State} {d : Reg} {v₁ v₂ : BitVec 32} (h₁ : Upd s s₁ d v₁) (h₂ : Upd s₁ s₂ d v₂) :
    Upd s s₂ d v₂ :=
  ⟨h₂.gpr, fun r h => (h₂.other r h).trans (h₁.other r h), h₂.sp.trans h₁.sp, h₂.mem.trans h₁.mem,
    h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.syms.trans h₁.syms, h₂.z.trans h₁.z, h₂.c.trans h₁.c⟩

/-- `s'` is `s` with register `d` set to `v`, and `t` maybe changed. -/
structure Upd2 (s s' : State) (d t : Reg) (v : BitVec 32) : Prop where
  gpr : s'.gpr d = v
  other : ∀ r, r ≠ d → r ≠ t → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  keep : Keep s s'

theorem upd_upd2 {s s' : State} {d : Reg} {v : BitVec 32} (t : Reg) (h : Upd s s' d v) : Upd2 s s' d t v :=
  ⟨h.gpr, fun r h' _ => h.other r h', h.mem, (upd_keep h)⟩

/-- The value of a data-processing instruction (as `exec` computes it). -/
def dpAp : DpOp → BitVec 32 → BitVec 32 → BitVec 32
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .and, x, y => x &&& y
  | .orr, x, y => x ||| y
  | .eor, x, y => x ^^^ y
  | .bic, x, y => x &&& ~~~y

theorem eval_imm {s : State} {v : BitVec 32} (h : encodable v = true) : (Op2.imm v).eval s = some v := by
  simp only [Op2.eval, h, ↓reduceIte]

theorem eval_reg (s : State) (r : Reg) : (Op2.reg r).eval s = some (s.gpr r) := rfl

theorem eval_lsl {s : State} {r : Reg} {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) :
    (Op2.shifted r .lsl k).eval s = some (s.gpr r <<< k) := by
  simp only [Op2.eval, hk, and_self, ↓reduceIte]

theorem eval_lsr {s : State} {r : Reg} {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) :
    (Op2.shifted r .lsr k).eval s = some (s.gpr r >>> k) := by
  simp only [Op2.eval, hk, and_self, ↓reduceIte]

theorem eval_ror {s : State} {r : Reg} {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) :
    (Op2.shifted r .ror k).eval s = some ((s.gpr r).rotateRight k) := by
  simp only [Op2.eval, hk, and_self, ↓reduceIte]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `mov d, op2`. -/
theorem wp_mov {d : Reg} {op2 : Op2} {y : BitVec 32} (h : op2.eval s = some y)
    (k : ∀ s', Upd s s' d y → WP isa (.block is) s' Q) : WP isa (.block (.mov d op2 :: is)) s Q :=
  WP.cons (s' := s.setReg d y) (by simp only [reduceExec, h, Option.map_some]) (k _ (Upd.setReg _ _ _))

/-- `mvn d, op2`. -/
theorem wp_mvn {d : Reg} {op2 : Op2} {y : BitVec 32} (h : op2.eval s = some y)
    (k : ∀ s', Upd s s' d (~~~y) → WP isa (.block is) s' Q) : WP isa (.block (.mvn d op2 :: is)) s Q :=
  WP.cons (s' := s.setReg d (~~~y)) (by simp only [reduceExec, h, Option.map_some]) (k _ (Upd.setReg _ _ _))

/-- `add`/`sub`/`and`/`orr`/`eor`/`bic d, n, op2`. -/
theorem wp_dp {op : DpOp} {d n : Reg} {op2 : Op2} {y : BitVec 32} (h : op2.eval s = some y)
    (k : ∀ s', Upd s s' d (dpAp op (s.gpr n) y) → WP isa (.block is) s' Q) :
    WP isa (.block (.dp op d n op2 :: is)) s Q :=
  WP.cons (s' := s.setReg d (dpAp op (s.gpr n) y))
    (by cases op <;> simp only [reduceExec, h, Option.map_some, dpAp]) (k _ (Upd.setReg _ _ _))

/-- `subs d, n, op2`. -/
theorem wp_subs {d n : Reg} {op2 : Op2} {y : BitVec 32} (h : op2.eval s = some y)
    (k : ∀ s', UpdF s s' d (s.gpr n - y) (s.gpr n) y → WP isa (.block is) s' Q) :
    WP isa (.block (.subs d n op2 :: is)) s Q :=
  WP.cons (s' := (subFlags s (s.gpr n) y).setReg d (s.gpr n - y)) (by simp only [reduceExec, h, Option.map_some])
    (k _ ⟨RegUpd.gpr_setReg_self _ _ _, fun _ h => RegUpd.gpr_setReg_of_ne _ _ h,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)

/-- `cmp n, op2`. -/
theorem wp_cmp {n : Reg} {op2 : Op2} {y : BitVec 32} (h : op2.eval s = some y)
    (k : ∀ s', s'.gpr = s.gpr → Fl s s' (s.gpr n) y → WP isa (.block is) s' Q) :
    WP isa (.block (.cmp n op2 :: is)) s Q :=
  WP.cons (s' := subFlags s (s.gpr n) y) (by simp only [reduceExec, h, Option.map_some])
    (k _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `movw d, #imm`. -/
theorem wp_movw {d : Reg} {imm : BitVec 16} (k : ∀ s', Upd s s' d (imm.setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movw d imm :: is)) s Q :=
  WP.cons rfl (k _ (Upd.setReg _ _ _))

/-- `movt d, #imm`. -/
theorem wp_movt {d : Reg} {imm : BitVec 16}
    (k : ∀ s', Upd s s' d (imm ++ (s.gpr d).extractLsb' 0 16 : BitVec 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movt d imm :: is)) s Q :=
  WP.cons rfl (k _ (Upd.setReg _ _ _))

/-- `rev d, m`. -/
theorem wp_rev {d m : Reg} (k : ∀ s', Upd s s' d (rev (s.gpr m)) → WP isa (.block is) s' Q) :
    WP isa (.block (.rev d m :: is)) s Q :=
  WP.cons rfl (k _ (Upd.setReg _ _ _))

/-- `ldrb t, [n, #off]`, zero-extended. -/
theorem wp_ldrb {t n : Reg} {off : Nat} {a : Addr} (ho : off < 4096)
    (ha : State.addr (s.gpr n + BitVec.ofNat 32 off) = a) (hin : InRegions (s.rd ++ s.wr) a 1)
    (k : ∀ s', Upd s s' t ((s.mem a).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.ldrb t n off :: is)) s Q := by
  subst ha
  exact WP.cons (by simp only [reduceExec, ho, ↓reduceIte, State.load8, hin, Option.map_some])
    (k _ (Upd.setReg _ _ _))

/-- `strb t, [n, #off]`. -/
theorem wp_strb {t n : Reg} {off : Nat} {a : Addr} (ho : off < 4096)
    (ha : State.addr (s.gpr n + BitVec.ofNat 32 off) = a) (hout : InRegions s.wr a 1)
    (k : ∀ s', Mupd s s' (s.mem.writeW a ((s.gpr t).setWidth 8)) → WP isa (.block is) s' Q) :
    WP isa (.block (.strb t n off :: is)) s Q := by
  subst ha
  exact WP.cons (s' := { s with mem := s.mem.writeW _ ((s.gpr t).setWidth 8) })
    (by simp only [reduceExec, ho, ↓reduceIte, State.store8, hout]) (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `ldr t, [n, #off]`, at `at' (s.gpr n) off`. -/
theorem wp_ldr' {t n : Reg} {off : Nat} (ho : off < 4096) (hf : (s.gpr n).toNat + off < 2 ^ 32)
    (hin : InRegions (s.rd ++ s.wr) (at' (s.gpr n) off) 4)
    (k : ∀ s', Upd s s' t (s.mem.readW (at' (s.gpr n) off) 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.ldr t n off :: is)) s Q :=
  wp_ldr ho (addr_add hf) hin k

/-- `str t, [n, #off]`, at `at' (s.gpr n) off`. -/
theorem wp_str' {t n : Reg} {off : Nat} (ho : off < 4096) (hf : (s.gpr n).toNat + off < 2 ^ 32)
    (hout : InRegions s.wr (at' (s.gpr n) off) 4)
    (k : ∀ s', Mupd s s' (s.mem.writeW (at' (s.gpr n) off) (s.gpr t)) → WP isa (.block is) s' Q) :
    WP isa (.block (.str t n off :: is)) s Q :=
  wp_str ho (addr_add hf) hout k

end

/-! ## Constants and address arithmetic -/

variable {is : List Instr} {s : State} {Q : State → Prop}

theorem lo16_eq {v : Nat} (h : v / 65536 % 65536 = 0) :
    ((BitVec.ofNat 32 v).extractLsb' 0 16).setWidth 32 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

/-- `movI d v`: `d ← v` (modulo `2³²`), whichever instructions it takes. -/
theorem movI_ok {d : Reg} {v : Nat} (k : ∀ s', Upd s s' d (BitVec.ofNat 32 v) → WP isa (.block is) s' Q) :
    WP isa (.block (movI d v ++ is)) s Q := by
  simp only [movI]
  split
  · rename_i h
    rw [List.singleton_append]
    exact wp_mov (eval_imm h) k
  · split
    · rename_i h
      rw [List.singleton_append]
      exact wp_mvn (eval_imm h) fun s' u => k s' (upd_congr u BitVec.not_not)
    · rw [List.cons_append]
      refine wp_movw fun s₁ u₁ => ?_
      split
      · rename_i h
        rw [List.nil_append]
        exact k s₁ (upd_congr u₁ (lo16_eq h))
      · rw [List.singleton_append]
        refine wp_movt fun s₂ u₂ => k s₂ (upd_congr (upd_trans u₁ u₂) ?_)
        rw [u₁.gpr]
        exact movw_movt _

/-- `lea d b off`: `d ← b + off`. -/
theorem lea_ok {d b : Reg} {off : Nat} (hdb : d ≠ b ∨ encodable (BitVec.ofNat 32 off) = true)
    (k : ∀ s', Upd s s' d (s.gpr b + BitVec.ofNat 32 off) → WP isa (.block is) s' Q) :
    WP isa (.block (lea d b off ++ is)) s Q := by
  simp only [lea]
  split
  · rename_i h
    subst h
    rw [List.singleton_append]
    exact wp_mov (eval_reg s b) fun s' u => k s' (upd_congr u (BitVec.add_zero _).symm)
  · split
    · rename_i h
      rw [List.singleton_append]
      exact wp_dp (op := .add) (eval_imm h) k
    · rename_i h
      have hne : d ≠ b := hdb.resolve_right h
      rw [List.append_assoc, List.singleton_append]
      refine movI_ok fun s₁ u₁ => wp_dp (op := .add) (eval_reg _ _) fun s₂ u₂ => k s₂ (upd_congr (upd_trans u₁ u₂) ?_)
      simp only [dpAp, u₁.gpr, u₁.other _ hne.symm]

/-- `addI d v tmp`: `d ← d + v`, through `tmp ≠ d`. -/
theorem addI_ok {d tmp : Reg} (hdt : d ≠ tmp) {v : Nat}
    (k : ∀ s', Upd2 s s' d tmp (s.gpr d + BitVec.ofNat 32 v) → WP isa (.block is) s' Q) :
    WP isa (.block (addI d v tmp ++ is)) s Q := by
  simp only [addI]
  split
  · rename_i h
    rw [List.singleton_append]
    exact wp_dp (op := .add) (eval_imm h) fun s' u => k s' (upd_upd2 tmp u)
  · rw [List.append_assoc, List.singleton_append]
    refine movI_ok fun s₁ u₁ => wp_dp (op := .add) (eval_reg _ _) fun s₂ u₂ => k s₂ ⟨?_, ?_, ?_, ?_⟩
    · rw [u₂.gpr]; simp only [dpAp, u₁.gpr, u₁.other _ hdt]
    · intro r h₁ h₂; rw [u₂.other _ h₁, u₁.other _ h₂]
    · rw [u₂.mem, u₁.mem]
    · exact (upd_keep u₁).trans (upd_keep u₂)

/-- What `subs` (or `subsI`) does: `d ← x - y`, `t` maybe changed, and the
flags of `x - y`. -/
structure SubsPost (s s' : State) (d t : Reg) (x y : BitVec 32) : Prop where
  gpr : s'.gpr d = x - y
  other : ∀ r, r ≠ d → r ≠ t → s'.gpr r = s.gpr r
  fl : Fl s s' x y

/-- `subsI d n v tmp`: `d ← n - v` and the flags of `n - v` (Z: `n = v`),
through `tmp ≠ n`. -/
theorem subsI_ok {d n tmp : Reg} (hnt : n ≠ tmp) {v : Nat}
    (k : ∀ s', SubsPost s s' d tmp (s.gpr n) (BitVec.ofNat 32 v) → WP isa (.block is) s' Q) :
    WP isa (.block (subsI d n v tmp ++ is)) s Q := by
  simp only [subsI]
  split
  · rename_i h
    rw [List.singleton_append]
    exact wp_subs (eval_imm h) fun s' u => k s' ⟨u.gpr, fun r h _ => u.other r h, u.fl⟩
  · rw [List.append_assoc, List.singleton_append]
    refine movI_ok fun s₁ u₁ => wp_subs (eval_reg _ _) fun s₂ u₂ => k s₂ ?_
    rw [u₁.gpr, u₁.other _ hnt] at u₂
    exact ⟨u₂.gpr, fun r h₁ h₂ => by rw [u₂.other _ h₁, u₁.other _ h₂],
      ⟨u₂.fl.sp.trans u₁.sp, u₂.fl.mem.trans u₁.mem, u₂.fl.rd.trans u₁.rd, u₂.fl.wr.trans u₁.wr,
        u₂.fl.syms.trans u₁.syms, u₂.fl.z, u₂.fl.c⟩⟩

/-- The Z flag of a subtraction: whether the operands are equal. -/
theorem sub_beq_zero (x y : BitVec 32) : (x - y == 0) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0 := fun e => h (by
      have := BitVec.sub_add_cancel x y
      rw [e] at this; simpa using this.symm)
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

/-- `c·2^sh` is an encodable immediate, for `c < 256`, `sh` even. -/
theorem encodable_chunk {c sh : Nat} (hc : c < 256) (hs : sh % 2 = 0) (h : c * 2 ^ sh < 2 ^ 32) :
    encodable (BitVec.ofNat 32 (c * 2 ^ sh)) = true := by
  unfold encodable
  rw [List.any_eq_true]
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · exact ⟨0, by decide, by rw [Nat.zero_mul]; decide⟩
  have hsh : sh < 32 := by
    refine Nat.lt_of_not_le fun hle => ?_
    have : 2 ^ 32 ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) hle
    have : 2 ^ sh ≤ c * 2 ^ sh := Nat.le_mul_of_pos_left _ hc0
    omega_using [h, this, ‹2 ^ 32 ≤ 2 ^ sh›]
  have hx : (BitVec.ofNat 32 (c * 2 ^ sh)).toNat = c * 2 ^ sh := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hp : 0 < 2 ^ sh := Nat.two_pow_pos _
  rcases Nat.eq_zero_or_pos sh with rfl | hs0
  · refine ⟨0, by decide, decide_eq_true ?_⟩
    rw [BitVec.toNat_rotateLeft_eq_add, hx]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by omega_using [h]), Nat.add_zero, Nat.mod_eq_of_lt (by omega_using [h])]
    exact hc
  · refine ⟨(32 - sh) / 2, List.mem_range.mpr (by omega_using [hsh, hs0]), decide_eq_true ?_⟩
    rw [BitVec.toNat_rotateLeft_eq_add, hx, show 2 * ((32 - sh) / 2) % 32 = 32 - sh by omega_using [hsh, hs0, hs],
      show 32 - (32 - sh) = sh by omega_using [hsh], Nat.mul_div_cancel _ hp, Nat.mul_assoc, ← Nat.pow_add,
      show sh + (32 - sh) = 32 by omega_using [hsh], Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega_using [hc])]
    exact hc

theorem subChunks_go_ok {d : Reg} : ∀ (fuel v sh : Nat), v * 2 ^ sh < 2 ^ 32 → 32 ≤ 2 * fuel + sh → sh % 2 = 0 →
    ∀ {s : State} {is : List Instr} {Q : State → Prop},
      (∀ s', Upd s s' d (s.gpr d - BitVec.ofNat 32 (v * 2 ^ sh)) → WP isa (.block is) s' Q) →
      WP isa (.block (subChunks.go d v sh fuel ++ is)) s Q
  | 0, v, sh, hv, hf, _, s, is, Q, k => by
    have : v = 0 := by
      rcases Nat.eq_zero_or_pos v with h | h
      · exact h
      · have : 2 ^ 32 ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) (by omega_using [hf])
        have : 2 ^ sh ≤ v * 2 ^ sh := Nat.le_mul_of_pos_left _ h
        omega_using [hv, this, ‹2 ^ 32 ≤ 2 ^ sh›]
    subst this
    rw [subChunks.go, List.nil_append]
    exact k s (upd_congr (upd_self s d) (by rw [Nat.zero_mul]; exact (BitVec.sub_zero _).symm))
  | fuel + 1, v, sh, hv, hf, hs, s, is, Q, k => by
    rw [subChunks.go]
    split
    · rename_i h
      subst h
      rw [List.nil_append]
      exact k s (upd_congr (upd_self s d) (by rw [Nat.zero_mul]; exact (BitVec.sub_zero _).symm))
    · split
      · rename_i _ h4
        have e : v / 4 * 2 ^ (sh + 2) = v * 2 ^ sh := by
          rw [Nat.pow_add, ← Nat.mul_comm (2 ^ 2), ← Nat.mul_assoc, Nat.mul_comm (v / 4),
            show 2 ^ 2 = 4 from rfl, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)]
        refine subChunks_go_ok fuel (v / 4) (sh + 2) (by rw [e]; exact hv) (by omega_using [hf])
          (by omega_using [hs]) fun s' u => k s' ?_
        rwa [e] at u
      · rename_i _ h4
        have e : v * 2 ^ sh = v % 256 * 2 ^ sh + v / 256 * 2 ^ (sh + 8) := by
          rw [Nat.pow_add, show 2 ^ 8 = 256 from rfl, Nat.mul_comm (2 ^ sh) 256, ← Nat.mul_assoc,
            ← Nat.add_mul, Nat.mod_add_div' v 256]
        have hle : v / 256 * 2 ^ (sh + 8) ≤ v * 2 ^ sh := by rw [e]; exact Nat.le_add_left _ _
        have hle' : v % 256 * 2 ^ sh ≤ v * 2 ^ sh := by rw [e]; exact Nat.le_add_right _ _
        rw [List.cons_append]
        refine wp_dp (op := .sub) (eval_imm (encodable_chunk (Nat.mod_lt _ (by decide)) hs (by omega_using [hv, hle'])))
          fun s₁ u₁ => subChunks_go_ok fuel (v / 256) (sh + 8) (by omega_using [hv, hle]) (by omega_using [hf])
            (by omega_using [hs]) fun s₂ u₂ => k s₂ (upd_congr (upd_trans u₁ u₂) ?_)
        rw [u₁.gpr]
        simp only [dpAp]
        rw [BitVec.sub_sub, ← BitVec.ofNat_add, ← e]

/-- `subChunks d v`: `d ← d - v`, for `v < 2³²`. -/
theorem subChunks_ok {d : Reg} {v : Nat} (hv : v < 2 ^ 32)
    (k : ∀ s', Upd s s' d (s.gpr d - BitVec.ofNat 32 v) → WP isa (.block is) s' Q) :
    WP isa (.block (subChunks d v ++ is)) s Q :=
  subChunks_go_ok 16 v 0 (by rw [Nat.pow_zero, Nat.mul_one]; exact hv) (by omega_using []) rfl
    fun s' u => k s' (by rwa [Nat.pow_zero, Nat.mul_one] at u)

/-! ## The multiplication by `n` and the mask of a comparison -/

theorem shl_val (x : BitVec 32) (k : Nat) : x <<< k = BitVec.ofNat 32 (x.toNat * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

/-- `mulN n r`: `r ← r·n` (modulo `2³²`), for `n` 16, 24 or 32. -/
theorem mulN_ok {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) {r : Reg}
    (k : ∀ s', Upd s s' r (BitVec.ofNat 32 ((s.gpr r).toNat * n)) → WP isa (.block is) s' Q) :
    WP isa (.block (mulN n r ++ is)) s Q := by
  rcases hn with rfl | rfl | rfl
  · simp only [mulN, Nat.reduceEqDiff, ↓reduceIte, List.singleton_append]
    exact wp_mov (eval_lsl (by decide)) fun s' u => k s' (upd_congr u (by rw [shl_val]))
  · simp only [mulN, ↓reduceIte, List.cons_append, List.nil_append]
    refine wp_dp (op := .add) (eval_lsl (by decide)) fun s₁ u₁ =>
      wp_mov (eval_lsl (by decide)) fun s₂ u₂ => k s₂ (upd_congr (upd_trans u₁ u₂) ?_)
    rw [u₁.gpr]
    simp only [dpAp, shl_val]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  · simp only [mulN, Nat.reduceEqDiff, ↓reduceIte, List.singleton_append]
    exact wp_mov (eval_lsl (by decide)) fun s' u => k s' (upd_congr u (by rw [shl_val]))

/-- `-((x - 1) ≫ 31)`, as `maskZero` computes it: all ones if `x` is 0, and 0
if it is positive and below `2³¹`. -/
theorem mask_zero {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ~~~(((x - 1) >>> 31) - 1) = if x = 0 then BitVec.allOnes 32 else 0 := by
  by_cases h : x = 0
  · subst h; decide
  · simp only [h, ↓reduceIte]
    have h1 : (1 : BitVec 32) ≤ x := by
      rw [BitVec.le_def]
      have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      show 1 ≤ _; omega_using [this]
    have hs : (x - 1) >>> 31 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le h1, Nat.shiftRight_eq_div_pow]
      show _ = 0
      exact Nat.div_eq_of_lt (by have : (1 : BitVec 32).toNat = 1 := rfl; omega_using [hx, this])
    rw [hs]; decide

/-- `maskZero r`: `r ←` all ones if `r` is 0, and 0 if it is positive and
below `2³¹`. -/
theorem maskZero_ok {r : Reg} (hr : (s.gpr r).toNat < 2 ^ 31)
    (k : ∀ s', Upd s s' r (if s.gpr r = 0 then BitVec.allOnes 32 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (maskZero r ++ is)) s Q := by
  simp only [maskZero, List.cons_append, List.nil_append]
  refine wp_dp (op := .sub) (eval_imm (by decide)) fun s₁ u₁ => wp_mov (eval_lsr (by decide)) fun s₂ u₂ =>
    wp_dp (op := .sub) (eval_imm (by decide)) fun s₃ u₃ => wp_mvn (eval_reg _ _) fun s₄ u₄ =>
      k s₄ (upd_congr (upd_trans (upd_trans (upd_trans u₁ u₂) u₃) u₄) ?_)
  rw [u₃.gpr, u₂.gpr, u₁.gpr]
  exact mask_zero hr

/-! ## Bytes of memory -/

theorem bytesAt_ext {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m' (a' + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bytesAt m' a' n = bytesAt m a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- Bytes a frame does not meet are unchanged. -/
theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 2 ^ 64) : bytesAt m' a n = bytesAt m a n :=
  bytesAt_ext fun _ hi => hf.bytes (R := ⟨a, n⟩) hd hn hi

theorem ofNat_add' (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- An offset of an offset. -/
theorem at'_add (x : BitVec 32) (d e : Nat) : at' x (d + e) = at' x d + BitVec.ofNat 64 e :=
  (ofNat_add' _ d e).symm

/-- The address of `[b, #o]`, when `b + o` does not wrap. -/
theorem addr_at' {x : BitVec 32} {o : Nat} (h : x.toNat + o < 2 ^ 32) :
    State.addr (x + BitVec.ofNat 32 o) = at' x o := addr_add h

/-- The four bytes of a 32-bit write. -/
theorem bytesAt_writeW32 (m : Mem) (a : Addr) (v : BitVec 32) :
    bytesAt (m.writeW a v) a 4 = (List.range 4).map fun d => v.extractLsb' (8 * d) 8 := by
  simp only [bytesAt]
  exact List.map_congr_left fun d hd => st_byte m a v (List.mem_range.mp hd)

/-- A write's frame. -/
theorem frame_write (m : Mem) (a : Addr) {n : Nat} (v : BitVec (8 * n)) (hn : n < 2 ^ 64) :
    Frame [⟨a, n⟩] m (m.write a n v) :=
  (Frame.refl _ _).write (List.mem_singleton_self _) _ (by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_using [hn])

theorem frame_writeW32 (m : Mem) (a : Addr) (v : BitVec 32) : Frame [⟨a, 4⟩] m (m.writeW a v) :=
  frame_write m a (n := 4) v (by decide)

/-- The bytes of `N` zero words. -/
theorem bytes_of_words {m : Mem} {P : Addr} {N : Nat} (h : ∀ j < N, m.readW (P + BitVec.ofNat 64 (4 * j)) 32 = 0)
    {q : Nat} (hq : q < 4 * N) : m (P + BitVec.ofNat 64 q) = 0 := by
  rw [show P + BitVec.ofNat 64 q = P + BitVec.ofNat 64 (4 * (q / 4)) + BitVec.ofNat 64 (q % 4) by
      rw [ofNat_add']; congr 2; omega,
    Mem.readW_byte m _ (Nat.mod_lt _ (by decide)), h _ (by omega)]
  simp

/-- A range at an offset of a range a region contains. -/
theorem contains_off {r : Region} {a : Addr} {n k l : Nat} (h : r.Contains a n) (hk : k + l ≤ n) :
    r.Contains (a + BitVec.ofNat 64 k) l := by
  unfold Region.Contains at h ⊢
  have e : a + BitVec.ofNat 64 k - r.base = (a - r.base) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  rw [e, BitVec.toNat_add]
  have h₁ := Nat.mod_le ((a - r.base).toNat + (BitVec.ofNat 64 k).toNat) (2 ^ 64)
  have h₂ : (BitVec.ofNat 64 k).toNat ≤ k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  omega

theorem inRegions_off {rs : List Region} {a : Addr} {n k l : Nat} (h : InRegions rs a n) (hk : k + l ≤ n) :
    InRegions rs (a + BitVec.ofNat 64 k) l := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, hr, contains_off hc hk⟩

/-- A word at an offset of a range the regions permit. -/
theorem inRegions_at' {rs : List Region} {x : BitVec 32} {d n k l : Nat} (h : InRegions rs (at' x d) n)
    (hk : k + l ≤ n) : InRegions rs (at' x (d + k)) l := by
  rw [at'_add]; exact inRegions_off h hk

theorem inRegions_wr {s : State} {a : Addr} {n : Nat} (h : InRegions s.wr a n) : InRegions (s.rd ++ s.wr) a n := by
  obtain ⟨r, hr, c⟩ := h; exact ⟨r, List.mem_append_right _ hr, c⟩

/-! ## Fields of an address -/

/-- Byte `d` of `rev x` is byte `3 - d` of `x`. -/
theorem rev_byte (x : BitVec 32) {d : Nat} (hd : d < 4) :
    (rev x).extractLsb' (8 * d) 8 = x.extractLsb' (8 * (3 - d)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  exact rev_bit x hd hj

/-- Byte `d` of a 32-bit value, as `toByte` writes byte `3 - d` of it. -/
theorem toByte4_getElem (x : BitVec 32) {d : Nat} (hd : d < 4) :
    (Spec.SlhDsa.toByte x.toNat 4)[d]'(by simp [Spec.SlhDsa.toByte, hd]) = x.extractLsb' (8 * (3 - d)) 8 := by
  simp only [Spec.SlhDsa.toByte, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ (4 - 1 - d) = 2 ^ (8 * (3 - d)) by rw [Nat.pow_mul]]

/-- The bytes of `rev x` little-endian are `x`'s big-endian. -/
theorem rev_bytes (x : BitVec 32) :
    ((List.range 4).map fun d => (rev x).extractLsb' (8 * d) 8) = Spec.SlhDsa.toByte x.toNat 4 := by
  apply List.ext_getElem (by simp [Spec.SlhDsa.toByte])
  intro d h₁ _
  simp only [List.length_map, List.length_range] at h₁
  rw [List.getElem_map, List.getElem_range, rev_byte _ h₁, toByte4_getElem _ h₁]

theorem bswap_split {v : Nat} (hv : v < 2 ^ 32) : ∃ b₀ b₁ b₂ b₃ : Nat, b₀ < 256 ∧ b₁ < 256 ∧ b₂ < 256 ∧ b₃ < 256 ∧
    v = b₀ + 256 * b₁ + 65536 * b₂ + 16777216 * b₃ ∧ bswap32 v = 16777216 * b₀ + 65536 * b₁ + 256 * b₂ + b₃ :=
  ⟨v % 256, v / 256 % 256, v / 65536 % 256, v / 16777216 % 256, by omega_using [], by omega_using [],
    by omega_using [], by omega_using [], by omega_using [hv], by unfold bswap32; omega_using []⟩

/-- The bytes of `bswap32 v` little-endian are `v`'s big-endian. -/
theorem bswap_bytes {v : Nat} (hv : v < 2 ^ 32) :
    ((List.range 4).map fun d => (BitVec.ofNat 32 (bswap32 v)).extractLsb' (8 * d) 8) = Spec.SlhDsa.toByte v 4 := by
  obtain ⟨b₀, b₁, b₂, b₃, h₀, h₁, h₂, h₃, rfl, e⟩ := bswap_split hv
  have hX : 16777216 * b₀ + 65536 * b₁ + 256 * b₂ + b₃ < 2 ^ 32 := by omega_using [h₀, h₁, h₂, h₃]
  rw [e]
  simp only [Spec.SlhDsa.toByte, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hX] <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
  · exact (Eq.trans (b := b₃) (by omega_using [h₀, h₁, h₂, h₃]) (by omega_using [h₀, h₁, h₂, h₃]))
  · exact (Eq.trans (b := b₂) (by omega_using [h₀, h₁, h₂, h₃]) (by omega_using [h₀, h₁, h₂, h₃]))
  · exact (Eq.trans (b := b₁) (by omega_using [h₀, h₁, h₂, h₃]) (by omega_using [h₀, h₁, h₂, h₃]))
  · exact (Eq.trans (b := b₀) (by omega_using [h₀, h₁, h₂, h₃]) (by omega_using [h₀, h₁, h₂, h₃]))

/-- What a store of a field (as `setField` and `setFieldR` make it) does. -/
structure FieldPost (s s' : State) (a : Addr) (v : Nat) : Prop where
  gpr : ∀ r, r ≠ .r12 → s'.gpr r = s.gpr r
  keep : Keep s s'
  bytes : bytesAt s'.mem a 4 = Spec.SlhDsa.toByte v 4
  frame : Frame [⟨a, 4⟩] s.mem s'.mem

/-- `setFieldR b d r`: the field at `b + d` set to the register `r`. -/
theorem setFieldR_ok {b r : Reg} (hb : b ≠ .r12) {d : Nat} (hd : d < 4096)
    (hf : (s.gpr b).toNat + d + 4 ≤ 2 ^ 32) (hin : InRegions s.wr (at' (s.gpr b) d) 4)
    (k : ∀ s', FieldPost s s' (at' (s.gpr b) d) (s.gpr r).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (setFieldR b d r ++ is)) s Q := by
  simp only [setFieldR, List.cons_append, List.nil_append]
  refine wp_rev fun s₁ u₁ => ?_
  rw [← u₁.other _ hb] at hf hin k
  refine wp_str' hd (by omega_using [hf]) (by rw [u₁.wr]; exact hin) fun s₂ u₂ => k s₂
    ⟨fun g h => by rw [u₂.gpr, u₁.other _ h], (upd_keep u₁).trans (mupd_keep u₂), ?_, ?_⟩
  · rw [u₂.mem, u₁.gpr, u₁.mem, bytesAt_writeW32, rev_bytes]
  · rw [u₂.mem, u₁.mem]; exact frame_writeW32 _ _ _

/-- `setField b d v`: the field at `b + d` set to `v`. -/
theorem setField_ok {b : Reg} (hb : b ≠ .r12) {d v : Nat} (hd : d < 4096) (hv : v < 2 ^ 32)
    (hf : (s.gpr b).toNat + d + 4 ≤ 2 ^ 32) (hin : InRegions s.wr (at' (s.gpr b) d) 4)
    (k : ∀ s', FieldPost s s' (at' (s.gpr b) d) v → WP isa (.block is) s' Q) :
    WP isa (.block (setField b d v ++ is)) s Q := by
  simp only [setField, List.append_assoc, List.cons_append, List.nil_append]
  refine movI_ok fun s₁ u₁ => ?_
  rw [← u₁.other _ hb] at hf hin k
  refine wp_str' hd (by omega_using [hf]) (by rw [u₁.wr]; exact hin) fun s₂ u₂ => k s₂
    ⟨fun g h => by rw [u₂.gpr, u₁.other _ h], (upd_keep u₁).trans (mupd_keep u₂), ?_, ?_⟩
  · rw [u₂.mem, u₁.gpr, u₁.mem, bytesAt_writeW32, bswap_bytes hv]
  · rw [u₂.mem, u₁.mem]; exact frame_writeW32 _ _ _

/-! ## Blocks over `List.range` -/

/-- Blocks over `List.range`, one at a time. -/
theorem wp_range_flatMap {f : Nat → List Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State}, P 0 s → (∀ j < K, ∀ t, P j t → WP isa (.block (f j)) t (P (j + 1))) →
      WP isa (.block ((List.range K).flatMap f)) s (P K)
  | 0, _, h0, _ => WP.block_nil h0
  | K + 1, _, h0, hs => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WP.block_append (WP.mono (wp_range_flatMap K h0 fun j hj => hs j (by omega_using [hj]))
      fun t ht => hs K (by omega_using []) t ht)

/-! ## Words of memory -/

/-- What a block that writes the `len` bytes at `a`, byte `q` to `f q`, does:
it writes no register but `r12` and `t`, keeps `sp`, `rd`, `wr`, `syms` and
the flags (`Keep`), and changes memory only there. -/
structure WordsPost (s s' : State) (t : Reg) (a : Addr) (len : Nat) (f : Nat → Byte) : Prop where
  gpr : ∀ r, r ≠ .r12 → r ≠ t → s'.gpr r = s.gpr r
  keep : Keep s s'
  bytes : ∀ q < len, s'.mem (a + BitVec.ofNat 64 q) = f q
  frame : Frame [⟨a, len⟩] s.mem s'.mem

/-- A copy of `len` bytes from `src` to `dst`, through `r12`. -/
abbrev CopyPost (s s' : State) (dst src : Addr) (len : Nat) : Prop :=
  WordsPost s s' .r12 dst len fun q => s.mem (src + BitVec.ofNat 64 q)

/-- Zeros at `len` bytes from `dst`, through `r12`. -/
abbrev ZeroPost (s s' : State) (dst : Addr) (len : Nat) : Prop :=
  WordsPost s s' .r12 dst len fun _ => 0

/-- The masked select of `len` bytes from `src` into `dst`, through `t` and
`r12`: the bytes of `src` if `b`, and `dst`'s own otherwise. -/
abbrev SelPost (s s' : State) (t : Reg) (b : Bool) (dst src : Addr) (len : Nat) : Prop :=
  WordsPost s s' t dst len fun q =>
    if b then s.mem (src + BitVec.ofNat 64 q) else s.mem (dst + BitVec.ofNat 64 q)

/-- The masked xor of `len` bytes of `src` into `dst`, through `t` and
`r12`: `dst ⊕ src` if `b`, and `dst` otherwise. -/
abbrev XorPost (s s' : State) (t : Reg) (b : Bool) (dst src : Addr) (len : Nat) : Prop :=
  WordsPost s s' t dst len fun q =>
    if b then s.mem (dst + BitVec.ofNat 64 q) ^^^ s.mem (src + BitVec.ofNat 64 q) else s.mem (dst + BitVec.ofNat 64 q)

theorem WordsPost.refl (s : State) (t : Reg) (a : Addr) (f : Nat → Byte) : WordsPost s s t a 0 f :=
  ⟨fun _ _ _ => rfl, Keep.refl s, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩

theorem WordsPost.congr {s s' : State} {t : Reg} {a : Addr} {len : Nat} {f g : Nat → Byte}
    (h : WordsPost s s' t a len f) (e : ∀ q < len, f q = g q) : WordsPost s s' t a len g :=
  ⟨h.gpr, h.keep, fun q hq => (h.bytes q hq).trans (e q hq), h.frame⟩

/-- The bytes `[0, a)`, then `[a, a + c)`. -/
theorem WordsPost.trans {s s₁ s₂ : State} {t : Reg} {D : Addr} {a c : Nat} {f : Nat → Byte}
    (h₁ : WordsPost s s₁ t D a f) (h₂ : WordsPost s₁ s₂ t (D + BitVec.ofNat 64 a) c fun q => f (a + q))
    (hac : a + c ≤ 2 ^ 64) : WordsPost s s₂ t D (a + c) f := by
  refine ⟨fun r h h' => by rw [h₂.gpr r h h', h₁.gpr r h h'], h₁.keep.trans h₂.keep, fun q hq => ?_, ?_⟩
  · by_cases cq : q < a
    · rw [h₂.frame.bytes (R := ⟨D, a⟩) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.base_disjoint D (Nat.le_refl a) hac) (by show a ≤ 2 ^ 64; omega_using [hac]) cq,
        h₁.bytes q cq]
    · have e : D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 a + BitVec.ofNat 64 (q - a) := by
        rw [ofNat_add', Nat.add_sub_cancel' (by omega_using [cq])]
      rw [e, h₂.bytes _ (by omega_using [hq, cq]), Nat.add_sub_cancel' (by omega_using [cq])]
  · refine (h₁.frame.sub fun r hr => ?_).trans (h₂.frame.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (Nat.le_add_right a c)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base D (Nat.le_refl _)⟩

/-- A write of a register the post allows, before. -/
theorem WordsPost.of_upd {s s₀ s' : State} {d t : Reg} {v : BitVec 32} {a : Addr} {len : Nat} {f : Nat → Byte}
    (u : Upd s s₀ d v) (hd : d = .r12 ∨ d = t) (h : WordsPost s₀ s' t a len f) : WordsPost s s' t a len f := by
  refine ⟨fun r h₁ h₂ => by rw [h.gpr r h₁ h₂, u.other r (by rcases hd with rfl | rfl <;> with_reducible assumption)],
    (upd_keep u).trans h.keep, h.bytes, ?_⟩
  rw [← u.mem]; exact h.frame

/-- Bytes the block has not reached yet are unchanged: those of a range
disjoint from what it writes. -/
theorem WordsPost.mem_out {s u : State} {t : Reg} {D B : Addr} {a L : Nat} {f : Nat → Byte}
    (h : WordsPost s u t D a f) (hdis : Region.Disjoint ⟨D, L⟩ ⟨B, L⟩) (ha : a ≤ L) (hL : L ≤ 2 ^ 64)
    {q : Nat} (hq : q < L) : u.mem (B + BitVec.ofNat 64 q) = s.mem (B + BitVec.ofNat 64 q) :=
  h.frame.bytes (R := ⟨B, L⟩) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hdis.symm.sub_right (Region.sub_prefix ha)) hL hq

/-- … and those after it. -/
theorem WordsPost.mem_above {s u : State} {t : Reg} {D : Addr} {a c : Nat} {f : Nat → Byte}
    (h : WordsPost s u t D a f) (hac : a + c ≤ 2 ^ 64) {q : Nat} (hq : q < c) :
    u.mem (D + BitVec.ofNat 64 a + BitVec.ofNat 64 q) = s.mem (D + BitVec.ofNat 64 a + BitVec.ofNat 64 q) :=
  h.frame.bytes (R := ⟨D + BitVec.ofNat 64 a, c⟩) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint_base D (Nat.le_refl a) hac) (by show c ≤ 2 ^ 64; omega_using [hac]) hq

/-- Blocks that each write the next four bytes, `F` from `D`, keeping an
invariant `I`. -/
theorem words_ok {f : Nat → List Instr} {t : Reg} {D : Addr} {F : Nat → Byte} {I : State → Prop} (W : Nat)
    (hW : 4 * W ≤ 2 ^ 64) (h0 : I s)
    (step : ∀ j < W, ∀ u, WordsPost s u t D (4 * j) F → I u →
      WP isa (.block (f j)) u
        (fun u' => WordsPost u u' t (D + BitVec.ofNat 64 (4 * j)) 4 (fun q => F (4 * j + q)) ∧ I u')) :
    WP isa (.block ((List.range W).flatMap f)) s (fun s' => WordsPost s s' t D (4 * W) F ∧ I s') := by
  refine WP.mono (wp_range_flatMap (P := fun j u => j ≤ W → WordsPost s u t D (4 * j) F ∧ I u) W
    (fun _ => ⟨WordsPost.refl s t D F, h0⟩) fun j hj u hu => ?_) fun u h => h (Nat.le_refl _)
  obtain ⟨c, hi⟩ := hu (by omega_using [hj])
  refine WP.mono (step j hj u c hi) fun u' h' _ => ⟨?_, h'.2⟩
  have := c.trans h'.1 (by omega_using [hW, hj])
  rwa [show 4 * j + 4 = 4 * (j + 1) by omega_using []] at this

/-! ## Copies and zeros -/

/-- A word through `r12`. -/
theorem copy4_ok {t sr : Reg} (ht : t ≠ .r12) {e₁ e₂ : Nat} (h₁ : e₁ < 4096) (h₂ : e₂ < 4096)
    (hf₁ : (s.gpr sr).toNat + e₁ < 2 ^ 32) (hf₂ : (s.gpr t).toNat + e₂ < 2 ^ 32)
    (hsrc : InRegions (s.rd ++ s.wr) (at' (s.gpr sr) e₁) 4) (hdst : InRegions s.wr (at' (s.gpr t) e₂) 4) :
    WP isa (.block [.ldr .r12 sr e₁, .str .r12 t e₂]) s
      (fun s' => CopyPost s s' (at' (s.gpr t) e₂) (at' (s.gpr sr) e₁) 4) := by
  refine wp_ldr' h₁ hf₁ hsrc fun s₁ u₁ => ?_
  have e : s₁.gpr t = s.gpr t := u₁.other _ ht
  refine wp_str' h₂ (by rw [e]; exact hf₂) (by rw [u₁.wr, e]; exact hdst) fun s₂ u₂ => WP.block_nil ?_
  refine ⟨fun r h _ => by rw [u₂.gpr, u₁.other _ h], (upd_keep u₁).trans (mupd_keep u₂), fun q hq => ?_, ?_⟩
  · rw [u₂.mem, e, u₁.gpr, u₁.mem, st_byte _ _ _ hq, ← Mem.readW_byte _ _ hq]
  · rw [u₂.mem, e, u₁.mem]; exact frame_writeW32 _ _ _

/-- `copyWords t d₂ sr d₁ w`: the `4 w` bytes at `sr + d₁` copied to `t + d₂`,
ranges that do not overlap. -/
theorem copyWords_ok {t sr : Reg} (ht : t ≠ .r12) (hs : sr ≠ .r12) {d₁ d₂ w : Nat}
    (ho₁ : d₁ + 4 * w ≤ 4096) (ho₂ : d₂ + 4 * w ≤ 4096)
    (hf₁ : (s.gpr sr).toNat + d₁ + 4 * w ≤ 2 ^ 32) (hf₂ : (s.gpr t).toNat + d₂ + 4 * w ≤ 2 ^ 32)
    (hsrc : InRegions (s.rd ++ s.wr) (at' (s.gpr sr) d₁) (4 * w))
    (hdst : InRegions s.wr (at' (s.gpr t) d₂) (4 * w))
    (hdis : Region.Disjoint ⟨at' (s.gpr t) d₂, 4 * w⟩ ⟨at' (s.gpr sr) d₁, 4 * w⟩) :
    WP isa (.block (copyWords t d₂ sr d₁ w)) s
      (fun s' => CopyPost s s' (at' (s.gpr t) d₂) (at' (s.gpr sr) d₁) (4 * w)) := by
  refine WP.mono (words_ok (I := fun _ => True) w (by omega_using [ho₁]) trivial fun j hj u c _ => ?_)
    fun _ h => h.1
  have ut : u.gpr t = s.gpr t := c.gpr t ht ht
  have us : u.gpr sr = s.gpr sr := c.gpr sr hs hs
  refine WP.mono (copy4_ok (s := u) (e₁ := d₁ + 4 * j) (e₂ := d₂ + 4 * j) ht (by omega_using [ho₁, hj])
    (by omega_using [ho₂, hj]) (by rw [us]; omega_using [hf₁, hj]) (by rw [ut]; omega_using [hf₂, hj])
    (by rw [us, c.keep.rd, c.keep.wr]; exact inRegions_at' hsrc (by omega_using [hj]))
    (by rw [ut, c.keep.wr]; exact inRegions_at' hdst (by omega_using [hj]))) fun u' c' => ⟨?_, trivial⟩
  rw [ut, us, at'_add, at'_add] at c'
  refine c'.congr fun q hq => ?_
  rw [ofNat_add']
  exact c.mem_out hdis (by omega_using [hj]) (by omega_using [ho₁]) (by omega_using [hq, hj])

/-- `zeroWords t d w`: zeros at the `4 w` bytes from `t + d`. -/
theorem zeroWords_ok {t : Reg} (ht : t ≠ .r12) {d w : Nat} (ho : d + 4 * w ≤ 4096)
    (hf : (s.gpr t).toNat + d + 4 * w ≤ 2 ^ 32) (hdst : InRegions s.wr (at' (s.gpr t) d) (4 * w)) :
    WP isa (.block (zeroWords t d w)) s (fun s' => ZeroPost s s' (at' (s.gpr t) d) (4 * w)) := by
  simp only [zeroWords]
  refine wp_mov (eval_imm (by decide)) fun s₀ u₀ => ?_
  have e : s₀.gpr t = s.gpr t := u₀.other _ ht
  rw [← e] at hf hdst ⊢
  rw [← u₀.wr] at hdst
  rw [List.map_eq_flatMap]
  refine WP.mono (words_ok (I := fun u => u.gpr .r12 = 0) w (by omega_using [ho]) u₀.gpr
    fun j hj u c hz => ?_) fun _ h => WordsPost.of_upd u₀ (.inl rfl) h.1
  have ut : u.gpr t = s₀.gpr t := c.gpr t ht ht
  refine wp_str' (by omega_using [ho, hj]) (by rw [ut]; omega_using [hf, hj])
    (by rw [ut, c.keep.wr]; exact inRegions_at' hdst (by omega_using [hj])) fun u' m => WP.block_nil ⟨?_, ?_⟩
  · refine ⟨fun r _ _ => by rw [m.gpr], mupd_keep m, fun q hq => ?_, ?_⟩
    · rw [m.mem, ut, hz, at'_add, st_byte _ _ _ hq, BitVec.ofNat_eq_ofNat, BitVec.extractLsb'_zero]; rfl
    · rw [m.mem, ut, at'_add]; exact frame_writeW32 _ _ _
  · rw [m.gpr]; exact hz

/-! ## Masked copies -/

/-- One word of the masked select (WOTS⁺'s capture of a chain's value):
`x ← x ⊕ ((y ⊕ x) ∧ m)` for the word `x` at `[dst, #o₂]` and `y` at
`[src, #o₁]`, with the mask in `m`, through `tx` and `r12`. -/
def selWord (dst src tx m : Reg) (o₁ o₂ : Nat) : List Instr :=
  [.ldr tx dst o₂, .ldr .r12 src o₁, .dp .eor .r12 .r12 (.reg tx), .dp .and .r12 .r12 (.reg m),
    .dp .eor tx tx (.reg .r12), .str tx dst o₂]

/-- One word of the masked xor (FORS's capture of a private key value, and
`levels`' scan for the sibling): `x ← x ⊕ (y ∧ m)` for the word `x` at
`[dst, #o₂]` and `y` at `[src, #o₁]`, with the mask in `m`, through `ty` and
`r12`. -/
def xorWord (dst src ty m : Reg) (o₁ o₂ : Nat) : List Instr :=
  [.ldr ty src o₁, .dp .and ty ty (.reg m), .ldr .r12 dst o₂, .dp .eor .r12 .r12 (.reg ty), .str .r12 dst o₂]

/-- The mask selects. -/
theorem sel32 (b : Bool) (x y : BitVec 32) :
    x ^^^ ((y ^^^ x) &&& (if b then BitVec.allOnes 32 else 0)) = if b then y else x := by
  cases b
  · simp
  · simp only [ite_true, BitVec.and_allOnes]
    rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The mask chooses whether to xor. -/
theorem xor32 (b : Bool) (x y : BitVec 32) :
    x ^^^ (y &&& (if b then BitVec.allOnes 32 else 0)) = if b then x ^^^ y else x := by
  cases b
  · simp
  · simp only [ite_true, BitVec.and_allOnes]

/-- A byte of a value the mask chose. -/
theorem byte_ite (b : Bool) (m : Mem) (a a' : Addr) {q : Nat} (hq : q < 4) :
    (if b then m.readW a 32 else m.readW a' 32).extractLsb' (8 * q) 8 =
      if b then m (a + BitVec.ofNat 64 q) else m (a' + BitVec.ofNat 64 q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ← Mem.readW_byte _ _ hq]

theorem byte_xor_ite (b : Bool) (m : Mem) (a a' : Addr) {q : Nat} (hq : q < 4) :
    (if b then m.readW a' 32 ^^^ m.readW a 32 else m.readW a' 32).extractLsb' (8 * q) 8 =
      if b then m (a' + BitVec.ofNat 64 q) ^^^ m (a + BitVec.ofNat 64 q) else m (a' + BitVec.ofNat 64 q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.extractLsb'_xor, ← Mem.readW_byte _ _ hq]

/-- One word of the masked select. -/
theorem selWord_ok {dst src tx m : Reg}
    (hr : tx ≠ .r12 ∧ dst ≠ tx ∧ dst ≠ .r12 ∧ src ≠ tx ∧ m ≠ tx ∧ m ≠ .r12) {b : Bool}
    (hm : s.gpr m = if b then BitVec.allOnes 32 else 0) {o₁ o₂ : Nat} (h₁ : o₁ < 4096) (h₂ : o₂ < 4096)
    (hf₁ : (s.gpr src).toNat + o₁ < 2 ^ 32) (hf₂ : (s.gpr dst).toNat + o₂ < 2 ^ 32)
    (hsrc : InRegions (s.rd ++ s.wr) (at' (s.gpr src) o₁) 4) (hdst : InRegions s.wr (at' (s.gpr dst) o₂) 4) :
    WP isa (.block (selWord dst src tx m o₁ o₂)) s
      (fun s' => SelPost s s' tx b (at' (s.gpr dst) o₂) (at' (s.gpr src) o₁) 4) := by
  obtain ⟨htx, hdt, hd12, hst, hmt, hm12⟩ := hr
  simp only [selWord]
  refine wp_ldr' h₂ hf₂ (inRegions_wr hdst) fun s₁ u₁ => ?_
  have e₁ : s₁.gpr src = s.gpr src := u₁.other _ hst
  refine wp_ldr' h₁ (by rw [e₁]; exact hf₁) (by rw [e₁, u₁.rd, u₁.wr]; exact hsrc) fun s₂ u₂ => ?_
  refine wp_dp (eval_reg _ _) fun s₃ u₃ => wp_dp (eval_reg _ _) fun s₄ u₄ => wp_dp (eval_reg _ _) fun s₅ u₅ => ?_
  have ed : s₅.gpr dst = s.gpr dst := by
    rw [u₅.other _ hdt, u₄.other _ hd12, u₃.other _ hd12, u₂.other _ hd12, u₁.other _ hdt]
  have hm₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hv : s₅.gpr tx = if b then s.mem.readW (at' (s.gpr src) o₁) 32 else s.mem.readW (at' (s.gpr dst) o₂) 32 := by
    have a₂ : s₂.gpr tx = s.mem.readW (at' (s.gpr dst) o₂) 32 := by rw [u₂.other _ htx, u₁.gpr]
    have a₁₂ : s₂.gpr .r12 = s.mem.readW (at' (s.gpr src) o₁) 32 := by rw [u₂.gpr, e₁, u₁.mem]
    have am : s₃.gpr m = s.gpr m := by rw [u₃.other _ hm12, u₂.other _ hm12, u₁.other _ hmt]
    rw [u₅.gpr, u₄.other _ htx, u₃.other _ htx, u₄.gpr, u₃.gpr, am, hm, a₂, a₁₂]
    exact sel32 b _ _
  refine wp_str' h₂ (by rw [ed]; exact hf₂) (by rw [ed, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hdst)
    fun s₆ u₆ => WP.block_nil ?_
  refine ⟨fun r h h' => by
      rw [u₆.gpr, u₅.other _ h', u₄.other _ h, u₃.other _ h, u₂.other _ h, u₁.other _ h'],
    (upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans ((upd_keep u₄).trans
      ((upd_keep u₅).trans (mupd_keep u₆))))), fun q hq => ?_, ?_⟩
  · rw [u₆.mem, ed, hm₅, hv, st_byte _ _ _ hq, byte_ite b _ _ _ hq]
  · rw [u₆.mem, ed, hm₅]; exact frame_writeW32 _ _ _

/-- One word of the masked xor. -/
theorem xorWord_ok {dst src ty m : Reg}
    (hr : ty ≠ .r12 ∧ dst ≠ ty ∧ dst ≠ .r12 ∧ m ≠ ty) {b : Bool}
    (hm : s.gpr m = if b then BitVec.allOnes 32 else 0) {o₁ o₂ : Nat} (h₁ : o₁ < 4096) (h₂ : o₂ < 4096)
    (hf₁ : (s.gpr src).toNat + o₁ < 2 ^ 32) (hf₂ : (s.gpr dst).toNat + o₂ < 2 ^ 32)
    (hsrc : InRegions (s.rd ++ s.wr) (at' (s.gpr src) o₁) 4) (hdst : InRegions s.wr (at' (s.gpr dst) o₂) 4) :
    WP isa (.block (xorWord dst src ty m o₁ o₂)) s
      (fun s' => XorPost s s' ty b (at' (s.gpr dst) o₂) (at' (s.gpr src) o₁) 4) := by
  obtain ⟨hty, hdt, hd12, hmt⟩ := hr
  simp only [xorWord]
  refine wp_ldr' h₁ hf₁ hsrc fun s₁ u₁ => ?_
  refine wp_dp (eval_reg _ _) fun s₂ u₂ => ?_
  have e₂ : s₂.gpr dst = s.gpr dst := by rw [u₂.other _ hdt, u₁.other _ hdt]
  refine wp_ldr' h₂ (by rw [e₂]; exact hf₂)
    (by rw [e₂, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact inRegions_wr hdst) fun s₃ u₃ => ?_
  refine wp_dp (eval_reg _ _) fun s₄ u₄ => ?_
  have ed : s₄.gpr dst = s.gpr dst := by rw [u₄.other _ hd12, u₃.other _ hd12, e₂]
  have hm₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hv : s₄.gpr .r12 = if b then s.mem.readW (at' (s.gpr dst) o₂) 32 ^^^ s.mem.readW (at' (s.gpr src) o₁) 32
      else s.mem.readW (at' (s.gpr dst) o₂) 32 := by
    have a₂ : s₂.gpr ty = s.mem.readW (at' (s.gpr src) o₁) 32 &&& s.gpr m := by
      rw [u₂.gpr]; simp only [dpAp]; rw [u₁.gpr, u₁.other _ hmt]
    rw [u₄.gpr, u₃.gpr, u₃.other _ hty]
    simp only [dpAp]
    rw [a₂, u₂.mem, u₁.mem, e₂, hm]
    exact xor32 b _ _
  refine wp_str' h₂ (by rw [ed]; exact hf₂) (by rw [ed, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hdst)
    fun s₅ u₅ => WP.block_nil ?_
  refine ⟨fun r h h' => by
      rw [u₅.gpr, u₄.other _ h, u₃.other _ h, u₂.other _ h', u₁.other _ h'],
    (upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans ((upd_keep u₄).trans (mupd_keep u₅)))),
    fun q hq => ?_, ?_⟩
  · rw [u₅.mem, ed, hm₄, hv, st_byte _ _ _ hq, byte_xor_ite b _ _ _ hq]
  · rw [u₅.mem, ed, hm₄]; exact frame_writeW32 _ _ _

/-- `(List.range W).flatMap fun w => selWord dst src tx m (d₁ + 4 w) (d₂ + 4 w)`
(the offsets given as functions `o₁`, `o₂`, as the code writes them): the
masked select of the `4 W` bytes at `src + d₁` into `dst + d₂`, ranges that
do not overlap, with the mask, all ones if `b` and zero otherwise, in `m`. -/
theorem selWords_ok {dst src tx m : Reg}
    (hr : tx ≠ .r12 ∧ dst ≠ tx ∧ dst ≠ .r12 ∧ src ≠ tx ∧ src ≠ .r12 ∧ m ≠ tx ∧ m ≠ .r12) {b : Bool}
    (hm : s.gpr m = if b then BitVec.allOnes 32 else 0) {o₁ o₂ : Nat → Nat} {d₁ d₂ W : Nat}
    (ho₁ : ∀ w, o₁ w = d₁ + 4 * w) (ho₂ : ∀ w, o₂ w = d₂ + 4 * w)
    (hl₁ : d₁ + 4 * W ≤ 4096) (hl₂ : d₂ + 4 * W ≤ 4096)
    (hf₁ : (s.gpr src).toNat + d₁ + 4 * W ≤ 2 ^ 32) (hf₂ : (s.gpr dst).toNat + d₂ + 4 * W ≤ 2 ^ 32)
    (hsrc : InRegions (s.rd ++ s.wr) (at' (s.gpr src) d₁) (4 * W))
    (hdst : InRegions s.wr (at' (s.gpr dst) d₂) (4 * W))
    (hdis : Region.Disjoint ⟨at' (s.gpr dst) d₂, 4 * W⟩ ⟨at' (s.gpr src) d₁, 4 * W⟩) :
    WP isa (.block ((List.range W).flatMap fun w => selWord dst src tx m (o₁ w) (o₂ w))) s
      (fun s' => SelPost s s' tx b (at' (s.gpr dst) d₂) (at' (s.gpr src) d₁) (4 * W)) := by
  obtain ⟨htx, hdt, hd12, hst, hs12, hmt, hm12⟩ := hr
  refine WP.mono (words_ok (I := fun _ => True) W (by omega_using [hl₁]) trivial fun j hj u c _ => ?_)
    fun _ h => h.1
  have ud : u.gpr dst = s.gpr dst := c.gpr dst hd12 hdt
  have us : u.gpr src = s.gpr src := c.gpr src hs12 hst
  have um : u.gpr m = s.gpr m := c.gpr m hm12 hmt
  rw [ho₁ j, ho₂ j]
  refine WP.mono (selWord_ok (s := u) ⟨htx, hdt, hd12, hst, hmt, hm12⟩ (by rw [um]; exact hm)
    (by omega_using [hl₁, hj]) (by omega_using [hl₂, hj]) (by rw [us]; omega_using [hf₁, hj])
    (by rw [ud]; omega_using [hf₂, hj])
    (by rw [us, c.keep.rd, c.keep.wr]; exact inRegions_at' hsrc (by omega_using [hj]))
    (by rw [ud, c.keep.wr]; exact inRegions_at' hdst (by omega_using [hj]))) fun u' c' => ⟨?_, trivial⟩
  rw [ud, us, at'_add, at'_add] at c'
  refine c'.congr fun q hq => ?_
  rw [c.mem_above (c := 4) (by omega_using [hl₁, hj]) hq, ofNat_add' (at' (s.gpr dst) d₂) (4 * j) q,
    ofNat_add' (at' (s.gpr src) d₁) (4 * j) q,
    c.mem_out hdis (by omega_using [hj]) (by omega_using [hl₁]) (by omega_using [hq, hj])]

/-- `(List.range W).flatMap fun w => xorWord dst src ty m (d₁ + 4 w) (d₂ + 4 w)`:
the masked xor of the `4 W` bytes at `src + d₁` into `dst + d₂`, ranges that
do not overlap, with the mask, all ones if `b` and zero otherwise, in `m`. -/
theorem xorWords_ok {dst src ty m : Reg}
    (hr : ty ≠ .r12 ∧ dst ≠ ty ∧ dst ≠ .r12 ∧ src ≠ ty ∧ src ≠ .r12 ∧ m ≠ ty ∧ m ≠ .r12) {b : Bool}
    (hm : s.gpr m = if b then BitVec.allOnes 32 else 0) {o₁ o₂ : Nat → Nat} {d₁ d₂ W : Nat}
    (ho₁ : ∀ w, o₁ w = d₁ + 4 * w) (ho₂ : ∀ w, o₂ w = d₂ + 4 * w)
    (hl₁ : d₁ + 4 * W ≤ 4096) (hl₂ : d₂ + 4 * W ≤ 4096)
    (hf₁ : (s.gpr src).toNat + d₁ + 4 * W ≤ 2 ^ 32) (hf₂ : (s.gpr dst).toNat + d₂ + 4 * W ≤ 2 ^ 32)
    (hsrc : InRegions (s.rd ++ s.wr) (at' (s.gpr src) d₁) (4 * W))
    (hdst : InRegions s.wr (at' (s.gpr dst) d₂) (4 * W))
    (hdis : Region.Disjoint ⟨at' (s.gpr dst) d₂, 4 * W⟩ ⟨at' (s.gpr src) d₁, 4 * W⟩) :
    WP isa (.block ((List.range W).flatMap fun w => xorWord dst src ty m (o₁ w) (o₂ w))) s
      (fun s' => XorPost s s' ty b (at' (s.gpr dst) d₂) (at' (s.gpr src) d₁) (4 * W)) := by
  obtain ⟨hty, hdt, hd12, hst, hs12, hmt, hm12⟩ := hr
  refine WP.mono (words_ok (I := fun _ => True) W (by omega_using [hl₁]) trivial fun j hj u c _ => ?_)
    fun _ h => h.1
  have ud : u.gpr dst = s.gpr dst := c.gpr dst hd12 hdt
  have us : u.gpr src = s.gpr src := c.gpr src hs12 hst
  have um : u.gpr m = s.gpr m := c.gpr m hm12 hmt
  rw [ho₁ j, ho₂ j]
  refine WP.mono (xorWord_ok (s := u) ⟨hty, hdt, hd12, hmt⟩ (by rw [um]; exact hm)
    (by omega_using [hl₁, hj]) (by omega_using [hl₂, hj]) (by rw [us]; omega_using [hf₁, hj])
    (by rw [ud]; omega_using [hf₂, hj])
    (by rw [us, c.keep.rd, c.keep.wr]; exact inRegions_at' hsrc (by omega_using [hj]))
    (by rw [ud, c.keep.wr]; exact inRegions_at' hdst (by omega_using [hj]))) fun u' c' => ⟨?_, trivial⟩
  rw [ud, us, at'_add, at'_add] at c'
  refine c'.congr fun q hq => ?_
  rw [c.mem_above (c := 4) (by omega_using [hl₁, hj]) hq, ofNat_add' (at' (s.gpr dst) d₂) (4 * j) q,
    ofNat_add' (at' (s.gpr src) d₁) (4 * j) q,
    c.mem_out hdis (by omega_using [hj]) (by omega_using [hl₁]) (by omega_using [hq, hj])]

/-! ## Saved registers -/

/-- What `saveRegsAt` does: the registers `rs` in the words from `a`. -/
structure SavePost (s s' : State) (a : Addr) (rs : List Reg) : Prop where
  gpr : s'.gpr = s.gpr
  keep : Keep s s'
  words : ∀ i (h : i < rs.length), s'.mem.readW (a + BitVec.ofNat 64 (4 * i)) 32 = s.gpr rs[i]
  frame : Frame [⟨a, 4 * rs.length⟩] s.mem s'.mem

theorem saveRegs_go {b : Reg} {o : Nat} {B : BitVec 32} {f : Reg × Nat → Instr}
    (hfi : ∀ r i, f (r, i) = .str r b (o + 4 * i)) :
    ∀ (rs : List Reg) (k : Nat) (s : State), s.gpr b = B → o + 4 * (k + rs.length) ≤ 4096 →
      B.toNat + o + 4 * (k + rs.length) ≤ 2 ^ 32 → InRegions s.wr (at' B (o + 4 * k)) (4 * rs.length) →
      WP isa (.block ((rs.zipIdx k).map f)) s (fun s' => SavePost s s' (at' B (o + 4 * k)) rs)
  | [], _, s, _, _, _, _ => WP.block_nil ⟨rfl, Keep.refl s, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
  | r :: rs, k, s, hB, ho, hf, hin => by
    simp only [List.length_cons] at ho hf hin
    rw [List.zipIdx_cons, List.map_cons, hfi]
    rw [← hB] at hf hin
    refine wp_str' (by omega_using [ho]) (by omega_using [hf])
      (by have := inRegions_at' (k := 0) (l := 4) hin (by omega_using []); rwa [Nat.add_zero] at this)
      fun s₁ u₁ => ?_
    rw [hB] at hf hin u₁
    have e : o + 4 * k + 4 = o + 4 * (k + 1) := by omega_using []
    refine WP.mono (saveRegs_go hfi rs (k + 1) s₁ (by rw [u₁.gpr, hB]) (by omega_using [ho]) (by omega_using [hf])
      (by rw [u₁.wr, ← e]; exact inRegions_at' hin (by omega_using []))) fun s₂ c => ?_
    have dis : Region.Disjoint ⟨at' B (o + 4 * k), 4⟩ ⟨at' B (o + 4 * (k + 1)), 4 * rs.length⟩ :=
      Offset.disjoint _ (.inl (by omega_using [])) (by omega_using [ho]) (by omega_using [ho])
    refine ⟨by rw [c.gpr, u₁.gpr], (mupd_keep u₁).trans c.keep, fun i hi => ?_, ?_⟩
    · cases i with
      | zero =>
        rw [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
          c.frame.readW (Region.contains_self _ _) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact dis) (by decide),
          u₁.mem, Mem.readW_writeW_self32]
      | succ i =>
        have := c.words i (by simp only [List.length_cons] at hi; omega_using [hi])
        rw [List.getElem_cons_succ, ← u₁.gpr, ← this, ofNat_add', ofNat_add', show o + 4 * k + 4 * (i + 1) =
          o + 4 * (k + 1) + 4 * i by omega_using []]
    · have f₁ : Frame [⟨at' B (o + 4 * k), 4⟩] s.mem s₁.mem := by rw [u₁.mem]; exact frame_writeW32 _ _ _
      refine (f₁.sub fun r hr => ?_).trans (c.frame.sub fun r hr => ?_)
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by simp only [List.length_cons]; omega_using [])⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega_using []) (by simp only [List.length_cons]; omega_using [])⟩

/-- `saveRegsAt o b rs`: the registers `rs` in the words from `b + o`. -/
theorem saveRegsAt_ok {b : Reg} {o : Nat} {rs : List Reg} (ho : o + 4 * rs.length ≤ 4096)
    (hf : (s.gpr b).toNat + o + 4 * rs.length ≤ 2 ^ 32) (hin : InRegions s.wr (at' (s.gpr b) o) (4 * rs.length)) :
    WP isa (.block (saveRegsAt o b rs)) s (fun s' => SavePost s s' (at' (s.gpr b) o) rs) := by
  unfold saveRegsAt
  have := saveRegs_go (b := b) (o := o) (f := fun (r, i) => .str r b (o + 4 * i)) (fun _ _ => rfl) rs 0 s rfl
    (by omega_using [ho]) (by omega_using [hf]) (by rw [Nat.mul_zero, Nat.add_zero]; exact hin)
  rw [Nat.mul_zero, Nat.add_zero] at this
  exact this

/-- What `restoreRegsAt` does: the registers `rs` from the words from `a`. -/
structure RestorePost (s s' : State) (a : Addr) (rs : List Reg) : Prop where
  regs : ∀ i (h : i < rs.length), s'.gpr rs[i] = s.mem.readW (a + BitVec.ofNat 64 (4 * i)) 32
  other : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  keep : Keep s s'

/-- Loads of the words `o + 4 i` from `r4` into registers `r`, for the pairs
`(r, i)` of `l`, none of them `r4`, or one `r4` alone. -/
theorem loads_ok {o : Nat} {f : Reg × Nat → Instr} (hfi : ∀ r i, f (r, i) = .ldr r .r4 (o + 4 * i)) :
    ∀ (l : List (Reg × Nat)) (s : State), (∀ p ∈ l, p.1 ≠ .r4) ∨ l.length ≤ 1 → (l.map Prod.fst).Nodup →
      (∀ p ∈ l, o + 4 * p.2 < 4096 ∧ (s.gpr .r4).toNat + (o + 4 * p.2) < 2 ^ 32 ∧
        InRegions (s.rd ++ s.wr) (at' (s.gpr .r4) (o + 4 * p.2)) 4) →
      WP isa (.block (l.map f)) s (fun s' =>
        (∀ p ∈ l, s'.gpr p.1 = s.mem.readW (at' (s.gpr .r4) (o + 4 * p.2)) 32) ∧
        (∀ r, r ∉ l.map Prod.fst → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ Keep s s')
  | [], s, _, _, _ => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, rfl, Keep.refl s⟩
  | (r, i) :: l, s, h4, hnd, hP => by
    rw [List.map_cons, hfi]
    obtain ⟨h₁, h₂, h₃⟩ := hP (r, i) List.mem_cons_self
    refine wp_ldr' h₁ h₂ h₃ fun s₁ u₁ => ?_
    simp only [List.map_cons, List.nodup_cons] at hnd
    have e4 : l = [] ∨ s₁.gpr .r4 = s.gpr .r4 := by
      rcases h4 with h4 | h4
      · exact .inr (u₁.other _ (Ne.symm (h4 (r, i) List.mem_cons_self)))
      · simp only [List.length_cons] at h4
        exact .inl (List.eq_nil_of_length_eq_zero (by omega_using [h4]))
    refine WP.mono (loads_ok hfi l s₁ (h4.imp (fun h p hp => h p (List.mem_cons_of_mem _ hp))
      (fun h => by simp only [List.length_cons] at h; omega_using [h])) hnd.2 fun p hp => ?_) fun s₂ c => ?_
    · rcases e4 with rfl | e4
      · exact absurd hp List.not_mem_nil
      · rw [e4, u₁.rd, u₁.wr]; exact hP p (List.mem_cons_of_mem _ hp)
    · obtain ⟨c₁, c₂, c₃, c₄⟩ := c
      refine ⟨fun p hp => ?_, fun r' hr' => ?_, c₃.trans u₁.mem, (upd_keep u₁).trans c₄⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · rw [c₂ _ hnd.1, u₁.gpr]
        · rcases e4 with rfl | e4
          · exact absurd hp List.not_mem_nil
          · rw [c₁ p hp, e4, u₁.mem]
      · simp only [List.map_cons, List.mem_cons, not_or] at hr'
        rw [c₂ _ hr'.2, u₁.other _ hr'.1]

/-- `restoreRegsAt o rs`: the registers `rs` (each once) from the words from
`r4 + o`, `r4` last. -/
theorem restoreRegsAt_ok {o : Nat} {rs : List Reg} (hnd : rs.Nodup) (ho : o + 4 * rs.length ≤ 4096)
    (hf : (s.gpr .r4).toNat + o + 4 * rs.length ≤ 2 ^ 32)
    (hin : InRegions (s.rd ++ s.wr) (at' (s.gpr .r4) o) (4 * rs.length)) :
    WP isa (.block (restoreRegsAt o rs)) s (fun s' => RestorePost s s' (at' (s.gpr .r4) o) rs) := by
  unfold restoreRegsAt
  rw [WP.block_append_iff]
  have hP : ∀ p ∈ rs.zipIdx, o + 4 * p.2 < 4096 ∧ (s.gpr .r4).toNat + (o + 4 * p.2) < 2 ^ 32 ∧
      InRegions (s.rd ++ s.wr) (at' (s.gpr .r4) (o + 4 * p.2)) 4 := fun p hp => by
    have := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    exact ⟨by omega_using [ho, this], by omega_using [hf, this], inRegions_at' hin (by omega_using [this])⟩
  have nd : ∀ G : Reg × Nat → Bool, ((rs.zipIdx.filter G).map Prod.fst).Nodup := fun G =>
    (List.filter_sublist.map Prod.fst).nodup (by rw [List.zipIdx_map_fst]; exact hnd)
  have nin : ∀ r, r ∉ rs → ∀ G : Reg × Nat → Bool, r ∉ (rs.zipIdx.filter G).map Prod.fst := fun r hr G hx =>
    hr (by have := (List.filter_sublist.map Prod.fst).subset hx; rwa [List.zipIdx_map_fst] at this)
  have h₁ := loads_ok (o := o) (f := fun (r, i) => .ldr r .r4 (o + 4 * i)) (fun _ _ => rfl)
    (rs.zipIdx.filter (·.1 != .r4)) s (.inl fun p hp => by simpa using (List.mem_filter.mp hp).2) (nd _)
    fun p hp => hP p (List.mem_filter.mp hp).1
  refine WP.mono h₁ fun s₁ ⟨a₁, b₁, c₁, d₁⟩ => ?_
  have e4 : s₁.gpr .r4 = s.gpr .r4 := b₁ _ fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp hp).2
    simp [e] at this
  have hlen : (rs.zipIdx.filter (·.1 == .r4)).length ≤ 1 := by
    have hall : ∀ p ∈ rs.zipIdx.filter (·.1 == .r4), p.1 = .r4 := fun p hp => by
      simpa using (List.mem_filter.mp hp).2
    have hn := nd (·.1 == .r4)
    generalize rs.zipIdx.filter (·.1 == .r4) = l at hall hn
    match l, hall, hn with
    | [], _, _ => exact Nat.zero_le _
    | [_], _, _ => exact Nat.le_refl _
    | p :: q :: _, hall, hn =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
      exact absurd ((hall p List.mem_cons_self).trans (hall q (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
        hn.1.1
  have h₂ := loads_ok (o := o) (f := fun (r, i) => .ldr r .r4 (o + 4 * i)) (fun _ _ => rfl)
    (rs.zipIdx.filter (·.1 == .r4)) s₁ (.inr hlen) (nd _) fun p hp => by
      rw [e4, d₁.rd, d₁.wr]; exact hP p (List.mem_filter.mp hp).1
  refine WP.mono h₂ fun s₂ ⟨a₂, b₂, c₂, d₂⟩ => ?_
  rw [e4, c₁] at a₂
  refine ⟨fun i hi => ?_, fun r hr => by rw [b₂ _ (nin r hr _), b₁ _ (nin r hr _)], c₂.trans c₁, d₁.trans d₂⟩
  have hm : (rs[i], i) ∈ rs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  rw [← at'_add]
  by_cases h : rs[i] = .r4
  · exact a₂ (rs[i], i) (List.mem_filter.mpr ⟨hm, by simp [h]⟩)
  · have nr : rs[i] ∉ (rs.zipIdx.filter (·.1 == .r4)).map Prod.fst := fun hx => by
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hx
      have := (List.mem_filter.mp hp).2
      simp only [beq_iff_eq] at this
      exact h (e ▸ this)
    rw [b₂ _ nr]
    exact a₁ (rs[i], i) (List.mem_filter.mpr ⟨hm, by simp [h]⟩)

end VG.Proof.SlhDsa.Arm.Blocks
