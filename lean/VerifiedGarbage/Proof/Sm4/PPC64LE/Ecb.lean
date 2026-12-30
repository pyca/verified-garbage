module

public import VerifiedGarbage.Impl.Aes.PPC64LE.Linear
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Ecb
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Sm4.Common
public import VerifiedGarbage.Proof.Sm4.Contract
public import VerifiedGarbage.Spec.Sm4.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Sm4.Layout

/-!
# SM4 ECB on PPC64LE: the instructions around the batches

The copies of up to sixteen blocks between the data and the tail buffer
(`copy_wp`), the size of a group (`groupCount_wp`), and the addresses,
branches and directions of `Impl/Sm4/PPC64LE/Prepared.lean`.
-/

@[expose] public section

namespace VG.Proof.Sm4

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE

/-- The specification's direction. -/
def specDirPPC64LE : Dir → Spec.Sm4.Direction
  | .encrypt => .encrypt
  | .decrypt => .decrypt

end VG.Proof.Sm4

namespace VG.Proof.Sm4.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE
open VG.Impl.Aes.PPC64LE (sb movR shrI)
open VG.Proof.Sm4 (specDirPPC64LE)

theorem slots_eq : slots = 48 := rfl
theorem tableSlot_eq : tableSlot = 32 := rfl
theorem tailSlot_eq : tailSlot = 0 := rfl

theorem addr_add (b : Addr) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := VG.Offset.add_add b x y

/-- `sub d, n, m`, keeping all else. -/
theorem subR_ok (s : State) (d n m : Reg) :
    ∃ s', runBlock isa [.sub d n m] s = some s' ∧ s'.gpr d = s.gpr n - s.gpr m ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  have u := Upd.write s d (s.gpr n - s.gpr m)
  ⟨_, by simp only [runBlock_cons, exec_sub, runStep_some, runBlock_nil], u.gpr, u.other, u.mem, u.rd, u.wr⟩

theorem entry_beq (b : Addr) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (b + BitVec.ofNat 64 x - (b + BitVec.ofNat 64 y) == 0) = decide (x = y) := by
  rw [VG.Offset.add_sub_add_left, VG.Offset.ofNat_sub_ofNat_beq hx hy]

/-- `bne`: whether `r` is not zero. -/
theorem eval_nonzero (s : State) (r : Reg) : isa.eval (.nonzero .d r) s = some !(s.gpr r == 0) := by
  show VG.PPC64LE.eval (.nonzero .d r) s = _
  simp only [VG.PPC64LE.eval, State.read, Size.bits, BitVec.setWidth_eq, bne]

/-- `beq`: whether `r` is zero. -/
theorem eval_zero (s : State) (r : Reg) : isa.eval (.zero .d r) s = some (s.gpr r == 0) := by
  show VG.PPC64LE.eval (.zero .d r) s = _
  simp only [VG.PPC64LE.eval, State.read, Size.bits, BitVec.setWidth_eq]

/-- `addi r, sb, 8 k`. -/
theorem slotAddr_ok (s : State) (r : Reg) (k : Nat) (hk : 8 * k < 2 ^ 15) :
    ∃ s', runBlock isa (slotAddr r k) s = some s' ∧
      s'.gpr r = s.gpr sb + BitVec.ofNat 64 (8 * k) ∧ (∀ r', r' ≠ r → s'.gpr r' = s.gpr r') ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  have u := Upd.write s r (s.gpr sb + BitVec.ofNat 64 (8 * k))
  ⟨_, by simp only [slotAddr, runBlock_cons, exec_addi (show sb ≠ .r0 by decide) hk, runStep_some,
      runBlock_nil], u.gpr, u.other, u.mem, u.rd, u.wr⟩

theorem addI_ok (s : State) (d n : Reg) {imm : Nat} (hn : n ≠ .r0 := by decide) (h : imm < 2 ^ 15 := by decide) :
    ∃ s', runBlock isa [.addi d n imm] s = some s' ∧ s'.gpr d = s.gpr n + BitVec.ofNat 64 imm ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  have u := Upd.write s d (s.gpr n + BitVec.ofNat 64 imm)
  ⟨_, by simp only [runBlock_cons, exec_addi hn h, runStep_some, runBlock_nil], u.gpr, u.other, u.mem, u.rd, u.wr⟩

theorem subI_ok (s : State) (d n : Reg) {imm : Nat} (hn : n ≠ .r0 := by decide) (h : imm ≤ 2 ^ 15 := by decide) :
    ∃ s', runBlock isa [.subi d n imm] s = some s' ∧ s'.gpr d = s.gpr n - BitVec.ofNat 64 imm ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  have u := Upd.write s d (s.gpr n - BitVec.ofNat 64 imm)
  ⟨_, by simp only [runBlock_cons, exec_subi hn h, runStep_some, runBlock_nil], u.gpr, u.other, u.mem, u.rd, u.wr⟩

theorem gpr_write_self (s : State) (d : Reg) (v : BitVec 64) : (s.write d v).gpr d = v := (Upd.write s d v).gpr

theorem li_ok (s : State) (d : Reg) {v : Nat} (hv : v < 2 ^ 15 := by decide) :
    ∃ s', runBlock isa [.li d v] s = some s' ∧ s'.gpr d = BitVec.ofNat 64 v ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  have u := Upd.write s d (BitVec.ofNat 64 v)
  ⟨_, by simp only [runBlock_cons, exec_li hv, runStep_some, runBlock_nil], u.gpr, u.other, u.mem, u.rd, u.wr⟩

/-- `ld .r9, d(r6); std .r9, d(r7)`. -/
theorem copyWord_ok (s : State) {d : Nat} (hd : d % 8 = 0 ∧ d < 32768)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .r6 + BitVec.ofNat 64 d) 8)
    (hw : InRegions s.wr (s.gpr .r10 + BitVec.ofNat 64 d) 8) :
    ∃ s', runBlock isa [.load .d .r9 .r6 d, .store .d .r9 .r10 d] s = some s' ∧
      s'.mem = s.mem.writeW (s.gpr .r10 + BitVec.ofNat 64 d) (s.mem.readW (s.gpr .r6 + BitVec.ofNat 64 d) 64) ∧
      (∀ r, r ≠ .r9 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain u := Upd.write s .r9 (s.mem.readW (s.gpr .r6 + BitVec.ofNat 64 d) 64)
  obtain h7 : (s.write .r9 (s.mem.readW (s.gpr .r6 + BitVec.ofNat 64 d) 64)).gpr .r10 = s.gpr .r10 :=
    u.other _ (by decide)
  let s₁ := s.write .r9 (s.mem.readW (s.gpr .r6 + BitVec.ofNat 64 d) 64)
  refine ⟨{ s₁ with mem := s₁.mem.writeW (s₁.gpr .r10 + BitVec.ofNat 64 d) (s₁.gpr .r9) }, ?_, ?_, u.other,
    u.rd, u.wr⟩
  · simp only [runBlock_cons, exec_load_d (show Reg.r6 ≠ .r0 by decide) ⟨hd.2, by omega_using [hd]⟩ hr, runStep_some,
      exec_store_d (show Reg.r10 ≠ .r0 by decide) ⟨hd.2, by omega_using [hd]⟩ (by rw [h7]; exact hw), runBlock_nil, s₁]
  · show Mem.writeW _ _ _ = _
    rw [h7, u.gpr, u.mem]

/-- Copying, after `j` of `c` blocks. -/
structure CopyInv (A B : Addr) (c : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  src : s.gpr .r6 = A + BitVec.ofNat 64 (16 * j)
  dst : s.gpr .r10 = B + BitVec.ofNat 64 (16 * j)
  cnt : s.gpr .r3 = BitVec.ofNat 64 (c - j)
  copied : ∀ t < 16 * j, s.mem (B + BitVec.ofNat 64 t) = s₀.mem (A + BitVec.ofNat 64 t)
  frame : Frame [⟨B, 16 * c⟩] s₀.mem s.mem
  regs : ∀ r, r ≠ .r6 → r ≠ .r10 → r ≠ .r3 → r ≠ .r9 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem copyBlocks_wp {A B : Addr} {c : Nat} {s₀ : State} (hc : 0 < c) (hc16 : c ≤ 16)
    (hA : ∀ t < 2 * c, InRegions (s₀.rd ++ s₀.wr) (A + BitVec.ofNat 64 (8 * t)) 8)
    (hB : ∀ t < 2 * c, InRegions s₀.wr (B + BitVec.ofNat 64 (8 * t)) 8)
    (hsep : Region.Disjoint ⟨A, 16 * c⟩ ⟨B, 16 * c⟩) (hs : CopyInv A B c s₀ 0 s₀) :
    WP isa copyBlocks s₀ (CopyInv A B c s₀ c) := by
  refine WP.loop (M := isa) (fun n s => ∃ j, n = c - j ∧ j < c ∧ CopyInv A B c s₀ j s)
    (fun n s hs => ?_) c s₀ ⟨0, by omega_arith, hc, hs⟩
  obtain ⟨j, rfl, hj, hi⟩ := hs
  obtain hA0 := hA (2 * j) (by omega_arith)
  obtain hA1 := hA (2 * j + 1) (by omega_arith)
  obtain hB0 := hB (2 * j) (by omega_arith)
  obtain hB1 := hB (2 * j + 1) (by omega_arith)
  have hfA : Frame [⟨B, 16 * c⟩] s₀.mem s.mem := hi.frame
  obtain hAs : ∀ t < 16 * c, s.mem (A + BitVec.ofNat 64 t) = s₀.mem (A + BitVec.ofNat 64 t) := fun t ht =>
    hfA.bytes (R := ⟨A, 16 * c⟩) (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hsep)
      (by simp only; omega_arith) ht
  obtain ⟨s₁, e₁, m₁, g₁, rd₁, wr₁⟩ := copyWord_ok s (d := 0) (by decide)
    (by rw [hi.rd, hi.wr, hi.src, addr_add, show 16 * j + 0 = 8 * (2 * j) by omega_arith]; exact hA0)
    (by rw [hi.wr, hi.dst, addr_add, show 16 * j + 0 = 8 * (2 * j) by omega_arith]; exact hB0)
  obtain ⟨s₂, e₂, m₂, g₂, rd₂, wr₂⟩ := copyWord_ok s₁ (d := 8) (by decide)
    (by rw [rd₁, wr₁, hi.rd, hi.wr, g₁ _ (by decide), hi.src, addr_add,
      show 16 * j + 8 = 8 * (2 * j + 1) by omega_arith]; exact hA1)
    (by rw [wr₁, hi.wr, g₁ _ (by decide), hi.dst, addr_add, show 16 * j + 8 = 8 * (2 * j + 1) by omega_arith]; exact hB1)
  obtain ⟨s₃, e₃, a₃, o₃, m₃, rd₃, wr₃⟩ := addI_ok s₂ .r6 .r6 (imm := 16) (by decide)
  obtain ⟨s₄, e₄, a₄, o₄, m₄, rd₄, wr₄⟩ := addI_ok s₃ .r10 .r10 (imm := 16) (by decide)
  obtain ⟨s₅, e₅, c₅, o₅, m₅, rd₅, wr₅⟩ := subI_ok s₄ .r3 .r3 (imm := 1) (by decide)
  refine WP.of_runBlock ⟨s₅, by
    rw [show ([Instr.load .d .r9 .r6 0, .store .d .r9 .r10 0, .load .d .r9 .r6 8, .store .d .r9 .r10 8,
      .addi .r6 .r6 16, .addi .r10 .r10 16, .subi .r3 .r3 1] : List Instr) =
      [.load .d .r9 .r6 0, .store .d .r9 .r10 0] ++ ([.load .d .r9 .r6 8, .store .d .r9 .r10 8] ++
      ([.addi .r6 .r6 16] ++ ([.addi .r10 .r10 16] ++ [.subi .r3 .r3 1]))) from rfl,
      VG.Interleave.runBlock_append, e₁, Option.bind_some, VG.Interleave.runBlock_append, e₂, Option.bind_some, VG.Interleave.runBlock_append, e₃,
      Option.bind_some, VG.Interleave.runBlock_append, e₄, Option.bind_some, e₅], ?_⟩
  obtain hn : 16 * c < 2 ^ 64 := by omega_arith
  obtain r1 : s₁.gpr .r10 = B + BitVec.ofNat 64 (16 * j) := by rw [g₁ _ (by decide), hi.dst]
  obtain a1 : s₁.gpr .r6 = A + BitVec.ofNat 64 (16 * j) := by rw [g₁ _ (by decide), hi.src]
  obtain hm : s₅.mem = (s₁.mem.writeW (B + BitVec.ofNat 64 (16 * j + 8))
      (s₁.mem.readW (A + BitVec.ofNat 64 (16 * j + 8)) 64)) := by
    rw [m₅, m₄, m₃, m₂, r1, a1, addr_add, addr_add]
  obtain hm₁ : s₁.mem = s.mem.writeW (B + BitVec.ofNat 64 (16 * j))
      (s.mem.readW (A + BitVec.ofNat 64 (16 * j)) 64) := by
    rw [m₁, hi.dst, hi.src, addr_add, addr_add, Nat.add_zero]
  -- `s₁` and `s` agree on `A`'s area.
  obtain hA₁ : ∀ t < 16 * c, s₁.mem (A + BitVec.ofNat 64 t) = s.mem (A + BitVec.ofNat 64 t) := fun t ht => by
    rw [hm₁, writeW_readW_apply, ite_eq_right (not_in_of_disjoint hsep ht (by omega_arith) hn)]
  obtain hc₅ : s₅.gpr .r3 = BitVec.ofNat 64 (c - (j + 1)) := by
    rw [c₅, o₄ _ (by decide), o₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), hi.cnt,
      VG.Offset.ofNat_sub_ofNat (by omega_arith), show c - j - 1 = c - (j + 1) by omega_arith]
  obtain hinv : CopyInv A B c s₀ (j + 1) s₅ := by
    refine ⟨?_, ?_, hc₅, fun t ht => ?_, hi.frame.trans fun x hx => ?_, fun r h1 h2 h3 h4 => ?_,
      by rw [rd₅, rd₄, rd₃, rd₂, rd₁, hi.rd], by rw [wr₅, wr₄, wr₃, wr₂, wr₁, hi.wr]⟩
    · rw [o₅ _ (by decide), o₄ _ (by decide), a₃, g₂ _ (by decide), a1, addr_add,
        show 16 * j + 16 = 16 * (j + 1) by omega_arith]
    · rw [o₅ _ (by decide), a₄, o₃ _ (by decide), g₂ _ (by decide), r1, addr_add,
        show 16 * j + 16 = 16 * (j + 1) by omega_arith]
    · rw [hm, writeW_readW_apply]
      by_cases h8 : 16 * j + 8 ≤ t
      · rw [ite_eq_left (by rw [off_sub_toNat B h8 (by omega_arith)]; omega_arith), off_sub_toNat B h8 (by omega_arith), addr_add,
          show 16 * j + 8 + (t - (16 * j + 8)) = t by omega_arith, hA₁ t (by omega_arith), hAs t (by omega_arith)]
      · rw [ite_eq_right (off_sub_not B (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith)), hm₁,
          writeW_readW_apply]
        by_cases h0 : 16 * j ≤ t
        · rw [ite_eq_left (by rw [off_sub_toNat B h0 (by omega_arith)]; omega_arith), off_sub_toNat B h0 (by omega_arith), addr_add,
            show 16 * j + (t - 16 * j) = t by omega_arith, hAs t (by omega_arith)]
        · rw [ite_eq_right (off_sub_not B (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith))]
          exact hi.copied t (by omega_arith)
    · have hout : ∀ e, e + 8 ≤ 16 * c → ¬ (x - (B + BitVec.ofNat 64 e)).toNat < 8 := fun e he h =>
        hx _ (List.mem_singleton_self _) (VG.Offset.sub_base B he _ (by simp only [Region.Contains]; omega_arith))
      rw [hm, writeW_readW_apply, ite_eq_right (hout _ (by omega_arith)), hm₁, writeW_readW_apply,
        ite_eq_right (hout _ (by omega_arith))]
    · rw [o₅ r h3, o₄ r h2, o₃ r h1, g₂ r h4, g₁ r h4, hi.regs r h1 h2 h3 h4]
  obtain hz : (s₅.gpr .r3 == 0) = decide (c - (j + 1) = 0) := by
    rw [hc₅, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega_arith
    · intro h; rw [h]
  by_cases hl : j + 1 = c
  · refine .inl ⟨(eval_nonzero s₅ .r3).trans (by rw [hz]; simp; omega_arith),
      by rw [show j + 1 = c from hl] at hinv; exact hinv⟩
  · exact .inr ⟨(eval_nonzero s₅ .r3).trans (by rw [hz]; simp; omega_arith), c - (j + 1), by omega_arith, j + 1, rfl,
      by omega_arith, hinv⟩

theorem lsr4_beq {v : Nat} (hv : v < 2 ^ 64) : (BitVec.ofNat 64 v >>> 4 == 0) = decide (v < 16) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow] at this
    simp at this
    omega_using [this]
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow]
    simp
    omega_using [h]

theorem movR_ok (s : State) (d n : Reg) :
    ∃ s', runBlock isa [movR d n] s = some s' ∧ s'.gpr d = s.gpr n ∧
      (∀ r, r ≠ d → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  have u := Upd.write s d (s.gpr n ||| s.gpr n)
  ⟨_, by simp only [movR, runBlock_cons, exec_logic, runStep_some, runBlock_nil], u.gpr.trans BitVec.or_self,
    u.other, u.mem, u.rd, u.wr⟩

/-- `r12 := min(r5, 16)`, through `r9`. -/
theorem groupCount_wp {s : State} {v : Nat} (hr : s.gpr .r5 = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    WP isa groupCount s fun s' => s'.gpr .r12 = BitVec.ofNat 64 (min v 16) ∧
      (∀ r, r ≠ .r12 → r ≠ .r9 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  let s₁ := s.write .r9 (s.gpr .r5 >>> 4)
  obtain u₁ := Upd.write s .r9 (s.gpr .r5 >>> 4)
  obtain e₁ : runBlock isa [shrI .r9 .r5 4] s = some s₁ := by
    simp only [shrI, runBlock_cons, exec_lsr_d (show 4 < 64 by decide), runStep_some, runBlock_nil, s₁]
  obtain t₁ : s₁.gpr .r9 = BitVec.ofNat 64 v >>> 4 := by rw [u₁.gpr, hr]
  have o₁ : ∀ r, r ≠ .r9 → s₁.gpr r = s.gpr r := u₁.other
  unfold groupCount
  refine WP.seq (WP.of_runBlock ⟨s₁, e₁, ?_⟩)
  refine WP.ite (decide (16 ≤ v)) ((eval_nonzero s₁ .r9).trans (by rw [t₁, lsr4_beq hv]; by_cases h : v < 16 <;> simp [h] <;> omega_using [h]))
    (fun h => ?_) (fun h => ?_)
  · obtain ⟨s₂, e₂, r₂, o₂, m₂, rd₂, wr₂⟩ := li_ok s₁ .r12 (v := 16)
    refine WP.of_runBlock ⟨s₂, e₂, ?_, fun r h1 h2 => by rw [o₂ r h1, o₁ r h2], m₂, rd₂, wr₂⟩
    rw [r₂, Nat.min_eq_right (by simp at h; omega_using [h])]
  · obtain ⟨s₂, e₂, r₂, o₂, m₂, rd₂, wr₂⟩ := movR_ok s₁ .r12 .r5
    refine WP.of_runBlock ⟨s₂, e₂, ?_, fun r h1 h2 => by rw [o₂ r h1, o₁ r h2], m₂, rd₂, wr₂⟩
    rw [r₂, o₁ _ (by decide), hr, Nat.min_eq_left (by simp at h; omega_using [h])]

/-- `copyBlocks` from `r6` to `r10`, `r3` blocks, set up. -/
theorem copy_wp {s : State} {X Y : Addr} {c : Nat} (hc : 0 < c) (hc16 : c ≤ 16)
    (hx : s.gpr .r6 = X) (hy : s.gpr .r10 = Y) (hcx : s.gpr .r3 = BitVec.ofNat 64 c)
    (hX : ∀ t < 2 * c, InRegions (s.rd ++ s.wr) (X + BitVec.ofNat 64 (8 * t)) 8)
    (hY : ∀ t < 2 * c, InRegions s.wr (Y + BitVec.ofNat 64 (8 * t)) 8)
    (hsep : Region.Disjoint ⟨X, 16 * c⟩ ⟨Y, 16 * c⟩) :
    WP isa copyBlocks s fun s' => (∀ t < 16 * c, s'.mem (Y + BitVec.ofNat 64 t) = s.mem (X + BitVec.ofNat 64 t)) ∧
      Frame [⟨Y, 16 * c⟩] s.mem s'.mem ∧
      (∀ r, r ≠ .r6 → r ≠ .r10 → r ≠ .r3 → r ≠ .r9 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  WP.mono (copyBlocks_wp hc hc16 hX hY hsep ⟨by rw [hx]; simp, by rw [hy]; simp, by rw [hcx, Nat.sub_zero],
    fun t ht => by omega, Frame.refl _ _, fun _ _ _ _ _ => rfl, rfl, rfl⟩)
    fun s' h => ⟨h.copied, h.frame, h.regs, h.rd, h.wr⟩

theorem inRd {s : State} {a : Addr} {n : Nat} (h : InRegions s.wr a n) : InRegions (s.rd ++ s.wr) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

/-- The direction `vg_sm4_prepare_keys`'s `decrypt` selects. -/
def dirOf (decrypt : BitVec 64) : Dir := if decrypt = 0 then .encrypt else .decrypt

theorem specDirA_dirOf (decrypt : BitVec 64) :
    specDirPPC64LE (dirOf decrypt) = Proof.Sm4.directionOf decrypt.toNat := by
  unfold dirOf Proof.Sm4.directionOf
  by_cases h : decrypt = 0
  · subst h; rfl
  · have h' : decrypt.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    simp only [h, h', ite_false]; rfl

end VG.Proof.Sm4.PPC64LE
