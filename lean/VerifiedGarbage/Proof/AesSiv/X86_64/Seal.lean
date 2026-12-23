module

public import VerifiedGarbage.Impl.AesSiv.X86_64
public import VerifiedGarbage.Proof.AesSiv.X86_64.Ctr
public import VerifiedGarbage.Proof.AesSiv.X86_64.FinishShort
public import VerifiedGarbage.Proof.Framework.X86_64.Spill
public import VerifiedGarbage.Spec.Siv
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.AesSiv.Ctr32
import VerifiedGarbage.Proof.AesSiv.X86_64.Bits
import VerifiedGarbage.Proof.AesSiv.X86_64.Call
import VerifiedGarbage.Proof.AesSiv.X86_64.CmacOf
import VerifiedGarbage.Proof.AesSiv.X86_64.Common
import VerifiedGarbage.Proof.AesSiv.X86_64.Crypt
import VerifiedGarbage.Proof.Cmac.Block
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.CmacAes.Stream.X86_64.Call
import VerifiedGarbage.Proof.CmacAes.Stream.X86_64.Copy
import VerifiedGarbage.Proof.CmacAes.X86_64.Subkeys
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Siv.Spec
meta import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
meta import VerifiedGarbage.Proof.Aes.X86_64.Lit
meta import VerifiedGarbage.Proof.AesSiv.X86_64.Call
meta import VerifiedGarbage.Proof.AesSiv.X86_64.Common
meta import VerifiedGarbage.Proof.AesSiv.X86_64.FinishShort
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# AES-SIV on x86-64: finishing S2V with a string of a block or more

For a last string `P` of `L ≥ 16` bytes, with `nb = ⌊(L − 1) / 16⌋` whole
blocks before its last 1 to 16 bytes, `k = max(nb, 1) − 1` (`kOf`) and
`j = min(nb, 1)` (`jOf`): `longTail` copies the last `T = L − 16 k` bytes of
`P` (17 to 32 of them, or 16 if `L = 16`) to the tail at `W + 32` and XORs
`D` into its last 16 bytes, so the tail is `P[16k..] xorend D`; `longMac`
chains the `k` blocks of `P`, then the first `j` blocks of the tail, and
finalizes the rest of the tail (`Siv.s2vFinish_long`, `Siv.macWith_split₂`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesSiv.X86_64 VG.WriteBytes
open VG.Impl.CmacAes.X86_64 (at_)
open VG.Proof.CmacAes.X86_64 (offset_nat bytesAt_frame k0 zero2 zero2_bytes frame_store2 mn xor2Mem xor2_ok
  xor2Mem_bytes xor2Mem_frame)
open VG.Proof.CmacAes.Stream.X86_64 (Copied copy_ok toNat_ofNat toNat_add_lt
  bytesAt_writeBytes_self)
open VG.Proof.Aes.X86_64 (Ctr32Impl)
open VG.Proof.CmacAes.X86_64 (UpdateImpl)

variable {g : Lay} {s₀ : State} {C D P W : Addr} {R L : Nat}

/-! ## The lengths -/

/-- The whole blocks of `P` chained before the tail. -/
def kOf (L : Nat) : Nat := if L < 17 then 0 else (L - 1) / 16 - 1

/-- The whole blocks of the tail chained before its last bytes. -/
def jOf (L : Nat) : Nat := if L < 17 then 0 else 1

theorem kOf_lt {L : Nat} (h : L < 17) : kOf L = 0 := by simp [kOf, h]

theorem kOf_ge {L : Nat} (h : ¬ L < 17) : kOf L = (L - 1) / 16 - 1 := by simp [kOf, h]

theorem kOf_tail {L : Nat} (h : 16 ≤ L) : 16 ≤ L - 16 * kOf L ∧ L - 16 * kOf L ≤ 32 := by
  unfold kOf; split <;> omega_arith

theorem jOf_rest {L : Nat} (h : 16 ≤ L) :
    16 * jOf L ≤ L - 16 * kOf L ∧ 0 < L - 16 * kOf L - 16 * jOf L ∧ L - 16 * kOf L - 16 * jOf L ≤ 16 := by
  unfold kOf jOf; split <;> omega_arith

/-- `16 k`, as the code computes it for `L ≥ 17`: `((L − 1) >> 4) − 1`, doubled four times. -/
theorem kOf_bv {L : Nat} (h : 17 ≤ L) (hL : L < 2 ^ 64) :
    (BitVec.ofNat 64 L - BitVec.signExtend 64 (BitVec.ofNat 32 1)) >>> 4 - BitVec.signExtend 64 (BitVec.ofNat 32 1) =
      BitVec.ofNat 64 (kOf L) := by
  rw [sx_ofNat (by decide)]
  unfold kOf
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega_arith))]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega_arith

/-! ## The tail -/

/-- XORing `D` into the last 16 of `T` bytes. -/
theorem xorend_mem (m : Mem) {B Q : Addr} {T : Nat} (hT : 16 ≤ T) (hw : B.toNat + T ≤ 2 ^ 64)
    (hd : (⟨B, T⟩ : Region).Disjoint ⟨Q, 16⟩) :
    Spec.Aes.bytesAt (xor2Mem m (B + BitVec.ofNat 64 (T - 16)) (B + BitVec.ofNat 64 (T - 16)) Q) B T =
      Spec.Siv.xorend (Spec.Aes.bytesAt m B T) (Spec.Aes.bytesAt m Q 16) := by
  have hc : Region.Sub ⟨B + BitVec.ofNat 64 (T - 16), 16⟩ ⟨B, T⟩ := Offset.sub_base B (by omega_arith)
  have e : T = (T - 16) + 16 := by omega_arith
  have hs := Proof.Cmac.Stream.bytesAt_append (xor2Mem m (B + BitVec.ofNat 64 (T - 16))
    (B + BitVec.ofNat 64 (T - 16)) Q) B (T - 16) 16
  rw [← e] at hs
  rw [hs, Spec.Siv.xorend, Proof.Cmac.bytesAt_length, Proof.Cmac.bytesAt_length]
  have tk := take_bytesAt m B (a := T - 16) (b := 16)
  have dr := drop_bytesAt m B (a := T - 16) (b := 16)
  rw [← e] at tk dr
  rw [tk, dr, bytesAt_frame (xor2Mem_frame _ _ _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint B (by omega_arith) (by omega_arith)) (by omega_arith),
    xor2Mem_bytes _ ?_ ?_, Siv.xor_eq]
  · rw [Offset.add_add]; exact Offset.disjoint B (by omega_arith) (by omega_arith) (by omega_arith)
  · exact (hd.sub_left (fun a ha => hc a (Region.sub_prefix (base := B + BitVec.ofNat 64 (T - 16)) (len := 8)
      (len' := 16) (by decide) a ha))).sub_right (Offset.sub_base Q (d := 8) (n := 8) (k := 16) (by decide))

theorem cmp17_ok {s : State} (h14 : s.gpr .r14 = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) :
    ∃ s', runBlock isa [.alu .cmp .r14 (imm 17)] s = some s' ∧ s'.cf = some (decide (L < 17)) ∧
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some]
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cf_arithFlags, h14, sx_ofNat (by decide), toNat_ofNat hL, toNat_ofNat (by decide)]
  all_goals rfl

/-- `16 k` in `rax`. -/
theorem kBranch_wp {s : State} (h14 : s.gpr .r14 = BitVec.ofNat 64 L) (hL16 : 16 ≤ L) (hL : L < 2 ^ 64)
    (hcf : s.cf = some (decide (L < 17))) :
    WP isa (.ite .b (.block [.alu32 .xor .rax (.reg .rax)])
        (.block [.mov .rcx (.reg .r14), .alu .sub .rcx (imm 1), .shift .shr .rcx 4,
          .alu .sub .rcx (imm 1), .mov .rax (.reg .rcx), .alu .add .rax (.reg .rax),
          .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax)])) s fun s' =>
      s'.gpr .rax = BitVec.ofNat 64 (16 * kOf L) ∧ (∀ r, r ≠ .rax → r ≠ .rcx → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine WP.ite (decide (L < 17)) hcf (fun hb => ?_) (fun hb => ?_)
  · have h17 : L < 17 := of_decide_eq_true hb
    refine WP.of_runBlock ⟨_, by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self, State.setReg32]
      rfl, ?_⟩
    refine ⟨?_, fun r h₁ _ => gpr_setReg_of_ne _ _ h₁, rfl, rfl, rfl⟩
    rw [gpr_setReg_self, kOf_lt h17]
    rfl
  · have h17 : ¬ L < 17 := of_decide_eq_false hb
    refine WP.of_runBlock ⟨_, by
      simp only [imm, runBlock_cons, runStep_some, exec, readSrc, execAlu, execShift,
        Option.bind_some, Option.map_some]
      rfl, ?_⟩
    simp (config := {decide := true}) only [↓reduceIte, Nat.reduceSub, Nat.reducePow, gpr_setReg, gpr_arithFlags, gpr_setFlags, mem_setReg,
      mem_arithFlags, mem_setFlags, rd_setReg, rd_arithFlags, rd_setFlags, wr_setReg, wr_arithFlags, wr_setFlags,
      h14, kOf_bv (by omega_arith) hL]
    refine ⟨dbl4 _ (by rw [kOf_ge h17]; omega_arith), fun r h₁ h₂ => by simp [h₁, h₂], trivial⟩

theorem t1_ok (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s) {a : Nat}
    (hrax : s.gpr .rax = BitVec.ofNat 64 a) (ha : a ≤ L) :
    ∃ s', runBlock isa [.store (at_ .r15 dbOff) .rax, .alu .add .r13 (.reg .rax), .mov .rcx (.reg .r14),
        .alu .sub .rcx (.reg .rax), .mov .rdx (.reg .r15), .alu .add .rdx (imm tailOff), .mov .r11 (.reg .rax)] s =
        some s' ∧
      s'.gpr .r13 = P + BitVec.ofNat 64 a ∧ s'.gpr .rcx = BitVec.ofNat 64 (L - a) ∧
      s'.gpr .rdx = W + BitVec.ofNat 64 32 ∧ s'.gpr .r11 = BitVec.ofNat 64 a ∧
      (∀ r, r ≠ .r13 → r ≠ .rcx → r ≠ .rdx → r ≠ .r11 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem.writeW (W + BitVec.ofNat 64 144) (BitVec.ofNat 64 a) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have w := h.inW hr.wr (d := dbOff) (n := 8) (by decide)
  refine ⟨_, by
    simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, imm, runBlock_cons, runStep_some, runBlock_nil, at_, exec, readSrc,
      execAlu, State.store64, State.ea, offset_nat, Option.bind_some, Option.map_some, gpr_setReg, gpr_arithFlags,
      hr.r15, w]
    rfl, ?_⟩
  simp (config := {decide := true}) only [↓reduceIte, gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags,
    rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags, hr.r13, hr.r14, hrax,
    tailOff, sx_ofNat (show 32 < 2 ^ 31 by decide), Offset.ofNat_sub_ofNat ha]
  refine ⟨trivial, trivial, trivial, trivial, fun r h₁ h₂ h₃ h₄ => by simp [h₁, h₂, h₃, h₄], rfl, trivial⟩

theorem t2a_ok {s : State} {a : Nat} (ha : a ≤ L)
    (h13 : s.gpr .r13 = P + BitVec.ofNat 64 a) (h14 : s.gpr .r14 = BitVec.ofNat 64 L) (h15 : s.gpr .r15 = W)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 a) :
    ∃ s', runBlock isa [.alu .sub .r13 (.reg .r11), .mov .rcx (.reg .r14),
        .alu .sub .rcx (.reg .r11), .alu .add .rcx (.reg .r15)] s = some s' ∧
      s'.gpr .r13 = P ∧ s'.gpr .rcx = W + BitVec.ofNat 64 (L - a) ∧
      (∀ r, r ≠ .r13 → r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some, Option.map_some]
    rfl, ?_⟩
  simp (config := {decide := true}) only [↓reduceIte, Nat.reducePow, gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags,
    rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags, h11, h13, h14, h15,
    Offset.ofNat_sub_ofNat ha, BitVec.add_sub_cancel]
  refine ⟨trivial, BitVec.add_comm _ _, fun r h₁ h₂ => by simp [h₁, h₂], trivial⟩

/-- `D` XORed into the last block of the `T` tail bytes. -/
theorem t2b_ok (h : Env g s₀ C D P W R L) {s : State} {T : Nat} (hT : 16 ≤ T) (hT32 : T ≤ 32)
    (hrcx : s.gpr .rcx = W + BitVec.ofNat 64 T) (h12 : s.gpr .r12 = D) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    ∃ s', runBlock isa [.mov .rax (.mem (at_ .rcx (tailOff - 16))), .alu .xor .rax (.mem (at_ .r12 0)),
        .store (at_ .rcx (tailOff - 16)) .rax, .mov .rax (.mem (at_ .rcx (tailOff - 8))),
        .alu .xor .rax (.mem (at_ .r12 8)), .store (at_ .rcx (tailOff - 8)) .rax] s = some s' ∧
      s'.mem = xor2Mem s.mem (W + BitVec.ofNat 64 32 + BitVec.ofNat 64 (T - 16))
        (W + BitVec.ofNat 64 32 + BitVec.ofNat 64 (T - 16)) D ∧
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have e : W + BitVec.ofNat 64 32 + BitVec.ofNat 64 (T - 16) = W + BitVec.ofNat 64 (T + 16) := by
    rw [Offset.add_add, show 32 + (T - 16) = T + 16 by omega_arith]
  have e8 : W + BitVec.ofNat 64 32 + BitVec.ofNat 64 (T - 16) + BitVec.ofNat 64 8 = W + BitVec.ofNat 64 (T + 24) := by
    rw [e, Offset.add_add]
  have i (d : Nat) (hd : d + 8 ≤ 64) : InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 d) 8 :=
    h.inRW hrd hwr (by omega_arith)
  obtain ⟨s', run, m, g, rd, wr⟩ := xor2_ok s .rcx .r12 .rcx (tailOff - 16) 0 (tailOff - 16)
    (P := W + BitVec.ofNat 64 32 + BitVec.ofNat 64 (T - 16)) (Q := D)
    (C := W + BitVec.ofNat 64 32 + BitVec.ofNat 64 (T - 16))
    (by rw [hrcx, e, Offset.add_add]; rfl) (by rw [hrcx, e8, Offset.add_add]; rfl)
    (by rw [h12, k0]) (by rw [h12])
    (by rw [hrcx, e, Offset.add_add]; rfl) (by rw [hrcx, e8, Offset.add_add]; rfl)
    ⟨by decide, by decide, by decide⟩
    (by rw [e]; exact i _ (by omega_arith)) (by rw [e8]; exact i _ (by omega_arith))
    (by have := h.inRD hrd hwr (d := 0) (n := 8) (by decide); rwa [k0] at this)
    (h.inRD hrd hwr (by decide))
    (by rw [e]; exact h.inW hwr (by omega_arith)) (by rw [e8]; exact h.inW hwr (by omega_arith))
  exact ⟨s', run, m, g, rd, wr⟩

/-- What `longTail` leaves: `16 k` at `W + 144`, and the tail
`P[16k..] xorend D` at `W + 32`. -/
structure LTail (s₀ : State) (C D P W : Addr) (R L : Nat) (s s' : State) : Prop where
  regs : Regs s₀ C D P W R L s'
  frame : Frame [⟨W + BitVec.ofNat 64 32, 32⟩, ⟨W + BitVec.ofNat 64 144, 8⟩] s.mem s'.mem
  a : s'.mem.readW (W + BitVec.ofNat 64 144) 64 = BitVec.ofNat 64 (16 * kOf L)
  tail : Spec.Aes.bytesAt s'.mem (W + BitVec.ofNat 64 32) (L - 16 * kOf L) =
    Spec.Siv.xorend (Spec.Aes.bytesAt s.mem (P + BitVec.ofNat 64 (16 * kOf L)) (L - 16 * kOf L))
      (Spec.Aes.bytesAt s.mem D 16)

theorem longTail_wp (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s) (hL16 : 16 ≤ L) :
    WP isa longTail s (LTail s₀ C D P W R L s) := by
  have hwW := h.wW
  have hnl := h.lay.lt
  have hlt := h.lt
  have hT := kOf_tail hL16
  obtain ⟨s₁, run₁, cf₁, g₁, m₁, rd₁, wr₁⟩ := cmp17_ok hr.r14 hlt
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.seq (WP.mono (kBranch_wp (by rw [g₁, hr.r14]) hL16 hlt cf₁) fun s₂ ⟨rax₂, g₂, m₂, rd₂, wr₂⟩ => ?_)
  have hr₂ : Regs s₀ C D P W R L s₂ := hr.keep (fun r hr' => by
    rw [g₂ r (by rintro rfl; simp [calleeSaved] at hr') (by rintro rfl; simp [calleeSaved] at hr'), g₁])
    (by rw [rd₂, rd₁]) (by rw [wr₂, wr₁]) (by rw [m₂, m₁])
  obtain ⟨s₃, run₃, r13₃, rcx₃, rdx₃, r11₃, g₃, m₃, rd₃, wr₃⟩ := t1_ok h hr₂ rax₂ (by omega_arith)
  refine WP.seq (WP.of_runBlock ⟨s₃, run₃, ?_⟩)
  have rd₃' : s₃.rd = s₀.rd := by rw [rd₃, hr₂.rd]
  have wr₃' : s₃.wr = s₀.wr := by rw [wr₃, hr₂.wr]
  have dPT : (⟨P + BitVec.ofNat 64 (16 * kOf L), L - 16 * kOf L⟩ : Region).Disjoint
      ⟨W + BitVec.ofNat 64 32, L - 16 * kOf L⟩ :=
    (h.p_w.sub_left (h.sP (by omega_arith))).sub_right (h.sW (by omega_arith))
  refine WP.seq (WP.mono (copy_ok s₃ (by omega_arith) r13₃ rdx₃ rcx₃
    (fun i hi => by rw [Offset.add_add]; exact h.inRP rd₃' wr₃' (by omega_arith))
    (fun i hi => by rw [Offset.add_add]; exact h.inW wr₃' (by omega_arith)) dPT) fun s₄ h₄ => ?_)
  have g₄ (r : Reg) (h₁ : r ≠ .rax) (h₂ : r ≠ .r10) (h₃ : r ≠ .r13) (h₅ : r ≠ .rcx) (h₆ : r ≠ .rdx)
      (h₇ : r ≠ .r11) : s₄.gpr r = s₂.gpr r := by rw [h₄.other r h₁ h₂, g₃ r h₃ h₅ h₆ h₇]
  have hlen : (Spec.Aes.bytesAt s₃.mem (P + BitVec.ofNat 64 (16 * kOf L)) (L - 16 * kOf L)).length =
      L - 16 * kOf L := Proof.Cmac.bytesAt_length _ _ _
  have f₄ : Frame [⟨W + BitVec.ofNat 64 32, 32⟩] s₃.mem s₄.mem := by
    rw [h₄.mem]; exact writeBytes_frame _ _ _ (by
      rw [hlen]; simpa using Offset.contains_base (W + BitVec.ofNat 64 32) (d := 0) (n := L - 16 * kOf L) (k := 32)
        (by omega_arith) (by decide))
  have f₃ : Frame [⟨W + BitVec.ofNat 64 144, 8⟩] s₂.mem s₃.mem := by
    rw [m₃]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have a₄ : s₄.mem.readW (W + BitVec.ofNat 64 144) 64 = BitVec.ofNat 64 (16 * kOf L) := by
    rw [f₄.readW (w := 64) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint W (d := 144) (n := 8) (e := 32) (k := 32) (by omega_arith) (by omega_arith) (by omega_arith))
        (by decide), m₃, Mem.readW_writeW_self64]
  obtain ⟨s₅, run₅, r13₅, rcx₅, g₅, m₅, rd₅, wr₅⟩ := t2a_ok (P := P) (W := W) (L := L) (a := 16 * kOf L) (by omega_arith)
    (by rw [h₄.other _ (by decide) (by decide), r13₃])
    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.r14])
    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.r15])
    (by rw [h₄.other _ (by decide) (by decide), r11₃])
  obtain ⟨s₆, run₆, m₆, g₆, rd₆, wr₆⟩ := t2b_ok h hT.1 hT.2 rcx₅
    (by rw [g₅ _ (by decide) (by decide), g₄ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hr₂.r12]) (by rw [rd₅, h₄.rd, rd₃']) (by rw [wr₅, h₄.wr, wr₃'])
  refine WP.of_runBlock ⟨s₆, by
    rw [show ([.alu .sub .r13 (.reg .r11), .mov .rcx (.reg .r14),
        .alu .sub .rcx (.reg .r11), .alu .add .rcx (.reg .r15),
        .mov .rax (.mem (at_ .rcx (tailOff - 16))), .alu .xor .rax (.mem (at_ .r12 0)),
        .store (at_ .rcx (tailOff - 16)) .rax, .mov .rax (.mem (at_ .rcx (tailOff - 8))),
        .alu .xor .rax (.mem (at_ .r12 8)), .store (at_ .rcx (tailOff - 8)) .rax] : List Instr) =
        [.alu .sub .r13 (.reg .r11), .mov .rcx (.reg .r14),
        .alu .sub .rcx (.reg .r11), .alu .add .rcx (.reg .r15)] ++
        [.mov .rax (.mem (at_ .rcx (tailOff - 16))), .alu .xor .rax (.mem (at_ .r12 0)),
        .store (at_ .rcx (tailOff - 16)) .rax, .mov .rax (.mem (at_ .rcx (tailOff - 8))),
        .alu .xor .rax (.mem (at_ .r12 8)), .store (at_ .rcx (tailOff - 8)) .rax] from rfl,
      runBlock_append, run₅, Option.bind_some, run₆], ?_⟩
  have keep (r : Reg) (h₁ : r ≠ .rax) (h₂ : r ≠ .r10) (h₃ : r ≠ .r13) (h₅ : r ≠ .rcx) (h₆ : r ≠ .rdx)
      (h₇ : r ≠ .r11) : s₆.gpr r = s₂.gpr r := by rw [g₆ r h₁, g₅ r h₃ h₅, g₄ r h₁ h₂ h₃ h₅ h₆ h₇]
  have f₆ : Frame [⟨W + BitVec.ofNat 64 32, 32⟩] s₅.mem s₆.mem := by
    rw [m₆]; exact (xor2Mem_frame _ _ _ _).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨W + BitVec.ofNat 64 32, 32⟩, List.mem_singleton_self _,
        Offset.sub_base (W + BitVec.ofNat 64 32) (d := L - 16 * kOf L - 16) (n := 16) (k := 32) (by omega_arith)⟩
  refine ⟨⟨by rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.rbx],
      by rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.rbp],
      by rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.r12],
      by rw [g₆ _ (by decide), r13₅],
      by rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.r14],
      by rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.r15],
      by rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr₂.rsp],
      by rw [rd₆, rd₅, h₄.rd, rd₃'], by rw [wr₆, wr₅, h₄.wr, wr₃'],
      by rw [rnd_frame1 h (by decide) (by decide) f₆, m₅, rnd_frame1 h (by decide) (by decide) f₄,
        rnd_frame1 h (by decide) (by decide) f₃]; exact hr₂.rnd⟩, ?_, ?_, ?_⟩
  · have e₂ : s₂.mem = s.mem := by rw [m₂, m₁]
    rw [← e₂]
    exact ((f₃.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; simp, fun _ h => h⟩).trans
      (f₄.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; simp, fun _ h => h⟩)).trans
      (by rw [← m₅]; exact f₆.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; simp, fun _ h => h⟩)
  · rw [f₆.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith))
        (by decide), m₅, a₄]
  · have dD (r : Region) (hr : r ∈ [(⟨W + BitVec.ofNat 64 32, 32⟩ : Region)]) : (⟨D, 16⟩ : Region).Disjoint r := by
      simp only [List.mem_singleton] at hr; subst hr; exact h.d_w.sub_right (h.sW (by decide))
    have tD : (⟨W + BitVec.ofNat 64 32, L - 16 * kOf L⟩ : Region).Disjoint ⟨D, 16⟩ :=
      (h.d_w.sub_right (h.sW (by omega_arith))).symm
    have ws := bytesAt_writeBytes_self s₃.mem (W + BitVec.ofNat 64 32)
      (xs := Spec.Aes.bytesAt s₃.mem (P + BitVec.ofNat 64 (16 * kOf L)) (L - 16 * kOf L)) (by rw [hlen]; omega_arith)
    rw [hlen] at ws
    rw [m₆, xorend_mem _ hT.1 (by rw [toNat_add_lt W hwW (by omega_using [h.lay.lt])]; omega_arith) tD, m₅, bytesAt_frame f₄ dD (by decide),
      h₄.mem, ws,
      bytesAt_frame f₃ (p := D) (n := 16) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact h.d_w.sub_right (h.sW (by decide))) (by decide),
      bytesAt_frame f₃ (p := P + BitVec.ofNat 64 (16 * kOf L)) (n := L - 16 * kOf L) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (h.p_w.sub_left (h.sP (by omega_arith))).sub_right (h.sW (by decide))) (by omega_arith), m₂, m₁]

/-! ## The calls -/

/-- The arguments of the update over the `k` blocks of `P`. -/
theorem m1_ok (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s) {out : Nat}
    (hout : out = 0 ∨ out = 112) (hL16 : 16 ≤ L)
    (ha : s.mem.readW (W + BitVec.ofNat 64 dbOff) 64 = BitVec.ofNat 64 (16 * kOf L)) :
    ∃ s', runBlock isa (.mov .rsi (.mem (at_ .r15 roundsOff)) :: zero16 .r15 out ++
        ([.mov .r8 (.mem (at_ .r15 dbOff)), .shift .shr .r8 4, .mov .rdi (.reg .rbx),
         .mov .rdx (.reg .r15), .alu .add .rdx (imm out), .mov .rcx (.reg .r13), .mov .r9 (.reg .r15),
         .alu .add .r9 (.imm g.x)] : List Instr)) s = some s' ∧ Regs s₀ C D P W R L s' ∧
      UA g s' C (W + BitVec.ofNat 64 out) P W R (kOf L) ∧
      s'.mem = zero2 s.mem (W + BitVec.ofNat 64 out) := by
  have hT := kOf_tail hL16
  have hlt := h.lt
  obtain ⟨t, run₀, rsi₀, -, m₀, -, -, -, -, hrt⟩ := h.rsi_ok hr
  obtain ⟨s₁, run₁, m₁, g₁, rd₁, wr₁⟩ := h.zero16_ok hrt.r15 hrt.wr (d := out) (by omega_arith)
  have hr₁ := hrt.keep (fun r hr' => g₁ r (by rintro rfl; simp [calleeSaved] at hr')) rd₁ wr₁
    (by rw [m₁]; exact rnd_zero2 h t.mem (by omega_arith) (by unfold roundsOff saveOff; omega_arith))
  have rsi₁ : s₁.gpr .rsi = BitVec.ofNat 64 R := by rw [g₁ _ (by decide), rsi₀]
  have ha₁ : s₁.mem.readW (W + BitVec.ofNat 64 dbOff) 64 = BitVec.ofNat 64 (16 * kOf L) := by
    rw [m₁, m₀, zero2, (frame_store2 _ _ _).readW (w := 64) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint W (d := dbOff) (n := 8) (e := out) (k := 16) (by simp only [dbOff]; omega_arith)
        (by simp only [dbOff]; omega_arith) (by omega_arith)) (by decide), ha]
  have r := h.inRW hr₁.rd hr₁.wr (d := dbOff) (n := 8) (by decide)
  have e₂ := sx_ofNat (show out < 2 ^ 31 by omega_arith)
  have e₅ := shr4 (show 16 * kOf L < 2 ^ 64 by omega_arith)
  obtain ⟨s₂, run₂, hr₂, rdi, rsi, rdx, rcx, r8, r9, m₂⟩ : ∃ s₂, runBlock isa
      [.mov .r8 (.mem (at_ .r15 dbOff)), .shift .shr .r8 4, .mov .rdi (.reg .rbx),
       .mov .rdx (.reg .r15), .alu .add .rdx (imm out), .mov .rcx (.reg .r13), .mov .r9 (.reg .r15),
       .alu .add .r9 (.imm g.x)] s₁ = some s₂ ∧ Regs s₀ C D P W R L s₂ ∧ s₂.gpr .rdi = C ∧
      s₂.gpr .rsi = BitVec.ofNat 64 R ∧ s₂.gpr .rdx = W + BitVec.ofNat 64 out ∧ s₂.gpr .rcx = P ∧
      s₂.gpr .r8 = BitVec.ofNat 64 (kOf L) ∧ s₂.gpr .r9 = W + BitVec.signExtend 64 g.x ∧ s₂.mem = s₁.mem := by
    refine ⟨_, by
      simp (config := {decide := true}) only [↓reduceIte, Nat.reduceSub, Nat.reducePow, imm, runBlock_cons, runStep_some, runBlock_nil, at_, exec,
        readSrc, execAlu, execShift, State.load64, State.ea, offset_nat, Option.bind_some, Option.map_some,
        gpr_setReg, gpr_arithFlags, gpr_setFlags, hr₁.r15, r]
      rfl, ?_⟩
    refine ⟨hr₁.keep (fun r hr' => ?_) rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gpr_setReg, gpr_setFlags]
    all_goals simp only [reduceCtorEq, ↓reduceIte, gpr_setReg, gpr_arithFlags, mem_setReg,
      mem_arithFlags, mem_setFlags, gpr_setFlags, hr₁.rbx, rsi₁, hr₁.r13, ha₁,
      e₂, e₅, Nat.mul_div_cancel_left _ (show 0 < 16 by decide)]
  refine ⟨s₂, by rw [runBlock_append, Env.runBlock_cons_split, run₀, Option.bind_some,
      run₁, Option.bind_some, run₂], hr₂,
    h.uargs hr₂.rd hr₂.wr hr₂.rsp (by omega_arith) (h.srcData₀ (by omega_arith) (by omega_arith)) (by omega_arith) rdi rsi rdx rcx r8 r9,
    by rw [m₂, m₁, m₀]⟩

theorem jOf_le (L : Nat) : jOf L ≤ 1 := by unfold jOf; split <;> omega_arith

theorem m2_ok {s : State} (h14 : s.gpr .r14 = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) :
    ∃ s₁, runBlock isa [.alu32 .xor .r8 (.reg .r8), .alu .cmp .r14 (imm 17)] s = some s₁ ∧ s₁.gpr .r8 = 0 ∧
      s₁.cf = some (decide (L < 17)) ∧ (∀ r, r ≠ .r8 → s₁.gpr r = s.gpr r) ∧
      s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  refine ⟨_, by
    simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu32_xor_self, execAlu,
      State.setReg32, Option.bind_some]
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg]
  · rw [cf_arithFlags]
    simp only [gpr_setReg, gpr_arithFlags, ite_false, reduceCtorEq, h14, sx_ofNat (show 17 < 2 ^ 31 by decide),
      toNat_ofNat hL, toNat_ofNat (show 17 < 2 ^ 64 by decide)]
  · intro r hr; simp [gpr_setReg, hr]
  all_goals rfl

/-- `j` in `r8`. -/
theorem jIte_wp {s : State} (h8 : s.gpr .r8 = 0) (hcf : s.cf = some (decide (L < 17))) :
    WP isa (.ite .b (.block []) (.block [.mov32 .r8 (imm 1)])) s fun s' =>
      s'.gpr .r8 = BitVec.ofNat 64 (jOf L) ∧ (∀ r, r ≠ .r8 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine WP.ite (decide (L < 17)) hcf (fun hb => WP.block_nil ?_) (fun hb => ?_)
  · have h17 : L < 17 := of_decide_eq_true hb
    exact ⟨by rw [h8]; simp [jOf, h17], fun _ _ => rfl, rfl, rfl, rfl⟩
  · have h17 : ¬ L < 17 := of_decide_eq_false hb
    refine WP.of_runBlock ⟨_, by
      simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, State.setReg32, Option.map_some]
      rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gpr_setReg_self]; simp [jOf, h17]
    · intro r hr; rw [gpr_setReg_of_ne _ _ hr]
    all_goals rfl

/-- The arguments of the update over the first `j` blocks of the tail. -/
theorem m3_ok (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s) {out : Nat}
    (hout : out = 0 ∨ out = 112) (h8 : s.gpr .r8 = BitVec.ofNat 64 (jOf L)) :
    ∃ s', runBlock isa [.mov .rdi (.reg .rbx), .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15),
        .alu .add .rdx (imm out), .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff),
        .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x), .store (at_ .r15 (dbOff + 8)) .r8] s = some s' ∧
      Regs s₀ C D P W R L s' ∧
      UA g s' C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W R (jOf L) ∧
      s'.mem = s.mem.writeW (W + BitVec.ofNat 64 (dbOff + 8)) (BitVec.ofNat 64 (jOf L)) := by
  have hj := jOf_le L
  have w := h.inW hr.wr (d := dbOff + 8) (n := 8) (by decide)
  have rR := h.inRW hr.rd hr.wr (d := roundsOff) (n := 8) (by decide)
  have e₂ := sx_ofNat (show out < 2 ^ 31 by omega_arith)
  obtain ⟨s', run, hr', rdi, rsi, rdx, rcx, r8, r9, m⟩ : ∃ s', runBlock isa [.mov .rdi (.reg .rbx),
      .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15), .alu .add .rdx (imm out), .mov .rcx (.reg .r15),
      .alu .add .rcx (imm tailOff), .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x),
      .store (at_ .r15 (dbOff + 8)) .r8] s = some s' ∧ Regs s₀ C D P W R L s' ∧ s'.gpr .rdi = C ∧
      s'.gpr .rsi = BitVec.ofNat 64 R ∧ s'.gpr .rdx = W + BitVec.ofNat 64 out ∧
      s'.gpr .rcx = W + BitVec.ofNat 64 32 ∧ s'.gpr .r8 = BitVec.ofNat 64 (jOf L) ∧
      s'.gpr .r9 = W + BitVec.signExtend 64 g.x ∧
      s'.mem = s.mem.writeW (W + BitVec.ofNat 64 (dbOff + 8)) (BitVec.ofNat 64 (jOf L)) := by
    refine ⟨_, by
      simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, imm, tailOff, runBlock_cons, runStep_some, runBlock_nil, at_,
        exec, readSrc, execAlu, State.load64, State.store64, State.ea, offset_nat, Option.bind_some, Option.map_some,
        gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags, rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags,
        hr.r15, w, rR]
      rfl, ?_⟩
    refine ⟨hr.keep (fun r hr' => ?_) rfl rfl ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [gpr_setReg, gpr_arithFlags, reduceCtorEq, ↓reduceIte]
    · exact Mem.readW_writeW_sep (Offset.sep W (by decide) (by decide) (by decide)) (by decide)
    all_goals simp only [reduceCtorEq, ↓reduceIte, gpr_setReg, gpr_arithFlags,
      hr.rbx, hr.rnd, h8, e₂,
      sx_ofNat (show 32 < 2 ^ 31 by decide)]
  exact ⟨s', run, hr', h.uargs hr'.rd hr'.wr hr'.rsp (by omega_arith)
    (h.srcWork (o := out) (t := 32) (n := 16 * jOf L) (by omega_arith) (by omega_arith) (by omega_arith)) (by omega_arith)
    rdi rsi rdx rcx r8 r9, m⟩

/-- The arguments of the finalization of the rest of the tail. -/
theorem m4_ok (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s) {out : Nat}
    (hout : out = 0 ∨ out = 112) (hL16 : 16 ≤ L)
    (ha : s.mem.readW (W + BitVec.ofNat 64 dbOff) 64 = BitVec.ofNat 64 (16 * kOf L))
    (hj : s.mem.readW (W + BitVec.ofNat 64 (dbOff + 8)) 64 = BitVec.ofNat 64 (jOf L)) :
    ∃ s', runBlock isa [.mov .rax (.mem (at_ .r15 (dbOff + 8))), .alu .add .rax (.reg .rax),
        .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax),
        .mov .r8 (.reg .r14), .alu .sub .r8 (.mem (at_ .r15 dbOff)), .alu .sub .r8 (.reg .rax),
        .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .alu .add .rcx (.reg .rax),
        .mov .rdi (.reg .rbx), .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15),
        .alu .add .rdx (imm out), .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x)] s = some s' ∧
      Regs s₀ C D P W R L s' ∧
      FA g s' C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 (32 + 16 * jOf L)) W
        (L - 16 * kOf L - 16 * jOf L) R ∧ s'.mem = s.mem := by
  have hT := kOf_tail hL16
  have hJ := jOf_rest hL16
  have hj1 := jOf_le L
  have hlt := h.lt
  have r₁ := h.inRW hr.rd hr.wr (d := dbOff + 8) (n := 8) (by decide)
  have r₂ := h.inRW hr.rd hr.wr (d := dbOff) (n := 8) (by decide)
  have rR := h.inRW hr.rd hr.wr (d := roundsOff) (n := 8) (by decide)
  have e₁ := dbl4 (jOf L) (by omega_arith)
  have e₂ := sx_ofNat (show out < 2 ^ 31 by omega_arith)
  have e₃ := Offset.ofNat_sub_ofNat (w := 64) (show 16 * kOf L ≤ L by omega_arith)
  have e₄ := Offset.ofNat_sub_ofNat (w := 64) (show 16 * jOf L ≤ L - 16 * kOf L by omega_arith)
  obtain ⟨s', run, hr', rdi, rsi, rdx, rcx, r8, r9, m⟩ : ∃ s', runBlock isa
      [.mov .rax (.mem (at_ .r15 (dbOff + 8))), .alu .add .rax (.reg .rax),
        .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax),
        .mov .r8 (.reg .r14), .alu .sub .r8 (.mem (at_ .r15 dbOff)), .alu .sub .r8 (.reg .rax),
        .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .alu .add .rcx (.reg .rax),
        .mov .rdi (.reg .rbx), .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15),
        .alu .add .rdx (imm out), .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x)] s = some s' ∧
      Regs s₀ C D P W R L s' ∧ s'.gpr .rdi = C ∧ s'.gpr .rsi = BitVec.ofNat 64 R ∧
      s'.gpr .rdx = W + BitVec.ofNat 64 out ∧ s'.gpr .rcx = W + BitVec.ofNat 64 (32 + 16 * jOf L) ∧
      s'.gpr .r8 = BitVec.ofNat 64 (L - 16 * kOf L - 16 * jOf L) ∧ s'.gpr .r9 = W + BitVec.signExtend 64 g.x ∧
      s'.mem = s.mem := by
    refine ⟨_, by
      simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, imm, tailOff, runBlock_cons, runStep_some, runBlock_nil, at_,
        exec, readSrc, execAlu, State.load64, State.ea, offset_nat, Option.bind_some, Option.map_some, gpr_setReg,
        gpr_arithFlags, mem_setReg, mem_arithFlags, rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags, hr.r15, r₁, r₂,
        rR]
      rfl, ?_⟩
    refine ⟨hr.keep (fun r hr' => ?_) rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [gpr_setReg, gpr_arithFlags, reduceCtorEq, ↓reduceIte]
    all_goals simp only [reduceCtorEq, ↓reduceIte, gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags,
      hr.rbx, hr.rnd, hr.r14, ha, hj, e₁, e₂, sx_ofNat (show 32 < 2 ^ 31 by decide), Offset.add_add, e₃, e₄]
  exact ⟨s', run, hr', h.fargs hr'.rd hr'.wr hr'.rsp (by omega_arith)
    (h.srcWork (o := out) (t := 32 + 16 * jOf L) (n := L - 16 * kOf L - 16 * jOf L) (by omega_arith) (by omega_arith)
      (by omega_arith)) (by omega_arith) rdi rsi rdx rcx r8 r9, m⟩

/-! ## The whole long case -/

/-- The regions `longMac` writes. -/
abbrev macRegions (g : Lay) (W : Addr) (out : Nat) (sp : Addr) : List Region :=
  [⟨W + BitVec.ofNat 64 out, 16⟩, ⟨W + BitVec.ofNat 64 144, 16⟩, ⟨W + BitVec.ofNat 64 256, g.xn⟩, below sp 16]

/-- What `longMac` leaves: CMAC's last step on the tail's last bytes, after the
`k` blocks of `P` and the first `j` blocks of the tail, all as they were. -/
structure LMac (g : Lay) (s₀ : State) (C D P W : Addr) (R L out : Nat) (s s' : State) : Prop where
  regs : Regs s₀ C D P W R L s'
  frame : Frame (macRegions g W out (s₀.gpr .rsp)) s.mem s'.mem
  out : Spec.Aes.bytesAt s'.mem (W + BitVec.ofNat 64 out) 16 =
    Spec.Cmac.aesWith R (Spec.Aes.bytesAt s.mem C (16 * (R + 1)))
      (Spec.Cmac.xor (Spec.Cmac.lastBlock 16 (Spec.Aes.bytesAt s.mem (C + BitVec.ofNat 64 240) 16)
          (Spec.Aes.bytesAt s.mem (C + BitVec.ofNat 64 256) 16)
          (Spec.Aes.bytesAt s.mem (W + BitVec.ofNat 64 (32 + 16 * jOf L)) (L - 16 * kOf L - 16 * jOf L)))
        (Spec.Cmac.chain (Spec.Cmac.aesWith R (Spec.Aes.bytesAt s.mem C (16 * (R + 1))))
          (Spec.Cmac.chain (Spec.Cmac.aesWith R (Spec.Aes.bytesAt s.mem C (16 * (R + 1)))) (Spec.Cmac.zeros 16)
            (Spec.Cmac.blocks 16 (Spec.Aes.bytesAt s.mem P (16 * kOf L))))
          (Spec.Cmac.blocks 16 (Spec.Aes.bytesAt s.mem (W + BitVec.ofNat 64 32) (16 * jOf L)))))

theorem longMac_wp (v : UpdateImpl) (K : Calls v g) (h : Env g s₀ C D P W R L) {s₁ : State} (hr₁ : Regs s₀ C D P W R L s₁)
    (hL16 : 16 ≤ L) {out : Nat} (hout : out = 0 ∨ out = 112)
    (ha : s₁.mem.readW (W + BitVec.ofNat 64 144) 64 = BitVec.ofNat 64 (16 * kOf L)) :
    WP isa (longMac g.x v.callee v.ctr.callee v.ctr.suffix out) s₁ (LMac g s₀ C D P W R L out s₁) := by
  have hwW := h.wW
  have hxle := h.xle
  have hlt := h.lt
  have hT := kOf_tail hL16
  have hJ := jOf_rest hL16
  have hj1 := jOf_le L
  have hRb : 16 * (R + 1) ≤ 240 := by rcases h.rounds with h | h | h <;> omega_arith
  obtain ⟨s₂, run₂, hr₂, u₂, m₂⟩ := m1_ok h hr₁ hout hL16 ha
  refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
  refine WP.seq (WP.mono (K.upd u₂) fun s₃ h₃ => ?_)
  have hro : out + 16 ≤ roundsOff := by rcases hout with rfl | rfl <;> decide
  have hr₃ := hr₂.keep h₃.saved h₃.rd h₃.wr (rnd_call h hr₂.rsp hro rfl h₃.frame)
  obtain ⟨s₄', run₄', r8₄', cf₄', g₄', m₄', rd₄', wr₄'⟩ := m2_ok hr₃.r14 hlt
  refine WP.seq (WP.of_runBlock ⟨s₄', run₄', ?_⟩)
  refine WP.seq (WP.mono (jIte_wp r8₄' cf₄') fun s₄ ⟨r8₄, g₄'', m₄'', rd₄'', wr₄''⟩ => ?_)
  have g₄ (r : Reg) (hr' : r ≠ .r8) : s₄.gpr r = s₃.gpr r := by rw [g₄'' r hr', g₄' r hr']
  have m₄ : s₄.mem = s₃.mem := by rw [m₄'', m₄']
  have rd₄ : s₄.rd = s₃.rd := by rw [rd₄'', rd₄']
  have wr₄ : s₄.wr = s₃.wr := by rw [wr₄'', wr₄']
  have hr₄ := hr₃.keepM (fun r hr' => g₄ r (by rintro rfl; simp [calleeSaved] at hr')) rd₄ wr₄ m₄
  obtain ⟨s₅, run₅, hr₅, u₅, m₅⟩ := m3_ok h hr₄ hout r8₄
  refine WP.seq (WP.of_runBlock ⟨s₅, run₅, ?_⟩)
  refine WP.seq (WP.mono (K.upd u₅) fun s₆ h₆ => ?_)
  have hr₆ := hr₅.keep h₆.saved h₆.rd h₆.wr (rnd_call h hr₅.rsp hro rfl h₆.frame)
  -- The frames of the calls.
  have dO (d n : Nat) (hd : d + n ≤ 256) (hs : d + n ≤ out ∨ out + 16 ≤ d) (r : Region)
      (hr' : r ∈ [(⟨W + BitVec.ofNat 64 out, 16⟩ : Region), ⟨W + BitVec.ofNat 64 256, g.xn⟩, below (s₀.gpr .rsp) 16]) :
      (⟨W + BitVec.ofNat 64 d, n⟩ : Region).Disjoint r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact Offset.disjoint W hs (by omega_arith) (by omega_arith)
    · exact Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith)
    · exact (h.stk_w.sub_right (h.sW (by omega_arith))).symm
  have f₃ : Frame [⟨W + BitVec.ofNat 64 out, 16⟩, ⟨W + BitVec.ofNat 64 256, g.xn⟩, below (s₀.gpr .rsp) 16]
      s₂.mem s₃.mem := by rw [← hr₂.rsp]; exact h₃.frame
  have f₆ : Frame [⟨W + BitVec.ofNat 64 out, 16⟩, ⟨W + BitVec.ofNat 64 256, g.xn⟩, below (s₀.gpr .rsp) 16]
      s₅.mem s₆.mem := by rw [← hr₅.rsp]; exact h₆.frame
  have ha₆ : s₆.mem.readW (W + BitVec.ofNat 64 dbOff) 64 = BitVec.ofNat 64 (16 * kOf L) := by
    have c := Region.contains_self (W + BitVec.ofNat 64 dbOff) 8
    rw [f₆.readW c (dO 144 8 (by decide) (by omega_arith)) (by decide), m₅,
      Mem.readW_writeW_sep (Offset.sep W (d := dbOff) (n := 8) (e := dbOff + 8) (k := 8) (by decide) (by decide)
        (by decide)) (by decide), m₄, f₃.readW c (dO 144 8 (by decide) (by omega_arith)) (by decide), m₂, zero2,
      (frame_store2 _ _ _).readW (w := 64) c (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint W (d := dbOff) (n := 8) (e := out) (k := 16) (by simp only [dbOff]; omega_arith)
          (by simp only [dbOff]; omega_arith) (by omega_arith)) (by decide)]
    exact ha
  have hj₆ : s₆.mem.readW (W + BitVec.ofNat 64 (dbOff + 8)) 64 = BitVec.ofNat 64 (jOf L) := by
    rw [f₆.readW (Region.contains_self _ 8) (dO 152 8 (by decide) (by omega_arith)) (by decide), m₅,
      Mem.readW_writeW_self64]
  obtain ⟨s₇, run₇, hr₇, fa₇, m₇⟩ := m4_ok h hr₆ hout hL16 ha₆ hj₆
  refine WP.seq (WP.of_runBlock ⟨s₇, run₇, ?_⟩)
  refine WP.mono (K.fin _ fa₇) fun s₈ h₈ => ?_
  have f₈ : Frame [⟨W + BitVec.ofNat 64 out, 16⟩, ⟨W + BitVec.ofNat 64 256, g.xn⟩, below (s₀.gpr .rsp) 16]
      s₇.mem s₈.mem := by rw [← hr₇.rsp]; exact h₈.frame
  -- Everything after the tail, as one frame.
  have f₂ : Frame [⟨W + BitVec.ofNat 64 out, 16⟩] s₁.mem s₂.mem := by rw [m₂]; exact frame_store2 _ _ _
  have f₅ : Frame [⟨W + BitVec.ofNat 64 144, 16⟩] s₄.mem s₅.mem := by
    have c : (⟨W + BitVec.ofNat 64 144, 16⟩ : Region).Contains (W + BitVec.ofNat 64 (dbOff + 8)) 8 := by
      rw [show W + BitVec.ofNat 64 (dbOff + 8) = W + BitVec.ofNat 64 144 + BitVec.ofNat 64 8 from
        (Offset.add_add _ _ _).symm]
      exact Offset.contains_base _ (d := 8) (n := 8) (k := 16) (by decide) (by decide)
    rw [m₅]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ c
  let rs : List Region := [⟨W + BitVec.ofNat 64 out, 16⟩, ⟨W + BitVec.ofNat 64 144, 16⟩,
    ⟨W + BitVec.ofNat 64 256, g.xn⟩, below (s₀.gpr .rsp) 16]
  have sub (xs : List Region) (hx : ∀ r ∈ xs, r ∈ rs) : ∀ r ∈ xs, ∃ r' ∈ rs, Region.Sub r r' :=
    fun r hr => ⟨r, hx r hr, fun _ h => h⟩
  have f₄ : Frame rs s₃.mem s₄.mem := by rw [m₄]; exact Frame.refl _ _
  have f₇ : Frame rs s₆.mem s₇.mem := by rw [m₇]; exact Frame.refl _ _
  have g₂₅ : Frame rs s₁.mem s₅.mem :=
    (((f₂.sub (sub _ (by simp [rs]))).trans (f₃.sub (sub _ (by simp [rs])))).trans f₄).trans
      (f₅.sub (sub _ (by simp [rs])))
  have g₂₇ : Frame rs s₁.mem s₇.mem := (g₂₅.trans (f₆.sub (sub _ (by simp [rs])))).trans f₇
  have g₂₈ : Frame rs s₁.mem s₈.mem := g₂₇.trans (f₈.sub (sub _ (by simp [rs])))
  refine ⟨hr₇.keep h₈.saved h₈.rd h₈.wr (rnd_call h hr₇.rsp hro rfl h₈.frame), g₂₈, ?_⟩
  have dC {m : Mem} (hm : Frame rs s₁.mem m) {d n : Nat} (hd : d + n ≤ 512) :
      Spec.Aes.bytesAt m (C + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt s₁.mem (C + BitVec.ofNat 64 d) n :=
    bytesAt_frame hm (fun r hr => by
      have hc := h.c_w.sub_left (h.sC hd)
      simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hc.sub_right (h.sW (by omega_arith))
      · exact hc.sub_right (h.sW (by decide))
      · exact hc.sub_right h.sX
      · exact (h.stk_c.sub_right (h.sC hd)).symm) (by omega_arith)
  have dP {m : Mem} (hm : Frame rs s₁.mem m) {d n : Nat} (hd : d + n ≤ L) :
      Spec.Aes.bytesAt m (P + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt s₁.mem (P + BitVec.ofNat 64 d) n :=
    bytesAt_frame hm (fun r hr => by
      have hc := h.p_w.sub_left (h.sP hd)
      simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hc.sub_right (h.sW (by omega_arith))
      · exact hc.sub_right (h.sW (by decide))
      · exact hc.sub_right h.sX
      · exact (h.stk_p.sub_right (h.sP hd)).symm) (by omega_arith)
  have dT {m : Mem} (hm : Frame rs s₁.mem m) {d n : Nat} (hd : 32 ≤ d) (hd' : d + n ≤ 64) :
      Spec.Aes.bytesAt m (W + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt s₁.mem (W + BitVec.ofNat 64 d) n :=
    bytesAt_frame hm (fun r hr => by
      simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith)
      · exact Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith)
      · exact Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith)
      · exact (h.stk_w.sub_right (h.sW (by omega_arith))).symm) (by omega_arith)
  have F₂ : Frame rs s₁.mem s₂.mem := f₂.sub (sub _ (by simp [rs]))
  have o₅ : Spec.Aes.bytesAt s₅.mem (W + BitVec.ofNat 64 out) 16 = Spec.Aes.bytesAt s₄.mem (W + BitVec.ofNat 64 out) 16 :=
    bytesAt_frame f₅ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith))
      (by decide)
  have hz : Spec.Aes.bytesAt s₂.mem (W + BitVec.ofNat 64 out) 16 = Spec.Cmac.zeros 16 := by
    rw [m₂]; exact zero2_bytes _ _
  have sch₂ := dC F₂ (d := 0) (n := 16 * (R + 1)) (by omega_arith)
  have sch₅ := dC g₂₅ (d := 0) (n := 16 * (R + 1)) (by omega_arith)
  have sch₇ := dC g₂₇ (d := 0) (n := 16 * (R + 1)) (by omega_arith)
  rw [k0] at sch₂ sch₅ sch₇
  have k1 := dC g₂₇ (d := 240) (n := 16) (by decide)
  have k2 := dC g₂₇ (d := 256) (n := 16) (by decide)
  have pk := dP F₂ (d := 0) (n := 16 * kOf L) (by omega_arith)
  rw [k0] at pk
  have t₅ := dT g₂₅ (d := 32) (n := 16 * jOf L) (by decide) (by omega_arith)
  have t₇ := dT g₂₇ (d := 32 + 16 * jOf L) (n := L - 16 * kOf L - 16 * jOf L) (by omega_arith) (by omega_arith)
  rw [h₈.out, mn, sch₇, k1, k2, t₇, m₇, h₆.out, Proof.Cmac.Stream.blocksAt_eq, sch₅, t₅, o₅, m₄, h₃.out,
    Proof.Cmac.Stream.blocksAt_eq, sch₂, pk, hz]

/-- S2V's end for a string of a block or more, as `longMac` computes it. -/
theorem long_spec (ciph : Spec.Cmac.Cipher) (k1 k2 d p : List Byte) (hd : d.length = 16) (hL16 : 16 ≤ p.length) :
    ciph (Spec.Cmac.xor (Spec.Cmac.lastBlock 16 k1 k2
          ((Spec.Siv.xorend (p.drop (16 * kOf p.length)) d).drop (16 * jOf p.length)))
        (Spec.Cmac.chain ciph (Spec.Cmac.chain ciph (Spec.Cmac.zeros 16)
            (Spec.Cmac.blocks 16 (p.take (16 * kOf p.length))))
          (Spec.Cmac.blocks 16 ((Spec.Siv.xorend (p.drop (16 * kOf p.length)) d).take (16 * jOf p.length))))) =
      Spec.Siv.s2vFinish (Spec.Cmac.macWith ciph 16 k1 k2) d p := by
  have hT := kOf_tail hL16
  have hJ := jOf_rest hL16
  have hlT : (Spec.Siv.xorend (p.drop (16 * kOf p.length)) d).length = p.length - 16 * kOf p.length := by
    rw [Siv.length_xorend (by rw [List.length_drop, hd]; omega_arith), List.length_drop]
  rw [Siv.s2vFinish_long _ hd (a := 16 * kOf p.length) (by omega_arith)]
  generalize Spec.Siv.xorend (List.drop (16 * kOf p.length) p) d = tl at hlT ⊢
  conv => rhs; rw [← List.take_append_drop (16 * jOf p.length) tl]
  rw [← List.append_assoc, Siv.macWith_split₂ _ _ _ (by rw [List.length_take]; omega_arith)
      (by rw [List.length_take, hlT]; omega_arith) (by rw [List.length_drop, hlT]; omega_arith)
      (Or.inr (by rw [List.length_drop, hlT]; omega_arith)), Proof.Cmac.xor_comm]

theorem finishLong_wp (v : UpdateImpl) (K : Calls v g) (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s)
    (hL16 : 16 ≤ L) {out : Nat} (hout : out = 0 ∨ out = 112) :
    WP isa (.seq longTail (longMac g.x v.callee v.ctr.callee v.ctr.suffix out)) s (FinPost g s₀ C D P W R L out s) := by
  have hwW := h.wW
  have hxle := h.xle
  have hlt := h.lt
  have hT := kOf_tail hL16
  have hJ := jOf_rest hL16
  have hRb : 16 * (R + 1) ≤ 240 := by rcases h.rounds with h | h | h <;> omega_arith
  refine WP.seq (WP.mono (longTail_wp h hr hL16) fun s₁ h₁ => ?_)
  refine WP.mono (longMac_wp v K h h₁.regs hL16 hout h₁.a) fun s₂ h₂ => ?_
  have f₁ : Frame (finRegions g W out (s₀.gpr .rsp)) s.mem s₁.mem := h₁.frame.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨⟨W + BitVec.ofNat 64 144, 16⟩, by simp, Region.sub_prefix (by decide)⟩
  have f₂ : Frame (finRegions g W out (s₀.gpr .rsp)) s₁.mem s₂.mem := h₂.frame.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, fun _ h => h⟩
  refine ⟨h₂.regs, f₁.trans f₂, ?_⟩
  have dC {d n : Nat} (hd : d + n ≤ 512) :
      Spec.Aes.bytesAt s₁.mem (C + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt s.mem (C + BitVec.ofNat 64 d) n :=
    bytesAt_frame h₁.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (h.c_w.sub_left (h.sC hd)).sub_right (h.sW (by decide))
      · exact (h.c_w.sub_left (h.sC hd)).sub_right (h.sW (by decide))) (by omega_arith)
  have sch := dC (d := 0) (n := 16 * (R + 1)) (by omega_arith)
  have k1 := dC (d := 240) (n := 16) (by decide)
  have k2 := dC (d := 256) (n := 16) (by decide)
  rw [k0] at sch
  have pk : Spec.Aes.bytesAt s₁.mem P (16 * kOf L) = Spec.Aes.bytesAt s.mem P (16 * kOf L) :=
    bytesAt_frame h₁.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (h.p_w.sub_left (Region.sub_prefix (by omega_arith))).sub_right (h.sW (by decide))
      · exact (h.p_w.sub_left (Region.sub_prefix (by omega_arith))).sub_right (h.sW (by decide))) (by omega_arith)
  -- The tail, as the calls read it.
  have hTsplit : L - 16 * kOf L = 16 * jOf L + (L - 16 * kOf L - 16 * jOf L) := by omega_arith
  have tk := take_bytesAt s₁.mem (W + BitVec.ofNat 64 32) (a := 16 * jOf L) (b := L - 16 * kOf L - 16 * jOf L)
  have dr := drop_bytesAt s₁.mem (W + BitVec.ofNat 64 32) (a := 16 * jOf L) (b := L - 16 * kOf L - 16 * jOf L)
  rw [← hTsplit, h₁.tail] at tk dr
  rw [Offset.add_add] at dr
  have hLsplit : L = 16 * kOf L + (L - 16 * kOf L) := by omega_arith
  have pt := take_bytesAt s.mem P (a := 16 * kOf L) (b := L - 16 * kOf L)
  have pd := drop_bytesAt s.mem P (a := 16 * kOf L) (b := L - 16 * kOf L)
  rw [← hLsplit] at pt pd
  have hlP : (Spec.Aes.bytesAt s.mem P L).length = L := Proof.Cmac.bytesAt_length _ _ _
  have hs := long_spec (Spec.Siv.schedCiph s.mem C R) (Spec.Aes.bytesAt s.mem (C + 240) 16)
    (Spec.Aes.bytesAt s.mem (C + 256) 16) (Spec.Aes.bytesAt s.mem D 16) (Spec.Aes.bytesAt s.mem P L)
    (Proof.Cmac.bytesAt_length _ _ _) (by rw [hlP]; exact hL16)
  rw [hlP, pt, pd] at hs
  rw [h₂.out, sch, k1, k2, ← dr, ← tk, pk, Spec.Siv.ctxMac, ← hs]
  rfl

end VG.Proof.AesSiv.X86_64

end

/-! ### `AesSiv.X86_64.Finish`, which this module and modules that import it used -/

section

/-!
# AES-SIV on x86-64: finishing S2V (`finish`)

`finish` branches on `L < 16` to the short case (`finishShort_wp`) or the
long one (`finishLong_wp`), which leave S2V's end at `W + out`. Every
branch and loop in it is on `L`, and the arguments of its calls are the same
in two runs with the same pointers and lengths (`finish_rel`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesSiv.X86_64
open VG.Impl.CmacAes.X86_64 (at_)
open VG.Proof.CmacAes.X86_64 (k0 zero2 frame_store2)
open VG.Proof.CmacAes.Stream.X86_64 (toNat_ofNat)
open VG.Proof.Aes.X86_64 (Ctr32Impl)
open VG.Proof.CmacAes.X86_64 (UpdateImpl)

variable {g : Lay} {s₀ : State} {C D P W : Addr} {R L : Nat}

theorem cmp16_ok {s : State} (h14 : s.gpr .r14 = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) :
    ∃ s', runBlock isa [.alu .cmp .r14 (imm 16)] s = some s' ∧ s'.cf = some (decide (L < 16)) ∧
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some]
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cf_arithFlags, h14, sx_ofNat (by decide), toNat_ofNat hL, toNat_ofNat (by decide)]
  all_goals rfl

theorem FinPost.of_mem {s₁ s s' : State} {out : Nat} (hm : s₁.mem = s.mem) (h : FinPost g s₀ C D P W R L out s₁ s') :
    FinPost g s₀ C D P W R L out s s' :=
  ⟨h.regs, hm ▸ h.frame, hm ▸ h.out⟩

theorem finish_wp (v : UpdateImpl) (K : Calls v g) (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s)
    {out : Nat} (hout : out = 0 ∨ out = 112) :
    WP isa (finish g.x v.callee v.ctr.callee v.ctr.suffix out) s (FinPost g s₀ C D P W R L out s) := by
  obtain ⟨s₁, run₁, cf₁, g₁, m₁, rd₁, wr₁⟩ := cmp16_ok hr.r14 h.lt
  have hr₁ : Regs s₀ C D P W R L s₁ := hr.keepM (fun r _ => by rw [g₁]) rd₁ wr₁ m₁
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.ite (decide (L < 16)) cf₁ (fun hb => ?_) (fun hb => ?_)
  · exact WP.mono (finishShort_wp v.ctr K.toCCalls h hr₁ (of_decide_eq_true hb) hout) fun _ p => p.of_mem m₁
  · exact WP.mono (finishLong_wp v K h hr₁ (by have := of_decide_eq_false hb; omega_using [this]) hout) fun _ p => p.of_mem m₁

/-! ## Constant time -/

/-- A slot of the working space below `W + 160`, apart from the state at
`W + out`, keeps its value across an update. -/
theorem upd_keep (v : UpdateImpl) (K : Calls v g) (h : Env g s₀ C D P W R L) {s : State} (hr : Regs s₀ C D P W R L s) {out : Nat}
    (hout : out = 0 ∨ out = 112) {Q : Addr} {n : Nat}
    (hu : UA g s C (W + BitVec.ofNat 64 out) Q W R n)
    (S : Nat → Prop) (hS : ∀ d, S d → 144 ≤ d ∧ d + 8 ≤ 160) :
    WP isa (.call v.callee.name v.callee.code) s fun s' => Regs s₀ C D P W R L s' ∧
      ∀ d, S d → s'.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 := by
  refine WP.mono (K.upd hu) fun s' h' => ⟨hr.keep h'.saved h'.rd h'.wr
    (rnd_call h hr.rsp (o := out) (by rcases hout with rfl | rfl <;> decide) rfl h'.frame), fun d hd => ?_⟩
  have := hS d hd
  have hwW := h.wW
  refine h'.frame.readW (Region.contains_self _ 8) (fun r hr' => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact Offset.disjoint W (by omega_using [hout, this]) (by omega_using [this]) (by omega_using [hout])
  · exact h.dX (by omega_using [this])
  · rw [hr.rsp]; exact (h.stk_w.sub_right (h.sW (by omega_using [this]))).symm

/-- The pair of runs, with the same arguments. -/
abbrev RR (s₀ s₀' : State) (C D P W : Addr) (R L : Nat) (a b : State) : Prop :=
  Regs s₀ C D P W R L a ∧ Regs s₀' C D P W R L b

theorem short_rel (v : Ctr32Impl) (K : CCalls v g) {s₀' : State} (h : Env g s₀ C D P W R L) (h' : Env g s₀' C D P W R L)
    (hq : s₀.gpr .rsp = s₀'.gpr .rsp) (hL : L < 16) {out : Nat} (hout : out = 0 ∨ out = 112) :
    RelCT isa (RR s₀ s₀' C D P W R L) (.seq shortTail (shortMac g.x v.callee v.suffix out)) (RR s₀ s₀' C D P W R L) := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14, .r15, .rsp]) shortTail
      hc).isSome = true := ⟨_, by taint_decide⟩
  have hB' : ∀ o : Nat, o = 0 ∨ o = 112 → ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14, .r15,
      .rsp]) (.block (.mov .rsi (.mem (at_ .r15 roundsOff)) :: zero16 .r15 o ++
        [.mov .rdi (.reg .rbx), .mov .rdx (.reg .r15), .alu .add .rdx (imm o),
         .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .mov32 .r8 (imm 16), .mov .r9 (.reg .r15),
         .alu .add .r9 (.imm g.x)])) hc).isSome = true := by
    rintro o (rfl | rfl) <;> rcases h.lay with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ := hB' out hout
  have t₁ := (RelCT.taint (A := taint) (P := RR s₀ s₀' C D P W R L) _ (fun a b hab => regs_agree hq hab.1 hab.2)
    hA).wp (F₁ := Regs s₀ C D P W R L) (F₂ := Regs s₀' C D P W R L)
    fun a b hab => ⟨WP.mono (shortTail_wp h hab.1 hL) fun _ p => p.1, WP.mono (shortTail_wp h' hab.2 hL) fun _ p => p.1⟩
  have mpre {σ x : State} (hσ : Env g σ C D P W R L) (hx : Regs σ C D P W R L x) :
      WP isa (.block (.mov .rsi (.mem (at_ .r15 roundsOff)) :: zero16 .r15 out ++
        [.mov .rdi (.reg .rbx), .mov .rdx (.reg .r15), .alu .add .rdx (imm out),
         .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .mov32 .r8 (imm 16), .mov .r9 (.reg .r15),
         .alu .add .r9 (.imm g.x)])) x fun y => Regs σ C D P W R L y ∧
        FA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W 16 R := by
    obtain ⟨y, run, hy, fa, _⟩ := macPre_ok hσ hx hout
    exact WP.of_runBlock ⟨y, run, hy, fa⟩
  have t₂ := (RelCT.taint (A := taint) (P := RR s₀ s₀' C D P W R L) _ (fun a b hab => regs_agree hq hab.1 hab.2)
    hB).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧
      FA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W 16 R)
    (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧
      FA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W 16 R)
    fun a b hab => ⟨mpre h hab.1, mpre h' hab.2⟩
  have t₃ := (K.finRel ("vg_cmac_aes_finalize" ++ v.suffix)
    (P := fun a b => (Regs s₀ C D P W R L a ∧
      FA g a C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W 16 R) ∧
      Regs s₀' C D P W R L b ∧
      FA g b C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W 16 R)
    fun a b hab => ⟨_, _, _, _, _, _, hab.1.2, hab.2.2, by rw [hab.1.1.rsp, hab.2.1.rsp, hq]⟩).wp
    (F₁ := Regs s₀ C D P W R L) (F₂ := Regs s₀' C D P W R L)
    fun a b hab => ⟨WP.mono (K.fin _ hab.1.2) fun _ p => hab.1.1.keep p.saved p.rd p.wr
      (rnd_call h hab.1.1.rsp (o := out) (by rcases hout with rfl | rfl <;> decide) rfl p.frame),
      WP.mono (K.fin _ hab.2.2) fun _ p => hab.2.1.keep p.saved p.rd p.wr
      (rnd_call h' hab.2.1.rsp (o := out) (by rcases hout with rfl | rfl <;> decide) rfl p.frame)⟩
  exact (t₁.mono (fun _ _ h => h) fun _ _ h => h.2).seq ((t₂.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    (t₃.mono (fun _ _ h => h) fun _ _ h => h.2))

theorem long_rel (v : UpdateImpl) (K : Calls v g) {s₀' : State} (h : Env g s₀ C D P W R L) (h' : Env g s₀' C D P W R L)
    (hq : s₀.gpr .rsp = s₀'.gpr .rsp) (hL16 : 16 ≤ L) {out : Nat} (hout : out = 0 ∨ out = 112) :
    RelCT isa (RR s₀ s₀' C D P W R L) (.seq longTail (longMac g.x v.callee v.ctr.callee v.ctr.suffix out)) (RR s₀ s₀' C D P W R L) := by
  have hlt := h.lt
  have hj1 := jOf_le L
  have hwW := h.wW
  obtain ⟨_, hT⟩ : ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14, .r15, .rsp]) longTail
      hc).isSome = true := ⟨_, by taint_decide⟩
  have hM1' : ∀ o : Nat, o = 0 ∨ o = 112 → ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14,
      .r15, .rsp]) (.block (.mov .rsi (.mem (at_ .r15 roundsOff)) :: zero16 .r15 o ++
        [.mov .r8 (.mem (at_ .r15 dbOff)), .shift .shr .r8 4, .mov .rdi (.reg .rbx), 
         .mov .rdx (.reg .r15), .alu .add .rdx (imm o), .mov .rcx (.reg .r13), .mov .r9 (.reg .r15),
         .alu .add .r9 (.imm g.x)])) hc).isSome = true := by
    rintro o (rfl | rfl) <;> rcases h.lay with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hM1⟩ := hM1' out hout
  have hM3' : ∀ o : Nat, o = 0 ∨ o = 112 → ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14,
      .r15, .rsp]) (.block [.mov .rdi (.reg .rbx), .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15),
        .alu .add .rdx (imm o), .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff),
        .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x), .store (at_ .r15 (dbOff + 8)) .r8]) hc).isSome = true := by
    rintro o (rfl | rfl) <;> rcases h.lay with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hM3⟩ := hM3' out hout
  have hM4' : ∀ o : Nat, o = 0 ∨ o = 112 → ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14,
      .r15, .rsp]) (.block [.mov .rax (.mem (at_ .r15 (dbOff + 8))), .alu .add .rax (.reg .rax),
        .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax),
        .mov .r8 (.reg .r14), .alu .sub .r8 (.mem (at_ .r15 dbOff)), .alu .sub .r8 (.reg .rax),
        .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .alu .add .rcx (.reg .rax),
        .mov .rdi (.reg .rbx), .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15),
        .alu .add .rdx (imm o), .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x)]) hc).isSome = true := by
    rintro o (rfl | rfl) <;> rcases h.lay with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hM4⟩ := hM4' out hout
  obtain ⟨_, hM2⟩ : ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14, .r15, .rsp])
      (.block [.alu32 .xor .r8 (.reg .r8), .alu .cmp .r14 (imm 17)]) hc).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hI0⟩ : ∃ hc, (taint.check (Taint.ofRegs []) (.block []) hc).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hI1⟩ : ∃ hc, (taint.check (Taint.ofRegs []) (.block [.mov32 .r8 (imm 1)]) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  -- What each run keeps between the calls.
  let A := fun (x : State) => x.mem.readW (W + BitVec.ofNat 64 dbOff) 64 = BitVec.ofNat 64 (16 * kOf L)
  let J := fun (x : State) => x.mem.readW (W + BitVec.ofNat 64 (dbOff + 8)) 64 = BitVec.ofNat 64 (jOf L)
  have wT {σ x : State} (hσ : Env g σ C D P W R L) (hx : Regs σ C D P W R L x) :
      WP isa longTail x fun y => Regs σ C D P W R L y ∧ A y :=
    WP.mono (longTail_wp hσ hx hL16) fun _ p => ⟨p.regs, p.a⟩
  have wM1 {σ x : State} (hσ : Env g σ C D P W R L) (hx : Regs σ C D P W R L x) (ha : A x) :
      WP isa (.block (.mov .rsi (.mem (at_ .r15 roundsOff)) :: zero16 .r15 out ++
        [.mov .r8 (.mem (at_ .r15 dbOff)), .shift .shr .r8 4, .mov .rdi (.reg .rbx), 
         .mov .rdx (.reg .r15), .alu .add .rdx (imm out), .mov .rcx (.reg .r13), .mov .r9 (.reg .r15),
         .alu .add .r9 (.imm g.x)])) x fun y => Regs σ C D P W R L y ∧
        UA g y C (W + BitVec.ofNat 64 out) P W R (kOf L) ∧ A y := by
    obtain ⟨y, run, hy, u, m⟩ := m1_ok hσ hx hout hL16 ha
    refine WP.of_runBlock ⟨y, run, hy, u, ?_⟩
    show y.mem.readW _ 64 = _
    rw [m, zero2, (frame_store2 _ _ _).readW (w := 64) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint W (d := dbOff) (n := 8) (e := out) (k := 16) (by simp only [dbOff]; omega_using [hout])
        (by simp only [dbOff]; omega_using []) (by omega_using [hout])) (by decide)]
    exact ha
  have wU1 {σ x : State} (hσ : Env g σ C D P W R L) (hx : Regs σ C D P W R L x)
      (hu : UA g x C (W + BitVec.ofNat 64 out) P W R (kOf L)) (ha : A x) :
      WP isa (.call v.callee.name v.callee.code) x fun y => Regs σ C D P W R L y ∧ A y :=
    WP.mono (upd_keep v K hσ hx hout hu (fun d => d = dbOff) (fun d hd => by subst hd; decide))
      fun _ p => ⟨p.1, (p.2 dbOff rfl).trans ha⟩
  have wM2 {σ x : State} (hx : Regs σ C D P W R L x) (ha : A x) :
      WP isa (.block [.alu32 .xor .r8 (.reg .r8), .alu .cmp .r14 (imm 17)]) x fun y => Regs σ C D P W R L y ∧
        y.gpr .r8 = 0 ∧ y.cf = some (decide (L < 17)) ∧ A y := by
    obtain ⟨y, run, r8, cf, g, m, rd, wr⟩ := m2_ok hx.r14 hlt
    exact WP.of_runBlock ⟨y, run, hx.keepM (fun r hr => g r (by rintro rfl; simp [calleeSaved] at hr)) rd wr m, r8, cf,
      by show y.mem.readW _ 64 = _; rw [m]; exact ha⟩
  have wI {σ x : State} (hx : Regs σ C D P W R L x) (h8 : x.gpr .r8 = 0)
      (hcf : x.cf = some (decide (L < 17))) (ha : A x) :
      WP isa (.ite .b (.block []) (.block [.mov32 .r8 (imm 1)])) x fun y => Regs σ C D P W R L y ∧
        y.gpr .r8 = BitVec.ofNat 64 (jOf L) ∧ A y :=
    WP.mono (jIte_wp h8 hcf) fun y ⟨r8, g, m, rd, wr⟩ =>
      ⟨hx.keepM (fun r hr => g r (by rintro rfl; simp [calleeSaved] at hr)) rd wr m, r8,
        by show y.mem.readW _ 64 = _; rw [m]; exact ha⟩
  have wM3 {σ x : State} (hσ : Env g σ C D P W R L) (hx : Regs σ C D P W R L x)
      (h8 : x.gpr .r8 = BitVec.ofNat 64 (jOf L)) (ha : A x) :
      WP isa (.block [.mov .rdi (.reg .rbx), .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15),
        .alu .add .rdx (imm out), .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff),
        .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x), .store (at_ .r15 (dbOff + 8)) .r8]) x fun y => Regs σ C D P W R L y ∧
        UA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W R (jOf L) ∧
        A y ∧ J y := by
    obtain ⟨y, run, hy, u, m⟩ := m3_ok hσ hx hout h8
    refine WP.of_runBlock ⟨y, run, hy, u, ?_, ?_⟩
    · show y.mem.readW _ 64 = _
      rw [m, Mem.readW_writeW_sep (Offset.sep W (d := dbOff) (n := 8) (e := dbOff + 8) (k := 8) (by decide)
        (by decide) (by decide)) (by decide)]
      exact ha
    · show y.mem.readW _ 64 = _
      rw [m, Mem.readW_writeW_self64]
  have wU2 {σ x : State} (hσ : Env g σ C D P W R L) (hx : Regs σ C D P W R L x)
      (hu : UA g x C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W R (jOf L))
      (ha : A x) (hj : J x) :
      WP isa (.call v.callee.name v.callee.code) x fun y => Regs σ C D P W R L y ∧ A y ∧ J y :=
    WP.mono (upd_keep v K hσ hx hout hu (fun d => d = dbOff ∨ d = dbOff + 8)
        (fun d hd => by rcases hd with rfl | rfl <;> decide))
      fun _ p => ⟨p.1, (p.2 dbOff (Or.inl rfl)).trans ha, (p.2 (dbOff + 8) (Or.inr rfl)).trans hj⟩
  have wM4 {σ x : State} (hσ : Env g σ C D P W R L) (hx : Regs σ C D P W R L x) (ha : A x) (hj : J x) :
      WP isa (.block [.mov .rax (.mem (at_ .r15 (dbOff + 8))), .alu .add .rax (.reg .rax),
        .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax),
        .mov .r8 (.reg .r14), .alu .sub .r8 (.mem (at_ .r15 dbOff)), .alu .sub .r8 (.reg .rax),
        .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .alu .add .rcx (.reg .rax),
        .mov .rdi (.reg .rbx), .mov .rsi (.mem (at_ .r15 roundsOff)), .mov .rdx (.reg .r15),
        .alu .add .rdx (imm out), .mov .r9 (.reg .r15), .alu .add .r9 (.imm g.x)]) x fun y => Regs σ C D P W R L y ∧
        FA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 (32 + 16 * jOf L)) W
          (L - 16 * kOf L - 16 * jOf L) R := by
    obtain ⟨y, run, hy, fa, _⟩ := m4_ok hσ hx hout hL16 ha hj
    exact WP.of_runBlock ⟨y, run, hy, fa⟩
  -- The relations, segment by segment.
  have rT := (RelCT.taint (A := taint) (P := RR s₀ s₀' C D P W R L) _ (fun a b hab => regs_agree hq hab.1 hab.2)
    hT).wp (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧ A y) (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧ A y)
    fun a b hab => ⟨wT h hab.1, wT h' hab.2⟩
  have rM1 := (RelCT.taint (A := taint)
    (P := fun (a b : State) => (Regs s₀ C D P W R L a ∧ A a) ∧ Regs s₀' C D P W R L b ∧ A b) _
    (fun a b hab => regs_agree hq hab.1.1 hab.2.1) hM1).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧
      UA g y C (W + BitVec.ofNat 64 out) P W R (kOf L) ∧ A y)
    (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧
      UA g y C (W + BitVec.ofNat 64 out) P W R (kOf L) ∧ A y)
    fun a b hab => ⟨wM1 h hab.1.1 hab.1.2, wM1 h' hab.2.1 hab.2.2⟩
  have rU1 := (K.updRel
    (P := fun (a b : State) => (Regs s₀ C D P W R L a ∧
      UA g a C (W + BitVec.ofNat 64 out) P W R (kOf L) ∧ A a) ∧
      Regs s₀' C D P W R L b ∧ UA g b C (W + BitVec.ofNat 64 out) P W R (kOf L) ∧ A b)
    fun a b hab => ⟨_, _, _, _, _, _, hab.1.2.1, hab.2.2.1, by rw [hab.1.1.rsp, hab.2.1.rsp, hq]⟩).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧ A y) (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧ A y)
    fun a b hab => ⟨wU1 h hab.1.1 hab.1.2.1 hab.1.2.2, wU1 h' hab.2.1 hab.2.2.1 hab.2.2.2⟩
  have rM2 := (RelCT.taint (A := taint)
    (P := fun (a b : State) => (Regs s₀ C D P W R L a ∧ A a) ∧ Regs s₀' C D P W R L b ∧ A b) _
    (fun a b hab => regs_agree hq hab.1.1 hab.2.1) hM2).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧ y.gpr .r8 = 0 ∧ y.cf = some (decide (L < 17)) ∧ A y)
    (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧ y.gpr .r8 = 0 ∧ y.cf = some (decide (L < 17)) ∧ A y)
    fun a b hab => ⟨wM2 hab.1.1 hab.1.2, wM2 hab.2.1 hab.2.2⟩
  have rI := (RelCT.ite (P := fun (a b : State) =>
      (Regs s₀ C D P W R L a ∧ a.gpr .r8 = 0 ∧ a.cf = some (decide (L < 17)) ∧ A a) ∧
      Regs s₀' C D P W R L b ∧ b.gpr .r8 = 0 ∧ b.cf = some (decide (L < 17)) ∧ A b)
    (fun a b hab => by show a.cf = b.cf; rw [hab.1.2.2.1, hab.2.2.2.1])
    (RelCT.taint (A := taint) _ (fun _ _ _ => Taint.agree_ofRegs fun _ h => absurd h List.not_mem_nil) hI0)
    (RelCT.taint (A := taint) _ (fun _ _ _ => Taint.agree_ofRegs fun _ h => absurd h List.not_mem_nil) hI1)).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧ y.gpr .r8 = BitVec.ofNat 64 (jOf L) ∧ A y)
    (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧ y.gpr .r8 = BitVec.ofNat 64 (jOf L) ∧ A y)
    fun a b hab => ⟨wI hab.1.1 hab.1.2.1 hab.1.2.2.1 hab.1.2.2.2, wI hab.2.1 hab.2.2.1 hab.2.2.2.1 hab.2.2.2.2⟩
  have rM3 := (RelCT.taint (A := taint)
    (P := fun (a b : State) => (Regs s₀ C D P W R L a ∧ a.gpr .r8 = BitVec.ofNat 64 (jOf L) ∧ A a) ∧
      Regs s₀' C D P W R L b ∧ b.gpr .r8 = BitVec.ofNat 64 (jOf L) ∧ A b) _
    (fun a b hab => regs_agree hq hab.1.1 hab.2.1) hM3).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧
      UA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W R (jOf L) ∧ A y ∧ J y)
    (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧
      UA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W R (jOf L) ∧ A y ∧ J y)
    fun a b hab => ⟨wM3 h hab.1.1 hab.1.2.1 hab.1.2.2, wM3 h' hab.2.1 hab.2.2.1 hab.2.2.2⟩
  have rU2 := (K.updRel
    (P := fun (a b : State) => (Regs s₀ C D P W R L a ∧
      UA g a C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W R (jOf L) ∧ A a ∧ J a) ∧
      Regs s₀' C D P W R L b ∧
      UA g b C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 32) W R (jOf L) ∧ A b ∧ J b)
    fun a b hab => ⟨_, _, _, _, _, _, hab.1.2.1, hab.2.2.1, by rw [hab.1.1.rsp, hab.2.1.rsp, hq]⟩).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧ A y ∧ J y) (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧ A y ∧ J y)
    fun a b hab => ⟨wU2 h hab.1.1 hab.1.2.1 hab.1.2.2.1 hab.1.2.2.2, wU2 h' hab.2.1 hab.2.2.1 hab.2.2.2.1 hab.2.2.2.2⟩
  have rM4 := (RelCT.taint (A := taint)
    (P := fun (a b : State) => (Regs s₀ C D P W R L a ∧ A a ∧ J a) ∧ Regs s₀' C D P W R L b ∧ A b ∧ J b) _
    (fun a b hab => regs_agree hq hab.1.1 hab.2.1) hM4).wp
    (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧
      FA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 (32 + 16 * jOf L)) W
        (L - 16 * kOf L - 16 * jOf L) R)
    (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧
      FA g y C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 (32 + 16 * jOf L)) W
        (L - 16 * kOf L - 16 * jOf L) R)
    fun a b hab => ⟨wM4 h hab.1.1 hab.1.2.1 hab.1.2.2, wM4 h' hab.2.1 hab.2.2.1 hab.2.2.2⟩
  have rF := (K.finRel ("vg_cmac_aes_finalize" ++ v.ctr.suffix)
    (P := fun (a b : State) => (Regs s₀ C D P W R L a ∧
      FA g a C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 (32 + 16 * jOf L)) W
        (L - 16 * kOf L - 16 * jOf L) R) ∧ Regs s₀' C D P W R L b ∧
      FA g b C (W + BitVec.ofNat 64 out) (W + BitVec.ofNat 64 (32 + 16 * jOf L)) W
        (L - 16 * kOf L - 16 * jOf L) R)
    fun a b hab => ⟨_, _, _, _, _, _, hab.1.2, hab.2.2, by rw [hab.1.1.rsp, hab.2.1.rsp, hq]⟩).wp
    (F₁ := Regs s₀ C D P W R L) (F₂ := Regs s₀' C D P W R L)
    fun a b hab => ⟨WP.mono (K.fin _ hab.1.2) fun _ p => hab.1.1.keep p.saved p.rd p.wr
      (rnd_call h hab.1.1.rsp (o := out) (by rcases hout with rfl | rfl <;> decide) rfl p.frame),
      WP.mono (K.fin _ hab.2.2) fun _ p => hab.2.1.keep p.saved p.rd p.wr
      (rnd_call h' hab.2.1.rsp (o := out) (by rcases hout with rfl | rfl <;> decide) rfl p.frame)⟩
  exact (rT.mono (fun _ _ h => h) fun _ _ h => h.2).seq ((rM1.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    ((rU1.mono (fun _ _ h => h) fun _ _ h => h.2).seq ((rM2.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    ((rI.mono (fun _ _ h => h) fun _ _ h => h.2).seq ((rM3.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    ((rU2.mono (fun _ _ h => h) fun _ _ h => h.2).seq ((rM4.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    (rF.mono (fun _ _ h => h) fun _ _ h => h.2))))))))

theorem finish_rel (v : UpdateImpl) (K : Calls v g) {s₀' : State} (h : Env g s₀ C D P W R L) (h' : Env g s₀' C D P W R L)
    (hq : s₀.gpr .rsp = s₀'.gpr .rsp) {out : Nat} (hout : out = 0 ∨ out = 112) :
    RelCT isa (RR s₀ s₀' C D P W R L) (finish g.x v.callee v.ctr.callee v.ctr.suffix out) (RR s₀ s₀' C D P W R L) := by
  obtain ⟨_, hA⟩ : ∃ hc, (taint.check (Taint.ofRegs [.rbx, .r12, .r13, .r14, .r15, .rsp])
      (.block [.alu .cmp .r14 (imm 16)]) hc).isSome = true := ⟨_, by taint_decide⟩
  have w {σ x : State} (hx : Regs σ C D P W R L x) :
      WP isa (.block [.alu .cmp .r14 (imm 16)]) x fun y => Regs σ C D P W R L y ∧ y.cf = some (decide (L < 16)) := by
    obtain ⟨y, run, cf, g, m, rd, wr⟩ := cmp16_ok hx.r14 h.lt
    exact WP.of_runBlock ⟨y, run, hx.keepM (fun r _ => by rw [g]) rd wr m, cf⟩
  have a := (RelCT.taint (A := taint) (P := RR s₀ s₀' C D P W R L) _ (fun a b hab => regs_agree hq hab.1 hab.2)
    hA).wp (F₁ := fun (y : State) => Regs s₀ C D P W R L y ∧ y.cf = some (decide (L < 16)))
    (F₂ := fun (y : State) => Regs s₀' C D P W R L y ∧ y.cf = some (decide (L < 16)))
    fun a b hab => ⟨w hab.1, w hab.2⟩
  refine (a.mono (fun _ _ h => h) fun _ _ h => h.2).seq (RelCT.ite (fun a b hab => by
    show a.cf = b.cf; rw [hab.1.2, hab.2.2]) ?_ ?_)
  · by_cases hL : L < 16
    · exact (short_rel v.ctr K.toCCalls h h' hq hL hout).mono (fun _ _ p => ⟨p.1.1.1, p.1.2.1⟩) fun _ _ p => p
    · exact RelCT.of_false fun a b hab => by
        have e := hab.2; rw [show isa.eval .b a = a.cf from rfl, hab.1.1.2] at e; simp [hL] at e
  · by_cases hL : L < 16
    · exact RelCT.of_false fun a b hab => by
        have e := hab.2; rw [show isa.eval .b a = a.cf from rfl, hab.1.1.2] at e; simp [hL] at e
    · exact (long_rel v K h h' hq (by omega_using [hL]) hout).mono (fun _ _ p => ⟨p.1.1.1, p.1.2.1⟩) fun _ _ p => p

end VG.Proof.AesSiv.X86_64

end

end

/-! ### `AesSiv.X86_64.S2vAd`, which this module and modules that import it used -/

section

/-!
# AES-SIV on x86-64: a step of S2V over the associated data

After the CMAC of a component into the working space (`cmacOf_wp`), the code
doubles `D` in place and XORs the CMAC into it, so `D` is then
`dbl(D) ⊕ CMAC(S)` (`Spec.Siv.s2vStep`); then it moves to the next
descriptor and counts one fewer left (`adStep_wp`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesSiv.X86_64
open VG.Impl.CmacAes.X86_64 (at_)
open VG.Proof.CmacAes.X86_64 (offset_nat bytesAt_frame k0 dblMem dbl_ok dblMem_bytes)
open VG.Proof.CmacAes.Stream.X86_64 (toNat_ofNat)
open VG.Proof.Aes.X86_64 (Ctr32Impl)

theorem saved_le : ∀ p ∈ saved, p.2 + 8 ≤ 208 := by decide

theorem saved_ge : ∀ p ∈ saved, 160 ≤ p.2 := by decide

theorem saved_slots : Spill.Slots saved := by decide

theorem saved_all : ∀ r ∈ calleeSaved, r ≠ .rsp → r ≠ .rbp → r ∈ saved.map Prod.fst := by decide

variable {D W : Addr}

theorem one_out' {X Y : Region} (hw : X.Disjoint Y) : ∀ r ∈ [Y], X.Disjoint r := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact hw

theorem xorD_ok {s : State} (h12 : s.gpr .r12 = D) (h15 : s.gpr .r15 = W)
    (w₀ : InRegions s.wr D 8) (w₁ : InRegions s.wr (D + BitVec.ofNat 64 8) 8)
    (r₀ : InRegions (s.rd ++ s.wr) D 8) (r₁ : InRegions (s.rd ++ s.wr) (D + BitVec.ofNat 64 8) 8)
    (q₀ : InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 128) 8)
    (q₁ : InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 136) 8) :
    ∃ s', runBlock isa [.mov .rax (.mem (at_ .r12 0)), .alu .xor .rax (.mem (at_ .r15 stOff)),
        .store (at_ .r12 0) .rax, .mov .rax (.mem (at_ .r12 8)), .alu .xor .rax (.mem (at_ .r15 (stOff + 8))),
        .store (at_ .r12 8) .rax] s = some s' ∧
      s'.mem = (s.mem.writeW D (s.mem.readW D 64 ^^^ s.mem.readW (W + BitVec.ofNat 64 128) 64)).writeW
        (D + BitVec.ofNat 64 8)
        ((s.mem.writeW D (s.mem.readW D 64 ^^^ s.mem.readW (W + BitVec.ofNat 64 128) 64)).readW
            (D + BitVec.ofNat 64 8) 64 ^^^
          (s.mem.writeW D (s.mem.readW D 64 ^^^ s.mem.readW (W + BitVec.ofNat 64 128) 64)).readW
            (W + BitVec.ofNat 64 136) 64) ∧
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [reduceCtorEq, stOff, runBlock_cons, runStep_some, runBlock_nil, at_, exec,
      readSrc, execAlu, State.load64, State.store64, State.ea, offset_nat, k0, Option.bind_some, Option.map_some,
      gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags, rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags,
      ite_true, ite_false, h12, h15, w₀, w₁, r₀, r₁, q₀, q₁]
    rfl, ?_⟩
  refine ⟨rfl, fun r hr => ?_, rfl, rfl⟩
  simp [gpr_setReg, hr]

theorem adTail_ok {s : State} (h15 : s.gpr .r15 = W) (r₀ : InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 224) 8)
    (r₁ : InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 112) 8) (w₁ : InRegions s.wr (W + BitVec.ofNat 64 112) 8)
    (r₂ : InRegions (s.rd ++ s.wr) (W + BitVec.ofNat 64 120) 8) (w₂ : InRegions s.wr (W + BitVec.ofNat 64 120) 8) :
    ∃ s', runBlock isa [.mov .rbx (.mem (at_ .r15 ctxOff)),
        .mov .rax (.mem (at_ .r15 adsOff)), .alu .add .rax (imm 16), .store (at_ .r15 adsOff) .rax,
        .mov .rax (.mem (at_ .r15 leftOff)), .alu .sub .rax (imm 1), .store (at_ .r15 leftOff) .rax] s = some s' ∧
      s'.gpr .rbx = s.mem.readW (W + BitVec.ofNat 64 224) 64 ∧
      s'.mem = (s.mem.writeW (W + BitVec.ofNat 64 112) (s.mem.readW (W + BitVec.ofNat 64 112) 64 + 16)).writeW
        (W + BitVec.ofNat 64 120)
        ((s.mem.writeW (W + BitVec.ofNat 64 112) (s.mem.readW (W + BitVec.ofNat 64 112) 64 + 16)).readW
          (W + BitVec.ofNat 64 120) 64 - 1) ∧
      s'.zf = some ((s.mem.writeW (W + BitVec.ofNat 64 112) (s.mem.readW (W + BitVec.ofNat 64 112) 64 + 16)).readW
          (W + BitVec.ofNat 64 120) 64 - 1 == 0) ∧
      (∀ r, r ≠ .rax → r ≠ .rbx → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [reduceCtorEq, ctxOff, adsOff, leftOff, tOff, imm, runBlock_cons, runStep_some,
      runBlock_nil, at_, exec, readSrc, execAlu, State.load64, State.store64, State.ea, offset_nat,
      Option.bind_some, Option.map_some, gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags, rd_setReg,
      rd_arithFlags, wr_setReg, wr_arithFlags, ite_true, ite_false, h15, r₀, r₁, w₁, r₂, w₂]
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [reduceCtorEq, gpr_setReg, gpr_arithFlags, ite_true, ite_false]
  · simp only [sx_ofNat (show 16 < 2 ^ 31 by decide),
      sx_ofNat (show 1 < 2 ^ 31 by decide)]
    rfl
  · simp only [sx_ofNat (show 16 < 2 ^ 31 by decide), sx_ofNat (show 1 < 2 ^ 31 by decide)]
    rfl
  · intro r h₁ h₂; simp [gpr_setReg, h₁, h₂]
  all_goals rfl

/-- `adStep`: `dbl(D)` in place with the CMAC state XORed into it (the
context kept at `W + 224` while `rbx` holds `D`), then the descriptor pointer
at `W + 112` advanced by 16 and the count at `W + 120` decremented, ZF set
when it reaches 0. -/
theorem adStep_wp {s : State} (h12 : s.gpr .r12 = D) (h15 : s.gpr .r15 = W)
    {nW : Nat} (hnW : 256 ≤ nW) (hDw : (⟨D, 16⟩ : Region) ∈ s.wr) (hWw : (⟨W, nW⟩ : Region) ∈ s.wr)
    (hDW : (⟨D, 16⟩ : Region).Disjoint ⟨W, nW⟩) (_wD : D.toNat + 16 ≤ 2 ^ 64) (_wW : W.toNat + nW ≤ 2 ^ 64) :
    WP isa (.block adStep) s fun s' => s'.gpr .rbx = s.gpr .rbx ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .rbx → s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.zf = some (s.mem.readW (W + BitVec.ofNat 64 leftOff) 64 - 1 == 0) ∧
      Spec.Aes.bytesAt s'.mem D 16 =
        Spec.Siv.xor (Spec.Siv.dbl (Spec.Aes.bytesAt s.mem D 16)) (Spec.Aes.bytesAt s.mem (W + BitVec.ofNat 64 128) 16) ∧
      s'.mem.readW (W + BitVec.ofNat 64 adsOff) 64 = s.mem.readW (W + BitVec.ofNat 64 adsOff) 64 + 16 ∧
      s'.mem.readW (W + BitVec.ofNat 64 leftOff) 64 = s.mem.readW (W + BitVec.ofNat 64 leftOff) 64 - 1 ∧
      Frame [⟨D, 16⟩, ⟨W + BitVec.ofNat 64 112, 16⟩, ⟨W + BitVec.ofNat 64 224, 8⟩] s.mem s'.mem := by
  have inD (d : Nat) (hd : d + 8 ≤ 16) : InRegions s.wr (D + BitVec.ofNat 64 d) 8 :=
    ⟨_, hDw, Offset.contains_base D hd (by omega_arith)⟩
  have inW (d : Nat) (hd : d + 8 ≤ 256) : InRegions s.wr (W + BitVec.ofNat 64 d) 8 :=
    ⟨_, hWw, Offset.contains_base W (by omega_using [hd, hnW]) (by omega_using [hd])⟩
  have rr {a : Addr} (h : InRegions s.wr a 8) : InRegions (s.rd ++ s.wr) a 8 :=
    let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩
  have cD (d : Nat) (hd : d + 8 ≤ 16) : (⟨D, 16⟩ : Region).Contains (D + BitVec.ofNat 64 d) 8 :=
    Offset.contains_base D hd (by omega_arith)
  have dW {d n : Nat} (hd : d + n ≤ 256) (r : Region) (hr : r ∈ [(⟨D, 16⟩ : Region)]) :
      (⟨W + BitVec.ofNat 64 d, n⟩ : Region).Disjoint r := by
    simp only [List.mem_singleton] at hr; subst hr; exact hDW.symm.sub_left (Offset.sub_base W (by omega_using [hd, hnW]))
  -- The context saved, and `rbx` holding `D`.
  obtain ⟨s₁, run₁, m₁, b₁, g₁, rd₁, wr₁⟩ : ∃ s₁, runBlock isa [.store (at_ .r15 ctxOff) .rbx,
      .mov .rbx (.reg .r12)] s = some s₁ ∧ s₁.mem = s.mem.writeW (W + BitVec.ofNat 64 224) (s.gpr .rbx) ∧
      s₁.gpr .rbx = D ∧ (∀ r, r ≠ .rbx → s₁.gpr r = s.gpr r) ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    refine ⟨_, by
      simp only [ctxOff, runBlock_cons, runStep_some, runBlock_nil, at_, exec, readSrc, State.store64, State.ea,
        offset_nat, Option.map_some, h15, inW 224 (by decide), ite_true]
      rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rw [gpr_setReg_self]; exact h12
    · intro r hr; rw [gpr_setReg_of_ne _ _ hr]
    all_goals rfl
  -- The doubling.
  obtain ⟨s₂, run₂, m₂, g₂, rd₂, wr₂⟩ := dbl_ok s₁ b₁ (src := 0) (dst := 0)
    (by rw [rd₁, wr₁]; exact rr (inD 0 (by decide))) (by rw [rd₁, wr₁]; exact rr (inD (0 + 8) (by decide)))
    (by rw [wr₁]; exact inD 0 (by decide)) (by rw [wr₁]; exact inD (0 + 8) (by decide))
  have r12₂ : s₂.gpr .r12 = D := by
    rw [g₂ _ (by decide) (by decide) (by decide) (by decide), g₁ _ (by decide), h12]
  have r15₂ : s₂.gpr .r15 = W := by
    rw [g₂ _ (by decide) (by decide) (by decide) (by decide), g₁ _ (by decide), h15]
  have i₀ := inD 0 (by decide)
  rw [k0] at i₀
  obtain ⟨s₃, run₃, m₃, g₃, rd₃, wr₃⟩ := xorD_ok r12₂ r15₂ (by rw [wr₂, wr₁]; exact i₀)
    (by rw [wr₂, wr₁]; exact inD 8 (by decide)) (by rw [rd₂, wr₂, rd₁, wr₁]; exact rr i₀)
    (by rw [rd₂, wr₂, rd₁, wr₁]; exact rr (inD 8 (by decide)))
    (by rw [rd₂, wr₂, rd₁, wr₁]; exact rr (inW 128 (by decide)))
    (by rw [rd₂, wr₂, rd₁, wr₁]; exact rr (inW 136 (by decide)))
  have r15₃ : s₃.gpr .r15 = W := by rw [g₃ _ (by decide), r15₂]
  have e₃ : s₃.rd ++ s₃.wr = s.rd ++ s.wr := by rw [rd₃, wr₃, rd₂, wr₂, rd₁, wr₁]
  have ew : s₃.wr = s.wr := by rw [wr₃, wr₂, wr₁]
  obtain ⟨s₄, run₄, b₄, m₄, z₄, g₄, rd₄, wr₄⟩ := adTail_ok r15₃ (by rw [e₃]; exact rr (inW 224 (by decide)))
    (by rw [e₃]; exact rr (inW 112 (by decide))) (by rw [ew]; exact inW 112 (by decide))
    (by rw [e₃]; exact rr (inW 120 (by decide))) (by rw [ew]; exact inW 120 (by decide))
  -- What the doubling and the XOR write.
  have fd : Frame [⟨D, 16⟩] s₁.mem s₂.mem := by
    rw [m₂, dblMem]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (cD 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (cD (0 + 8) (by decide))
  have f₃ : Frame [⟨D, 16⟩] s₁.mem s₃.mem := by
    have c₀ := cD 0 (by decide)
    rw [k0] at c₀
    rw [m₃]
    exact (fd.writeW (List.mem_singleton_self _) _ c₀).writeW (List.mem_singleton_self _) _ (cD 8 (by decide))
  have f₁ : Frame [⟨W + BitVec.ofNat 64 224, 8⟩] s.mem s₁.mem := by
    rw [m₁]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ 8)
  have f₄ : Frame [⟨W + BitVec.ofNat 64 112, 16⟩] s₃.mem s₄.mem := by
    rw [m₄]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains W (d := 112) (e := 112) (n := 8)
      (k := 16) (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains W (d := 120) (e := 112) (n := 8) (k := 16) (by decide)
        (by decide) (by decide))
  -- The slots at `W + 112` and `W + 120` before the tail.
  have sl {d : Nat} (hd : d + 8 ≤ 224) : s₃.mem.readW (W + BitVec.ofNat 64 d) 64 =
      s.mem.readW (W + BitVec.ofNat 64 d) 64 := by
    rw [f₃.readW (Region.contains_self _ _) (dW (by omega_arith)) (by decide), f₁.readW (Region.contains_self _ _)
      (one_out' (Offset.disjoint W (by omega_arith) (by omega_arith) (by omega_arith))) (by decide)]
  have sep : Mem.Sep (W + BitVec.ofNat 64 120) (64 / 8) (W + BitVec.ofNat 64 112) (64 / 8) :=
    Offset.sep W (d := 120) (n := 8) (e := 112) (k := 8) (by decide) (by decide) (by decide)
  have l₃ : (s₃.mem.writeW (W + BitVec.ofNat 64 112) (s₃.mem.readW (W + BitVec.ofNat 64 112) 64 + 16)).readW
      (W + BitVec.ofNat 64 120) 64 = s.mem.readW (W + BitVec.ofNat 64 leftOff) 64 := by
    rw [Mem.readW_writeW_sep sep (by decide), sl (by decide)]; rfl
  rw [show adsOff = 112 from rfl, show leftOff = 120 from rfl]
  refine WP.of_runBlock ⟨s₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show adStep = [.store (at_ .r15 ctxOff) .rbx, .mov .rbx (.reg .r12)] ++ Impl.CmacAes.X86_64.dbl 0 0 ++
      [.mov .rax (.mem (at_ .r12 0)), .alu .xor .rax (.mem (at_ .r15 stOff)), .store (at_ .r12 0) .rax,
       .mov .rax (.mem (at_ .r12 8)), .alu .xor .rax (.mem (at_ .r15 (stOff + 8))), .store (at_ .r12 8) .rax] ++
      [.mov .rbx (.mem (at_ .r15 ctxOff)), .mov .rax (.mem (at_ .r15 adsOff)), .alu .add .rax (imm 16),
       .store (at_ .r15 adsOff) .rax, .mov .rax (.mem (at_ .r15 leftOff)), .alu .sub .rax (imm 1),
       .store (at_ .r15 leftOff) .rax] from rfl, runBlock_append, runBlock_append, runBlock_append, run₁,
      Option.bind_some, run₂, Option.bind_some, run₃, Option.bind_some, run₄]
  · rw [b₄, f₃.readW (Region.contains_self _ _) (dW (by decide)) (by decide), m₁, Mem.readW_writeW_self64]
  · intro r h₁ h₂ h₃ h₄ h₅
    rw [g₄ r h₁ h₅, g₃ r h₁, g₂ r h₁ h₂ h₃ h₄, g₁ r h₅]
  · rw [rd₄, rd₃, rd₂, rd₁]
  · rw [wr₄, wr₃, wr₂, wr₁]
  · rw [z₄, l₃]; rfl
  · -- The XOR, a word at a time, of `dbl(D)` and the state.
    have sepD : Mem.Sep (D + BitVec.ofNat 64 8) (64 / 8) D (64 / 8) := by
      simpa using Offset.sep D (d := 8) (n := 8) (e := 0) (k := 8) (by decide) (by decide) (by decide)
    have fw : Frame [⟨D, 16⟩] s₂.mem (s₂.mem.writeW D (s₂.mem.readW D 64 ^^^
        s₂.mem.readW (W + BitVec.ofNat 64 128) 64)) := by
      have c₀ := cD 0 (by decide)
      rw [k0] at c₀
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ c₀
    have e136 : W + BitVec.ofNat 64 136 = W + BitVec.ofNat 64 128 + BitVec.ofNat 64 8 := by
      rw [Offset.add_add]
    have d₄ : ∀ r ∈ [(⟨W + BitVec.ofNat 64 112, 16⟩ : Region)], (⟨D, 16⟩ : Region).Disjoint r :=
      one_out' (hDW.sub_right (Offset.sub_base W (by omega_using [hnW])))
    rw [bytesAt_frame f₄ d₄ (by decide), m₃, Proof.Cmac.bytesAt_store2, Mem.readW_writeW_sep sepD (by decide),
      fw.readW (Region.contains_self _ _) (fun r hr => dW (d := 136) (n := 8) (by decide) r hr) (by decide), e136,
      Proof.Cmac.xor_words]
    have hd := dblMem_bytes s₁.mem D 0 0
    rw [k0] at hd
    have dD : ∀ r ∈ [(⟨W + BitVec.ofNat 64 224, 8⟩ : Region)], (⟨D, 16⟩ : Region).Disjoint r :=
      one_out' (hDW.sub_right (Offset.sub_base W (by omega_using [hnW])))
    have d128 : ∀ r ∈ [(⟨W + BitVec.ofNat 64 224, 8⟩ : Region)],
        (⟨W + BitVec.ofNat 64 128, 16⟩ : Region).Disjoint r :=
      one_out' (Offset.disjoint W (by decide) (by omega_arith) (by omega_arith))
    rw [bytesAt_frame fd (fun r hr => dW (d := 128) (n := 16) (by decide) r hr) (by decide), m₂, hd,
      bytesAt_frame f₁ dD (by decide), bytesAt_frame f₁ d128 (by decide), Spec.Siv.dbl, Siv.xor_eq]
  · rw [m₄, Mem.readW_writeW_sep (Offset.sep W (d := 112) (n := 8) (e := 120) (k := 8) (by decide) (by decide)
      (by decide)) (by decide), Mem.readW_writeW_self64, sl (by decide)]
  · rw [m₄, Mem.readW_writeW_self64, l₃]; rfl
  · refine ((f₁.mono ?_).trans (f₃.mono ?_)).trans (f₄.mono ?_) <;> intro r hr <;>
      simp only [List.mem_singleton] at hr <;> subst hr <;> simp

end VG.Proof.AesSiv.X86_64

end

end

/-!
# AES-SIV on x86-64: the end of `vg_aes_siv_encrypt`

From S2V's state of the associated data on, `encrypt` finishes S2V with the
plaintext into the first 16 bytes of the working space (`finish_wp`), sets
the counter from that IV (`counter_ok`), encrypts the data in place with CTR
(`ctr_wp`) and restores the registers: the working space then starts with
the IV and the data is the ciphertext (`sealTail_wp`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesSiv.X86_64
open VG.Proof.CmacAes.X86_64 (bytesAt_frame k0)
open VG.Proof.Aes.X86_64 (Ctr32Impl)
open VG.Proof.CmacAes.X86_64 (UpdateImpl)

variable {g : Lay} {s₀ : State} {C D P W : Addr} {R L : Nat}

/-! ## What each step writes -/

/-- The regions the counter's two words are written to. -/
abbrev cntRegions (W : Addr) : List Region :=
  [⟨W + BitVec.ofNat 64 cntOff, 8⟩, ⟨W + BitVec.ofNat 64 (cntOff + 8), 8⟩]

theorem counter_frame (m : Mem) (W : Addr) (a b : BitVec 64) :
    Frame (cntRegions W) m ((m.writeW (W + BitVec.ofNat 64 cntOff) a).writeW (W + BitVec.ofNat 64 (cntOff + 8)) b) :=
  ((Frame.refl _ _).writeW List.mem_cons_self a (Region.contains_self (W + BitVec.ofNat 64 cntOff) 8)).writeW
    (List.mem_cons_of_mem _ List.mem_cons_self) b (Region.contains_self (W + BitVec.ofNat 64 (cntOff + 8)) 8)

/-! ## Ranges outside them -/

/-- A range of the working space outside what `finish` writes. -/
theorem fin_dis (h : Env g s₀ C D P W R L) {out d n : Nat} (hout : out + 16 ≤ 256) (hd : d + n ≤ 2560)
    (h1 : out + 16 ≤ d ∨ d + n ≤ out) (h2 : d + n ≤ 32 ∨ 64 ≤ d) (h3 : d + n ≤ 144 ∨ 160 ≤ d)
    (h4 : d + n ≤ 224 ∨ 232 ≤ d) (h5 : d + n ≤ 256) :
    ∀ r ∈ finRegions g W out (s₀.gpr .rsp), Region.Disjoint ⟨W + BitVec.ofNat 64 d, n⟩ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Offset.disjoint W (by omega_using [h1]) (by omega_using [hd]) (by omega_using [hout])
  · exact Offset.disjoint W (by omega_using [h2]) (by omega_using [hd]) (by omega_using [])
  · exact Offset.disjoint W (by omega_using [h3]) (by omega_using [hd]) (by omega_using [])
  · exact Offset.disjoint W (by omega_using [h4]) (by omega_using [hd]) (by omega_using [])
  · exact h.dX h5
  · exact (h.stk_w.sub_right (h.sW h5)).symm

/-- A region outside the working space and the stack, outside what `finish` writes. -/
theorem fin_out (h : Env g s₀ C D P W R L) {X : Region} {out : Nat} (hout : out + 16 ≤ 256) (hw : X.Disjoint ⟨W, g.n⟩)
    (hs : (below (s₀.gpr .rsp) 16).Disjoint X) : ∀ r ∈ finRegions g W out (s₀.gpr .rsp), X.Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw.sub_right (h.sW hout)
  · exact hw.sub_right (h.sW (by decide))
  · exact hw.sub_right (h.sW (by decide))
  · exact hw.sub_right (h.sW (by decide))
  · exact hw.sub_right h.sX
  · exact hs.symm

/-- A range of the working space outside what CTR writes. -/
theorem ctr_dis (h : Env g s₀ C D P W R L) {d n : Nat} (hd : d + n ≤ 256) (h1 : d + n ≤ 64 ∨ 112 ≤ d) :
    ∀ r ∈ ctrRegions g W P L (s₀.gpr .rsp), Region.Disjoint ⟨W + BitVec.ofNat 64 d, n⟩ r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h.p_w.symm.sub_left (h.sW (by omega_using [hd]))
  · exact Offset.disjoint W (by omega_using [h1]) (by omega_using [hd]) (by omega_using [])
  · exact h.dX hd
  · exact (h.stk_w.sub_right (h.sW (by omega_using [hd]))).symm

/-- A region outside the data, the working space and the stack, outside what CTR writes. -/
theorem ctr_out (h : Env g s₀ C D P W R L) {X : Region} (hp : X.Disjoint ⟨P, L⟩) (hw : X.Disjoint ⟨W, g.n⟩)
    (hs : (below (s₀.gpr .rsp) 16).Disjoint X) : ∀ r ∈ ctrRegions g W P L (s₀.gpr .rsp), X.Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hp
  · exact hw.sub_right (h.sW (by decide))
  · exact hw.sub_right h.sX
  · exact hs.symm

/-- A range of the working space outside the counter. -/
theorem cnt_dis {d n : Nat} (hd : d + n ≤ 2560) (h1 : d + n ≤ 64 ∨ 80 ≤ d) :
    ∀ r ∈ cntRegions W, Region.Disjoint ⟨W + BitVec.ofNat 64 d, n⟩ r := by
  intro r hr
  simp only [cntOff, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.disjoint W (by omega_using [h1]) (by omega_using [hd]) (by omega_using [])
  · exact Offset.disjoint W (by omega_using [h1]) (by omega_using [hd]) (by omega_using [])

/-- A region outside the working space, outside the counter. -/
theorem cnt_out (h : Env g s₀ C D P W R L) {X : Region} (hw : X.Disjoint ⟨W, g.n⟩) :
    ∀ r ∈ cntRegions W, X.Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hw.sub_right (h.sW (by decide))
  · exact hw.sub_right (h.sW (by decide))

theorem one_out {X Y : Region} (hw : X.Disjoint Y) : ∀ r ∈ [Y], X.Disjoint r := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact hw

/-! ## From S2V's end to the restore -/

/-- The registers, and the data pointer and length in their slots. -/
structure SPre (s₀ : State) (C D P W : Addr) (R L : Nat) (s : State) : Prop where
  regs : Regs s₀ C D P W R L s
  d208 : s.mem.readW (W + BitVec.ofNat 64 dataOff) 64 = P
  d216 : s.mem.readW (W + BitVec.ofNat 64 lenOff) 64 = BitVec.ofNat 64 L

/-- What `encrypt`'s and `decrypt`'s ends write: the data, the working space
and the stack. -/
abbrev endRegions (g : Lay) (W P : Addr) (L : Nat) (sp : Addr) : List Region := [⟨P, L⟩, ⟨W, g.n⟩, below sp 16]

theorem fin_sub (h : Env g s₀ C D P W R L) {out : Nat} (hout : out + 16 ≤ 256) :
    ∀ r ∈ finRegions g W out (s₀.gpr .rsp), ∃ r' ∈ endRegions g W P L (s₀.gpr .rsp), Region.Sub r r' := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sW (by omega_using [hout])⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sW (by decide)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sW (by decide)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sW (by decide)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sX⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ h => h⟩

theorem cnt_sub (h : Env g s₀ C D P W R L) :
    ∀ r ∈ cntRegions W, ∃ r' ∈ endRegions g W P L (s₀.gpr .rsp), Region.Sub r r' := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sW (by decide)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sW (by decide)⟩

theorem ctr_sub (h : Env g s₀ C D P W R L) :
    ∀ r ∈ ctrRegions g W P L (s₀.gpr .rsp), ∃ r' ∈ endRegions g W P L (s₀.gpr .rsp), Region.Sub r r' := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sW (by decide)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.sX⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ h => h⟩

/-- `encrypt` from S2V's state of the associated data at `D` on: S2V's end
with the plaintext into the first 16 bytes of the working space
(`finish_wp`), the counter from that IV (`counter_ok`), CTR over the data in
place (`ctr_wp`) and the restore of the registers saved in the working space. -/
theorem sealTail_wp (v : UpdateImpl) (K : Calls v g) (h : Env g s₀ C D P W R L) (hcp : (⟨C, 512⟩ : Region).Disjoint ⟨P, L⟩)
    (hPw : (⟨P, L⟩ : Region) ∈ s₀.wr) {s : State} (hs : SPre s₀ C D P W R L s) {gs : Reg → BitVec 64}
    (hsv : Spill.Saved s.mem W gs saved) :
    WP isa (.seq (finish g.x v.callee v.ctr.callee v.ctr.suffix 0) (.seq (.block (counter 0)) (.seq (ctr g.x v.ctr.callee) (.block restore)))) s
      fun s' => (∀ r ∈ saved.map Prod.fst, s'.gpr r = gs r) ∧ s'.gpr .rsp = s₀.gpr .rsp ∧
        s'.gpr .rbp = s₀.gpr .rbp ∧
        Frame (endRegions g W P L (s₀.gpr .rsp)) s.mem s'.mem ∧
        Spec.Siv.sealWith (Spec.Siv.ctxMac s.mem C R) (Spec.Siv.ctxCiph s.mem C R) (Spec.Aes.bytesAt s.mem D 16)
          (Spec.Aes.bytesAt s.mem P L) = (Spec.Aes.bytesAt s'.mem W 16, Spec.Aes.bytesAt s'.mem P L) := by
  have hRb : 16 * (R + 1) ≤ 240 := by rcases h.rounds with h | h | h <;> omega_using [h]
  have hL : L ≤ 2 ^ 64 := by have := h.lt; omega_using [this]
  refine WP.seq (WP.mono (finish_wp v K h hs.regs (Or.inl rfl)) fun s₂ h₂ => ?_)
  have f₂ := h₂.frame
  obtain ⟨s₃, run₃, m₃, g₃, rd₃, wr₃⟩ := counter_ok h h₂.regs.r15 h₂.regs.rd h₂.regs.wr
  have f₃ : Frame (cntRegions W) s₂.mem s₃.mem := m₃ ▸ counter_frame _ _ _ _
  have hr₃ : Regs s₀ C D P W R L s₃ := h₂.regs.keepF (fun r hr => g₃ r (by rintro rfl; revert hr; decide)
    (by rintro rfl; revert hr; decide)) rd₃ wr₃ f₃ (cnt_dis (d := roundsOff) (n := 8) (by decide) (by decide))
  refine WP.seq (WP.of_runBlock ⟨s₃, run₃, ?_⟩)
  -- The data pointer and its length, kept in their slots.
  have hslot {d : Nat} (hd : 208 ≤ d) (hd' : d + 8 ≤ 224) :
      s₃.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 := by
    rw [f₃.readW (Region.contains_self _ _) (cnt_dis (by omega_using [hd']) (by omega_using [hd])) (by decide),
      f₂.readW (Region.contains_self _ _) (fin_dis h (by decide) (by omega_using [hd']) (by omega_using [hd]) (by omega_using [hd]) (by omega_using [hd])
        (by omega_using [hd']) (by omega_using [hd'])) (by decide)]
  have h208 : s₃.mem.readW (W + BitVec.ofNat 64 dataOff) 64 = P := by
    rw [hslot (by decide) (by decide), hs.d208]
  have h216 : s₃.mem.readW (W + BitVec.ofNat 64 lenOff) 64 = BitVec.ofNat 64 L := by
    rw [hslot (by decide) (by decide), hs.d216]
  have hcnt : ∃ hi lo : BitVec 64, s₃.mem.readW (W + BitVec.ofNat 64 cntOff) 64 = bswap64 hi ∧
      s₃.mem.readW (W + BitVec.ofNat 64 (cntOff + 8)) 64 = bswap64 lo ∧
      (hi ++ lo : BitVec 128) = Spec.Gcm.ofBytes (Spec.Siv.counter (Spec.Aes.bytesAt s₂.mem W 16)) := by
    rw [m₃]; exact counter_cnt s₂.mem W
  refine WP.seq (WP.mono (ctr_wp v.ctr K.toCCalls h hcp hPw hr₃ (length_counter _) (counter_low _) hcnt h208 h216)
    fun s₄ h₄ => ?_)
  have f₄ := h₄.frame
  -- The saved registers.
  have hsv₄ : Spill.Saved s₄.mem W gs saved := by
    have hb (p : Reg × Nat) (hp : p ∈ saved) : 160 ≤ p.2 ∧ p.2 + 8 ≤ 208 := ⟨saved_ge p hp, saved_le p hp⟩
    refine (((hsv.frame f₂ fun p hp => ?_).frame f₃ fun p hp => ?_).frame f₄ fun p hp => ?_)
    · have := hb p hp
      exact fin_dis h (by decide) (by omega_using [this]) (by omega_using [this]) (by omega_using [this]) (by omega_using [this]) (by omega_using [this]) (by omega_using [this])
    · have := hb p hp; exact cnt_dis (by omega_using [this]) (by omega_using [this])
    · have := hb p hp; exact ctr_dis h (by omega_using [this]) (by omega_using [this])
  refine WP.mono (Spill.restore_ok .r15 saved gs s₄ (by decide) (fun p hp => by
      rw [h₄.regs.r15, h₄.regs.rd, h₄.regs.wr]; exact h.inRW rfl rfl (by have := saved_le p hp; omega_using [this]))
    (by rw [h₄.regs.r15]; exact hsv₄)) fun s₅ ⟨h₅a, h₅b, m₅, _, _⟩ => ?_
  have c₀ := ctr_dis h (d := 0) (n := 16) (by decide) (by decide)
  have d₀ := cnt_dis (W := W) (d := 0) (n := 16) (by decide) (by decide)
  rw [k0] at c₀ d₀
  -- The IV: S2V's end.
  have hv : Spec.Aes.bytesAt s₅.mem W 16 =
      Spec.Siv.s2vFinish (Spec.Siv.ctxMac s.mem C R) (Spec.Aes.bytesAt s.mem D 16) (Spec.Aes.bytesAt s.mem P L) := by
    have o₂ := h₂.out
    rw [k0] at o₂
    rw [m₅, bytesAt_frame f₄ c₀ (by decide), bytesAt_frame f₃ d₀ (by decide), o₂]
  -- The ciphertext: CTR of the data from the IV's counter.
  have hc : Spec.Aes.bytesAt s₅.mem P L =
      Spec.Siv.ctr (Spec.Siv.ctxCiph s.mem C R) (Spec.Siv.counter (Spec.Aes.bytesAt s₅.mem W 16))
        (Spec.Aes.bytesAt s.mem P L) := by
    rw [m₅, h₄.data, bytesAt_frame f₄ c₀ (by decide), bytesAt_frame f₃ d₀ (by decide),
      ctxCiph_frame f₃ (cnt_out h h.c_w) hRb, ctxCiph_frame f₂ (fin_out h (by decide) h.c_w h.stk_c) hRb,
      bytesAt_frame f₃ (cnt_out h h.p_w) hL, bytesAt_frame f₂ (fin_out h (by decide) h.p_w h.stk_p) hL]
  refine ⟨h₅a, by rw [h₅b _ (by decide), h₄.regs.rsp], by rw [h₅b _ (by decide), h₄.regs.rbp], ?_,
    by rw [hc, hv]; rfl⟩
  rw [m₅]
  exact ((f₂.sub (fin_sub h (by decide))).trans (f₃.sub (cnt_sub h))).trans (f₄.sub (ctr_sub h))

end VG.Proof.AesSiv.X86_64
