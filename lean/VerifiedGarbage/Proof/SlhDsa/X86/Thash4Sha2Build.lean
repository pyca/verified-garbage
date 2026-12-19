module

-- separate module: the symbolic execution of a lane's blocks, which changes to the pieces and the constant-time checks above it do not rebuild

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Lane
public import VerifiedGarbage.Proof.SlhDsa.Thash4Sha2Spec
public import VerifiedGarbage.Impl.SlhDsa.X86.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Absorb
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86.NoXmm

/-!
# SLH-DSA on x86 (32-bit), SHA2's `thash4`: where everything is

Untrusted: everything here is checked by Lean. The precondition of SHA2's
`thash4` (`Pre`, with 36 bytes of stack) implies SHAKE's (`Pre.shake`), whose
lemmas about the lanes, `work`, the arguments and the body's context
(`Thash4.Ctx`) this proof reuses. Between and within the lanes (`LB`): the
body's context, `esi` the lane, `ebp` = `len`, memory changed only in the
outputs before the lane, in `work` below its table and in the 20 bytes below
the body's stack pointer that the call of the compression function uses, and
the outputs before the lane written (`Done`). The blocks the code builds in
`work` (`Buf`: the bytes of `tail X` before `c`, zeros after), and the copy of
the hash value after the key's block (`Cont`).

## A lane's blocks

What `build` leaves for lane `k` (`build_wp`, `CS`): the blocks of
`tail X` (their bytes `tb X`, `Proof/SlhDsa/Thash4Sha2Spec.lean`) in
`work[BUF]`, the hash value after the key's block in `work[ST]`, and the
arguments of the compression function in `eax`, `ecx`, `edx` and `edi`. The
code zeroes the blocks (`zero_wp`), copies the hash value (`mid_wp`), forms
`ADRSᶜ` (`adrs_wp`), copies `M` (`msgBody_wp`) and stores the padding's `0x80`
and the bit length (`pad_wp`); the bytes stored so far are `Buf`'s.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4Sha2

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Proof.SlhDsa.X86.Thash4 (Ctx L32 LA WA E1 outsR out_eq k_stride)
open VG.Proof.SlhDsa.Thash4Sha2 (tb nbOf)
open VG.Spec.Sha3 (bytesAt)

/-- The precondition: SHA2's family, outputs of 16 bytes, 36 bytes of stack. -/
abbrev Pre : State → Prop := Thash4Pre sha2Fam 16 36

/-- SHA2's precondition implies SHAKE's, with less stack. -/
theorem Pre.shake {s : State} (hp : Pre s) : Thash4.Pre 16 s := by
  have hs : Region.Sub (below (s.gpr .esp) 28) (below (s.gpr .esp) 36) := below_sub (by decide) hp.sp
  exact ⟨hp.rd, hp.wr, by have := hp.sp; omega_using [this], hp.sp', hp.lanes_work, hp.lanes_ks, hp.work_ks,
    hp.args_lanes, hp.args_work, hp.args_ks, hp.ret_lanes, hp.ret_work, hp.ret_ks, hp.stk_lanes.sub_left hs,
    hp.stk_work.sub_left hs, hp.stk_ks.sub_left hs, hp.stk_args.sub_left hs, hp.lanes_fit, hp.work_fit, hp.ks_fit,
    hp.len_pos, hp.len_mod, hp.len_le, hp.out_fit, ⟨[], trivial⟩, trivial⟩

section
variable (s₀ : State)

/-- The blocks of each lane. -/
abbrev nb : Nat := nbOf (msgLen s₀)

/-- What the body may change before lane `k`: the outputs before it, `work`
below its table, and the 20 bytes below its stack pointer. -/
abbrev chg (k : Nat) : List Region := outsR 16 s₀ k ++ [⟨WA s₀, 1600⟩, below (E1 s₀) 20]

end

/-- The outputs before lane `k` are written, for every key whose table is
`work`'s on entry. -/
def Done (s₀ : State) (k : Nat) (m : Mem) : Prop :=
  ∀ pk, MidTable pk s₀.mem (WA s₀) → ∀ j < k, bytesAt m (outAt 16 s₀ j) 16 = sha2Th pk (msg s₀ j) 16

/-- Between and within lanes: lane `k` the current one. -/
structure LB (s₀ : State) (k : Nat) (s : State) : Prop where
  ctx : Ctx s₀ s
  esi : s.gpr .esi = L32 s₀ k
  ebp : s.gpr .ebp = arg s₀ 2
  frame : Frame (chg s₀ k) (P0 s₀).mem s.mem
  done : Done s₀ k s.mem

theorem bufR_work (s₀ : State) : Region.Sub ⟨WA s₀, 1600⟩ (workR s₀) := Region.sub_prefix (by simp [workLen])

namespace Pre

variable {s₀ : State} (hp : Pre s₀)
include hp

theorem len_lo : 56 ≤ msgLen s₀ := hp.len_ok.1
theorem len_hi : msgLen s₀ ≤ 608 := hp.len_ok.2.1
theorem len8 : msgLen s₀ % 8 = 0 := hp.len_mod
theorem len16 : msgLen s₀ % 16 = 0 := hp.len_ok.2.2
theorem sp36 : 36 ≤ (E0 s₀).toNat := hp.sp

theorem nb_pos : 1 ≤ nb s₀ := by have := hp.len_lo; simp only [nb, nbOf]; omega_using [this]
theorem nb_le : nb s₀ ≤ 10 := by have := hp.len_hi; simp only [nb, nbOf]; omega_using [this]
/-- The padding's `0x80` and the length are within the blocks, apart. -/
theorem nb_lo : msgLen s₀ - 26 + 9 ≤ 64 * nb s₀ := by
  have := hp.len_lo; simp only [nb, nbOf]; omega_using [this]
omit hp in
theorem nb_hi : 64 * nb s₀ ≤ msgLen s₀ + 46 := by simp only [nb, nbOf]; omega_using []

theorem e1_toNat : (E1 s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat (by have := hp.sp36; omega_using [this])

/-- The 20 bytes below the body's stack pointer are among the 36 below the entry's. -/
theorem stk_sub : Region.Sub (below (E1 s₀) 20) (below (E0 s₀) 36) :=
  below_inner (by decide) hp.sp36

theorem stk_args' : (argsR s₀ 4).Disjoint (below (E1 s₀) 20) := (hp.stk_args.sub_left hp.stk_sub).symm
theorem stk_lanes' : (below (E1 s₀) 20).Disjoint (lanesR s₀) := hp.stk_lanes.sub_left hp.stk_sub
theorem stk_work' : (below (E1 s₀) 20).Disjoint (workR s₀) := hp.stk_work.sub_left hp.stk_sub

theorem args_buf : (argsR s₀ 4).Disjoint ⟨WA s₀, 1600⟩ := hp.args_work.sub_right (bufR_work s₀)

/-- Output `j` is apart from `work`'s first 1600 bytes and the body's stack. -/
theorem out_buf {j : Nat} (hj : j < 4) : Region.Disjoint ⟨outAt 16 s₀ j, 16⟩ ⟨WA s₀, 1600⟩ :=
  (hp.shake.out_work hj).sub_right (bufR_work s₀)

theorem out_sub {j : Nat} (hj : j < 4) : Region.Sub ⟨outAt 16 s₀ j, 16⟩ (lanesR s₀) := by
  rw [out_eq 16 s₀]
  exact Proof.MlKem.X86.sub_of_contains (hp.shake.lane_contains hj (by have := hp.out_fit; omega_using [this]))

theorem out_stk {j : Nat} (hj : j < 4) : Region.Disjoint ⟨outAt 16 s₀ j, 16⟩ (below (E1 s₀) 20) :=
  (hp.stk_lanes'.sub_right (hp.out_sub hj)).symm

/-- Bytes `[o, o + m)` of lane `k` are apart from what the body changes,
but the outputs of the lanes from `k` on. -/
theorem lane_chg {k o m : Nat} (hk : k < 4) (h : o + m ≤ msgLen s₀) :
    ∀ r ∈ chg s₀ k, Region.Disjoint ⟨LA s₀ k + BitVec.ofNat 64 o, m⟩ r := by
  have hl := hp.len_le
  intro r hr
  simp only [chg, outsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact hp.shake.lane_out (by omega_using [hj, hk]) hk (by omega_using [hj]) (by omega_using [h, hl])
  · exact (hp.shake.lane_work hk (by omega_using [h, hl])).sub_right (bufR_work s₀)
  · exact (hp.stk_lanes'.sub_right (Proof.MlKem.X86.sub_of_contains
      (hp.shake.lane_contains hk (by omega_using [h, hl])))).symm

/-- Byte `q ≥ 1600` of `work` is apart from what the body changes. -/
theorem tab_chg {k q : Nat} (hk : k ≤ 4) (h₁ : 1600 ≤ q) (h₂ : q < workLen) :
    ∀ r ∈ chg s₀ k, Region.Disjoint ⟨WA s₀ + BitVec.ofNat 64 q, 1⟩ r := by
  have hw := hp.work_fit
  have hin : Region.Sub ⟨WA s₀ + BitVec.ofNat 64 q, 1⟩ (workR s₀) :=
    Proof.MlKem.X86.sub_of_contains (hp.shake.work_contains (by omega_using [h₂]))
  intro r hr
  simp only [chg, outsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact ((hp.shake.out_work (by omega_using [hj, hk])).sub_right hin).symm
  · exact Offset.disjoint_base _ h₁ (by simp only [workLen] at h₂ hw; omega_using [h₂])
  · exact (hp.stk_work'.sub_right hin).symm

/-- The table's bytes in the push's memory. -/
theorem tab_P0 {q : Nat} (h₂ : q < workLen) :
    (P0 s₀).mem (WA s₀ + BitVec.ofNat 64 q) = s₀.mem (WA s₀ + BitVec.ofNat 64 q) := by
  have hf := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by rw [Proof.MlKem.X86.saveRegs_len]; exact hp.shake.sp16)
  rw [Proof.MlKem.X86.saveRegs_len] at hf
  refine hf _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact hp.shake.frame_work _ hc (hp.shake.work_contains (o := q) (k := 1) (by omega_using [h₂]))

end Pre

/-! ## Registers and arithmetic -/

theorem upd_trans {s s₁ s₂ : State} {r : Reg} {v₁ v₂ : BitVec 32} (h₁ : Upd s s₁ r v₁) (h₂ : Upd s₁ s₂ r v₂) :
    Upd s s₂ r v₂ :=
  ⟨h₂.gpr, fun q hq => by rw [h₂.other _ hq, h₁.other _ hq], by rw [h₂.mem, h₁.mem], by rw [h₂.rd, h₁.rd],
    by rw [h₂.wr, h₁.wr], by rw [h₂.syms, h₁.syms]⟩

theorem arg_ofNat (s : State) (i : Nat) : arg s i = BitVec.ofNat 32 (arg s i).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofNat_shr {a : Nat} (n : Nat) (h : a < 2 ^ 32) : BitVec.ofNat 32 a >>> n = BitVec.ofNat 32 (a / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem ofNat_mul (a b : Nat) : BitVec.ofNat 32 a * BitVec.ofNat 32 b = BitVec.ofNat 32 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `r ← nb`, from `ebp = len`. -/
theorem wp_nbOf {r : Reg} {L : Nat} (he : s.gpr .ebp = BitVec.ofNat 32 L) (hL : L + 46 < 2 ^ 32)
    (k : ∀ s', Upd s s' r (BitVec.ofNat 32 (nbOf L)) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Thash4Sha2.nbOf r ++ is)) s Q := by
  show WP isa (.block (.mov r (.reg .ebp) :: .alu .add r (.imm 46) :: .shift .shr r 6 :: is)) s Q
  refine wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_shr (by decide) fun s₃ u₃ _ => k _ ?_
  refine upd_trans u₁ (upd_trans u₂ ?_)
  rw [u₂.gpr, u₁.gpr, he, show (46 : BitVec 32) = BitVec.ofNat 32 46 from rfl, ← BitVec.ofNat_add,
    ofNat_shr 6 hL] at u₃
  exact u₃

/-- `movzx d, byte [m]` -/
theorem wp_movzx8 {d : Reg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 1)
    (k : ∀ s', Upd s s' d ((s.mem a).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movzx8 d m :: is)) s Q :=
  cons (s' := s.setReg d ((s.mem a).setWidth 32)) (by simp [reduceExec, State.load8, ha, hin])
    (k _ (Upd.setReg _ _ _))

/-- `mov byte [m], r` -/
theorem wp_store8 {m : MemOp} {r : Reg8} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 1)
    (k : ∀ s', Mupd s s' (s.mem.writeW a ((s.gpr r.reg).setWidth 8)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store8 m r :: is)) s Q :=
  cons (s' := { s with mem := s.mem.writeW a ((s.gpr r.reg).setWidth 8) }) (by simp [reduceExec, State.store8, ha, hout])
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end

theorem setWidth8 (x : Byte) : (x.setWidth 32).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega_using [this]

/-- Byte `i` of a byte-swapped doubleword. -/
theorem bswap_byte (x : BitVec 32) {i : Nat} (hi : i < 4) :
    (bswap x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (3 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, bswap, BitVec.getLsbD_append]
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp +arith [hj] <;>
    (try intro h) <;> (try exact absurd h (by omega_using [hj, h]))

/-! ## Bytes in `work` -/

/-- The `n` bytes at `B` are `f`'s. -/
def Cont (m : Mem) (B : Addr) (f : Nat → Byte) (n : Nat) : Prop :=
  ∀ j < n, m (B + BitVec.ofNat 64 j) = f j

/-- The `N` bytes at `B`: before `c`, `f`'s; then zeros. -/
def Buf (m : Mem) (B : Addr) (f : Nat → Byte) (N c : Nat) : Prop :=
  ∀ j < N, m (B + BitVec.ofNat 64 j) = if j < c then f j else 0

/-- A write of `w` bytes at offset `c`, continuing `f`. -/
theorem buf_write {m : Mem} {B : Addr} {f : Nat → Byte} {N c w : Nat} {v : BitVec (8 * w)}
    (hb : Buf m B f N c) (hcw : c + w ≤ N) (hN : N < 2 ^ 64) (hv : ∀ i < w, v.extractLsb' (8 * i) 8 = f (c + i)) :
    Buf (m.write (B + BitVec.ofNat 64 c) w v) B f N (c + w) := by
  intro j hj
  simp only [Mem.write]
  rw [Offset.sub_toNat' B (d := c) (e := j) (by omega_using [hcw, hN]) (by omega_using [hj, hN])]
  by_cases h : c ≤ j
  · rw [ite_eq_left h]
    by_cases h' : j - c < w
    · rw [ite_eq_left h', ite_eq_left (show j < c + w by omega_using [h, h'])]
      have := hv (j - c) h'
      rwa [show c + (j - c) = j by omega_using [h]] at this
    · rw [ite_eq_right h', hb j hj, ite_eq_right (show ¬ j < c by omega_using [h, h']),
        ite_eq_right (show ¬ j < c + w by omega_using [h, h'])]
  · rw [ite_eq_right (show ¬ (if c ≤ j then j - c else 2 ^ 64 + j - c) < w by
      rw [ite_eq_right h]; omega_using [h, hcw, hN, hj]), hb j hj, ite_eq_left (show j < c by omega_using [h]),
      ite_eq_left (show j < c + w by omega_using [h])]

theorem buf_writeW32 {m : Mem} {B : Addr} {f : Nat → Byte} {N c : Nat} {v : BitVec 32}
    (hb : Buf m B f N c) (hcw : c + 4 ≤ N) (hN : N < 2 ^ 64) (hv : ∀ i < 4, v.extractLsb' (8 * i) 8 = f (c + i)) :
    Buf (m.writeW (B + BitVec.ofNat 64 c) v) B f N (c + 4) :=
  buf_write (w := 4) (v := v.setWidth (8 * (32 / 8))) hb hcw hN fun i hi => by rw [← hv i hi]; rfl

theorem buf_writeW8 {m : Mem} {B : Addr} {f : Nat → Byte} {N c : Nat} {v : BitVec 8}
    (hb : Buf m B f N c) (hcw : c + 1 ≤ N) (hN : N < 2 ^ 64) (hv : v = f c) :
    Buf (m.writeW (B + BitVec.ofNat 64 c) v) B f N (c + 1) :=
  buf_write (w := 1) (v := v.setWidth (8 * (8 / 8))) hb hcw hN fun i hi => by
    obtain rfl : i = 0 := by omega_using [hi]
    rw [Nat.add_zero, ← hv]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj]

/-- `Buf` through a write apart from its bytes. -/
theorem buf_write_sep {m : Mem} {B a : Addr} {f : Nat → Byte} {N c w : Nat} {v : BitVec (8 * w)}
    (hb : Buf m B f N c) (hs : Mem.Sep a w B N) (hN : N < 2 ^ 64) : Buf (m.write a w v) B f N c := by
  intro j hj
  rw [Mem.write_apply fun h => hs _ h (by rw [Mem.sub_ofNat_toNat B (by omega_using [hj, hN])]; exact hj)]
  exact hb j hj

/-- `Cont` through a write apart from its bytes. -/
theorem cont_write_sep {m : Mem} {B a : Addr} {f : Nat → Byte} {N w : Nat} {v : BitVec (8 * w)}
    (hb : Cont m B f N) (hs : Mem.Sep a w B N) (hN : N < 2 ^ 64) : Cont (m.write a w v) B f N := by
  intro j hj
  rw [Mem.write_apply fun h => hs _ h (by rw [Mem.sub_ofNat_toNat B (by omega_using [hj, hN])]; exact hj)]
  exact hb j hj

/-- A write of `w` bytes at offset `o`, continuing `f`'s first `o` bytes. -/
theorem cont_write {m : Mem} {B : Addr} {f : Nat → Byte} {o w : Nat} {v : BitVec (8 * w)}
    (hc : Cont m B f o) (hfit : o + w < 2 ^ 64) (hv : ∀ i < w, v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.write (B + BitVec.ofNat 64 o) w v) B f (o + w) := by
  intro j hj
  simp only [Mem.write]
  rw [Offset.sub_toNat' B (d := o) (e := j) (by omega_using [hfit]) (by omega_using [hj, hfit])]
  by_cases h : o ≤ j
  · rw [ite_eq_left h, ite_eq_left (by omega_using [h, hj])]
    have := hv (j - o) (by omega_using [h, hj])
    rwa [show o + (j - o) = j by omega_using [h]] at this
  · rw [ite_eq_right h, ite_eq_right (by omega_using [h, hfit, hj])]
    exact hc j (by omega_using [h])

theorem cont_writeW32 {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {v : BitVec 32}
    (hc : Cont m B f o) (hfit : o + 4 < 2 ^ 64) (hv : ∀ i < 4, v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f (o + 4) :=
  cont_write (w := 4) (v := v.setWidth (8 * (32 / 8))) hc hfit fun i hi => by rw [← hv i hi]; rfl

/-! ## Between and within the lanes -/

namespace LB

variable {s₀ s s' : State} {k : Nat}

/-- Code that writes only registers but `esp`, `ebx`, `esi` and `ebp`. -/
theorem regs (h : LB s₀ k s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem)
    (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx) (hsi : s'.gpr .esi = s.gpr .esi)
    (hbp : s'.gpr .ebp = s.gpr .ebp) : LB s₀ k s' :=
  ⟨h.ctx.regs hrd hwr hm hsp hbx, hsi.trans h.esi, hbp.trans h.ebp, by rw [hm]; exact h.frame,
    by rw [hm]; exact h.done⟩

/-- A write of a register but `esp`, `ebx`, `esi` and `ebp`. -/
theorem upd (h : LB s₀ k s) {r : Reg} {v : BitVec 32} (u : Upd s s' r v) (h₁ : Reg.esp ≠ r) (h₂ : Reg.ebx ≠ r)
    (h₃ : Reg.esi ≠ r) (h₄ : Reg.ebp ≠ r) : LB s₀ k s' :=
  h.regs u.rd u.wr u.mem (u.other _ h₁) (u.other _ h₂) (u.other _ h₃) (u.other _ h₄)

/-- Only the flags. -/
theorem flags (h : LB s₀ k s) (u : Fupd s s') : LB s₀ k s' :=
  h.regs u.rd u.wr u.mem (by rw [u.gpr]) (by rw [u.gpr]) (by rw [u.gpr]) (by rw [u.gpr])

/-- Memory changed only within `work`'s first 1600 bytes and the 20 bytes
below the body's stack pointer. -/
theorem mem (hp : Pre s₀) (hk : k ≤ 4) (h : LB s₀ k s) {rs : List Region}
    (hrs : ∀ r ∈ rs, Region.Sub r ⟨WA s₀, 1600⟩ ∨ Region.Sub r (below (E1 s₀) 20)) (hf : Frame rs s.mem s'.mem)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx)
    (hsi : s'.gpr .esi = s.gpr .esi) (hbp : s'.gpr .ebp = s.gpr .ebp) : LB s₀ k s' := by
  have hd : ∀ R : Region, R.Disjoint ⟨WA s₀, 1600⟩ → R.Disjoint (below (E1 s₀) 20) → ∀ r ∈ rs, R.Disjoint r :=
    fun R h₁ h₂ r hr => (hrs r hr).elim (fun h => h₁.sub_right h) (fun h => h₂.sub_right h)
  refine ⟨h.ctx.mem hp.shake hrd hwr hsp hbx hf (fun r hr => hd _ hp.args_buf hp.stk_args' r hr),
    hsi.trans h.esi, hbp.trans h.ebp, h.frame.trans (hf.sub fun r hr => ?_), fun pk hpk j hj => ?_⟩
  · rcases hrs r hr with h' | h'
    · exact ⟨⟨WA s₀, 1600⟩, by simp [chg], h'⟩
    · exact ⟨below (E1 s₀) 20, by simp [chg], h'⟩
  · rw [← h.done pk hpk j hj]
    exact Proof.MlKem.bytesAt_congr fun i hi => hf.bytes (R := ⟨outAt 16 s₀ j, 16⟩)
      (hd _ (hp.out_buf (by omega_using [hj, hk])) (hp.out_stk (by omega_using [hj, hk])))
      (show 16 ≤ 2 ^ 64 by decide) hi

/-- A store within `work`'s first 1600 bytes. -/
theorem store (hp : Pre s₀) (hk : k ≤ 4) (h : LB s₀ k s) {a : Addr} {w : Nat} {v : BitVec w}
    (u : Mupd s s' (s.mem.writeW a v)) (ha : (⟨WA s₀, 1600⟩ : Region).Contains a (w / 8)) : LB s₀ k s' :=
  h.mem hp hk (rs := [⟨WA s₀, 1600⟩]) (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact .inl fun _ h => h)
    (by rw [u.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ ha) u.rd u.wr
    (by rw [u.gpr]) (by rw [u.gpr]) (by rw [u.gpr]) (by rw [u.gpr])

/-- Byte `x` of lane `k`'s message. -/
theorem msgB (hp : Pre s₀) (hk : k < 4) (h : LB s₀ k s) {x : Nat} (hx : x < msgLen s₀) :
    s.mem (LA s₀ k + BitVec.ofNat 64 x) = (msg s₀ k).getD x 0 := by
  rw [← hp.shake.msg_P0 hk hx]
  have e := h.frame.bytes (R := ⟨LA s₀ k + BitVec.ofNat 64 x, 1⟩) (hp.lane_chg hk (by omega_using [hx]))
    (show 1 ≤ 2 ^ 64 by decide) (show 0 < 1 by decide)
  simpa using e

/-- Byte `q ≥ 1600` of `work`, as on entry. -/
theorem tab (hp : Pre s₀) (hk : k ≤ 4) (h : LB s₀ k s) {q : Nat} (h₁ : 1600 ≤ q) (h₂ : q < workLen) :
    s.mem (WA s₀ + BitVec.ofNat 64 q) = s₀.mem (WA s₀ + BitVec.ofNat 64 q) := by
  rw [← hp.tab_P0 h₂]
  have e := h.frame.bytes (R := ⟨WA s₀ + BitVec.ofNat 64 q, 1⟩) (hp.tab_chg hk h₁ h₂)
    (show 1 ≤ 2 ^ 64 by decide) (show 0 < 1 by decide)
  simpa using e

end LB


open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr cnt_next cnt_ne add_ofNat_add ofNat_sub_ofNat)
open VG.Proof.SlhDsa.X86.Thash4 (Ctx L32 LA WA E1 outsR out_eq k_stride)
open VG.Proof.SlhDsa.Thash4Sha2 (tb nbOf adrsIdx)
open VG.Impl.SlhDsa.X86 (at_ copyWords)

/-! ## Addresses -/

theorem addr_add (x : BitVec 32) (o d : Nat) : addr (x + BitVec.ofNat 32 o) d = addr x (o + d) := by
  simp only [addr, BitVec.add_assoc, BitVec.ofNat_add]

theorem add_ofNat (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

namespace Pre

variable {s₀ : State} (hp : Pre s₀)
include hp

/-- `[work + o + d]`. -/
theorem wk_addr {o d : Nat} (h : o + d < workLen) : addr (work s₀ + BitVec.ofNat 32 o) d = WA s₀ + BitVec.ofNat 64 (o + d) := by
  rw [addr_add]; exact hp.shake.work_addr h

/-- `[lane k + o + d]`. -/
theorem ln_addr {k o d : Nat} (hk : k < 4) (h : o + d < stride s₀) :
    addr (L32 s₀ k + BitVec.ofNat 32 o) d = LA s₀ k + BitVec.ofNat 64 (o + d) := by
  rw [addr_add]; exact hp.shake.lane_addr hk h

theorem stride_ge : 64 ≤ stride s₀ := by have := hp.out_fit; omega_using [this]
theorem len_le' : msgLen s₀ ≤ stride s₀ := hp.len_le

end Pre

/-! ## Counted loops -/

/-- A loop of `N ≥ 1` iterations, with the invariant `Inv i` after `i`. -/
theorem wp_count {body : Prog isa} {cnd : Cond} (Inv : Nat → State → Prop) {N : Nat} (hN : 0 < N)
    (hb : ∀ i < N, ∀ s, Inv i s → WP isa body s fun s' => Inv (i + 1) s' ∧ isa.eval cnd s' = some (decide (i + 1 < N)))
    {s : State} (h₀ : Inv 0 s) : WP isa (.loop body cnd) s (Inv N) := by
  refine WP.loop (M := isa) (fun n (t : State) => ∃ i, n = N - i ∧ i < N ∧ Inv i t)
    (fun n t hi => ?_) N s ⟨0, (Nat.sub_zero N).symm, hN, h₀⟩
  obtain ⟨i, hn, hi, ht⟩ := hi
  refine (hb i hi t ht).mono fun t' ⟨h', hc⟩ => ?_
  by_cases h : i + 1 < N
  · exact .inr ⟨by rw [hc, decide_eq_true h], N - (i + 1), by omega_using [hn, hi, h], i + 1, rfl, h, h'⟩
  · exact .inl ⟨by rw [hc, decide_eq_false h], by rw [show N = i + 1 by omega_using [hi, h]]; exact h'⟩

/-! ## 16-byte loads and stores -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `movdqu x, [b + o]`: only `x` changes. -/
theorem wp_ldx {d : XReg} {b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 16)
    (k : ∀ s', s'.xmm d = s.mem.readW (addr B o) 128 → s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd →
      s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquLoad d ⟨b, o⟩ :: is)) s Q :=
  cons (s' := s.setXmm d (s.mem.readW (addr B o) 128))
    (by simp only [reduceExec, State.load128, ea_mk, hb, hin, ite_true, Option.map_some])
    (k _ (by simp [State.setXmm]) rfl rfl rfl rfl)

/-- `movdqu [b + o], x`: only memory changes. -/
theorem wp_stx {b : Reg} {B : BitVec 32} {o : Nat} {r : XReg} (hb : s.gpr b = B)
    (hin : InRegions s.wr (addr B o) 16)
    (k : ∀ s', Mupd s s' (s.mem.writeW (addr B o) (s.xmm r)) → s'.xmm = s.xmm → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquStore ⟨b, o⟩ r :: is)) s Q := by
  refine cons (s' := { s with mem := s.mem.writeW (addr B o) (s.xmm r) }) ?_
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
  simp only [reduceExec, State.store128, ea_mk, hb, hin, ite_true]

/-- `pxor x, x`: `x` zeroed, nothing else changes. -/
theorem wp_pxor_self {d : XReg}
    (k : ∀ s', s'.xmm d = 0 → s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      WP isa (.block is) s' Q) :
    WP isa (.block (.xop (.bin .pxor d d) :: is)) s Q :=
  cons (s' := s.setXmm d (s.xmm d ^^^ s.xmm d)) rfl
    (k _ (by simp [State.setXmm]) rfl rfl rfl rfl)

end

/-- Byte `i` of a little-endian 16-byte read. -/
theorem readW128_byte (m : Mem) (a : Addr) {i : Nat} (hi : i < 16) :
    m (a + BitVec.ofNat 64 i) = (m.readW a 128).extractLsb' (8 * i) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 16) hi]
  simp only [Mem.readW]
  rfl

theorem buf_writeW128 {m : Mem} {B : Addr} {f : Nat → Byte} {N c : Nat} {v : BitVec 128}
    (hb : Buf m B f N c) (hcw : c + 16 ≤ N) (hN : N < 2 ^ 64) (hv : ∀ i < 16, v.extractLsb' (8 * i) 8 = f (c + i)) :
    Buf (m.writeW (B + BitVec.ofNat 64 c) v) B f N (c + 16) :=
  buf_write (w := 16) (v := v.setWidth (8 * (128 / 8))) hb hcw hN fun i hi => by rw [← hv i hi]; rfl

theorem cont_writeW128 {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {v : BitVec 128}
    (hc : Cont m B f o) (hfit : o + 16 < 2 ^ 64) (hv : ∀ i < 16, v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f (o + 16) :=
  cont_write (w := 16) (v := v.setWidth (8 * (128 / 8))) hc hfit fun i hi => by rw [← hv i hi]; rfl

/-- Code that changes no general-purpose register and no memory. -/
theorem LB.xmmOnly {s₀ s s' : State} {k : Nat} (h : LB s₀ k s) (hg : s'.gpr = s.gpr) (hm : s'.mem = s.mem)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : LB s₀ k s' :=
  h.regs hrd hwr hm (by rw [hg]) (by rw [hg]) (by rw [hg]) (by rw [hg])

/-! ## Zeroing the blocks -/

/-- The zeroing loop, after `i` rows of 16 bytes. -/
structure ZS (s₀ : State) (k i : Nat) (s : State) : Prop where
  lb : LB s₀ k s
  x0 : s.xmm .xmm0 = 0
  edx : s.gpr .edx = work s₀ + BitVec.ofNat 32 (16 * i)
  ecx : s.gpr .ecx = BitVec.ofNat 32 (4 * nb s₀ - i)
  buf : Cont s.mem (WA s₀) (fun _ => 0) (16 * i)

theorem arg2_eq (s₀ : State) : arg s₀ 2 = BitVec.ofNat 32 (msgLen s₀) := arg_ofNat s₀ 2

theorem zeroInit_wp {s₀ : State} (hp : Pre s₀) {k : Nat} {s : State} (h : LB s₀ k s) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.zeroInit) s (ZS s₀ k 0) := by
  have hl := hp.len_hi
  refine wp_nbOf (r := .ecx) (L := msgLen s₀) (by rw [h.ebp, arg2_eq]) (by omega_using [hl]) fun s₁ u₁ => ?_
  refine wp_imul3 fun s₂ u₂ => wp_mov fun s₃ u₃ => wp_pxor_self fun s₄ x₄ g₄ m₄ r₄ w₄ => WP.block_nil ?_
  have l₃ : LB s₀ k s₃ := (((h.upd u₁ (by decide) (by decide) (by decide) (by decide)).upd u₂ (by decide) (by decide)
    (by decide) (by decide)).upd u₃ (by decide) (by decide) (by decide) (by decide))
  refine ⟨l₃.xmmOnly g₄ m₄ r₄ w₄, x₄, ?_, ?_, fun j hj => absurd hj (by omega_using [])⟩
  · rw [g₄, u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h.ctx.ebx]; simp
  · rw [g₄, u₃.other _ (by decide), u₂.gpr, u₁.gpr,
      show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ofNat_mul, Nat.sub_zero, Nat.mul_comm]

theorem zeroBody_wp {s₀ : State} (hp : Pre s₀) {k i : Nat} (hk : k < 4) (hi : i < 4 * nb s₀) {s : State} (h : ZS s₀ k i s) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.zeroBody) s fun s' =>
      ZS s₀ k (i + 1) s' ∧ isa.eval .ne s' = some (decide (i + 1 < 4 * nb s₀)) := by
  have hn := hp.nb_le
  have ha : addr (work s₀ + BitVec.ofNat 32 (16 * i)) 0 = WA s₀ + BitVec.ofNat 64 (16 * i) := by
    rw [hp.wk_addr (by simp only [workLen]; omega_using [hi, hn]), Nat.add_zero]
  refine wp_stx (b := .edx) (r := .xmm0) h.edx
    (by rw [ha]; exact hp.shake.work_in h.lb.ctx (by simp only [workLen]; omega_using [hi, hn])) fun s₁ u₁ x₁ => ?_
  have hx : WP isa (.block [.alu .add .edx (.imm 16), .alu .sub .ecx (.imm 1)]) s₁ fun s' =>
      (ZS s₀ k (i + 1) s' ∧ isa.eval .ne s' = some (decide (i + 1 < 4 * nb s₀))) ∨ s'.xmm .xmm0 ≠ 0 := by
    refine wp_addi fun s₂ u₂ => wp_subi fun s₃ u₃ _ z₃ => WP.block_nil ?_
    by_cases hx3 : s₃.xmm .xmm0 = 0
    · refine .inl ⟨?_, ?_⟩
      · have l₁ : LB s₀ k s₁ := h.lb.store hp (by omega_using [hk]) u₁ (by
          rw [ha]; exact Offset.contains_base _ (by omega_using [hi, hn]) (by omega_using [hi, hn]))
        refine ⟨(l₁.upd u₂ (by decide) (by decide) (by decide) (by decide)).upd u₃ (by decide) (by decide) (by decide)
          (by decide), hx3, ?_, ?_, ?_⟩
        · rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, h.edx, show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
            add_ofNat_add, Nat.mul_succ]
        · rw [u₃.gpr, u₂.other _ (by decide), u₁.gpr, h.ecx]; exact cnt_next hi
        · rw [u₃.mem, u₂.mem, u₁.mem, ha, Nat.mul_succ, h.x0]
          exact cont_writeW128 h.buf (by omega_using [hi, hn]) fun t ht => by simp
      · show s₃.zf.map (!·) = _
        rw [z₃, u₂.other _ (by decide), u₁.gpr, h.ecx]
        exact cnt_ne hi (by omega_using [hi, hn])
    · exact .inr hx3
  refine (NoXmm.WP.keepX (by decide) hx).mono fun s' ⟨hq, hxs⟩ => ?_
  rcases hq with hq | hq
  · exact hq
  · exact absurd (by rw [hxs, x₁, h.x0]) hq

/-- The blocks zeroed. -/
theorem zero_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {s : State} (h : LB s₀ k s) :
    WP isa (.seq (.block Impl.SlhDsa.X86.Thash4Sha2.zeroInit) (.loop (.block Impl.SlhDsa.X86.Thash4Sha2.zeroBody) .ne)) s
      (ZS s₀ k (4 * nb s₀)) :=
  WP.seq ((zeroInit_wp hp h).mono fun _ h₀ =>
    wp_count (ZS s₀ k) (by have := hp.nb_pos; omega_using [this]) (fun i hi _ h' => zeroBody_wp hp hk hi h') h₀)

/-! ## The hash value after the key's block -/

/-- The table's bytes, from `work + 1600`. -/
abbrev fmid (s₀ : State) (j : Nat) : Byte := s₀.mem (WA s₀ + BitVec.ofNat 64 (1600 + j))

/-- The copy of the hash value, after `i` rows of 16 bytes. -/
structure MS (s₀ : State) (k i : Nat) (s : State) : Prop where
  lb : LB s₀ k s
  zero : Cont s.mem (WA s₀) (fun _ => 0) (64 * nb s₀)
  st : Cont s.mem (WA s₀ + BitVec.ofNat 64 640) (fmid s₀) (16 * i)

theorem sep_symm {a b : Addr} {n k : Nat} (h : Mem.Sep a n b k) : Mem.Sep b k a n := fun x h₁ h₂ => h x h₂ h₁

/-- Row `i` of the hash value. -/
theorem midRow_wp {s₀ : State} (hp : Pre s₀) {k i : Nat} (hk : k < 4) (hi : i < 2) {s : State} (h : MS s₀ k i s)
    {is : List Instr} {Q : State → Prop} (K : ∀ s', MS s₀ k (i + 1) s' → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquLoad .xmm1 ⟨.ebx, 1600 + 16 * i⟩ :: .movdquStore ⟨.ebx, 640 + 16 * i⟩ .xmm1 :: is)) s Q := by
  have hn := hp.nb_le
  have e₁ : addr (work s₀) (1600 + 16 * i) = WA s₀ + BitVec.ofNat 64 (1600 + 16 * i) :=
    hp.shake.work_addr (by simp only [workLen]; omega_using [hi])
  have e₂ : addr (work s₀) (640 + 16 * i) = WA s₀ + BitVec.ofNat 64 (640 + 16 * i) :=
    hp.shake.work_addr (by simp only [workLen]; omega_using [hi])
  refine wp_ldx (b := .ebx) (B := work s₀) (o := 1600 + 16 * i) h.lb.ctx.ebx
    (by rw [e₁]; exact hp.shake.work_inRW h.lb.ctx (by simp only [workLen]; omega_using [hi]))
    fun t₁ x₁ g₁ m₁ r₁ w₁ => ?_
  have l₁ : LB s₀ k t₁ := h.lb.xmmOnly g₁ m₁ r₁ w₁
  refine wp_stx (b := .ebx) (B := work s₀) (o := 640 + 16 * i) l₁.ctx.ebx
    (by rw [e₂]; exact hp.shake.work_in l₁.ctx (by simp only [workLen]; omega_using [hi])) fun t₂ u₂ _ => K _ ⟨?_, ?_, ?_⟩
  · exact l₁.store hp (by omega_using [hk]) u₂ (by
      rw [e₂]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
  · rw [u₂.mem, m₁, e₂]
    exact cont_write_sep h.zero (sep_symm (Offset.sep_base _ (by omega_using [hn]) (by omega_using [hi])))
      (by omega_using [hn])
  · rw [u₂.mem, m₁, e₂, ← add_ofNat, x₁, e₁, Nat.mul_succ]
    refine cont_writeW128 h.st (by omega_using [hi]) fun j hj => ?_
    rw [← readW128_byte _ _ hj, add_ofNat, h.lb.tab hp (by omega_using [hk]) (by omega_using [])
      (by simp only [workLen]; omega_using [hi, hj]), show 1600 + 16 * i + j = 1600 + (16 * i + j) by omega_using []]

theorem mid_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {s : State} (h : MS s₀ k 0 s) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.midCopy) s (MS s₀ k 2) := by
  show WP isa (.block [.movdquLoad .xmm1 ⟨.ebx, 1600 + 16 * 0⟩, .movdquStore ⟨.ebx, 640 + 16 * 0⟩ .xmm1,
    .movdquLoad .xmm1 ⟨.ebx, 1600 + 16 * 1⟩, .movdquStore ⟨.ebx, 640 + 16 * 1⟩ .xmm1]) s (MS s₀ k 2)
  exact midRow_wp (is := [_, _]) hp hk (i := 0) (by decide) h fun _ h₁ =>
    midRow_wp (is := []) hp hk (i := 1) (by decide) h₁ fun _ h₂ => WP.block_nil h₂

/-! ## `ADRSᶜ` and `M` -/

/-- The blocks, after `c` of their bytes, and the hash value copied. -/
structure BS (s₀ : State) (k c : Nat) (s : State) : Prop where
  lb : LB s₀ k s
  buf : Buf s.mem (WA s₀) (tb (msg s₀ k)) (64 * nb s₀) c
  st : Cont s.mem (WA s₀ + BitVec.ofNat 64 640) (fmid s₀) 32

theorem MS.bs {s₀ : State} {k : Nat} {s : State} (h : MS s₀ k 2 s) : BS s₀ k 0 s :=
  ⟨h.lb, fun j hj => by rw [h.zero j hj, ite_eq_right (by omega_using [])], h.st⟩

/-- A doubleword of lane `k`'s message, at offset `o`, to the blocks' byte `c`. -/
theorem copyDw {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {c : Nat} {s : State} (h : BS s₀ k c s)
    {b d : Reg} {ob od o : Nat} (hd : d ≠ .eax)
    (hba : addr (s.gpr b) ob = LA s₀ k + BitVec.ofNat 64 o) (hda : addr (s.gpr d) od = WA s₀ + BitVec.ofNat 64 c)
    (ho : o + 4 ≤ msgLen s₀) (hc : c + 4 ≤ 64 * nb s₀)
    (hv : ∀ t < 4, tb (msg s₀ k) (c + t) = (msg s₀ k).getD (o + t) 0)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ s', BS s₀ k (c + 4) s' → (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov .eax (.mem ⟨b, ob⟩) :: .store ⟨d, od⟩ .eax :: is)) s Q := by
  have hn := hp.nb_le
  have hl := hp.len_le
  refine wp_ldm (b := b) rfl (by rw [hba]; exact hp.shake.lanes_in h.lb.ctx hk (by omega_using [ho, hl]))
    fun s₁ u₁ => ?_
  refine wp_stm (b := d) (u₁.other _ hd) (by rw [hda, u₁.wr]; exact hp.shake.work_in h.lb.ctx (by
    simp only [workLen]; omega_using [hc, hn])) fun s₂ u₂ => K _ ⟨?_, ?_, ?_⟩ fun r hr => by
      rw [u₂.gpr, u₁.other _ hr]
  · exact (h.lb.upd u₁ (by decide) (by decide) (by decide) (by decide)).store hp (by omega_using [hk]) u₂ (by
      rw [hda]; exact Offset.contains_base _ (by omega_using [hc, hn]) (by omega_using [hc, hn]))
  · rw [u₂.mem, u₁.mem, hda, u₁.gpr, hba]
    refine buf_writeW32 h.buf hc (by omega_using [hn]) fun t ht => ?_
    rw [← Mem.readW_byte _ _ ht, add_ofNat, h.lb.msgB hp hk (by omega_using [ho, ht]), hv t ht]
  · rw [u₂.mem, u₁.mem, hda]
    exact cont_write_sep h.st (Offset.sep _ (.inl (by omega_using [hc, hn])) (by omega_using [hc, hn]) (by decide))
      (by decide)

/-- 16 bytes of lane `k`'s message, at offset `o`, to the blocks' byte `c`, through `xmm1`. -/
theorem copyX {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {c : Nat} {s : State} (h : BS s₀ k c s)
    {b d : Reg} {ob od o : Nat}
    (hba : addr (s.gpr b) ob = LA s₀ k + BitVec.ofNat 64 o) (hda : addr (s.gpr d) od = WA s₀ + BitVec.ofNat 64 c)
    (ho : o + 16 ≤ msgLen s₀) (hc : c + 16 ≤ 64 * nb s₀)
    (hv : ∀ t < 16, tb (msg s₀ k) (c + t) = (msg s₀ k).getD (o + t) 0)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ s', BS s₀ k (c + 16) s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquLoad .xmm1 ⟨b, ob⟩ :: .movdquStore ⟨d, od⟩ .xmm1 :: is)) s Q := by
  have hn := hp.nb_le
  have hl := hp.len_le
  refine wp_ldx (b := b) rfl (by rw [hba]; exact hp.shake.lanes_in h.lb.ctx hk (by omega_using [ho, hl]))
    fun s₁ x₁ g₁ m₁ r₁ w₁ => ?_
  have l₁ : LB s₀ k s₁ := h.lb.xmmOnly g₁ m₁ r₁ w₁
  refine wp_stx (b := d) (by rw [g₁]) (by rw [hda, w₁]; exact hp.shake.work_in h.lb.ctx (by
    simp only [workLen]; omega_using [hc, hn])) fun s₂ u₂ _ => K _ ⟨?_, ?_, ?_⟩ (by rw [u₂.gpr, g₁])
  · exact l₁.store hp (by omega_using [hk]) u₂ (by
      rw [hda]; exact Offset.contains_base _ (by omega_using [hc, hn]) (by omega_using [hc, hn]))
  · rw [u₂.mem, m₁, hda, x₁, hba]
    refine buf_writeW128 h.buf hc (by omega_using [hn]) fun t ht => ?_
    rw [← readW128_byte _ _ ht, add_ofNat, h.lb.msgB hp hk (by omega_using [ho, ht]), hv t ht]
  · rw [u₂.mem, m₁, hda]
    exact cont_write_sep h.st (Offset.sep _ (.inl (by omega_using [hc, hn])) (by omega_using [hc, hn]) (by decide))
      (by decide)

/-- A byte of lane `k`'s message, at offset `o`, to the blocks' byte `c`. -/
theorem copyB {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {c : Nat} {s : State} (h : BS s₀ k c s)
    {o : Nat} (hba : addr (s.gpr .esi) o = LA s₀ k + BitVec.ofNat 64 o)
    (hda : addr (s.gpr .ebx) c = WA s₀ + BitVec.ofNat 64 c)
    (ho : o + 1 ≤ msgLen s₀) (hc : c + 1 ≤ 64 * nb s₀) (hv : tb (msg s₀ k) c = (msg s₀ k).getD o 0)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ s', BS s₀ k (c + 1) s' → (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.movzx8 .eax ⟨.esi, o⟩ :: .store8 ⟨.ebx, c⟩ .al :: is)) s Q := by
  have hn := hp.nb_le
  have hl := hp.len_le
  refine wp_movzx8 (a := LA s₀ k + BitVec.ofNat 64 o) hba (hp.shake.lanes_in h.lb.ctx hk (by omega_using [ho, hl]))
    fun s₁ u₁ => ?_
  refine wp_store8 (a := WA s₀ + BitVec.ofNat 64 c) (by rw [← hda, ← u₁.other _ (by decide)]; rfl)
    (by rw [u₁.wr]; exact hp.shake.work_in h.lb.ctx (by simp only [workLen]; omega_using [hc, hn])) fun s₂ u₂ => K _ ⟨?_, ?_, ?_⟩ fun r hr => by
      rw [u₂.gpr, u₁.other _ hr]
  · exact (h.lb.upd u₁ (by decide) (by decide) (by decide) (by decide)).store hp (by omega_using [hk]) u₂
      (Offset.contains_base _ (by omega_using [hc, hn]) (by omega_using [hc, hn]))
  · rw [u₂.mem, u₁.mem, show Reg8.al.reg = .eax from rfl, u₁.gpr, setWidth8]
    refine buf_writeW8 h.buf hc (by omega_using [hn]) ?_
    have e := h.lb.msgB hp hk (x := o) (by omega_using [ho])
    rw [hv, ← e]
  · rw [u₂.mem, u₁.mem]
    exact cont_write_sep h.st (Offset.sep _ (.inl (by omega_using [hc, hn])) (by omega_using [hc, hn]) (by decide))
      (by decide)

/-! ## Bytes of `tail X` -/

theorem msg_len (s₀ : State) (k : Nat) : (msg s₀ k).length = msgLen s₀ := Proof.MlKem.bytesAt_length _ _ _

theorem tb_adrs (X : List Byte) {j : Nat} (hj : j < 22) : tb X j = X.getD (adrsIdx j) 0 := by
  simp only [tb, ite_eq_left hj]

theorem tb_msg (X : List Byte) {j : Nat} (h₁ : 22 ≤ j) (h₂ : j < X.length - 26) : tb X j = X.getD (26 + j) 0 := by
  simp only [tb, ite_eq_right (show ¬ j < 22 by omega_using [h₁]), ite_eq_left h₂]

theorem tb_pad (X : List Byte) {j : Nat} (h₁ : X.length - 26 < j) (h₂ : j < 64 * nbOf X.length - 8)
    (h₃ : 22 ≤ j) : tb X j = 0 := by
  simp only [tb, ite_eq_right (show ¬ j < 22 by omega_using [h₃]), ite_eq_right (show ¬ j < X.length - 26 by omega_using [h₁]),
    ite_eq_right (show ¬ j = X.length - 26 by omega_using [h₁]), ite_eq_left h₂]

theorem tb_80 (X : List Byte) (h : 48 ≤ X.length) : tb X (X.length - 26) = 0x80 := by
  simp only [tb, ite_eq_right (show ¬ X.length - 26 < 22 by omega_using [h]), ite_eq_right (Nat.lt_irrefl _), ite_true]

theorem tb_len (X : List Byte) {j : Nat} (h₁ : 64 * nbOf X.length - 8 ≤ j) (h₂ : X.length - 26 < j) (h₃ : 22 ≤ j) :
    tb X j = (BitVec.ofNat 64 (8 * (X.length + 38))).extractLsb' (8 * (64 * nbOf X.length - 1 - j)) 8 := by
  simp only [tb, ite_eq_right (show ¬ j < 22 by omega_using [h₃]), ite_eq_right (show ¬ j < X.length - 26 by omega_using [h₂]),
    ite_eq_right (show ¬ j = X.length - 26 by omega_using [h₂]),
    ite_eq_right (show ¬ j < 64 * nbOf X.length - 8 by omega_using [h₁])]

/-- `tb` of `ADRSᶜ`'s bytes `[c, c + 4)`, from the lane's bytes `[o, o + 4)`. -/
theorem tb_adrs4 (X : List Byte) {c o : Nat} (h : ∀ t < 4, c + t < 22 ∧ adrsIdx (c + t) = o + t) :
    ∀ t < 4, tb X (c + t) = X.getD (o + t) 0 := fun t ht => by
  rw [tb_adrs X (h t ht).1, (h t ht).2]

theorem ext32_64 {x : Nat} (s : Nat) (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x).extractLsb' s 8 = (BitVec.ofNat 64 x).extractLsb' s 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega_using [hx])]

theorem ext64_hi {x s : Nat} (hx : x < 2 ^ 32) (hs : 32 ≤ s) : (BitVec.ofNat 64 x).extractLsb' s 8 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega_using [hx]),
    Nat.shiftRight_eq_div_pow]
  have : 2 ^ 32 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  rw [Nat.div_eq_of_lt (by omega_using [hx, this])]
  rfl

/-! ## `ADRSᶜ` -/

theorem adrsC_eq : Impl.SlhDsa.X86.Thash4Sha2.adrsC =
    [.movzx8 .eax ⟨.esi, 19⟩, .store8 ⟨.ebx, 0⟩ .al, .mov .eax (.mem ⟨.esi, 24⟩), .store ⟨.ebx, 1⟩ .eax,
      .mov .eax (.mem ⟨.esi, 28⟩), .store ⟨.ebx, 5⟩ .eax, .movzx8 .eax ⟨.esi, 35⟩, .store8 ⟨.ebx, 9⟩ .al,
      .mov .eax (.mem ⟨.esi, 36⟩), .store ⟨.ebx, 10⟩ .eax, .mov .eax (.mem ⟨.esi, 40⟩), .store ⟨.ebx, 14⟩ .eax,
      .mov .eax (.mem ⟨.esi, 44⟩), .store ⟨.ebx, 18⟩ .eax] := rfl

/-- `ADRSᶜ` to the start of the blocks. -/
theorem adrs_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {s : State} (h : BS s₀ k 0 s)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ s', BS s₀ k 22 s' → (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Thash4Sha2.adrsC ++ is)) s Q := by
  have hst := hp.stride_ge
  have hl := hp.len_lo
  have hn := hp.nb_pos
  have la : ∀ {t : State}, (∀ r, r ≠ .eax → t.gpr r = s.gpr r) → ∀ o, o < 64 →
      addr (t.gpr .esi) o = LA s₀ k + BitVec.ofNat 64 o := fun g o ho => by
    rw [g _ (by decide), h.lb.esi]; exact hp.shake.lane_addr hk (by omega_using [ho, hst])
  have wa : ∀ {t : State}, (∀ r, r ≠ .eax → t.gpr r = s.gpr r) → ∀ o, o < 64 →
      addr (t.gpr .ebx) o = WA s₀ + BitVec.ofNat 64 o := fun g o ho => by
    rw [g _ (by decide), h.lb.ctx.ebx]; exact hp.shake.work_addr (by simp only [workLen]; omega_using [ho])
  have g₀ : ∀ r, r ≠ .eax → s.gpr r = s.gpr r := fun _ _ => rfl
  rw [adrsC_eq]
  refine copyB hp hk h (la g₀ 19 (by decide)) (wa g₀ 0 (by decide)) (by omega_using [hl]) (by omega_using [hn])
    (tb_adrs _ (by decide)) fun s₁ h₁ g₁ => ?_
  refine copyDw hp hk h₁ (by decide) (la g₁ 24 (by decide)) (wa g₁ 1 (by decide)) (by omega_using [hl])
    (by omega_using [hn]) (tb_adrs4 _ (by decide)) fun s₂ h₂ g₂ => ?_
  have g₂' : ∀ r, r ≠ .eax → s₂.gpr r = s.gpr r := fun r hr => (g₂ r hr).trans (g₁ r hr)
  refine copyDw hp hk h₂ (by decide) (la g₂' 28 (by decide)) (wa g₂' 5 (by decide)) (by omega_using [hl])
    (by omega_using [hn]) (tb_adrs4 _ (by decide)) fun s₃ h₃ g₃ => ?_
  have g₃' : ∀ r, r ≠ .eax → s₃.gpr r = s.gpr r := fun r hr => (g₃ r hr).trans (g₂' r hr)
  refine copyB hp hk h₃ (la g₃' 35 (by decide)) (wa g₃' 9 (by decide)) (by omega_using [hl]) (by omega_using [hn])
    (tb_adrs _ (by decide)) fun s₄ h₄ g₄ => ?_
  have g₄' : ∀ r, r ≠ .eax → s₄.gpr r = s.gpr r := fun r hr => (g₄ r hr).trans (g₃' r hr)
  refine copyDw hp hk h₄ (by decide) (la g₄' 36 (by decide)) (wa g₄' 10 (by decide)) (by omega_using [hl])
    (by omega_using [hn]) (tb_adrs4 _ (by decide)) fun s₅ h₅ g₅ => ?_
  have g₅' : ∀ r, r ≠ .eax → s₅.gpr r = s.gpr r := fun r hr => (g₅ r hr).trans (g₄' r hr)
  refine copyDw hp hk h₅ (by decide) (la g₅' 40 (by decide)) (wa g₅' 14 (by decide)) (by omega_using [hl])
    (by omega_using [hn]) (tb_adrs4 _ (by decide)) fun s₆ h₆ g₆ => ?_
  have g₆' : ∀ r, r ≠ .eax → s₆.gpr r = s.gpr r := fun r hr => (g₆ r hr).trans (g₅' r hr)
  refine copyDw hp hk h₆ (by decide) (la g₆' 44 (by decide)) (wa g₆' 18 (by decide)) (by omega_using [hl])
    (by omega_using [hn]) (tb_adrs4 _ (by decide)) fun s₇ h₇ g₇ => K _ h₇ fun r hr => (g₇ r hr).trans (g₆' r hr)

theorem BS.upd {s₀ : State} {k c : Nat} {s s' : State} (h : BS s₀ k c s) {r : Reg} {v : BitVec 32} (u : Upd s s' r v)
    (h₁ : Reg.esp ≠ r) (h₂ : Reg.ebx ≠ r) (h₃ : Reg.esi ≠ r) (h₄ : Reg.ebp ≠ r) : BS s₀ k c s' :=
  ⟨h.lb.upd u h₁ h₂ h₃ h₄, by rw [u.mem]; exact h.buf, by rw [u.mem]; exact h.st⟩

/-! ## `M` -/

/-- The rows of 16 bytes of `M`. -/
abbrev nq (s₀ : State) : Nat := (msgLen s₀ - 48) / 16

/-- The copy of `M`, after `i` rows. -/
structure ML (s₀ : State) (k i : Nat) (s : State) : Prop where
  bs : BS s₀ k (22 + 16 * i) s
  edi : s.gpr .edi = L32 s₀ k + BitVec.ofNat 32 (48 + 16 * i)
  edx : s.gpr .edx = work s₀ + BitVec.ofNat 32 (22 + 16 * i)
  ecx : s.gpr .ecx = BitVec.ofNat 32 (nq s₀ - i)

theorem lit32 (n : Nat) : (OfNat.ofNat n : BitVec 32) = BitVec.ofNat 32 n := rfl

theorem msgInit_wp {s₀ : State} (hp : Pre s₀) {k : Nat} {s : State} (h : BS s₀ k 22 s) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.msgInit) s (ML s₀ k 0) := by
  have hl := hp.len_lo
  have hh := hp.len_hi
  refine wp_mov fun s₁ u₁ => wp_subi fun s₂ u₂ _ _ => wp_shr (by decide) fun s₃ u₃ _ => ?_
  refine wp_mov fun s₄ u₄ => wp_addi fun s₅ u₅ => wp_mov fun s₆ u₆ => wp_addi fun s₇ u₇ => WP.block_nil ?_
  refine ⟨(((((((h.upd u₁ (by decide) (by decide) (by decide) (by decide)).upd u₂ (by decide) (by decide) (by decide)
    (by decide)).upd u₃ (by decide) (by decide) (by decide) (by decide)).upd u₄ (by decide) (by decide) (by decide)
    (by decide)).upd u₅ (by decide) (by decide) (by decide) (by decide)).upd u₆ (by decide) (by decide) (by decide)
    (by decide)).upd u₇ (by decide) (by decide) (by decide) (by decide)), ?_, ?_, ?_⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), h.lb.esi]; rfl
  · rw [u₇.gpr, u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), h.lb.ctx.ebx]; rfl
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr,
      u₂.gpr, u₁.gpr, h.lb.ebp, arg2_eq, lit32, ofNat_sub_ofNat (by omega_using [hl]),
      ofNat_shr 4 (by omega_using [hh]), Nat.sub_zero]

theorem msgBody_wp {s₀ : State} (hp : Pre s₀) {k i : Nat} (hk : k < 4) (hi : i < nq s₀) {s : State} (h : ML s₀ k i s) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.msgBody) s fun s' =>
      ML s₀ k (i + 1) s' ∧ isa.eval .ne s' = some (decide (i + 1 < nq s₀)) := by
  have hl := hp.len_lo
  have hh := hp.len_hi
  have hs := hp.len_le'
  have hb := hp.nb_lo
  have hX := msg_len s₀ k
  have hi' : 16 * i + 16 ≤ msgLen s₀ - 48 := by simp only [nq] at hi; omega_using [hi]
  refine copyX hp hk h.bs (b := .edi) (d := .edx) (ob := 0) (od := 0) (o := 48 + 16 * i)
    (by rw [h.edi, hp.ln_addr hk (by omega_using [hi', hs, hl]), Nat.add_zero])
    (by rw [h.edx, hp.wk_addr (by simp only [workLen]; omega_using [hi', hh]), Nat.add_zero])
    (by omega_using [hi', hl]) (by omega_using [hi', hb, hl]) (fun t ht => by
      rw [tb_msg _ (by omega_using []) (by rw [hX]; omega_using [hi', ht, hl])]; congr 1; omega_using [])
    fun s₁ h₁ g₁ => ?_
  refine wp_addi fun s₂ u₂ => wp_addi fun s₃ u₃ => wp_subi fun s₄ u₄ _ z₄ => WP.block_nil ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show 22 + 16 * (i + 1) = 22 + 16 * i + 16 by omega_using []]
    exact ((h₁.upd u₂ (by decide) (by decide) (by decide) (by decide)).upd u₃ (by decide) (by decide) (by decide)
      (by decide)).upd u₄ (by decide) (by decide) (by decide) (by decide)
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, g₁, h.edi, lit32, add_ofNat_add]
    congr 2
  · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), g₁, h.edx, lit32, add_ofNat_add]
    congr 2
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), g₁, h.ecx]; exact cnt_next hi
  · show s₄.zf.map (!·) = _
    rw [z₄, u₃.other _ (by decide), u₂.other _ (by decide), g₁, h.ecx]
    exact cnt_ne hi (by simp only [nq]; omega_using [hh])

/-! ## The padding, and the arguments -/

/-- The blocks built, and the hash value copied. -/
structure PD (s₀ : State) (k : Nat) (s : State) : Prop where
  lb : LB s₀ k s
  blk : Cont s.mem (WA s₀) (tb (msg s₀ k)) (64 * nb s₀)
  st : Cont s.mem (WA s₀ + BitVec.ofNat 64 640) (fmid s₀) 32

/-- The state from which the compression function is called. -/
structure CS (s₀ : State) (k : Nat) (s : State) : Prop where
  lb : LB s₀ k s
  blk : Cont s.mem (WA s₀) (tb (msg s₀ k)) (64 * nb s₀)
  st : Cont s.mem (WA s₀ + BitVec.ofNat 64 640) (fmid s₀) 32
  eax : s.gpr .eax = work s₀ + BitVec.ofNat 32 640
  ecx : s.gpr .ecx = work s₀
  edx : s.gpr .edx = BitVec.ofNat 32 (nb s₀)
  edi : s.gpr .edi = work s₀ + BitVec.ofNat 32 672

theorem ofNat_add_sub4 (w : BitVec 32) {a : Nat} (h : 4 ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a + w - 4 = w + BitVec.ofNat 32 (a - 4) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, lit32]
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := a - 4) (by omega_using [ha]),
    Nat.mod_eq_of_lt (a := 4) (by decide)]
  omega_using [h, ha, this]

/-- The last doubleword of the blocks, over `Buf`'s bytes to `|X| − 25`: all of `tail X`. -/
theorem buf_last {m : Mem} {B : Addr} {X : List Byte} (hX : 48 ≤ X.length) (hX' : X.length ≤ 608)
    (hb : Buf m B (tb X) (64 * nbOf X.length) (X.length - 25)) :
    Cont (m.writeW (B + BitVec.ofNat 64 (64 * nbOf X.length - 4))
      (bswap (BitVec.ofNat 32 (8 * (X.length + 38))))) B (tb X) (64 * nbOf X.length) := by
  have hN : X.length - 26 + 9 ≤ 64 * nbOf X.length := by simp only [nbOf]; omega_using [hX]
  have hN' : 64 * nbOf X.length ≤ 654 := by simp only [nbOf]; omega_using [hX']
  have hv : 8 * (X.length + 38) < 2 ^ 32 := by omega_using [hX']
  intro j hj
  simp only [Mem.writeW, Mem.write]
  rw [Offset.sub_toNat' B (d := 64 * nbOf X.length - 4) (e := j) (by omega_using [hN']) (by omega_using [hj, hN'])]
  by_cases h : 64 * nbOf X.length - 4 ≤ j
  · rw [ite_eq_left h, ite_eq_left (show j - (64 * nbOf X.length - 4) < 32 / 8 by omega_using [hj, h])]
    have ht : j - (64 * nbOf X.length - 4) < 4 := by omega_using [hj, h]
    rw [show 8 * (32 / 8) = 32 from rfl, BitVec.setWidth_eq, bswap_byte _ ht, ext32_64 _ hv,
      tb_len X (by omega_using [h]) (by omega_using [h, hN]) (by omega_using [h, hN])]
    congr 2; omega_using [hj, h]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (2 ^ 64 + j - (64 * nbOf X.length - 4)) < 32 / 8 by omega_using [hj, h, hN']),
      hb j hj]
    by_cases hc : j < X.length - 25
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      by_cases h8 : j < 64 * nbOf X.length - 8
      · rw [tb_pad X (by omega_using [hc, hX]) h8 (by omega_using [hc, hX])]
      · rw [tb_len X (by omega_using [h8]) (by omega_using [hc, hX]) (by omega_using [hc, hX]),
          ext64_hi hv (by omega_using [h, h8, hj])]

theorem pad_eq (is : List Instr) : Impl.SlhDsa.X86.Thash4Sha2.pad ++ is =
    .mov .eax (.imm 0x80) :: .store8 ⟨.edx, 0⟩ .al :: .mov .eax (.reg .ebp) :: .alu .add .eax (.imm 38) ::
      .imul3 .eax .eax 8 :: .bswap .eax :: (Impl.SlhDsa.X86.Thash4Sha2.nbOf .ecx ++
        (.imul3 .ecx .ecx 64 :: .alu .add .ecx (.reg .ebx) :: .alu .sub .ecx (.imm 4) :: .store ⟨.ecx, 0⟩ .eax :: is)) := by
  simp only [Impl.SlhDsa.X86.Thash4Sha2.pad, List.append_assoc, List.cons_append, List.nil_append]; rfl

/-- The padding's `0x80` and the bit length. -/
theorem pad_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {s : State} (h : ML s₀ k (nq s₀) s)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ s', PD s₀ k s' → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Thash4Sha2.pad ++ is)) s Q := by
  have hl := hp.len_lo
  have hh := hp.len_hi
  have h8 := hp.len8
  have hb := hp.nb_lo
  have hb' := Pre.nb_hi (s₀ := s₀)
  have hn := hp.nb_pos
  have hX := msg_len s₀ k
  have hn1 : 1 ≤ nbOf (msgLen s₀) := hp.nb_pos
  have hn10 : nbOf (msgLen s₀) ≤ 10 := hp.nb_le
  have hn10' : nb s₀ ≤ 10 := hp.nb_le
  have hn1' : 1 ≤ nb s₀ := hp.nb_pos
  have h16 := hp.len16
  have hc : 22 + 16 * nq s₀ = msgLen s₀ - 26 := by simp only [nq]; omega_using [hl, h16]
  have ha : addr (s.gpr .edx) 0 = WA s₀ + BitVec.ofNat 64 (msgLen s₀ - 26) := by
    rw [h.edx, hp.wk_addr (by simp only [workLen]; omega_using [hh, hc]), Nat.add_zero, hc]
  rw [pad_eq]
  refine wp_movi fun s₁ u₁ => wp_store8 (a := WA s₀ + BitVec.ofNat 64 (msgLen s₀ - 26)) (by rw [← ha, ← u₁.other _ (by decide)]; rfl)
    (by rw [u₁.wr]; exact hp.shake.work_in h.bs.lb.ctx (by simp only [workLen]; omega_using [hh])) fun s₂ u₂ => ?_
  have l₂ : LB s₀ k s₂ := (h.bs.lb.upd u₁ (by decide) (by decide) (by decide) (by decide)).store hp (by omega_using [hk]) u₂
    (Offset.contains_base _ (by omega_using [hh]) (by omega_using [hh]))
  have b₂ : Buf s₂.mem (WA s₀) (tb (msg s₀ k)) (64 * nb s₀) (msgLen s₀ - 25) := by
    rw [u₂.mem, u₁.mem, show Reg8.al.reg = .eax from rfl, u₁.gpr, show msgLen s₀ - 25 = msgLen s₀ - 26 + 1 by omega_using [hl]]
    refine buf_writeW8 (by rw [← hc]; exact h.bs.buf) (by omega_using [hb, hl]) (by omega_using [hn10']) ?_
    rw [← hX, tb_80 _ (by rw [hX]; omega_using [hl])]; rfl
  have t₂ : Cont s₂.mem (WA s₀ + BitVec.ofNat 64 640) (fmid s₀) 32 := by
    rw [u₂.mem, u₁.mem]
    exact cont_write_sep h.bs.st (Offset.sep _ (.inl (by omega_using [hh])) (by omega_using [hh]) (by decide)) (by decide)
  refine wp_mov fun s₃ u₃ => wp_addi fun s₄ u₄ => wp_imul3 fun s₅ u₅ => wp_bswap fun s₆ u₆ => ?_
  have l₆ : LB s₀ k s₆ := (((l₂.upd u₃ (by decide) (by decide) (by decide) (by decide)).upd u₄ (by decide) (by decide)
    (by decide) (by decide)).upd u₅ (by decide) (by decide) (by decide) (by decide)).upd u₆ (by decide) (by decide)
    (by decide) (by decide)
  have m₆ : s₆.mem = s₂.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem]
  have eax₆ : s₆.gpr .eax = bswap (BitVec.ofNat 32 (8 * (msgLen s₀ + 38))) := by
    rw [u₆.gpr, u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, u₁.other _ (by decide), h.bs.lb.ebp, arg2_eq, lit32, lit32,
      ← BitVec.ofNat_add, ofNat_mul, Nat.mul_comm]
  refine wp_nbOf (r := .ecx) (L := msgLen s₀) (by rw [l₆.ebp, arg2_eq]) (by omega_using [hh]) fun s₇ u₇ => ?_
  refine wp_imul3 fun s₈ u₈ => wp_add fun s₉ u₉ _ => wp_subi fun s₁₀ u₁₀ _ _ => ?_
  have ea : addr (s₁₀.gpr .ecx) 0 = WA s₀ + BitVec.ofNat 64 (64 * nb s₀ - 4) := by
    rw [u₁₀.gpr, u₉.gpr, u₈.gpr, u₇.gpr, u₈.other _ (by decide), u₇.other _ (by decide), l₆.ctx.ebx, lit32, ofNat_mul,
      ofNat_add_sub4 _ (by omega_using [hn1]) (by omega_using [hn10]),
      hp.wk_addr (by simp only [workLen]; omega_using [hn1, hn10]), Nat.add_zero, Nat.mul_comm]
  have l₁₀ : LB s₀ k s₁₀ := (((l₆.upd u₇ (by decide) (by decide) (by decide) (by decide)).upd u₈ (by decide) (by decide)
    (by decide) (by decide)).upd u₉ (by decide) (by decide) (by decide) (by decide)).upd u₁₀ (by decide) (by decide)
    (by decide) (by decide)
  have m₁₀ : s₁₀.mem = s₂.mem := by rw [u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, m₆]
  have eax₁₀ : s₁₀.gpr .eax = s₆.gpr .eax := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide)]
  refine wp_stm (b := .ecx) rfl (by rw [ea]; exact hp.shake.work_in l₁₀.ctx (by simp only [workLen]; omega_using [hn1', hn10'])) fun s₁₁ u₁₁ => K _ ⟨?_, ?_, ?_⟩
  · exact l₁₀.store hp (by omega_using [hk]) u₁₁ (by
      rw [ea]; exact Offset.contains_base _ (by omega_using [hn1', hn10']) (by omega_using [hn10']))
  · rw [u₁₁.mem, ea, eax₁₀, eax₆, m₁₀]
    have e : nb s₀ = nbOf (msg s₀ k).length := by rw [hX]
    rw [e, ← hX] at b₂ ⊢
    exact buf_last (by omega_using [hl, hX]) (by omega_using [hh, hX]) b₂
  · rw [u₁₁.mem, ea, m₁₀]
    exact cont_write_sep t₂ (Offset.sep _ (.inl (by omega_using [hn1', hn10'])) (by omega_using [hn10'])
      (by decide)) (by decide)

/-- The arguments of the compression function. -/
theorem args_wp {s₀ : State} (hp : Pre s₀) {k : Nat} {s : State} (h : PD s₀ k s) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.args) s (CS s₀ k) := by
  have hh := hp.len_hi
  show WP isa (.block (.mov .eax (.reg .ebx) :: .alu .add .eax (.imm (BitVec.ofNat 32 640)) :: .mov .ecx (.reg .ebx) ::
    (Impl.SlhDsa.X86.Thash4Sha2.nbOf .edx ++ [.mov .edi (.reg .ebx), .alu .add .edi (.imm (BitVec.ofNat 32 672))]))) s
    (CS s₀ k)
  refine wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_mov fun s₃ u₃ => ?_
  have l₃ : LB s₀ k s₃ := ((h.lb.upd u₁ (by decide) (by decide) (by decide) (by decide)).upd u₂ (by decide) (by decide)
    (by decide) (by decide)).upd u₃ (by decide) (by decide) (by decide) (by decide)
  refine wp_nbOf (r := .edx) (L := msgLen s₀) (by rw [l₃.ebp, arg2_eq]) (by omega_using [hh]) fun s₄ u₄ => ?_
  refine wp_mov fun s₅ u₅ => wp_addi fun s₆ u₆ => WP.block_nil ?_
  have m₆ : s₆.mem = s.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨((l₃.upd u₄ (by decide) (by decide) (by decide) (by decide)).upd u₅ (by decide) (by decide) (by decide)
    (by decide)).upd u₆ (by decide) (by decide) (by decide) (by decide), by rw [m₆]; exact h.blk,
    by rw [m₆]; exact h.st, ?_, ?_, ?_, ?_⟩
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.gpr, h.lb.ctx.ebx]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), h.lb.ctx.ebx]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr]
  · rw [u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      h.lb.ctx.ebx]

/-- A lane's blocks, the hash value to update, and the arguments of the call. -/
theorem build_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {s : State} (h : LB s₀ k s) :
    WP isa Impl.SlhDsa.X86.Thash4Sha2.build s (CS s₀ k) := by
  have hl := hp.len_lo
  refine WP.seq ((zeroInit_wp hp h).mono fun s₁ h₁ => WP.seq ((wp_count (ZS s₀ k)
    (by have := hp.nb_pos; omega_using [this]) (fun i hi _ h' => zeroBody_wp hp hk hi h') h₁).mono fun s₂ h₂ => ?_))
  have m₂ : MS s₀ k 0 s₂ := ⟨h₂.lb, by rw [show 64 * nb s₀ = 16 * (4 * nb s₀) by omega_using []]; exact h₂.buf,
    fun j hj => absurd hj (by omega_using [])⟩
  refine WP.seq (WP.block_append ((mid_wp hp hk m₂).mono fun s₃ h₃ =>
    adrs_wp hp hk h₃.bs fun s₄ h₄ _ => msgInit_wp hp h₄) |>.mono fun s₅ h₅ => WP.seq ((wp_count (ML s₀ k)
      (by have h16 := hp.len16; simp only [nq]; omega_using [hl, h16]) (fun i hi _ h' => msgBody_wp hp hk hi h') h₅).mono fun s₆ h₆ => ?_))
  exact pad_wp hp hk h₆ fun s₇ h₇ => args_wp hp h₇

end VG.Proof.SlhDsa.X86.Thash4Sha2
