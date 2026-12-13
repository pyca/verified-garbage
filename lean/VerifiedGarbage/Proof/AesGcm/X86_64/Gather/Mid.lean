module

public import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.AesGcm.X86_64.Contract
public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecP
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.SealGather


/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: the contract's parts

Untrusted: everything here is checked by Lean. For `vg_aes_gcm_seal_gather`,
`(ctx = rdi, rounds = rsi, nonce = rdx, nonce_len = rcx, aad = r8,
aad_len = r9, src = [rsp + 8], src_count = [rsp + 16], dst = [rsp + 24],
len = [rsp + 32], tag = [rsp + 40], work = [rsp + 48])`: what two runs agree
on (`sealGatherPub`) and what it leaves (`sealGatherPostG`).
-/

@[expose] public section

namespace VG.Proof.AesGcm

open VG VG.X86_64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith gathered gatheredLen)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

/-- What two runs agree on: the arguments but the scratch's contents, and the
descriptors. -/
def sealGatherPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ arg s₁ 0 = arg s₂ 0 ∧ arg s₁ 1 = arg s₂ 1 ∧ arg s₁ 2 = arg s₂ 2 ∧
    arg s₁ 3 = arg s₂ 3 ∧ arg s₁ 4 = arg s₂ 4 ∧ arg s₁ 5 = arg s₂ 5 ∧
    (∀ i < (arg s₁ 1).toNat * 16, s₁.mem (arg s₁ 0 + BitVec.ofNat 64 i) = s₂.mem (arg s₁ 0 + BitVec.ofNat 64 i)) ∧
    s₁.mxcsr = s₂.mxcsr

/-- What `vg_aes_gcm_seal_gather` leaves: `sealGatherPost`. -/
def sealGatherPostG (s s' : State) : Prop :=
  encryptWith (ctxCiph s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) (ctxH s.mem (s.gpr .rdi)) 16
      (bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat) (gathered 64 s.mem (arg s 0) (arg s 1).toNat)
      (bytesAt s.mem (s.gpr .r8) (s.gpr .r9).toNat) =
    (bytesAt s'.mem (arg s 2) (arg s 3).toNat, bytesAt s'.mem (arg s 4) 16)

end VG.Proof.AesGcm

end

/-! ### `AesGcm.X86_64.Gather.Base`, which only this module used -/

section

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: the setting

Untrusted: everything here is checked by Lean. The arguments of the entry
state `s` (`K`, `Nn`, `NL`, `Ad`, `AL`, `Src`, `Cnt`, `Dst`, `L`, `Tg`,
`W`), their regions, and the facts of the precondition by name
(`GatherLayout`, `SG`); the states the entry block runs from (`Same`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (gathered gatheredLen)

section
variable (s : State)

abbrev K : Addr := s.gpr .rdi
abbrev Nn : Addr := s.gpr .rdx
abbrev NL : Nat := (s.gpr .rcx).toNat
abbrev Ad : Addr := s.gpr .r8
abbrev AL : BitVec 64 := s.gpr .r9
abbrev Src : Addr := stackArg s 0
abbrev Cnt : Nat := (stackArg s 1).toNat
abbrev Dst : Addr := stackArg s 2
abbrev L : Nat := (stackArg s 3).toNat
abbrev Tg : Addr := stackArg s 4
abbrev W : Addr := stackArg s 5
abbrev SP : Addr := s.gpr .rsp

abbrev nR : Region := ⟨Nn s, NL s⟩
abbrev aR : Region := ⟨Ad s, (AL s).toNat⟩
/-- The descriptors. -/
abbrev dsR : Region := ⟨Src s, Cnt s * 16⟩
/-- The slices they list. -/
abbrev lsR : List Region := Sig.listed 64 s.mem .u8 (Src s) (Cnt s)
/-- The stack arguments. -/
abbrev argR : Region := ⟨SP s + BitVec.ofNat 64 8, 48⟩
abbrev dR : Region := ⟨Dst s, L s⟩
abbrev tgR : Region := ⟨Tg s, 16⟩

/-- The bytes of the first `i` slices, and their number. -/
abbrev pt (i : Nat) : List Byte := gathered 64 s.mem (Src s) i
abbrev gl (i : Nat) : Nat := gatheredLen 64 s.mem (Src s) i

end

/-- The key context, of kind `M`. -/
abbrev kR (M : CtxMode) (s : State) : Region := ⟨K s, M.len⟩

/-- The facts of the precondition, by name, for a work area of `size` bytes
and `depth` bytes of stack below the entry. -/
structure GatherLayout (M : CtxMode) (s : State) (size depth : Nat) : Prop where
  rd : s.rd = [kR M s, nR s, aR s, dsR s] ++ lsR s ++ [argR s]
  wr : s.wr = [dR s, tgR s, ⟨W s, size⟩]
  k_d : (kR M s).Disjoint (dR s)
  k_t : (kR M s).Disjoint (tgR s)
  k_w : (kR M s).Disjoint ⟨W s, size⟩
  n_d : (nR s).Disjoint (dR s)
  n_t : (nR s).Disjoint (tgR s)
  n_w : (nR s).Disjoint ⟨W s, size⟩
  a_d : (aR s).Disjoint (dR s)
  a_t : (aR s).Disjoint (tgR s)
  a_w : (aR s).Disjoint ⟨W s, size⟩
  ds_d : (dsR s).Disjoint (dR s)
  ds_t : (dsR s).Disjoint (tgR s)
  ds_w : (dsR s).Disjoint ⟨W s, size⟩
  ls : ∀ r ∈ lsR s, r.Disjoint (dR s) ∧ r.Disjoint (tgR s) ∧ r.Disjoint ⟨W s, size⟩
  d_t : (dR s).Disjoint (tgR s)
  d_w : (dR s).Disjoint ⟨W s, size⟩
  t_w : (tgR s).Disjoint ⟨W s, size⟩
  d_a : (dR s).Disjoint (argR s)
  t_a : (tgR s).Disjoint (argR s)
  w_a : (⟨W s, size⟩ : Region).Disjoint (argR s)
  r_d : (⟨SP s, 8⟩ : Region).Disjoint (dR s)
  r_t : (⟨SP s, 8⟩ : Region).Disjoint (tgR s)
  r_w : (⟨SP s, 8⟩ : Region).Disjoint ⟨W s, size⟩
  b_k : (below (SP s) depth).Disjoint (kR M s)
  b_n : (below (SP s) depth).Disjoint (nR s)
  b_a : (below (SP s) depth).Disjoint (aR s)
  b_ds : (below (SP s) depth).Disjoint (dsR s)
  b_ls : ∀ r ∈ lsR s, (below (SP s) depth).Disjoint r
  b_d : (below (SP s) depth).Disjoint (dR s)
  b_t : (below (SP s) depth).Disjoint (tgR s)
  b_w : (below (SP s) depth).Disjoint ⟨W s, size⟩
  w_k : (K s).toNat + M.len ≤ 2 ^ 64
  w_n : (Nn s).toNat + NL s ≤ 2 ^ 64
  w_ad : (Ad s).toNat + (AL s).toNat ≤ 2 ^ 64
  w_ds : (Src s).toNat + Cnt s * 16 ≤ 2 ^ 64
  w_ls : ∀ r ∈ lsR s, r.base.toNat + r.len ≤ 2 ^ 64
  w_d : (Dst s).toNat + L s ≤ 2 ^ 64
  w_t : (Tg s).toNat + 16 ≤ 2 ^ 64
  w_w : (W s).toNat + size ≤ 2 ^ 64
  w_sp : depth ≤ (SP s).toNat
  w_sp' : (SP s).toNat + 56 ≤ 2 ^ 64
  rounds : (s.gpr .rsi).toNat = 10 ∨ (s.gpr .rsi).toNat = 12 ∨ (s.gpr .rsi).toNat = 14
  glen : gl s (Cnt s) = L s
  ok : M.ok s.mem (K s)

abbrev SG (M : CtxMode) (s : State) := GatherLayout M s 184 4888

theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The states the entry runs from -/

section
variable {M : CtxMode} {s : State} (hp : SG M s)
include hp

omit hp in
/-- A state the entry block runs from: the entry state `s` but for `rax`,
`r10`, `r11` and the flags (which a test before it may have changed). -/
structure Same (s st : State) : Prop where
  gpr : ∀ r, r ≠ .rax → r ≠ .r10 → r ≠ .r11 → st.gpr r = s.gpr r
  mem : st.mem = s.mem
  rd : st.rd = s.rd
  wr : st.wr = s.wr
  mx : st.mxcsr = s.mxcsr

omit hp in
theorem Same.refl (s : State) : Same s s := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

omit hp in
theorem gl_zero : gl s 0 = 0 := by simp [gl, gatheredLen, Sig.listed]

end

end VG.Proof.AesGcm.X86_64.Gather

end

end

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: the slices

Untrusted: everything here is checked by Lean. The rounds, the cipher, the
hash subkey, the IV, the additional data and the first counter block of the
entry state; and the slices one at a time (`gl_succ`, `pt_succ`,
`slice_mem`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block StreamRepr ctxCiph ctxH gctr inc32 j0 gathered gatheredLen)

section
variable (s : State)

/-- The rounds. -/
abbrev R : Nat := (s.gpr .rsi).toNat
/-- The cipher and the hash subkey of the key context. -/
abbrev ciph : Block → Block := ctxCiph s.mem (K s) (R s)
abbrev hk : Block := ctxH s.mem (K s)
/-- The IV and the additional data. -/
abbrev iv : List Byte := bytesAt s.mem (Nn s) (NL s)
abbrev ad : List Byte := bytesAt s.mem (Ad s) (AL s).toNat
/-- The first counter block. -/
abbrev icb : Block := inc32 (j0 (hk s) (iv s))

/-- Slice `i`: its address and its length, in the memory on entry. -/
abbrev sb (i : Nat) : Addr := s.mem.readW (Src s + BitVec.ofNat 64 (16 * i)) 64
abbrev sl (i : Nat) : Nat := (s.mem.readW (Src s + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) 64).toNat

end

/-! ## The slices -/

theorem desc_off (i : Nat) : i * (2 * (64 / 8)) = 16 * i := by omega_using []

theorem gl_succ (s : State) (i : Nat) : gl s (i + 1) = gl s i + sl s i := by
  simp only [gl, sl]
  rw [Proof.Gcm.gatheredLen_succ, desc_off]

theorem pt_succ (s : State) (i : Nat) : pt s (i + 1) = pt s i ++ bytesAt s.mem (sb s i) (sl s i) := by
  simp only [pt, sb, sl]
  rw [Proof.Gcm.gathered_succ, desc_off, BitVec.setWidth_eq]

theorem length_pt (s : State) (i : Nat) : (pt s i).length = gl s i := Proof.Gcm.length_gathered _ _ _ _

theorem gl_mono (s : State) {i j : Nat} (h : i ≤ j) : gl s i ≤ gl s j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Nat.le_refl _
    · rw [gl_succ]; exact Nat.le_trans (ih (by omega_using [h])) (Nat.le_add_right _ _)

/-- Slice `i` is listed. -/
theorem slice_mem (s : State) {i : Nat} (hi : i < Cnt s) : (⟨sb s i, sl s i⟩ : Region) ∈ lsR s := by
  simp only [lsR, Sig.listed, List.mem_map, List.mem_range]
  refine ⟨i, hi, ?_⟩
  simp only [desc_off, BitVec.setWidth_eq, Elem.size, Nat.mul_one]

end VG.Proof.AesGcm.X86_64.Gather
