module

public import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.AesGcm.X86_64.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Callee
public import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Proof.Gcm.SealGather
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecP
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.InlineCalls
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
meta import VerifiedGarbage.Impl.Gcm.X86_64
meta import VerifiedGarbage.Proof.AesGcm.Rounds
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Callee
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
meta import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Frame
meta import VerifiedGarbage.Proof.Framework.X86_64.InlineCalls
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Gcm.PrecomputedContract
meta import VerifiedGarbage.Proof.Gcm.SealGather
meta import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State
meta import VerifiedGarbage.TCB.X86_64.Target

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

end

/-! ### `AesGcm.X86_64.Gather.CT`, which this module and modules that import it used -/

section

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs from states with the
same public arguments and descriptors go through the same pieces: each load
of `work` from the stack, and of a descriptor's address from `work`, gives
both the same pointer (`rel_ld`), after which the taint analysis checks the
piece from it; every other value a piece branches on or addresses memory
with is the same in both runs by what correctness says of each (`pstep`):
the lengths, the slices done and the pointers, all functions of the public
arguments and the descriptors (`Pub`); and the calls get the same public
arguments.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (skip_rel)
open VG.Proof.Gcm (padA)

/-! ## Two runs, piece by piece -/

/-- A piece whose trace two runs share, with what correctness says of each run
after it. -/
theorem pstep {c : Prog isa} {F₁ F₂ G₁ G₂ : State → Prop}
    (hct : RelCT isa (fun s₁ s₂ => F₁ s₁ ∧ F₂ s₂) c fun _ _ => True)
    (hw₁ : ∀ s, F₁ s → WP isa c s G₁) (hw₂ : ∀ s, F₂ s → WP isa c s G₂) :
    RelCT isa (fun s₁ s₂ => F₁ s₁ ∧ F₂ s₂) c fun s₁ s₂ => G₁ s₁ ∧ G₂ s₂ :=
  (rel_wp hct (fun _ _ h => h) hw₁ hw₂).mono (fun _ _ h => h) fun _ _ h => h.2

/-- A block whose first instruction `i₀` leads each run to a state related to
the one it started from by `F`. -/
theorem rel_ld {P Q : State → State → Prop} {i₀ : Instr} {l : List Instr} (F : State → State → Prop)
    (hld : ∀ s₁ s₂, P s₁ s₂ → WP isa (.block [i₀]) s₁ (F s₁) ∧ WP isa (.block [i₀]) s₂ (F s₂))
    (hct₀ : RelCT isa P (.block [i₀]) fun _ _ => True)
    (hrest : RelCT isa (fun t₁ t₂ => ∃ σ₁ σ₂, P σ₁ σ₂ ∧ F σ₁ t₁ ∧ F σ₂ t₂) (.block l) Q) :
    RelCT isa P (.block (i₀ :: l)) Q :=
  rel_block_split (l₁ := [i₀]) (RelCT.seq ((hct₀.wpDep hld).mono (fun _ _ h => h) fun _ _ h => h.2) hrest)

/-- A load of `d` from `[b + off]`. -/
def LdF (d b : Reg) (off : Nat) (σ t : State) : Prop :=
  t.gpr d = σ.mem.readW (σ.gpr b + BitVec.ofNat 64 off) 64 ∧ (∀ r, r ≠ d → t.gpr r = σ.gpr r) ∧
    t.mem = σ.mem ∧ t.rd = σ.rd ∧ t.wr = σ.wr

/-- The registers `rs` and the loaded one agree after a load from a register
of `rs`, of the same value in both runs. -/
theorem ld_agree {P : State → State → Prop} {d b : Reg} {off : Nat} {rs : List Reg}
    (hag : ∀ s₁ s₂, P s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hS : ∀ s₁ s₂, P s₁ s₂ →
      s₁.mem.readW (s₁.gpr b + BitVec.ofNat 64 off) 64 = s₂.mem.readW (s₂.gpr b + BitVec.ofNat 64 off) 64) :
    ∀ t₁ t₂, (∃ σ₁ σ₂, P σ₁ σ₂ ∧ LdF d b off σ₁ t₁ ∧ LdF d b off σ₂ t₂) → ∀ r ∈ d :: rs, t₁.gpr r = t₂.gpr r := by
  rintro t₁ t₂ ⟨σ₁, σ₂, hσ, ⟨a₁, b₁, -⟩, ⟨a₂, b₂, -⟩⟩ r hr
  by_cases hx : r = d
  · subst hx; rw [a₁, a₂]; exact hS _ _ hσ
  · rw [b₁ r hx, b₂ r hx]; exact hag _ _ hσ r (List.mem_of_ne_of_mem hx hr)

/-! ## What two runs share -/

/-- What two entry states with the same public arguments share. -/
structure Pub (s₀ s₀' : State) : Prop where
  rdi : s₀'.gpr .rdi = s₀.gpr .rdi
  rsi : s₀'.gpr .rsi = s₀.gpr .rsi
  rdx : s₀'.gpr .rdx = s₀.gpr .rdx
  rcx : s₀'.gpr .rcx = s₀.gpr .rcx
  r8 : s₀'.gpr .r8 = s₀.gpr .r8
  r9 : s₀'.gpr .r9 = s₀.gpr .r9
  rsp : s₀'.gpr .rsp = s₀.gpr .rsp
  a : ∀ i, i < 6 → stackArg s₀' i = stackArg s₀ i
  desc : ∀ j < Cnt s₀ * 16, s₀'.mem (Src s₀ + BitVec.ofNat 64 j) = s₀.mem (Src s₀ + BitVec.ofNat 64 j)
  mx : s₀'.mxcsr = s₀.mxcsr

theorem Pub.of {s₀ s₀' : State} (h : Proof.AesGcm.sealGatherPub s₀ s₀') : Pub s₀ s₀' := by
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, a₀, a₁, a₂, a₃, a₄, a₅, hd, hm⟩ := h
  refine ⟨q₁.symm, q₂.symm, q₃.symm, q₄.symm, q₅.symm, q₆.symm, q₇.symm, fun i hi => ?_,
    fun j hj => (hd j hj).symm, hm.symm⟩
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a₀.symm, a₁.symm, a₂.symm, a₃.symm, a₄.symm, a₅.symm]

section
variable {s₀ s₀' : State} (pb : Pub s₀ s₀')
include pb

theorem Pub.src : Src s₀' = Src s₀ := pb.a 0 (by decide)
theorem Pub.cnt : Cnt s₀' = Cnt s₀ := by simp only [Cnt, pb.a 1 (by decide)]
theorem Pub.dst : Dst s₀' = Dst s₀ := pb.a 2 (by decide)
theorem Pub.len : stackArg s₀' 3 = stackArg s₀ 3 := pb.a 3 (by decide)
theorem Pub.eL : L s₀' = L s₀ := by simp only [L, pb.len]
theorem Pub.w : W s₀' = W s₀ := pb.a 5 (by decide)

/-- A word of the descriptors. -/
theorem Pub.descW {j : Nat} (hj : j + 8 ≤ Cnt s₀ * 16) :
    s₀'.mem.readW (Src s₀ + BitVec.ofNat 64 j) 64 = s₀.mem.readW (Src s₀ + BitVec.ofNat 64 j) 64 :=
  (Mem.readW_congr fun k hk => by
    rw [BitVec.add_assoc, ofNat_add_ofNat]; exact (pb.desc _ (by omega_using [hj, hk])).symm).symm

theorem Pub.sb {i : Nat} (hi : i < Cnt s₀) : sb s₀' i = sb s₀ i := by
  show s₀'.mem.readW (Src s₀' + BitVec.ofNat 64 (16 * i)) 64 = s₀.mem.readW (Src s₀ + BitVec.ofNat 64 (16 * i)) 64
  rw [pb.src]; exact pb.descW (by omega_using [hi])

theorem Pub.sl {i : Nat} (hi : i < Cnt s₀) : sl s₀' i = sl s₀ i := by
  show (s₀'.mem.readW (Src s₀' + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) 64).toNat =
    (s₀.mem.readW (Src s₀ + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) 64).toNat
  rw [pb.src, BitVec.add_assoc, ofNat_add_ofNat, pb.descW (by omega_using [hi])]

theorem Pub.gl {i : Nat} (hi : i ≤ Cnt s₀) : gl s₀' i = gl s₀ i := by
  induction i with
  | zero => rw [gl_zero, gl_zero]
  | succ i ih => rw [gl_succ, gl_succ, ih (by omega_using [hi]), pb.sl (by omega_using [hi])]

end

end VG.Proof.AesGcm.X86_64.Gather

end

end

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: related runs

Untrusted: everything here is checked by Lean. Code runs related from
states `P` relates when it does from each pair of them, related as
ChaCha20-Poly1305's gathering relates them
(`Proof/ChaCha20Poly1305/X86_64/Gather/LoopCT.lean`, `Eq2`): `rel_of_eq2`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT)
open VG.Proof.AesGcm.X86_64 (rel_block_split)

/-- Related runs, from relating each pair of states. -/
theorem rel_of_eq2 {P : State → State → Prop} {c : Prog isa}
    (h : ∀ σ₁ σ₂, P σ₁ σ₂ → RelCT isa (Eq2 σ₁ σ₂) c TT) : RelCT isa P c fun _ _ => True :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂ => h s₁ s₂ hp s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂

end VG.Proof.AesGcm.X86_64.Gather
