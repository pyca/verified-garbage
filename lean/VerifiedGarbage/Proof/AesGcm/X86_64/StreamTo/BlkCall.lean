module

public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.CallSp
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Aes.KeyExp
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Framework.SigEval
public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.Sig

/-! ### `AesGcm.X86_64.StreamTo.Callee`, which this module and modules that import it used -/

section

/-!
# AES-GCM out of place, x86-64: the whole blocks' function called

Untrusted: everything here is checked by Lean. What a caller needs of
`vg_aes_gcm_encrypt_blocks_to`, by its contract in the terms of this target
(`BlkToFn`, by `encryptBlocksToX86_64M`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.StreamTo

open VG VG.X86_64
open VG.Impl.AesGcm.X86_64 (Fn)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm (arg args)

/-- An implementation of `vg_aes_gcm_encrypt_blocks_to` for a key context of
kind `M`, by `encryptBlocksToX86_64M M`, that writes `rsp` only in its
frames, uses at most 24 bytes of stack and loads no `mxcsr`. -/
structure BlkToFn (M : CtxMode) where
  fn : Fn
  ok : ∀ s, (Proof.AesGcm.encryptBlocksToX86_64M M).pre s →
    ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ (Proof.AesGcm.encryptBlocksToX86_64M M).post s s'
  ct : ConstantTime isa (Proof.AesGcm.encryptBlocksToX86_64M M).pre Proof.AesGcm.blocksToPub fn.code
  sp : SpSafe fn.code
  xd : fn.code.x86_64Depth ≤ 24
  mx : fn.code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : fn.code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  spAll : fn.code.all (fun i => !X86_64.isa.writesSp i) = true

end VG.Proof.AesGcm.X86_64.StreamTo

end

end

/-! ### `AesGcm.X86_64.StreamTo.Steps`, which this module and modules that import it used -/

section

/-! ### `AesGcm.X86_64.StreamTo.Mid`, which this module and modules that import it used -/

section

/-! ### `AesGcm.X86_64.StreamTo.Base`, which this module and modules that import it used -/

section

/-!
# AES-GCM streaming encryption out of place, x86-64: the setting

Untrusted: everything here is checked by Lean. The arguments of the entry
state `s` (`K`, `St`, `AL`, `TL`, `Src`, `L`, `Dst`, `W`), their regions, and
the facts about them by name (`SP'`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.StreamTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

section
variable (s : State)

abbrev K : Addr := s.gpr .rdi
abbrev St : Addr := s.gpr .rdx
abbrev Src : Addr := s.gpr .r9
abbrev L : Nat := (stackArg s 0).toNat
abbrev Dst : Addr := stackArg s 1
abbrev W : Addr := stackArg s 3
abbrev SP : Addr := s.gpr .rsp
abbrev stR : Region := ⟨St s, 80⟩
abbrev srcR : Region := ⟨Src s, L s⟩
abbrev dR : Region := ⟨Dst s, L s⟩
abbrev wkR : Region := ⟨W s, 2192⟩
/-- The stack arguments `len`, `dst`, `dst_len` and `work`. -/
abbrev aR : Region := ⟨SP s + BitVec.ofNat 64 8, 32⟩
/-- What the code writes: the state, the output and `work`. -/
abbrev wR : List Region := [stR s, dR s, wkR s]
/-- The stack the calls use. -/
abbrev tR : Region := below (SP s) 2624

end

/-- The key context, of kind `M`. -/
abbrev kR (M : CtxMode) (s : State) : Region := ⟨K s, M.len⟩

/-- The regions of `s` with a key context of kind `M`, disjoint and not
wrapping around, by name (with the output's length `dst_len` equal to
`len`). -/
structure SP' (M : CtxMode) (s : State) : Prop where
  rd : s.rd = [kR M s, srcR s, aR s]
  wr : s.wr = wR s
  dl : stackArg s 2 = stackArg s 0
  k_st : (kR M s).Disjoint (stR s)
  k_d : (kR M s).Disjoint (dR s)
  k_w : (kR M s).Disjoint (wkR s)
  st_r : (stR s).Disjoint (srcR s)
  st_d : (stR s).Disjoint (dR s)
  st_w : (stR s).Disjoint (wkR s)
  st_a : (stR s).Disjoint (aR s)
  r_d : (srcR s).Disjoint (dR s)
  r_w : (srcR s).Disjoint (wkR s)
  d_w : (dR s).Disjoint (wkR s)
  d_a : (dR s).Disjoint (aR s)
  w_a : (wkR s).Disjoint (aR s)
  t_st : (⟨SP s, 8⟩ : Region).Disjoint (stR s)
  t_d : (⟨SP s, 8⟩ : Region).Disjoint (dR s)
  t_w : (⟨SP s, 8⟩ : Region).Disjoint (wkR s)
  b_k : (tR s).Disjoint (kR M s)
  b_st : (tR s).Disjoint (stR s)
  b_r : (tR s).Disjoint (srcR s)
  b_d : (tR s).Disjoint (dR s)
  b_w : (tR s).Disjoint (wkR s)
  w_k : (K s).toNat + M.len ≤ 2 ^ 64
  w_st : (St s).toNat + 80 ≤ 2 ^ 64
  w_r : (Src s).toNat + L s ≤ 2 ^ 64
  w_d : (Dst s).toNat + L s ≤ 2 ^ 64
  w_w : (W s).toNat + 2192 ≤ 2 ^ 64
  w_t : 2624 ≤ (SP s).toNat
  w_sp : (SP s).toNat + 40 ≤ 2 ^ 64
  rounds : (s.gpr .rsi).toNat = 10 ∨ (s.gpr .rsi).toNat = 12 ∨ (s.gpr .rsi).toNat = 14
  ok : M.ok s.mem (K s)

end VG.Proof.AesGcm.X86_64.StreamTo

end

end

end

/-!
# AES-GCM out of place, x86-64: the stack arguments of a call

Untrusted: everything here is checked by Lean. The stack arguments of the
state a call enters, read from the caller's stack (`stackArg_entry`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.StreamTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

/-- `stackArg` of the state a call enters, from the caller's stack. -/
theorem stackArg_entry {t : State} {F : Addr} (hsp : t.gpr .rsp = F) (hF : 8 ≤ F.toNat) (rd wr : List Region)
    {i : Nat} (hi : F.toNat + 8 * i + 8 ≤ 2 ^ 64) :
    stackArg (t.callEntry.withRegions rd wr) i = t.mem.readW (F + BitVec.ofNat 64 (8 * i)) 64 := by
  have hb : F - 8 + BitVec.ofNat 64 (8 * (i + 1)) = F + BitVec.ofNat 64 (8 * i) := by
    rw [show 8 * (i + 1) = 8 + 8 * i by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc,
      show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
  have hsep := Offset.sep (F - 8) (d := 8 * (i + 1)) (n := 8) (e := 0) (k := 8) (by omega_using []) (by omega_using [hF, hi]) (by omega_using [])
  rw [show F - 8 + BitVec.ofNat 64 0 = F - 8 from BitVec.add_zero _, hb] at hsep
  simp only [stackArg, stackArgAddr, State.withRegions_mem, State.withRegions_gpr, State.callEntry_rsp,
    State.callEntry_mem, hsp, hb]
  exact Mem.readW_writeW_sep hsep (by decide)

end VG.Proof.AesGcm.X86_64.StreamTo

end

end

/-!
# AES-GCM out of place, x86-64: addresses and regions

Untrusted: everything here is checked by Lean. Offsets below an address
(`sub_add_ofNat`), the parts of a buffer that does not wrap around
(`off_bound`), and `Covers` of a list of regions (`covers_cons'`,
`covers_nil'`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.StreamTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

theorem sub_add_ofNat (p : Addr) {b d : Nat} (h : d ≤ b) :
    p - BitVec.ofNat 64 b + BitVec.ofNat 64 d = p - BitVec.ofNat 64 (b - d) := by
  rw [Offset.sub_ofNat_eq p (show b - d ≤ b by omega_arith), Nat.sub_sub_self h]

/-- A part of a buffer that does not wrap around does not either. -/
theorem off_bound {p : Addr} {o n L : Nat} (hw : p.toNat + L ≤ 2 ^ 64) (h : o + n ≤ L) :
    (p + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; have := (p + BitVec.ofNat 64 o).isLt; omega_arith
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]
    omega_arith

theorem covers_cons' {r : Region} {rs ts : List Region} (h₁ : Covers [r] ts) (h₂ : Covers rs ts) :
    Covers (r :: rs) ts := by
  intro a n ⟨x, hx, hc⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h₁ a n ⟨x, List.mem_singleton_self _, hc⟩
  · exact h₂ a n ⟨x, hx, hc⟩

theorem covers_nil' {ts : List Region} : Covers [] ts := by
  intro a n ⟨x, hx, _⟩; cases hx

end VG.Proof.AesGcm.X86_64.StreamTo
